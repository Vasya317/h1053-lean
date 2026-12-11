module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import PublicationFormalization.H1053.EliminationReplay
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators

public abbrev F06Exponent (n : Nat) := Fin n →₀ Nat

@[expose] public def f06Weight {n : Nat} (e : F06Exponent n) : Nat := ∑ i : Fin n, e i

public def f06Code {n : Nat} (e : F06Exponent n) : Nat :=
  ∑ i : Fin n, e i * 4 ^ i.val

public theorem f06Code_add {n : Nat} (a b : F06Exponent n) : f06Code (a + b) = f06Code a + f06Code b := by
  unfold f06Code
  simp only [Finsupp.add_apply, Nat.add_mul, Finset.sum_add_distrib]

public theorem f06Code_single {n : Nat} (i : Fin n) (a : Nat) :
    f06Code (Finsupp.single i a) = a * 4 ^ i.val := by
  unfold f06Code
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

public theorem f06Weight_add {n : Nat} (a b : F06Exponent n) : f06Weight (a + b) = f06Weight a + f06Weight b := by
  unfold f06Weight
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]

public theorem f06Weight_single {n : Nat} (i : Fin n) (a : Nat) :
    f06Weight (Finsupp.single i a) = a := by
  unfold f06Weight
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_single]

public theorem f06CodeComplementAdd {n : Nat} (cap target q : F06Exponent n)
    (ht : target ≤ cap) (hq : q ≤ target) :
    f06Code (cap - target) + f06Code q = f06Code (cap - (target - q)) := by
  unfold f06Code
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.tsub_apply, ← Nat.add_mul]
  have hp : cap i - target i + q i = cap i - (target i - q i) := by
    have hi := ht i
    have hj := hq i
    omega
  rw [hp]

public theorem f06WeightSub {n : Nat} (target q : F06Exponent n) (hq : q ≤ target) :
    f06Weight (target - q) = f06Weight target - f06Weight q := by
  have h : f06Weight (target - q) + f06Weight q = f06Weight target := by
    unfold f06Weight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by
      simp only [Finsupp.tsub_apply]
      exact Nat.sub_add_cancel (hq i))
  omega

/-- All arithmetic in this function, including multiplication, is modulo
`2^64`. Logical right shifts implement the archived unsigned protocol. -/
@[expose] public def f06Mix64 (x : BitVec 64) : BitVec 64 :=
  let x := x + 0x9E3779B97F4A7C15
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  x ^^^ (x >>> 31)

@[expose] public def f06Key (seed blockDegree blockIndex : Nat) : BitVec 64 :=
  f06Mix64 ((BitVec.ofNat 64 seed) ^^^ ((BitVec.ofNat 64 blockDegree) <<< 48) ^^^
    (BitVec.ofNat 64 blockIndex))

public noncomputable def f06SeedBit {n : Nat} (cap e : F06Exponent n)
    (seed blockDegree blockIndex : Nat) : Bool :=
  (f06Mix64 ((BitVec.ofNat 64 (f06Code (cap - e))) ^^^
    f06Key seed blockDegree blockIndex)).getLsbD 0

public noncomputable def f06ProtocolBit {n : Nat} (cap target q : F06Exponent n)
    (seed blockDegree blockIndex : Nat) : Bool :=
  if q ≤ target then
    (f06Mix64 ((BitVec.ofNat 64 (f06Code (cap - target) + f06Code q)) ^^^
      f06Key seed blockDegree blockIndex)).getLsbD 0
  else false

public theorem f06ProtocolBit_eq_seedBit {n : Nat} (cap target q : F06Exponent n)
    (ht : target ≤ cap) (seed blockDegree blockIndex : Nat) :
    f06ProtocolBit cap target q seed blockDegree blockIndex =
      if q ≤ target then f06SeedBit cap (target - q) seed blockDegree blockIndex else false := by
  unfold f06ProtocolBit f06SeedBit
  split
  · rename_i hq
    rw [f06CodeComplementAdd cap target q ht hq]
  · rfl

@[expose] public def f06TupleCode {n : Nat} (e : Fin n → Nat) : Nat :=
  ((List.finRange n).map (fun i => e i * 4 ^ i.val)).sum

public theorem f06TupleCode_eq {n : Nat} (e : F06Exponent n) :
    f06TupleCode (fun i => e i) = f06Code e := by
  unfold f06TupleCode f06Code
  rw [← List.toFinset_finRange n, List.sum_toFinset _ (List.nodup_finRange n)]

@[expose] public def f06TupleBit {n : Nat} (cap target q : Fin n → Nat)
    (seed blockDegree blockIndex : Nat) : Bool :=
  if (List.finRange n).all (fun i => decide (q i ≤ target i)) then
    (f06Mix64 ((BitVec.ofNat 64 (f06TupleCode (fun i => cap i - target i) +
      f06TupleCode q)) ^^^ f06Key seed blockDegree blockIndex)).getLsbD 0
  else false

/-- The executable tuple routine determines the exact bit of the
polynomial definition, including the nondivisibility branch. -/
public theorem f06TupleBit_eq {n : Nat} (cap target q : F06Exponent n)
    (seed blockDegree blockIndex : Nat) :
    f06TupleBit (fun i => cap i) (fun i => target i) (fun i => q i)
      seed blockDegree blockIndex = f06ProtocolBit cap target q seed blockDegree blockIndex := by
  have hle : ((List.finRange n).all (fun i => decide (q i ≤ target i)) = true) ↔ q ≤ target := by
    rw [List.all_eq_true]
    constructor
    · intro h i
      exact of_decide_eq_true (h i (List.mem_finRange i))
    · intro h i _
      exact decide_eq_true (h i)
  have hcode : f06TupleCode (fun i => cap i - target i) = f06Code (cap - target) := by
    simpa only [Finsupp.tsub_apply] using f06TupleCode_eq (cap - target)
  unfold f06TupleBit f06ProtocolBit
  by_cases hq : q ≤ target
  · rw [ite_eq_left (hle.mpr hq), ite_eq_left hq, hcode, f06TupleCode_eq]
  · rw [ite_eq_right (fun h => hq (hle.mp h)), ite_eq_right hq]

public noncomputable def f06Allowed {n : Nat} (cap : F06Exponent n) :
    Finset (F06Exponent n) := by
  classical
  exact Finset.univ.image (fun x : (i : Fin n) → Fin (cap i + 1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (x i).val))

public theorem f06MemAllowed {n : Nat} (cap e : F06Exponent n) :
    e ∈ f06Allowed cap ↔ e ≤ cap := by
  classical
  rw [f06Allowed, Finset.mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩ i
    simpa using Nat.le_of_lt_succ (x i).isLt
  · intro he
    refine ⟨fun i => ⟨e i, Nat.lt_succ_of_le (he i)⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp

public noncomputable def f06Support {n : Nat} (cap : F06Exponent n) (degree : Nat) :
    Finset (F06Exponent n) :=
  (f06Allowed cap).filter (fun e => f06Weight e = degree)

public theorem f06MemSupport {n : Nat} (cap e : F06Exponent n) (degree : Nat) :
    e ∈ f06Support cap degree ↔ e ≤ cap ∧ f06Weight e = degree := by
  rw [f06Support, Finset.mem_filter, f06MemAllowed]

public noncomputable def f06SeededForm {n : Nat} (cap : F06Exponent n)
    (degree seed blockDegree blockIndex : Nat) : MvPolynomial (Fin n) ℤ :=
  ∑ e ∈ f06Support cap degree,
    MvPolynomial.monomial e (if f06SeedBit cap e seed blockDegree blockIndex then 1 else 0)

public theorem f06SeededForm_eq_sum {n : Nat} (cap : F06Exponent n)
    (degree seed blockDegree blockIndex : Nat) :
    f06SeededForm cap degree seed blockDegree blockIndex =
      ∑ e ∈ f06Support cap degree,
        MvPolynomial.monomial e (if f06SeedBit cap e seed blockDegree blockIndex then 1 else 0) := by
  unfold f06SeededForm
  rfl

public theorem f06SeededFormCoeff {n : Nat} (cap e : F06Exponent n)
    (degree seed blockDegree blockIndex : Nat) (hmem : e ∈ f06Support cap degree) :
    (f06SeededForm cap degree seed blockDegree blockIndex).coeff e =
      if f06SeedBit cap e seed blockDegree blockIndex then 1 else 0 := by
  classical
  rw [f06SeededForm, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [MvPolynomial.coeff_monomial, hb]
  · exact fun he => (he hmem).elim

/-- The archived bit is the corresponding integral product coefficient,
not an arbitrary bit in a matrix with the correct dimensions. -/
public theorem f06ProtocolIntCoefficient {n : Nat}
    (cap target q : F06Exponent n) (ht : target ≤ cap)
    (seed blockDegree blockIndex T : Nat)
    (hT : f06Weight target = T) (hQ : f06Weight q = blockDegree) :
    ((f06SeededForm cap (T - blockDegree) seed blockDegree blockIndex) *
      MvPolynomial.monomial q (1 : ℤ)).coeff target =
      if f06ProtocolBit cap target q seed blockDegree blockIndex then 1 else 0 := by
  rw [MvPolynomial.coeff_mul_monomial', f06ProtocolBit_eq_seedBit cap target q ht]
  by_cases hq : q ≤ target
  · have hs : target - q ∈ f06Support cap (T - blockDegree) := by
      rw [f06MemSupport, f06WeightSub target q hq, hT, hQ]
      exact ⟨(tsub_le_self.trans ht), rfl⟩
    simp [hq, f06SeededFormCoeff cap (target - q) (T - blockDegree)
      seed blockDegree blockIndex hs]
  · simp [hq]

public noncomputable def f06IntegralMatrix {n : Nat} {ρ κ : Type*}
    (cap : F06Exponent n) (target : ρ → F06Exponent n) (source : κ → F06Exponent n)
    (degree index : κ → Nat) (T seed : Nat) : Matrix ρ κ ℤ :=
  fun r j => ((f06SeededForm cap (T - degree j) seed (degree j) (index j)) *
    MvPolynomial.monomial (source j) (1 : ℤ)).coeff (target r)

public theorem f06IntegralMatrix_entry {n : Nat} {ρ κ : Type*}
    (cap : F06Exponent n) (target : ρ → F06Exponent n) (source : κ → F06Exponent n)
    (degree index : κ → Nat) (T seed : Nat) (r : ρ) (j : κ) :
    f06IntegralMatrix cap target source degree index T seed r j =
    ((f06SeededForm cap (T - degree j) seed (degree j) (index j)) *
      MvPolynomial.monomial (source j) (1 : ℤ)).coeff (target r) := by
  unfold f06IntegralMatrix
  rfl

public noncomputable def f06BitMatrix {n : Nat} {ρ κ : Type*}
    (cap : F06Exponent n) (target : ρ → F06Exponent n) (source : κ → F06Exponent n)
    (degree index : κ → Nat) (seed : Nat) : Matrix ρ κ (ZMod 2) :=
  fun r j => if f06ProtocolBit cap (target r) (source j) seed (degree j) (index j)
    then 1 else 0

public theorem f06BitMatrix_entry {n : Nat} {ρ κ : Type*}
    (cap : F06Exponent n) (target : ρ → F06Exponent n) (source : κ → F06Exponent n)
    (degree index : κ → Nat) (seed : Nat) (r : ρ) (j : κ) :
    f06BitMatrix cap target source degree index seed r j =
      (if f06ProtocolBit cap (target r) (source j) seed (degree j) (index j)
       then 1 else 0) := by
  unfold f06BitMatrix
  rfl

public theorem f06MapIntegralMatrix {n : Nat} {ρ κ : Type*}
    (cap : F06Exponent n) (target : ρ → F06Exponent n) (source : κ → F06Exponent n)
    (degree index : κ → Nat) (T seed : Nat)
    (ht : ∀ r, target r ≤ cap) (hT : ∀ r, f06Weight (target r) = T)
    (hq : ∀ j, f06Weight (source j) = degree j) :
    (f06IntegralMatrix cap target source degree index T seed).map
      (Int.castRingHom (ZMod 2)) = f06BitMatrix cap target source degree index seed := by
  ext r j
  change (Int.castRingHom (ZMod 2)) (((f06SeededForm cap (T - degree j) seed
      (degree j) (index j)) * MvPolynomial.monomial (source j) (1 : ℤ)).coeff (target r)) =
    if f06ProtocolBit cap (target r) (source j) seed (degree j) (index j) then 1 else 0
  rw [f06ProtocolIntCoefficient cap _ _ (ht r) seed (degree j) (index j) T (hT r) (hq j)]
  split <;> simp

/-- This combines the verified entry interpretation, reduction to
characteristic zero, and LU soundness. The equality `hpacked` is still a
concrete per-certificate obligation, not implied by matching SHA-256s. -/
public theorem f06RankOfCheckedPackedMinor {n t : Nat} {ρ κ K : Type*}
    [Fintype ρ] [Fintype κ] [Field K] [CharZero K]
    (cap : F06Exponent n) (target : ρ → F06Exponent n) (source : κ → F06Exponent n)
    (degree index : κ → Nat) (T seed : Nat)
    (ht : ∀ r, target r ≤ cap) (hT : ∀ r, f06Weight (target r) = T)
    (hq : ∀ j, f06Weight (source j) = degree j)
    (rows : Fin t → ρ) (cols : Fin t → κ) (a l u : Vector (BitVec t) t)
    (hsize : t = min (Fintype.card ρ) (Fintype.card κ))
    (hpacked : binaryMatrix a = (f06BitMatrix cap target source degree index seed).submatrix
      rows cols)
    (blocks : List (List (Fin t))) (hcover : blocks.flatten = List.finRange t)
    (hvalid : blocks.all (checkBinaryLURows a l u) = true) :
    ((f06IntegralMatrix cap target source degree index T seed).map
      (Int.castRingHom K)).rank = min (Fintype.card ρ) (Fintype.card κ) := by
  apply maximalRankOfCheckedBinaryLU (_ : Matrix ρ κ ℤ) rows cols a l u blocks hsize
  · rw [f06MapIntegralMatrix cap target source degree index T seed ht hT hq]
    exact hpacked
  · exact hcover
  · exact hvalid

variable {R : Type*} [CommRing R]

public noncomputable def f06CapIdeal {n : Nat} (cap : F06Exponent n) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span ((fun e => MvPolynomial.monomial e (1 : R)) ''
    Set.range (fun i : Fin n => Finsupp.single i (cap i + 1)))

public theorem f06CapIdeal_eq {n : Nat} (cap : F06Exponent n) :
    (f06CapIdeal cap : Ideal (MvPolynomial (Fin n) R)) =
      Ideal.span ((fun e => MvPolynomial.monomial e (1 : R)) ''
        Set.range (fun i : Fin n => Finsupp.single i (cap i + 1))) := by
  unfold f06CapIdeal
  rfl

public theorem f06CoeffZeroOfCapIdeal {n : Nat} (cap target : F06Exponent n)
    (p : MvPolynomial (Fin n) R) (hp : p ∈ f06CapIdeal cap) (ht : target ≤ cap) :
    p.coeff target = 0 := by
  by_contra hn
  obtain ⟨e, ⟨i, rfl⟩, he⟩ :=
    MvPolynomial.mem_ideal_span_monomial_image.mp hp target
      (MvPolynomial.mem_support_iff.mpr hn)
  have hi := he i
  have hti := ht i
  simp only [Finsupp.single_eq_same] at hi
  omega

/-- Allowed target coordinates depend just on the class modulo the powers
`x_i^(cap_i+1)`. This justifies discarding monomials above the cap. -/
public theorem f06CoeffInvariantModCapIdeal {n : Nat} (cap target : F06Exponent n)
    (p q : MvPolynomial (Fin n) R) (ht : target ≤ cap)
    (h : Ideal.Quotient.mk (f06CapIdeal cap) p = Ideal.Quotient.mk (f06CapIdeal cap) q) :
    p.coeff target = q.coeff target := by
  have hz := f06CoeffZeroOfCapIdeal cap target (p - q) (Ideal.Quotient.eq.mp h) ht
  rwa [MvPolynomial.coeff_sub, sub_eq_zero] at hz

/-- A polynomial lies in the power ideal exactly when all retained
coordinates vanish. The converse uses one excessive exponent per term. -/
public theorem f06MemCapIdealIff {n : Nat} (cap : F06Exponent n)
    (p : MvPolynomial (Fin n) R) :
    p ∈ f06CapIdeal cap ↔ ∀ e ≤ cap, p.coeff e = 0 := by
  constructor
  · exact fun h e he => f06CoeffZeroOfCapIdeal cap e p h he
  · intro h
    apply MvPolynomial.mem_ideal_span_monomial_image.mpr
    intro e he
    have hn : ¬ e ≤ cap := fun hc => (MvPolynomial.mem_support_iff.mp he) (h e hc)
    have hn' : ¬ ∀ i : Fin n, e i ≤ cap i := hn
    obtain ⟨i, hi⟩ := not_forall.mp hn'
    refine ⟨Finsupp.single i (cap i + 1), ⟨i, rfl⟩, ?_⟩
    intro j
    by_cases hij : i = j
    · subst j
      simp [Finsupp.single_eq_same, Nat.succ_le_of_lt (Nat.lt_of_not_ge hi)]
    · simp [Finsupp.single_eq_of_ne' hij]

/-- The unique representative using only the standard bounded monomials. -/
public noncomputable def f06NormalForm {n : Nat} (cap : F06Exponent n)
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ e ∈ f06Allowed cap, MvPolynomial.monomial e (p.coeff e)

public theorem f06NormalFormCoeff {n : Nat} (cap e : F06Exponent n)
    (p : MvPolynomial (Fin n) R) :
    (f06NormalForm cap p).coeff e = if e ≤ cap then p.coeff e else 0 := by
  classical
  rw [f06NormalForm, MvPolynomial.coeff_sum]
  by_cases he : e ≤ cap
  · rw [ite_eq_left he, Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      simp [MvPolynomial.coeff_monomial, hb]
    · exact fun hm => (hm ((f06MemAllowed cap e).mpr he)).elim
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro b hb
    have hbe : b ≠ e := fun hbe => he (hbe ▸ (f06MemAllowed cap b).mp hb)
    simp [MvPolynomial.coeff_monomial, hbe]

public theorem f06NormalForm_sameClass {n : Nat} (cap : F06Exponent n)
    (p : MvPolynomial (Fin n) R) :
    Ideal.Quotient.mk (f06CapIdeal cap) (f06NormalForm cap p) =
      Ideal.Quotient.mk (f06CapIdeal cap) p := by
  apply Ideal.Quotient.eq.mpr
  apply (f06MemCapIdealIff cap _).mpr
  intro e he
  rw [MvPolynomial.coeff_sub, f06NormalFormCoeff, ite_eq_left he, sub_self]

public theorem f06NormalForm_eqOfSameClass {n : Nat} (cap : F06Exponent n)
    (p q : MvPolynomial (Fin n) R)
    (h : Ideal.Quotient.mk (f06CapIdeal cap) p = Ideal.Quotient.mk (f06CapIdeal cap) q) :
    f06NormalForm cap p = f06NormalForm cap q := by
  apply MvPolynomial.ext
  intro e
  rw [f06NormalFormCoeff, f06NormalFormCoeff]
  split
  · rename_i he
    exact f06CoeffInvariantModCapIdeal cap e p q he h
  · rfl

end PublicationFormalization.H1053
