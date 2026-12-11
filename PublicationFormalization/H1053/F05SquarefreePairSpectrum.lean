module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

private theorem f05GramEnergy {E V : Type*} (S : Finset E) (T : Finset V)
    (B : E → V → ℝ) (z : E → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, z a * z b * (∑ i ∈ T, B a i * B b i)) =
      ∑ i ∈ T, (∑ a ∈ S, B a i * z a)^2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b ∈ S, ∑ i ∈ T, ∑ a ∈ S, B a i * z a * (B b i * z b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

private theorem f05DiagonalEnergy {E : Type*} [DecidableEq E] (S : Finset E) (z : E → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, z a * z b * (if a = b then 1 else 0)) = ∑ a ∈ S, z a ^ 2 := by
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single a]
  · simp [pow_two]
  · intro b _ h
    simp [Ne.symm h]
  · exact fun hn => (hn ha).elim

/-- On centered edge vectors the vertex-incidence adjoint has squared
norm at most k, once the column Gram matrix is k I + J. -/
public theorem f05IncidenceAdjoint_centeredEnergy {E V : Type*} [DecidableEq V]
    (S : Finset E) (T : Finset V) (B : E → V → ℝ) (z : E → ℝ) (k rowMass : ℝ)
    (hk : 0 ≤ k)
    (hrows : ∀ a ∈ S, (∑ i ∈ T, B a i) = rowMass)
    (hgram : ∀ i ∈ T, ∀ j ∈ T,
      (∑ a ∈ S, B a i * B a j) = k * (if i=j then 1 else 0) + 1)
    (hcenter : (∑ a ∈ S, z a) = 0) :
    (∑ i ∈ T, (∑ a ∈ S, B a i * z a)^2) ≤ k * (∑ a ∈ S, z a^2) := by
  let y (i : V) := ∑ a ∈ S, B a i * z a
  let By (a : E) := ∑ i ∈ T, B a i * y i
  have hy : (∑ i ∈ T, y i) = 0 := by
    unfold y
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ S, rowMass * z a := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_mul, hrows a ha]
      _ = _ := by rw [← Finset.mul_sum, hcenter, mul_zero]
  have hBy : (∑ a ∈ S, By a^2) = k * (∑ i ∈ T, y i^2) := by
    unfold By
    rw [← f05GramEnergy T S (fun i a => B a i) y]
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T, (k * (y i*y j * (if i=j then 1 else 0)) + y i*y j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hgram i hi j hj]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, f05DiagonalEnergy,
          hy, mul_zero, add_zero]
  have hdot : (∑ a ∈ S, z a * By a) = ∑ i ∈ T, y i^2 := by
    unfold By
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ a ∈ S, (B a i * z a) * y i := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  change (∑ i ∈ T, y i^2) ≤ _
  let D := ∑ i ∈ T, y i^2
  by_cases hD : 0 < D
  · have hc := Finset.sum_mul_sq_le_sq_mul_sq S z By
    rw [hdot, hBy] at hc
    apply le_of_mul_le_mul_right _ hD
    change D * D ≤ (k * ∑ a ∈ S, z a ^ 2) * D
    convert hc using 1 <;> ring
  · have hn : 0 ≤ D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hz : D = 0 := le_antisymm (le_of_not_gt hD) hn
    change D ≤ _
    rw [hz]
    exact mul_nonneg hk (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- All subsets of a fixed degree in the Boolean monomial box. -/
@[expose] public def f05SquarefreeLayer (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard k

private def f05PairVertex {n : ℕ} (p : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ p then 1 else 0

private theorem f05PairVertex_rows {n : ℕ} (p : Finset (Fin n))
    (hp : p ∈ f05SquarefreeLayer n 2) :
    (∑ i : Fin n, f05PairVertex p i) = 2 := by
  have hcard := (Finset.mem_powersetCard.mp hp).2
  simp [f05PairVertex, hcard]

private theorem f05PairVertex_gram {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (∑ p ∈ f05SquarefreeLayer n 2, f05PairVertex p i * f05PairVertex p j) =
      ((n-2 : ℕ) : ℝ) * (if i=j then 1 else 0) + 1 := by
  have h := Finset.card_filter_powersetCard_subset ({i,j} : Finset (Fin n))
    Finset.univ 2 (Finset.subset_univ _) (Finset.card_le_two)
  have hx : ∀ p : Finset (Fin n), f05PairVertex p i * f05PairVertex p j =
      if {i,j} ⊆ p then 1 else 0 := by
    intro p
    by_cases hi : i ∈ p <;> by_cases hj : j ∈ p <;>
      simp [f05PairVertex, Finset.insert_subset_iff, hi, hj]
  simp_rw [hx, Finset.sum_boole, f05SquarefreeLayer, h, Finset.card_univ, Fintype.card_fin]
  by_cases hij : i=j
  · subst j
    simp [show n-1 = n-2+1 by omega, Nat.choose_one_right]
  · simp [hij]

private theorem f05PairVertex_overlap {n : ℕ} (p q : Finset (Fin n)) :
    (∑ i : Fin n, f05PairVertex p i * f05PairVertex q i) = ((p ∩ q).card : ℝ) := by
  have hx : ∀ i, f05PairVertex p i * f05PairVertex q i =
      if i ∈ p ∩ q then 1 else 0 := by
    intro i
    by_cases hp : i ∈ p <;> by_cases hq : i ∈ q <;> simp [f05PairVertex, hp, hq]
  have hh : Finset.univ.filter (fun i => i ∈ p ∩ q) = p ∩ q := by
    ext i
    simp
  simp_rw [hx, Finset.sum_boole, hh]

private def f05PairDisjoint {n : ℕ} (p t : Finset (Fin n)) : ℝ :=
  if Disjoint p t then 1 else 0

private theorem f05PairDisjoint_gram {n : ℕ} (k : ℕ) (p q : Finset (Fin n)) :
    (∑ t ∈ f05SquarefreeLayer n k, f05PairDisjoint p t * f05PairDisjoint q t) =
      ((n - (p ∪ q).card).choose k : ℝ) := by
  have hx : ∀ t, f05PairDisjoint p t * f05PairDisjoint q t =
      if Disjoint p t ∧ Disjoint q t then 1 else 0 := by
    intro t
    by_cases hp : Disjoint p t <;> by_cases hq : Disjoint q t <;>
      simp [f05PairDisjoint, hp, hq]
  have hfilter : (f05SquarefreeLayer n k).filter (fun t => Disjoint p t ∧ Disjoint q t) =
      (Finset.univ \ (p ∪ q)).powersetCard k := by
    ext t
    simp only [f05SquarefreeLayer, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.subset_sdiff]
    constructor
    · rintro ⟨hc, hp, hq⟩
      exact ⟨(Finset.disjoint_union_left.mpr ⟨hp, hq⟩).symm, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨hc, Finset.disjoint_union_left.mp h.symm⟩
  simp_rw [hx, Finset.sum_boole, hfilter, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ (p ∪ q)), Finset.card_univ, Fintype.card_fin]

private theorem f05PairDisjoint_decomp {n : ℕ} (k : ℕ)
    (p q : Finset (Fin n)) (hp : p ∈ f05SquarefreeLayer n 2) (hq : q ∈ f05SquarefreeLayer n 2) :
    let t0 : ℝ := (n-4).choose k
    let t1 : ℝ := (n-3).choose k
    let t2 : ℝ := (n-2).choose k
    (∑ t ∈ f05SquarefreeLayer n k, f05PairDisjoint p t * f05PairDisjoint q t) =
      t0 + (t1-t0) * (∑ i : Fin n, f05PairVertex p i * f05PairVertex q i) +
        (t2-2*t1+t0) * (if p=q then 1 else 0) := by
  dsimp only
  rw [f05PairDisjoint_gram, f05PairVertex_overlap]
  have hp' := (Finset.mem_powersetCard.mp hp).2
  have hq' := (Finset.mem_powersetCard.mp hq).2
  have hel := Finset.card_union_add_card_inter p q
  by_cases h : p = q
  · subst q
    simp only [Finset.union_self, Finset.inter_self, hp', Nat.cast_ofNat, ite_true]
    ring
  · have hlt : (p ∩ q).card < 2 := by
      have hle : (p ∩ q).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hp'
      by_contra! notlt
      have hcard : (p ∩ q).card = 2 := le_antisymm hle notlt
      have hleft : p ∩ q = p := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hright : p ∩ q = q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h (hleft.symm.trans hright)
    rcases (show (p ∩ q).card = 0 ∨ (p ∩ q).card = 1 by omega) with hz | ho
    · rw [show (p ∪ q).card = 4 by omega, hz, Nat.cast_zero, ite_eq_right h]
      ring
    · rw [show (p ∪ q).card = 3 by omega, ho, Nat.cast_one, ite_eq_right h]
      ring

/-- The unnormalized energy of the disjoint-set averaging operator,
on a vector indexed by two-element subsets. -/
@[expose] public noncomputable def f05DisjointPairLayerEnergy (n d : ℕ)
    (z : Finset (Fin n) → ℝ) : ℝ :=
  ∑ t ∈ f05SquarefreeLayer n d,
    (∑ p ∈ f05SquarefreeLayer n 2, if Disjoint p t then z p else 0)^2

/-- The disjoint-pair Gram operator on centered vectors: its nonconstant
energy is controlled by the overlap-one mode, not by its constant eigenvalue. -/
public theorem f05DisjointPairLayerEnergy_bound (n d : ℕ) (hn : 4 ≤ n) (z : Finset (Fin n) → ℝ)
    (hcenter : (∑ p ∈ f05SquarefreeLayer n 2, z p) = 0)
    (hμ : 0 ≤ ((n-3).choose d : ℝ) - ((n-4).choose d : ℝ)) :
    f05DisjointPairLayerEnergy n d z ≤
      (((n-2).choose d : ℝ) - 2*((n-3).choose d : ℝ) + ((n-4).choose d : ℝ) +
        ((n-2 : ℕ) : ℝ)*(((n-3).choose d : ℝ)-((n-4).choose d : ℝ))) *
      (∑ p ∈ f05SquarefreeLayer n 2, z p^2) := by
  let S := f05SquarefreeLayer n 2
  let T := f05SquarefreeLayer n d
  let t0 : ℝ := (n-4).choose d
  let t1 : ℝ := (n-3).choose d
  let t2 : ℝ := (n-2).choose d
  let k : ℝ := (n-2 : ℕ)
  have hI := f05IncidenceAdjoint_centeredEnergy S Finset.univ f05PairVertex z k 2
    (by dsimp [k]; exact_mod_cast (Nat.zero_le (n-2)))
    f05PairVertex_rows (fun i _ j _ => f05PairVertex_gram (by omega) i j) hcenter
  have henergy : f05DisjointPairLayerEnergy n d z =
      (∑ t ∈ T, (∑ p ∈ S, f05PairDisjoint p t * z p)^2) := by
    simp only [f05DisjointPairLayerEnergy, S, T, f05PairDisjoint, ite_mul, one_mul, zero_mul]
  rw [henergy, ← f05GramEnergy S T f05PairDisjoint z]
  change _ ≤ (t2-2*t1+t0+k*(t1-t0)) * (∑ p ∈ S, z p ^ 2)
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, (t0*(z p*z q) +
        (t1-t0)*(z p*z q*(∑ i : Fin n, f05PairVertex p i * f05PairVertex q i)) +
        (t2-2*t1+t0)*(z p*z q*(if p=q then 1 else 0))) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [f05PairDisjoint_decomp d p q hp hq]
      ring
    _ = (t1-t0)*(∑ i : Fin n, (∑ p ∈ S, f05PairVertex p i*z p)^2) +
        (t2-2*t1+t0)*(∑ p ∈ S, z p ^ 2) := by
      have hc : (∑ p ∈ S, z p) = 0 := hcenter
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, f05GramEnergy, f05DiagonalEnergy,
        hc, mul_zero, zero_add]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hI hμ
      linarith only [h]

@[expose] public noncomputable def f05DisjointPairEnergy (n : ℕ) (z : Finset (Fin n) → ℝ) : ℝ :=
  f05DisjointPairLayerEnergy n 5 z

public theorem f05DisjointPairEnergy_bound (n : ℕ) (hn : 4 ≤ n) (z : Finset (Fin n) → ℝ)
    (hcenter : (∑ p ∈ f05SquarefreeLayer n 2, z p) = 0)
    (hμ : 0 ≤ ((n-3).choose 5 : ℝ) - ((n-4).choose 5 : ℝ)) :
    f05DisjointPairEnergy n z ≤
      (((n-2).choose 5 : ℝ) - 2*((n-3).choose 5 : ℝ) + ((n-4).choose 5 : ℝ) +
        ((n-2 : ℕ) : ℝ)*(((n-3).choose 5 : ℝ)-((n-4).choose 5 : ℝ))) *
      (∑ p ∈ f05SquarefreeLayer n 2, z p^2) :=
  f05DisjointPairLayerEnergy_bound n 5 hn z hcenter hμ

#print axioms f05IncidenceAdjoint_centeredEnergy
#print axioms f05DisjointPairEnergy_bound

/-- Exact centered Gram energy for a singleton conditioned on a disjoint
set of size `d`. This is the other nontrivial Boolean source layer for a
degree-two monomial when the base has exactly one cubic factor. -/
public theorem f05DisjointSingletonLayerEnergy_eq (n d : ℕ)
    (z : Finset (Fin n) → ℝ)
    (hcenter : (∑ p ∈ f05SquarefreeLayer n 1, z p) = 0) :
    (∑ t ∈ f05SquarefreeLayer n d,
      (∑ p ∈ f05SquarefreeLayer n 1, if Disjoint p t then z p else 0)^2) =
      (((n-1).choose d : ℝ) - ((n-2).choose d : ℝ)) *
        (∑ p ∈ f05SquarefreeLayer n 1, z p^2) := by
  let S := f05SquarefreeLayer n 1
  let T := f05SquarefreeLayer n d
  let a : ℝ := (n-1).choose d
  let b : ℝ := (n-2).choose d
  have hg (p q : Finset (Fin n)) (hp : p ∈ S) (hq : q ∈ S) :
      (∑ t ∈ T, f05PairDisjoint p t * f05PairDisjoint q t) =
        b + (a-b)*(if p=q then 1 else 0) := by
    rw [f05PairDisjoint_gram]
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hp).2
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hq).2
    by_cases hij : i=j
    · subst j
      simp [a,b]
    · have hn : ({i} : Finset (Fin n)) ≠ {j} := by simpa using hij
      simp [hij,hn,b]
  calc
    _ = ∑ t ∈ T, (∑ p ∈ S, f05PairDisjoint p t * z p)^2 := by
      simp only [f05PairDisjoint, ite_mul, one_mul, zero_mul, S, T]
    _ = ∑ p ∈ S, ∑ q ∈ S, (b*(z p*z q) +
           (a-b)*(z p*z q*(if p=q then 1 else 0))) := by
      rw [← f05GramEnergy S T f05PairDisjoint z]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [hg p q hp hq]
      ring
    _ = _ := by
      have hc : (∑ p ∈ S, z p) = 0 := hcenter
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, f05DiagonalEnergy,
        hc, mul_zero, zero_add, a, b, S]

#print axioms f05DisjointSingletonLayerEnergy_eq

private theorem f05BoundaryBooleanConstant_rat :
    ∀ (N : Fin 19) (D : Fin 8) (A : Fin 3), 4 ≤ N.val → D.val+A.val ≤ N.val →
      A.val ≠ 0 →
      let n := N.val
      let d := D.val
      let a := A.val
      let β := ((a*d : ℕ) : ℚ) / (((n-a)*(n-d) : ℕ) : ℚ)
      let K := β * (((n-a).choose d : ℚ) * ((n-d).choose a : ℚ))
      (if a = 1 then ((n-1).choose d : ℚ)-((n-2).choose d : ℚ)
        else ((n-2).choose d : ℚ)-2*((n-3).choose d : ℚ)+((n-4).choose d : ℚ)+
          ((n-2 : ℕ) : ℚ)*(((n-3).choose d : ℚ)-((n-4).choose d : ℚ))) = K := by
  decide +kernel

private theorem f05BoundaryBooleanConstant (n d a : ℕ)
    (hn : 4 ≤ n ∧ n ≤ 18) (hd : d ≤ 7) (ha : a = 1 ∨ a = 2) (hdis : d+a ≤ n) :
    let β := ((a*d : ℕ) : ℝ) / (((n-a)*(n-d) : ℕ) : ℝ)
    let K := β * (((n-a).choose d : ℝ) * ((n-d).choose a : ℝ))
    (if a = 1 then ((n-1).choose d : ℝ)-((n-2).choose d : ℝ)
      else ((n-2).choose d : ℝ)-2*((n-3).choose d : ℝ)+((n-4).choose d : ℝ)+
        ((n-2 : ℕ) : ℝ)*(((n-3).choose d : ℝ)-((n-4).choose d : ℝ))) = K := by
  have ha0 : a ≠ 0 := by omega
  have h := congrArg (fun x : ℚ => (x : ℝ))
    (f05BoundaryBooleanConstant_rat ⟨n,by omega⟩ ⟨d,by omega⟩ ⟨a,by omega⟩ hn.1 hdis ha0)
  dsimp only at h ⊢
  rcases ha with rfl | rfl
  · simpa only [ite_true,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast] using h
  · simpa only [show (2:ℕ)≠1 by decide,ite_false,Rat.cast_add,Rat.cast_sub,Rat.cast_div,
      Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using h

/-- The residual Boolean channels of the §705 profiles with at least
four square coordinates. The coefficient is the squared-norm bound
times the two regular degrees. -/
public theorem f05BoundaryBooleanEnergy (n d a : ℕ)
    (hn : 4 ≤ n ∧ n ≤ 18) (hd : d ≤ 7) (ha : a = 1 ∨ a = 2) (hdis : d+a ≤ n)
    (z : Finset (Fin n) → ℝ) (hz : (∑ p ∈ f05SquarefreeLayer n a, z p) = 0) :
    let β := ((a*d : ℕ) : ℝ) / (((n-a)*(n-d) : ℕ) : ℝ)
    (∑ t ∈ f05SquarefreeLayer n d,
      (∑ p ∈ f05SquarefreeLayer n a, if Disjoint p t then z p else 0)^2) ≤
        β * (((n-a).choose d : ℝ) * ((n-d).choose a : ℝ)) *
          (∑ p ∈ f05SquarefreeLayer n a, z p^2) := by
  dsimp only
  rw [← f05BoundaryBooleanConstant n d a hn hd ha hdis]
  rcases ha with rfl | rfl
  · simpa only [ite_true] using (f05DisjointSingletonLayerEnergy_eq n d z hz).le
  · have hμ : 0 ≤ ((n-3).choose d : ℝ)-((n-4).choose d : ℝ) := by
      apply sub_nonneg.mpr
      exact_mod_cast Nat.choose_le_choose d (show n-4 ≤ n-3 by omega)
    simpa only [show (2 : ℕ) ≠ 1 by decide,ite_false,f05DisjointPairLayerEnergy] using
      f05DisjointPairLayerEnergy_bound n d (by omega) z hz hμ

#print axioms f05BoundaryBooleanEnergy

/-- The product of the two degrees normalizes the pair Gram operator
for the uniform coupling of disjoint two- and five-element subsets. -/
@[expose] public noncomputable def f05UniformDisjointPairEnergy (n : ℕ)
    (z : Finset (Fin n) → ℝ) : ℝ :=
  f05DisjointPairEnergy n z / (((n-2).choose 5 : ℝ) * ((n-5).choose 2 : ℝ))

public theorem f05UniformDisjointPairEnergy_n15 (z : Finset (Fin 15) → ℝ)
    (hz : (∑ p ∈ f05SquarefreeLayer 15 2, z p) = 0) :
    f05UniformDisjointPairEnergy 15 z ≤ (1/13 : ℝ) * (∑ p ∈ f05SquarefreeLayer 15 2, z p^2) := by
  have ha : Nat.choose (15-4) 5 = 462 := by decide
  have hb : Nat.choose (15-3) 5 = 792 := by decide
  have hc : Nat.choose (15-2) 5 = 1287 := by decide
  have hd : Nat.choose (15-5) 2 = 45 := by decide
  have h := f05DisjointPairEnergy_bound 15 (by decide) z hz (by rw [ha, hb]; norm_num)
  rw [ha, hb, hc] at h
  unfold f05UniformDisjointPairEnergy
  rw [hc, hd]
  norm_num at h ⊢
  linarith only [h]

public theorem f05UniformDisjointPairEnergy_n16 (z : Finset (Fin 16) → ℝ)
    (hz : (∑ p ∈ f05SquarefreeLayer 16 2, z p) = 0) :
    f05UniformDisjointPairEnergy 16 z ≤ (5/77 : ℝ) * (∑ p ∈ f05SquarefreeLayer 16 2, z p^2) := by
  have ha : Nat.choose (16-4) 5 = 792 := by decide
  have hb : Nat.choose (16-3) 5 = 1287 := by decide
  have hc : Nat.choose (16-2) 5 = 2002 := by decide
  have hd : Nat.choose (16-5) 2 = 55 := by decide
  have h := f05DisjointPairEnergy_bound 16 (by decide) z hz (by rw [ha, hb]; norm_num)
  rw [ha, hb, hc] at h
  unfold f05UniformDisjointPairEnergy
  rw [hc, hd]
  norm_num at h ⊢
  linarith only [h]

#print axioms f05UniformDisjointPairEnergy_n15
#print axioms f05UniformDisjointPairEnergy_n16

private theorem f05CenteredAdjointEnergy {E V : Type*} (S : Finset E) (T : Finset V)
    (B : E → V → ℝ) (K c : ℝ) (hK : 0 ≤ K)
    (hcol : ∀ t ∈ T, (∑ p ∈ S, B p t) = c)
    (hforward : ∀ z : E → ℝ, (∑ p ∈ S, z p) = 0 →
      (∑ t ∈ T, (∑ p ∈ S, B p t * z p)^2) ≤ K * ∑ p ∈ S, z p^2)
    (y : V → ℝ) (hy : (∑ t ∈ T, y t) = 0) :
    (∑ p ∈ S, (∑ t ∈ T, B p t * y t)^2) ≤ K * ∑ t ∈ T, y t^2 := by
  let x p := ∑ t ∈ T, B p t * y t
  let Bx t := ∑ p ∈ S, B p t * x p
  have hx : (∑ p ∈ S, x p) = 0 := by
    unfold x
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    calc
      _ = ∑ t ∈ T, c * y t := Finset.sum_congr rfl (fun t ht => by rw [hcol t ht])
      _ = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  have hdot : (∑ t ∈ T, y t * Bx t) = ∑ p ∈ S, x p^2 := by
    unfold Bx
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    calc
      _ = ∑ t ∈ T, (B p t * y t) * x p := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  let D := ∑ p ∈ S, x p^2
  let A := ∑ t ∈ T, y t^2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change D ≤ K * A
  by_cases hD : 0 < D
  · have hc := Finset.sum_mul_sq_le_sq_mul_sq T y Bx
    rw [hdot] at hc
    change D^2 ≤ A * (∑ t ∈ T, Bx t ^ 2) at hc
    have hBx : (∑ t ∈ T, Bx t ^ 2) ≤ K * D := hforward x hx
    have he := hc.trans (mul_le_mul_of_nonneg_left hBx hA)
    apply le_of_mul_le_mul_right _ hD
    calc
      D * D = D^2 := by ring
      _ ≤ A * (K * D) := he
      _ = (K * A) * D := by ring
  · have hn : 0 ≤ D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [le_antisymm (le_of_not_gt hD) hn]
    exact mul_nonneg hK hA

/-- A fixed set has the same number of disjoint partners in a second
layer as any other set of the same cardinality. -/
public theorem f05DisjointLayer_degree {n a d : ℕ} (t : Finset (Fin n))
    (ht : t ∈ f05SquarefreeLayer n d) :
    (∑ p ∈ f05SquarefreeLayer n a, if Disjoint p t then (1 : ℝ) else 0) =
      ((n-d).choose a : ℝ) := by
  have hfilter : (f05SquarefreeLayer n a).filter (fun p => Disjoint p t) =
      (Finset.univ \ t).powersetCard a := by
    ext p
    simp only [f05SquarefreeLayer, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.subset_sdiff]
    exact and_comm
  have hcard := (Finset.mem_powersetCard.mp ht).2
  simp_rw [Finset.sum_boole, hfilter, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin, hcard]

private theorem f05PairDisjoint_column {n k : ℕ} (t : Finset (Fin n))
    (ht : t ∈ f05SquarefreeLayer n k) :
    (∑ p ∈ f05SquarefreeLayer n 2, f05PairDisjoint p t) = ((n-k).choose 2 : ℝ) :=
  f05DisjointLayer_degree t ht

/-- The same degree normalization for the adjoint operator, on five-element subsets. -/
@[expose] public noncomputable def f05UniformDisjointFiveEnergy (n : ℕ)
    (y : Finset (Fin n) → ℝ) : ℝ :=
  (∑ p ∈ f05SquarefreeLayer n 2,
    (∑ t ∈ f05SquarefreeLayer n 5, if Disjoint p t then y t else 0)^2) /
      (((n-2).choose 5 : ℝ) * ((n-5).choose 2 : ℝ))

private theorem f05UniformDisjointFiveEnergy_of_pair (n : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hd : 0 < (((n-2).choose 5 : ℝ) * ((n-5).choose 2 : ℝ)))
    (hf : ∀ z : Finset (Fin n) → ℝ, (∑ p ∈ f05SquarefreeLayer n 2, z p) = 0 →
      f05UniformDisjointPairEnergy n z ≤ β * ∑ p ∈ f05SquarefreeLayer n 2, z p^2)
    (y : Finset (Fin n) → ℝ) (hy : (∑ t ∈ f05SquarefreeLayer n 5, y t) = 0) :
    f05UniformDisjointFiveEnergy n y ≤ β * ∑ t ∈ f05SquarefreeLayer n 5, y t^2 := by
  let d := (((n-2).choose 5 : ℝ) * ((n-5).choose 2 : ℝ))
  have h := f05CenteredAdjointEnergy (f05SquarefreeLayer n 2) (f05SquarefreeLayer n 5)
    f05PairDisjoint (β * d) ((n-5).choose 2 : ℝ) (mul_nonneg hβ hd.le) f05PairDisjoint_column
    (fun z hz => by
      have hz' := (div_le_iff₀ hd).mp (hf z hz)
      simpa only [f05DisjointPairEnergy, f05DisjointPairLayerEnergy,
        f05PairDisjoint, ite_mul, one_mul, zero_mul,
        d, mul_right_comm β] using hz') y hy
  unfold f05UniformDisjointFiveEnergy
  apply (div_le_iff₀ hd).mpr
  simpa only [f05PairDisjoint, ite_mul, one_mul, zero_mul, d, mul_right_comm β] using h

public theorem f05UniformDisjointFiveEnergy_n15 (y : Finset (Fin 15) → ℝ)
    (hy : (∑ t ∈ f05SquarefreeLayer 15 5, y t) = 0) :
    f05UniformDisjointFiveEnergy 15 y ≤ (1/13 : ℝ) * (∑ t ∈ f05SquarefreeLayer 15 5, y t^2) :=
  f05UniformDisjointFiveEnergy_of_pair 15 (1/13) (by norm_num) (by
    rw [show Nat.choose (15-2) 5 = 1287 by decide, show Nat.choose (15-5) 2 = 45 by decide]
    norm_num) f05UniformDisjointPairEnergy_n15 y hy

public theorem f05UniformDisjointFiveEnergy_n16 (y : Finset (Fin 16) → ℝ)
    (hy : (∑ t ∈ f05SquarefreeLayer 16 5, y t) = 0) :
    f05UniformDisjointFiveEnergy 16 y ≤ (5/77 : ℝ) * (∑ t ∈ f05SquarefreeLayer 16 5, y t^2) :=
  f05UniformDisjointFiveEnergy_of_pair 16 (5/77) (by norm_num) (by
    rw [show Nat.choose (16-2) 5 = 2002 by decide, show Nat.choose (16-5) 2 = 55 by decide]
    norm_num) f05UniformDisjointPairEnergy_n16 y hy

#print axioms f05UniformDisjointFiveEnergy_n15
#print axioms f05UniformDisjointFiveEnergy_n16

private theorem f05PairDisjoint_row {n k : ℕ} (p : Finset (Fin n))
    (hp : p ∈ f05SquarefreeLayer n 2) :
    (∑ t ∈ f05SquarefreeLayer n k, f05PairDisjoint p t) = ((n-2).choose k : ℝ) := by
  have hs (t : Finset (Fin n)) : f05PairDisjoint p t * f05PairDisjoint p t =
      f05PairDisjoint p t := by
    by_cases h : Disjoint p t <;> simp [f05PairDisjoint, h]
  simpa only [hs, Finset.union_self, (Finset.mem_powersetCard.mp hp).2] using
    f05PairDisjoint_gram k p p

/-- On a finite biregular incidence, the conditional expectation of an
indicator has the same mean and inherits the centered squared norm bound. -/
private theorem f05RegularIndicatorMoments {E V : Type*} [DecidableEq E]
    (S : Finset E) (T : Finset V) (U : Finset E) (hU : U ⊆ S) (B : E → V → ℝ)
    (a b γ : ℝ) (hb : 0 < b) (hS : 0 < (S.card : ℝ))
    (hT : 0 < (T.card : ℝ))
    (hrow : ∀ p ∈ S, (∑ t ∈ T, B p t) = a)
    (hcol : ∀ t ∈ T, (∑ p ∈ S, B p t) = b)
    (hforward : ∀ x : E → ℝ, (∑ p ∈ S, x p) = 0 →
      (∑ t ∈ T, (∑ p ∈ S, B p t * x p)^2) ≤ (a*b) * (γ * ∑ p ∈ S, x p^2)) :
    let ρ := (U.card : ℝ) / S.card
    let f t := (∑ p ∈ U, B p t) / b
    (∑ t ∈ T, (1 / (T.card : ℝ)) * f t) = ρ ∧
      (∑ t ∈ T, (1 / (T.card : ℝ)) * (f t - ρ)^2) ≤ γ * ρ * (1 - ρ) := by
  dsimp only
  let ρ := (U.card : ℝ) / S.card
  let f t := (∑ p ∈ U, B p t) / b
  let z (p : E) : ℝ := if p ∈ U then 1 else 0
  let x p := z p - ρ
  let s : ℝ := S.card
  let t : ℝ := T.card
  have hcount : s*a = t*b := by
    have h₁ : (∑ p ∈ S, ∑ q ∈ T, B p q) = s*a := by
      calc
        _ = ∑ _ ∈ S, a := Finset.sum_congr rfl hrow
        _ = _ := by simp [s, nsmul_eq_mul]
    have h₂ : (∑ q ∈ T, ∑ p ∈ S, B p q) = t*b := by
      calc
        _ = ∑ _ ∈ T, b := Finset.sum_congr rfl hcol
        _ = _ := by simp [t, nsmul_eq_mul]
    rw [← h₁, Finset.sum_comm, h₂]
  have hρ : ρ*s = U.card := div_mul_cancel₀ _ hS.ne'
  have hz : (∑ p ∈ S, z p) = (U.card : ℝ) := by
    have he : S.filter (· ∈ U) = U := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hp => ⟨hU hp, hp⟩⟩
    simp_rw [z, Finset.sum_boole, he]
  have hx : (∑ p ∈ S, x p) = 0 := by
    simp only [x, Finset.sum_sub_distrib, hz, Finset.sum_const, nsmul_eq_mul]
    rw [show (S.card : ℝ) * ρ = U.card by simpa only [s, mul_comm] using hρ, sub_self]
  have hzs (p : E) : z p ^ 2 = z p := by by_cases h : p ∈ U <;> simp [z, h]
  have hx₂ : (∑ p ∈ S, x p ^ 2) = s * (ρ*(1-ρ)) := by
    calc
      _ = ∑ p ∈ S, (z p - (2*ρ)*z p + ρ^2) := by
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [x]
        calc
          _ = z p^2 - (2*ρ)*z p + ρ^2 := by ring
          _ = _ := by rw [hzs]
      _ = s * (ρ*(1-ρ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hz, Finset.sum_const, nsmul_eq_mul]
        change (U.card : ℝ) - 2*ρ*U.card + s*ρ^2 = _
        rw [← hρ]
        ring
  have hfx (q : V) (hq : q ∈ T) : f q - ρ = (∑ p ∈ S, B p q * x p) / b := by
    have hzsum : (∑ p ∈ S, B p q * z p) = ∑ p ∈ U, B p q := by
      have hsub := Finset.sum_subset hU (f := fun p => B p q * z p)
        (fun p _ hp => by simp [z, hp])
      rw [← hsub]
      apply Finset.sum_congr rfl
      intro p hp
      simp [z, hp]
    simp only [x, mul_sub, Finset.sum_sub_distrib, hzsum, ← Finset.sum_mul, hcol q hq, f]
    rw [sub_div, mul_comm b ρ, mul_div_cancel_right₀ _ hb.ne']
  have hsum : (∑ q ∈ T, ∑ p ∈ U, B p q) = (U.card : ℝ) * a := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ U, a := Finset.sum_congr rfl (fun p hp => hrow p (hU hp))
      _ = _ := by simp [nsmul_eq_mul]
  have hmean : (∑ q ∈ T, (1/t) * f q) = ρ := by
    calc
      _ = (∑ q ∈ T, ∑ p ∈ U, B p q) / (t*b) := by
        rw [div_eq_mul_inv (∑ q ∈ T, ∑ p ∈ U, B p q) (t*b), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        dsimp only [f]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [hsum, ← hρ, mul_assoc, hcount, mul_div_cancel_right₀ _ (mul_pos hT hb).ne']
  have hvar : (∑ q ∈ T, (1/t) * (f q - ρ)^2) ≤ γ * ρ * (1-ρ) := by
    let g q := ∑ p ∈ S, B p q * x p
    have hscale : 0 < t * b^2 := mul_pos hT (pow_pos hb 2)
    calc
      _ = (∑ q ∈ T, g q ^ 2) / (t * b^2) := by
        rw [div_eq_mul_inv (∑ q ∈ T, g q^2) (t*b^2), Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q hq
        rw [hfx q hq, div_pow]
        change (1/t) * (g q ^ 2 / b^2) = g q ^ 2 * (t * b^2)⁻¹
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (a*b) * (γ * (s * (ρ*(1-ρ)))) / (t*b^2) := by
        apply div_le_div_of_nonneg_right _ hscale.le
        rw [← hx₂]
        exact hforward x hx
      _ = _ := by
        have he : (a*b) * (γ * (s * (ρ*(1-ρ)))) = (γ * ρ * (1-ρ)) * (t*b^2) := by
          calc
            _ = (s*a) * b * (γ * ρ * (1-ρ)) := by ring
            _ = _ := by rw [hcount]; ring
        rw [he, mul_div_cancel_right₀ _ hscale.ne']
  exact ⟨hmean, hvar⟩

private theorem f05SquarefreeLayer_card_pos {n k : ℕ} (hk : k ≤ n) :
    0 < ((f05SquarefreeLayer n k).card : ℝ) := by
  rw [f05SquarefreeLayer, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- The same bound in the orientation used when the transport matrix is
indexed by the degree-seven monomial first. The adjoint has the same
centered squared-norm bound, with the same two regular degrees. -/
public theorem f05BoundaryBooleanAdjointEnergy (n d a : ℕ)
    (hn : 4 ≤ n ∧ n ≤ 18) (hd : d ≤ 7) (ha : a = 1 ∨ a = 2) (hdis : d+a ≤ n)
    (y : Finset (Fin n) → ℝ) (hy : (∑ t ∈ f05SquarefreeLayer n d, y t) = 0) :
    let β := ((a*d : ℕ) : ℝ) / (((n-a)*(n-d) : ℕ) : ℝ)
    (∑ p ∈ f05SquarefreeLayer n a,
      (∑ t ∈ f05SquarefreeLayer n d, if Disjoint p t then y t else 0)^2) ≤
        β * (((n-a).choose d : ℝ) * ((n-d).choose a : ℝ)) *
          (∑ t ∈ f05SquarefreeLayer n d, y t^2) := by
  let K : ℝ := (((a*d : ℕ) : ℝ) / (((n-a)*(n-d) : ℕ) : ℝ)) *
    (((n-a).choose d : ℝ) * ((n-d).choose a : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h := f05CenteredAdjointEnergy (f05SquarefreeLayer n a) (f05SquarefreeLayer n d)
    f05PairDisjoint K ((n-d).choose a : ℝ) hK
    (fun t ht => f05DisjointLayer_degree (a := a) t ht)
    (fun z hz => by
      simpa only [f05PairDisjoint, ite_mul, one_mul, zero_mul, K] using
        f05BoundaryBooleanEnergy n d a hn hd ha hdis z hz) y hy
  simpa only [f05PairDisjoint, ite_mul, one_mul, zero_mul, K] using h

#print axioms f05DisjointLayer_degree
#print axioms f05BoundaryBooleanAdjointEnergy

private theorem f05BiregularProbabilityBound {E V : Type*}
    (S : Finset E) (T : Finset V) (B : E → V → ℝ) (z : E → ℝ)
    (a b β : ℝ) (hS : 0 < (S.card : ℝ)) (hT : 0 < (T.card : ℝ)) (hb : 0 < b)
    (hrow : ∀ p ∈ S, (∑ t ∈ T, B p t) = a)
    (hcol : ∀ t ∈ T, (∑ p ∈ S, B p t) = b)
    (hraw : (∑ t ∈ T, (∑ p ∈ S, B p t * z p)^2) ≤
      β * (a*b) * (∑ p ∈ S, z p^2)) :
    (∑ t ∈ T, ((∑ p ∈ S, B p t * z p) / b)^2) / (T.card : ℝ) ≤
      β * ((∑ p ∈ S, z p^2) / (S.card : ℝ)) := by
  have hmass : (S.card : ℝ)*a = (T.card : ℝ)*b := by
    calc
      _ = ∑ _p ∈ S, a := by simp [mul_comm]
      _ = ∑ p ∈ S, ∑ t ∈ T, B p t :=
        Finset.sum_congr rfl (fun p hp => (hrow p hp).symm)
      _ = ∑ t ∈ T, ∑ p ∈ S, B p t := Finset.sum_comm
      _ = ∑ _t ∈ T, b := Finset.sum_congr rfl hcol
      _ = _ := by simp [mul_comm]
  simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
  calc
    _ ≤ (β * (a*b) * (∑ p ∈ S, z p^2)) * (b^2)⁻¹ * (T.card : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hraw (by positivity)) (by positivity)
    _ = _ := by
      field_simp [hS.ne',hT.ne',hb.ne']
      linear_combination (β * ∑ p ∈ S, z p^2) * hmass

/-- The conditional norm in both orientations on the actual uniform
Boolean layers, including the degree-zero large layer. -/
public theorem f05BoundaryBooleanProbabilityNorm (n d a : ℕ)
    (hn : 4 ≤ n ∧ n ≤ 18) (hd : d ≤ 7) (ha : a = 1 ∨ a = 2) (hdis : d+a ≤ n) :
    let S := f05SquarefreeLayer n a
    let T := f05SquarefreeLayer n d
    let β := ((a*d : ℕ) : ℝ) / (((n-a)*(n-d) : ℕ) : ℝ)
    (∀ z : Finset (Fin n) → ℝ, (∑ p ∈ S, z p) = 0 →
      (∑ t ∈ T, ((∑ p ∈ S, if Disjoint p t then z p else 0) / ((n-d).choose a : ℝ))^2) /
        (T.card : ℝ) ≤ β * ((∑ p ∈ S, z p^2) / (S.card : ℝ))) ∧
    (∀ z : Finset (Fin n) → ℝ, (∑ t ∈ T, z t) = 0 →
      (∑ p ∈ S, ((∑ t ∈ T, if Disjoint p t then z t else 0) / ((n-a).choose d : ℝ))^2) /
        (S.card : ℝ) ≤ β * ((∑ t ∈ T, z t^2) / (T.card : ℝ))) := by
  let S := f05SquarefreeLayer n a
  let T := f05SquarefreeLayer n d
  let A : ℝ := (n-a).choose d
  let B : ℝ := (n-d).choose a
  let β := ((a*d : ℕ) : ℝ) / (((n-a)*(n-d) : ℕ) : ℝ)
  have hS : 0 < (S.card : ℝ) := f05SquarefreeLayer_card_pos (by omega)
  have hT : 0 < (T.card : ℝ) := f05SquarefreeLayer_card_pos (by omega)
  have hA : 0 < A := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hB : 0 < B := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrow (p : Finset (Fin n)) (hp : p ∈ S) : (∑ t ∈ T, f05PairDisjoint p t) = A := by
    simpa only [f05PairDisjoint,disjoint_comm,S,T,A] using f05DisjointLayer_degree (a := d) p hp
  have hcol (t : Finset (Fin n)) (ht : t ∈ T) : (∑ p ∈ S, f05PairDisjoint p t) = B :=
    f05DisjointLayer_degree t ht
  constructor <;> intro z hz
  · have h := f05BiregularProbabilityBound S T f05PairDisjoint z A B β hS hT hB hrow hcol
      (by simpa only [f05PairDisjoint, ite_mul, one_mul, zero_mul,A,B,β,S,T] using
        f05BoundaryBooleanEnergy n d a hn hd ha hdis z hz)
    simpa only [f05PairDisjoint,ite_mul,one_mul,zero_mul,A,B,β,S,T] using h
  · have h := f05BiregularProbabilityBound T S (fun t p => f05PairDisjoint p t) z B A β hT hS hA
      hcol hrow
      (by simpa only [f05PairDisjoint,ite_mul,one_mul,zero_mul,mul_comm B A,A,B,β,S,T] using
        f05BoundaryBooleanAdjointEnergy n d a hn hd ha hdis z hz)
    simpa only [f05PairDisjoint,ite_mul,one_mul,zero_mul,A,B,β,S,T] using h

#print axioms f05BoundaryBooleanProbabilityNorm

/-- Conditional probability of a pair in `U`, given a disjoint five-set.
The variance coefficient `1/9` is the one used in the B=7 envelope. -/
public theorem f05SquarefreePairCompletionMoments (n : ℕ) (hn : n = 15 ∨ n = 16)
    (U : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n 2) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n 2).card
    let f q := (∑ p ∈ U, if Disjoint p q then (1 : ℝ) else 0) / ((n-5).choose 2 : ℝ)
    (∑ q ∈ f05SquarefreeLayer n 5, (1 / ((f05SquarefreeLayer n 5).card : ℝ)) * f q) = ρ ∧
      (∑ q ∈ f05SquarefreeLayer n 5, (1 / ((f05SquarefreeLayer n 5).card : ℝ)) *
        (f q - ρ)^2) ≤ (1/9 : ℝ) * ρ * (1-ρ) := by
  let a : ℝ := (n-2).choose 5
  let b : ℝ := (n-5).choose 2
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb : 0 < b := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply f05RegularIndicatorMoments _ _ U hU f05PairDisjoint a b (1/9) hb
    (f05SquarefreeLayer_card_pos (by omega)) (f05SquarefreeLayer_card_pos (by omega))
    f05PairDisjoint_row f05PairDisjoint_column
  intro x hx
  have h : f05UniformDisjointPairEnergy n x ≤ (1/9 : ℝ) * (∑ p ∈ f05SquarefreeLayer n 2, x p^2) := by
    have hs : 0 ≤ ∑ p ∈ f05SquarefreeLayer n 2, x p^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rcases hn with rfl | rfl
    · exact (f05UniformDisjointPairEnergy_n15 x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) hs)
    · exact (f05UniformDisjointPairEnergy_n16 x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) hs)
  have hh : f05DisjointPairEnergy n x / (a*b) ≤ _ := h
  rw [mul_comm (a*b)]
  simpa only [f05DisjointPairEnergy, f05DisjointPairLayerEnergy,
    f05PairDisjoint, ite_mul, one_mul, zero_mul] using
    (div_le_iff₀ (mul_pos ha hb)).mp hh

/-- The other orientation: probability of a selected five-set given the pair. -/
public theorem f05SquarefreeFiveCompletionMoments (n : ℕ) (hn : n = 15 ∨ n = 16)
    (U : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n 5) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n 5).card
    let f p := (∑ q ∈ U, if Disjoint p q then (1 : ℝ) else 0) / ((n-2).choose 5 : ℝ)
    (∑ p ∈ f05SquarefreeLayer n 2, (1 / ((f05SquarefreeLayer n 2).card : ℝ)) * f p) = ρ ∧
      (∑ p ∈ f05SquarefreeLayer n 2, (1 / ((f05SquarefreeLayer n 2).card : ℝ)) *
        (f p - ρ)^2) ≤ (1/9 : ℝ) * ρ * (1-ρ) := by
  let a : ℝ := (n-2).choose 5
  let b : ℝ := (n-5).choose 2
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb : 0 < b := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply f05RegularIndicatorMoments _ _ U hU (fun q p => f05PairDisjoint p q) b a (1/9) ha
    (f05SquarefreeLayer_card_pos (by omega)) (f05SquarefreeLayer_card_pos (by omega))
    f05PairDisjoint_column f05PairDisjoint_row
  intro x hx
  have h : f05UniformDisjointFiveEnergy n x ≤ (1/9 : ℝ) * (∑ q ∈ f05SquarefreeLayer n 5, x q^2) := by
    have hs : 0 ≤ ∑ q ∈ f05SquarefreeLayer n 5, x q^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rcases hn with rfl | rfl
    · exact (f05UniformDisjointFiveEnergy_n15 x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) hs)
    · exact (f05UniformDisjointFiveEnergy_n16 x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) hs)
  have hh := (div_le_iff₀ (mul_pos ha hb)).mp h
  rw [mul_comm b a, mul_comm (a*b)]
  simpa only [a, b, f05PairDisjoint, ite_mul, one_mul, zero_mul] using hh

#print axioms f05SquarefreePairCompletionMoments
#print axioms f05SquarefreeFiveCompletionMoments

/-- For the two squarefree §705 bases, the centered overlap mode for
disjoint pairs and seven-sets gives the stated exact squared norm bound. -/
public theorem f05SquarefreeSevenPairEnergy (n : ℕ) (hn : n = 19 ∨ n = 20)
    (z : Finset (Fin n) → ℝ) (hz : (∑ p ∈ f05SquarefreeLayer n 2, z p) = 0) :
    f05DisjointPairLayerEnergy n 7 z ≤
      (if n = 19 then (7/102 : ℝ) else 7/117) *
        (((n-2).choose 7 : ℝ) * ((n-7).choose 2 : ℝ)) *
        (∑ p ∈ f05SquarefreeLayer n 2, z p^2) := by
  rcases hn with rfl | rfl
  · have ha : (19-4 : ℕ).choose 7 = 6435 := by decide
    have hb : (19-3 : ℕ).choose 7 = 11440 := by decide
    have hc : (19-2 : ℕ).choose 7 = 19448 := by decide
    have hd : (19-7 : ℕ).choose 2 = 66 := by decide
    have h := f05DisjointPairLayerEnergy_bound 19 7 (by decide) z hz
      (by rw [ha, hb]; norm_num)
    rw [ha, hb, hc] at h
    rw [hc, hd]
    norm_num at h ⊢
    linarith only [h]
  · have ha : (20-4 : ℕ).choose 7 = 11440 := by decide
    have hb : (20-3 : ℕ).choose 7 = 19448 := by decide
    have hc : (20-2 : ℕ).choose 7 = 31824 := by decide
    have hd : (20-7 : ℕ).choose 2 = 78 := by decide
    have h := f05DisjointPairLayerEnergy_bound 20 7 (by decide) z hz
      (by rw [ha, hb]; norm_num)
    rw [ha, hb, hc] at h
    rw [hc, hd]
    norm_num at h ⊢
    linarith only [h]

/-- The same concrete transport controls the conditional expectations in
both orientations. This statement is for arbitrary subsets of the exact layers. -/
public theorem f05SquarefreeSevenCompletionMoments (n : ℕ) (hn : n = 19 ∨ n = 20) :
    (∀ (U : Finset (Finset (Fin n))), U ⊆ f05SquarefreeLayer n 2 →
      let ρ := (U.card : ℝ) / (f05SquarefreeLayer n 2).card
      let f q := (∑ p ∈ U, if Disjoint p q then (1 : ℝ) else 0) / ((n-7).choose 2 : ℝ)
      (∑ q ∈ f05SquarefreeLayer n 7, (1 / ((f05SquarefreeLayer n 7).card : ℝ)) * f q) = ρ ∧
      (∑ q ∈ f05SquarefreeLayer n 7, (1 / ((f05SquarefreeLayer n 7).card : ℝ)) *
        (f q - ρ)^2) ≤ (1/9 : ℝ) * ρ * (1-ρ)) ∧
    (∀ (U : Finset (Finset (Fin n))), U ⊆ f05SquarefreeLayer n 7 →
      let ρ := (U.card : ℝ) / (f05SquarefreeLayer n 7).card
      let f p := (∑ q ∈ U, if Disjoint p q then (1 : ℝ) else 0) / ((n-2).choose 7 : ℝ)
      (∑ p ∈ f05SquarefreeLayer n 2, (1 / ((f05SquarefreeLayer n 2).card : ℝ)) * f p) = ρ ∧
      (∑ p ∈ f05SquarefreeLayer n 2, (1 / ((f05SquarefreeLayer n 2).card : ℝ)) *
        (f p - ρ)^2) ≤ (1/9 : ℝ) * ρ * (1-ρ)) := by
  let S := f05SquarefreeLayer n 2
  let T := f05SquarefreeLayer n 7
  let a : ℝ := (n-2).choose 7
  let b : ℝ := (n-7).choose 2
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hb : 0 < b := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hS : 0 < (S.card : ℝ) := f05SquarefreeLayer_card_pos (by omega)
  have hT : 0 < (T.card : ℝ) := f05SquarefreeLayer_card_pos (by omega)
  have hnorm : ∀ z : Finset (Fin n) → ℝ, (∑ p ∈ S, z p) = 0 →
      (∑ q ∈ T, (∑ p ∈ S, f05PairDisjoint p q * z p)^2) ≤
      (1/9 : ℝ) * (a*b) * ∑ p ∈ S, z p^2 := by
    intro z hz
    have hcoef : (if n = 19 then (7/102 : ℝ) else 7/117) ≤ 1/9 := by
      split <;> norm_num
    have hs : 0 ≤ ∑ p ∈ S, z p^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa only [f05DisjointPairLayerEnergy, f05PairDisjoint, ite_mul, one_mul, zero_mul,
      S, T, a, b] using (f05SquarefreeSevenPairEnergy n hn z hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (mul_pos ha hb).le) hs)
  constructor
  · intro U hU
    apply f05RegularIndicatorMoments S T U hU f05PairDisjoint a b (1/9) hb hS hT
      f05PairDisjoint_row f05PairDisjoint_column
    intro z hz
    rw [← mul_assoc, mul_comm (a*b) (1/9 : ℝ)]
    exact hnorm z hz
  · intro U hU
    apply f05RegularIndicatorMoments T S U hU (fun q p => f05PairDisjoint p q) b a (1/9)
      ha hT hS f05PairDisjoint_column f05PairDisjoint_row
    intro z hz
    rw [mul_comm b a, ← mul_assoc, mul_comm (a*b) (1/9 : ℝ)]
    exact f05CenteredAdjointEnergy S T f05PairDisjoint ((1/9 : ℝ)*(a*b)) b
      (mul_nonneg (by norm_num) (mul_pos ha hb).le) f05PairDisjoint_column hnorm z hz

#print axioms f05SquarefreeSevenPairEnergy
#print axioms f05SquarefreeSevenCompletionMoments

/-- Ordered disjoint monomials on two squarefree layers. -/
@[expose] public def f05DisjointLayerEdges (n a b : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (f05SquarefreeLayer n a ×ˢ f05SquarefreeLayer n b).filter (fun e => Disjoint e.1 e.2)

private theorem f05DisjointLayerUnion_mem {n a b : ℕ} {e : Finset (Fin n) × Finset (Fin n)}
    (he : e ∈ f05DisjointLayerEdges n a b) : e.1 ∪ e.2 ∈ f05SquarefreeLayer n (a+b) := by
  obtain ⟨hp, hd⟩ := Finset.mem_filter.mp he
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.card_union_of_disjoint hd, (Finset.mem_powersetCard.mp ha).2,
    (Finset.mem_powersetCard.mp hb).2]

private theorem f05DisjointLayerUnion_fiber {n a b : ℕ} (h : Finset (Fin n))
    (hh : h ∈ f05SquarefreeLayer n (a+b)) :
    ((f05DisjointLayerEdges n a b).filter (fun e => e.1 ∪ e.2 = h)).card = (a+b).choose a := by
  have hcard := (Finset.mem_powersetCard.mp hh).2
  rw [← hcard, ← Finset.card_powersetCard]
  refine Finset.card_nbij' Prod.fst (fun p => (p, h \ p)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨he, hUnion⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    obtain ⟨hp, _⟩ := Finset.mem_filter.mp he
    have ha := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    apply Finset.mem_coe.mpr
    exact Finset.mem_powersetCard.mpr ⟨hUnion ▸ Finset.subset_union_left, ha⟩
  · intro p hp
    obtain ⟨hsub, hp⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hp)
    have hdiff : (h \ p).card = b := by
      rw [Finset.card_sdiff_of_subset hsub, hcard, hp]
      omega
    have hd : Disjoint p (h \ p) := by
      rw [Finset.disjoint_left]
      exact fun v hv hv' => (Finset.mem_sdiff.mp hv').2 hv
    apply Finset.mem_coe.mpr
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hd⟩, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hdiff⟩
    · exact (Finset.union_comm _ _).trans (Finset.sdiff_union_of_subset hsub)
  · intro e he
    obtain ⟨he, hUnion⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    have hd := (Finset.mem_filter.mp he).2
    refine Prod.ext ?_ ?_
    · rfl
    · change h \ e.1 = e.2
      rw [← hUnion, Finset.union_sdiff_cancel_left hd]
  · intro _ _
    rfl

/-- The union of a uniformly selected disjoint ordered pair is uniform on
the output layer: every output has exactly `choose (a+b) a` preimages. -/
public theorem f05DisjointLayerUnion_card {n a b : ℕ} (W : Finset (Finset (Fin n)))
    (hW : W ⊆ f05SquarefreeLayer n (a+b)) :
    ((f05DisjointLayerEdges n a b).filter (fun e => e.1 ∪ e.2 ∈ W)).card = W.card * (a+b).choose a := by
  let E := f05DisjointLayerEdges n a b
  let μ (e : Finset (Fin n) × Finset (Fin n)) := e.1 ∪ e.2
  let A := E.filter (fun e => μ e ∈ W)
  change A.card = _
  have hm : (A : Set (Finset (Fin n) × Finset (Fin n))).MapsTo μ W := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _ ∈ W, (a+b).choose a := by
      apply Finset.sum_congr rfl
      intro v hv
      have hF : A.filter (fun e => μ e = v) = E.filter (fun e => μ e = v) := by
        ext e
        simp only [A, Finset.mem_filter]
        exact ⟨fun ⟨⟨he, _⟩, hv'⟩ => ⟨he, hv'⟩,
          fun ⟨he, hv'⟩ => ⟨⟨he, by simpa only [hv'] using hv⟩, hv'⟩⟩
      rw [hF]
      exact f05DisjointLayerUnion_fiber v (hW hv)
    _ = _ := by simp

public theorem f05DisjointLayerEdges_card (n a b : ℕ) :
    (f05DisjointLayerEdges n a b).card = (n.choose (a+b)) * (a+b).choose a := by
  have he : (f05DisjointLayerEdges n a b).filter (fun e => e.1 ∪ e.2 ∈ f05SquarefreeLayer n (a+b)) =
      f05DisjointLayerEdges n a b := Finset.filter_eq_self.mpr (fun _ h => f05DisjointLayerUnion_mem h)
  have h := f05DisjointLayerUnion_card (f05SquarefreeLayer n (a+b)) (fun _ hh => hh)
  rw [he] at h
  simpa only [f05SquarefreeLayer, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using h

/-- Removing a set of output monomials removes precisely its uniform mass,
without an independence assumption between the two input layers. -/
public theorem f05DisjointLayerUnion_mass {n a b : ℕ} (_hn : a+b ≤ n)
    (W : Finset (Finset (Fin n))) (hW : W ⊆ f05SquarefreeLayer n (a+b)) :
    (((f05DisjointLayerEdges n a b).filter (fun e => e.1 ∪ e.2 ∈ W)).card : ℝ) /
      ((f05DisjointLayerEdges n a b).card : ℝ) = (W.card : ℝ) / (n.choose (a+b) : ℝ) := by
  rw [f05DisjointLayerUnion_card W hW, f05DisjointLayerEdges_card, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

#print axioms f05DisjointLayerUnion_card
#print axioms f05DisjointLayerUnion_mass

private theorem f05BadCompletions_card {n a b : ℕ} (U W : Finset (Finset (Fin n)))
    (hU : U ⊆ f05SquarefreeLayer n a) :
    (∑ q ∈ f05SquarefreeLayer n b, (U.filter (fun p => Disjoint p q ∧ p ∪ q ∈ W)).card) =
      ((f05DisjointLayerEdges n a b).filter (fun e => e.1 ∈ U ∧ e.1 ∪ e.2 ∈ W)).card := by
  let A := (f05DisjointLayerEdges n a b).filter (fun e => e.1 ∈ U ∧ e.1 ∪ e.2 ∈ W)
  let T := f05SquarefreeLayer n b
  have hm : (A : Set (Finset (Fin n) × Finset (Fin n))).MapsTo Prod.snd T := by
    intro e he
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).1).2
  change _ = A.card
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro q hq
  let X := U.filter (fun p => Disjoint p q ∧ p ∪ q ∈ W)
  have he : A.filter (fun e => e.2 = q) = X ×ˢ {q} := by
    ext e
    rcases e with ⟨p, t⟩
    simp only [A, X, f05DisjointLayerEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨⟨_, _⟩, hd⟩, hu, hw⟩, rfl⟩
      exact ⟨⟨hu, hd, hw⟩, rfl⟩
    · rintro ⟨⟨hu, hd, hw⟩, rfl⟩
      exact ⟨⟨⟨⟨hU hu, hq⟩, hd⟩, hu, hw⟩, rfl⟩
  change X.card = (A.filter (fun e => e.2 = q)).card
  rw [he, Finset.card_product, Finset.card_singleton, mul_one]

/-- In either orientation, discarding a family of unions loses at most
its uniform mass after restriction to selected partners. -/
public theorem f05SquarefreeRemovedCompletionMean {n a b : ℕ} (hn : a+b ≤ n)
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hW : W ⊆ f05SquarefreeLayer n (a+b)) :
    let den := ((n-b).choose a : ℝ)
    let f q := ((U.filter (fun p => Disjoint p q)).card : ℝ) / den
    let g q := ((U.filter (fun p => Disjoint p q ∧ p ∪ q ∉ W)).card : ℝ) / den
    (∑ q ∈ f05SquarefreeLayer n b, (1 / ((f05SquarefreeLayer n b).card : ℝ)) * (f q - g q)) ≤
      (W.card : ℝ) / (n.choose (a+b) : ℝ) := by
  dsimp only
  let T := f05SquarefreeLayer n b
  let den := ((n-b).choose a : ℝ)
  let bad q := (U.filter (fun p => Disjoint p q ∧ p ∪ q ∈ W)).card
  let A := (f05DisjointLayerEdges n a b).filter (fun e => e.1 ∈ U ∧ e.1 ∪ e.2 ∈ W)
  let Q := (f05DisjointLayerEdges n a b).filter (fun e => e.1 ∪ e.2 ∈ W)
  have hdeg : (f05DisjointLayerEdges n a b).card = T.card * (n-b).choose a := by
    change _ = (f05SquarefreeLayer n b).card * _
    rw [f05DisjointLayerEdges_card, f05SquarefreeLayer, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    rw [Nat.choose_symm_add (a := a) (b := b), Nat.choose_mul (show b ≤ a+b by omega)]
    rw [show a+b-b = a by omega]
  have hb q : ((U.filter (fun p => Disjoint p q)).card : ℝ) / den -
      ((U.filter (fun p => Disjoint p q ∧ p ∪ q ∉ W)).card : ℝ) / den = (bad q : ℝ) / den := by
    have hs := Finset.card_filter_add_card_filter_not (s := U.filter (fun p => Disjoint p q))
      (fun p => p ∪ q ∈ W)
    simp only [Finset.filter_filter] at hs
    have hreal : (bad q : ℝ) + ((U.filter (fun p => Disjoint p q ∧ p ∪ q ∉ W)).card : ℝ) =
        ((U.filter (fun p => Disjoint p q)).card : ℝ) := by exact_mod_cast hs
    rw [← sub_div]
    exact congrArg (fun v : ℝ => v / den) (by linarith only [hreal])
  have hcard : (∑ q ∈ T, (bad q : ℝ)) = A.card := by
    exact_mod_cast f05BadCompletions_card U W hU
  have hnneg : 0 ≤ ((f05DisjointLayerEdges n a b).card : ℝ) := Nat.cast_nonneg _
  calc
    _ = (∑ q ∈ T, (1 / (T.card : ℝ)) * ((bad q : ℝ) / den)) :=
      Finset.sum_congr rfl (fun q _ => by rw [hb])
    _ = (∑ q ∈ T, (bad q : ℝ)) / ((T.card : ℝ) * den) := by
      rw [div_eq_mul_inv (∑ q ∈ T, (bad q : ℝ)) ((T.card : ℝ) * den), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (A.card : ℝ) / (f05DisjointLayerEdges n a b).card := by rw [hcard, hdeg, Nat.cast_mul]
    _ ≤ (Q.card : ℝ) / (f05DisjointLayerEdges n a b).card := by
      apply div_le_div_of_nonneg_right _ hnneg
      exact Nat.cast_le.mpr (Finset.card_le_card (fun _ he =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩ : A ⊆ Q))
    _ = _ := f05DisjointLayerUnion_mass hn W hW

#print axioms f05SquarefreeRemovedCompletionMean

private theorem f05SquarefreeComplFamily {n a b : ℕ}
    (W : Finset (Finset (Fin n))) (hW : W ⊆ f05SquarefreeLayer n (n-(a+b)))
    (hn : a+b ≤ n) :
    let W' := W.image (fun w => Finset.univ \ w)
    W' ⊆ f05SquarefreeLayer n (a+b) ∧ W'.card = W.card ∧
      ∀ v : Finset (Fin n), v ∈ W' ↔ Finset.univ \ v ∈ W := by
  let c (w : Finset (Fin n)) := Finset.univ \ w
  have hi : Function.Involutive c := by
    intro w
    ext i
    simp [c]
  change W.image c ⊆ _ ∧ (W.image c).card = W.card ∧ _
  refine ⟨?_, Finset.card_image_of_injective _ hi.injective, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have h := (Finset.mem_powersetCard.mp (hW hw)).2
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    change (Finset.univ \ w).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ w), Finset.card_univ, Fintype.card_fin, h]
    omega
  · intro v
    change v ∈ W.image c ↔ c v ∈ W
    constructor
    · intro hv
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hv
      rw [← he, hi w]
      exact hw
    · intro hv
      exact Finset.mem_image.mpr ⟨c v, hv, hi v⟩

/-- The third monomial is the complement of the union of the first two.
Bounding the mean loss by its measured uniform mass therefore applies
to the actual complementary layer used in the B=7 transport. -/
public theorem f05SquarefreeRemovedComplementMean {n a b : ℕ} (hn : a+b ≤ n)
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hW : W ⊆ f05SquarefreeLayer n (n-(a+b))) :
    let den := ((n-b).choose a : ℝ)
    let f q := ((U.filter (fun p => Disjoint p q)).card : ℝ) / den
    let g q := ((U.filter (fun p => Disjoint p q ∧ Finset.univ \ (p ∪ q) ∉ W)).card : ℝ) / den
    (∑ q ∈ f05SquarefreeLayer n b, (1 / ((f05SquarefreeLayer n b).card : ℝ)) * (f q - g q)) ≤
      (W.card : ℝ) / (n.choose (a+b) : ℝ) := by
  let W' := W.image (fun w => Finset.univ \ w)
  have ⟨hS, hc, hm⟩ := f05SquarefreeComplFamily W hW hn
  change W'.card = W.card at hc
  change ∀ v : Finset (Fin n), v ∈ W' ↔ Finset.univ \ v ∈ W at hm
  have h := f05SquarefreeRemovedCompletionMean hn U W' hU hS
  simpa only [hc, hm] using h

#print axioms f05SquarefreeRemovedComplementMean

end PublicationFormalization.H1053
