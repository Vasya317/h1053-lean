module

public import PublicationFormalization.H1053.F05CubicWindows
public import PublicationFormalization.H1053.F05PairedIncidence

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- Keep exactly the variables whose defining power is quadratic.
The ambient coordinates do not change. -/
public noncomputable def f05SquareCap (cap : F06Exponent n) : F06Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun i => if cap i = 1 then 1 else 0)

public theorem f05SquareCap_apply (cap : F06Exponent n) (i : Fin n) :
    f05SquareCap cap i = if cap i = 1 then 1 else 0 :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin n => if cap j = 1 then 1 else 0)) i

private theorem squareCap_le (cap : F06Exponent n) : f05SquareCap cap ≤ cap := by
  intro i
  rw [f05SquareCap_apply]
  split <;> omega

/-- The restricted degree-two monomials are exactly the full-degree-two
monomials with zero exponent in every other variable. -/
public abbrev F05SquareQuadraticIndex (cap : F06Exponent n) :=
  {e : F06LayerIndex cap 2 // e.val ≤ f05SquareCap cap}

private theorem mappedCounts (xs : List Nat) :
    let ys := xs.map (fun x => if x = 1 then 1 else 0)
    f05PositiveCaps ys = xs.count 1 ∧ ys.count 2 = 0 := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    by_cases hx : x = 1
    · subst x
      simpa [f05PositiveCaps, List.count_cons, List.countP_cons] using ih
    · simpa [f05PositiveCaps, List.count_cons, List.countP_cons, hx, Ne.symm hx] using ih

/-- The actual square-only parameter space has exactly Q = binom(q,2)
coordinates; no cubic or repeated variable occurs in this count. -/
public theorem f05SquareQuadratic_card (cap : F06Exponent n) :
    Fintype.card (F05SquareQuadraticIndex cap) =
      ((List.ofFn fun i => cap i).count 1).choose 2 := by
  classical
  let E : F05SquareQuadraticIndex cap ≃ F06LayerIndex (f05SquareCap cap) 2 := {
    toFun e := ⟨e.val.val, (f06MemSupport _ _ 2).mpr
      ⟨e.property, ((f06MemSupport _ _ 2).mp e.val.property).2⟩⟩
    invFun e := ⟨⟨e.val, (f06MemSupport _ _ 2).mpr
      ⟨((f06MemSupport _ _ 2).mp e.property).1.trans (squareCap_le cap),
        ((f06MemSupport _ _ 2).mp e.property).2⟩⟩, ((f06MemSupport _ _ 2).mp e.property).1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Fintype.card_congr E, f05LayerCard_ofFn]
  simp_rw [f05SquareCap_apply]
  let xs := List.ofFn fun i => cap i
  let ys := xs.map (fun x => if x = 1 then 1 else 0)
  have heq : ys = List.ofFn (fun i : Fin n => if cap i = 1 then 1 else 0) := List.map_ofFn
  rw [← heq]
  have hcap : ∀ x ∈ ys, x ≤ 2 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    split <;> decide
  have hs := (f05PowerCount_through_cubic ys hcap).2.2.1
  have ⟨hp, hc⟩ := mappedCounts xs
  change f06PowerCount ys 2 = (xs.count 1).choose 2
  rw [hs, hp, hc, Nat.add_zero]

/-- Extension by zero to every coefficient excluded from the square-only
coordinate space. -/
public noncomputable def f05SquareQuadraticExtend (cap : F06Exponent n)
    (q : F05SquareQuadraticIndex cap → K) (e : F06LayerIndex cap 2) : K := by
  classical
  exact if h : e.val ≤ f05SquareCap cap then q ⟨e, h⟩ else 0

public theorem f05SquareQuadraticExtend_on (cap : F06Exponent n)
    (q : F05SquareQuadraticIndex cap → K) (e : F05SquareQuadraticIndex cap) :
    f05SquareQuadraticExtend cap q e.val = q e := by
  rw [f05SquareQuadraticExtend, dite_eq_left e.property]

public theorem f05SquareQuadraticExtend_ne_zero (cap : F06Exponent n)
    (q : F05SquareQuadraticIndex cap → K) (hq : q ≠ 0) :
    f05SquareQuadraticExtend cap q ≠ 0 := by
  intro h
  apply hq
  funext e
  have he := congrFun h e.val
  rw [f05SquareQuadraticExtend_on] at he
  exact he

public theorem f05SquareQuadraticRep_eq (cap : F06Exponent n) (q : F05SquareQuadraticIndex cap → K) :
    f05SupportedLayerRepresentative (Function.Embedding.subtype fun e : F06LayerIndex cap 2 =>
      e.val ≤ f05SquareCap cap) q = f06LayerRepresentative cap 2 (f05SquareQuadraticExtend cap q) := by
  classical
  let p := fun e : F06LayerIndex cap 2 => e.val ≤ f05SquareCap cap
  let term := fun e : F06LayerIndex cap 2 => MvPolynomial.monomial e.val (f05SquareQuadraticExtend cap q e)
  change (∑ e : F05SquareQuadraticIndex cap, MvPolynomial.monomial e.val.val (q e)) = ∑ e, term e
  rw [← Fintype.sum_subtype_add_sum_subtype p term]
  have hzero : (∑ e : {e // ¬ p e}, term e.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change MvPolynomial.monomial _ _ = 0
    rw [f05SquareQuadraticExtend, dite_eq_right i.property, map_zero]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  rw [show term e.val = MvPolynomial.monomial e.val.val _ from rfl, f05SquareQuadraticExtend_on]

public theorem f05SquareQuadraticExtend_noCubic (cap : F06Exponent n)
    (q : F05SquareQuadraticIndex cap → K) :
    ¬ ∃ e : F06LayerIndex cap 2, f05SquareQuadraticExtend cap q e ≠ 0 ∧
      ∃ i ∈ e.val.support, cap i = 2 := by
  rintro ⟨e, hq, i, hi, hc⟩
  by_cases he : e.val ≤ f05SquareCap cap
  · have hm := he i
    rw [f05SquareCap_apply, ite_eq_right (by omega : cap i ≠ 1)] at hm
    exact (Finsupp.mem_support_iff.mp hi) (Nat.eq_zero_of_le_zero hm)
  · rw [f05SquareQuadraticExtend, dite_eq_right he] at hq
    exact hq rfl

/-- The literal quadratic annihilator of a homogeneous vector, with all
degree-two monomials admitted. -/
@[expose] public noncomputable def f05QuadraticKernelAt (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) :
    Submodule K (F06LayerIndex cap 2 → K) :=
  LinearMap.ker (f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).mulVecLin

public theorem f05SquareSupport_of_noCubic (cap : F06Exponent n) (hc : ∀ i, cap i = 1 ∨ cap i = 2)
    (v : F06LayerIndex cap 2 → K)
    (hn : ¬ ∃ e : F06LayerIndex cap 2, v e ≠ 0 ∧ ∃ i ∈ e.val.support, cap i = 2) :
    ∀ e : F06LayerIndex cap 2, ¬ e.val ≤ f05SquareCap cap → v e = 0 := by
  intro e he
  by_contra hv
  apply hn
  obtain ⟨i,hi⟩ := not_forall.mp he
  have hne : e.val i ≠ 0 := fun hz => hi (by rw [hz]; exact Nat.zero_le _)
  refine ⟨e,hv,i,Finsupp.mem_support_iff.mpr hne,?_⟩
  rcases hc i with h | h
  · have hbound := ((f06MemSupport _ _ 2).mp e.property).1 i
    rw [f05SquareCap_apply, ite_eq_left h] at hi
    rw [h] at hbound
    exact (hi hbound).elim
  · exact h

public theorem f05QuadraticKernelAt_rank_add (cap : F06Exponent n) (u : Nat) (w : F06LayerIndex cap u → K) :
    (f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).rank +
      Module.finrank K (f05QuadraticKernelAt cap u w) = Fintype.card (F06LayerIndex cap 2) := by
  unfold f05QuadraticKernelAt
  rw [Matrix.rank]
  have hcard : Module.finrank K (F06LayerIndex cap 2 → K) = Fintype.card (F06LayerIndex cap 2) := by
    rw [Module.finrank_fintype_fun_eq_card]
  exact ((f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).mulVecLin.finrank_range_add_finrank_ker).trans hcard

/-- The same multiplication map with the source restricted to quadratic
variables. Permitted monomials have their original exponents. -/
public noncomputable def f05SquareKernelAt (cap : F06Exponent n) (u : Nat) (w : F06LayerIndex cap u → K) :
    Submodule K (F05SquareQuadraticIndex cap → K) :=
  LinearMap.ker ((f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).submatrix
    id (fun e : F05SquareQuadraticIndex cap => e.val)).mulVecLin

private theorem squareKernel_mulVec (cap : F06Exponent n) (u : Nat) (w : F06LayerIndex cap u → K)
    (q : F05SquareQuadraticIndex cap → K) :
    ((f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).submatrix
      id (fun e : F05SquareQuadraticIndex cap => e.val)).mulVec q =
    (f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).mulVec
      (f05SquareQuadraticExtend cap q) := by
  classical
  funext i
  let M := f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)
  let p := fun e : F06LayerIndex cap 2 => e.val ≤ f05SquareCap cap
  let term := fun e : F06LayerIndex cap 2 => M i e * f05SquareQuadraticExtend cap q e
  change (∑ e : F05SquareQuadraticIndex cap, M i e.val * q e) = ∑ e, term e
  rw [← Fintype.sum_subtype_add_sum_subtype p term]
  have hzero : (∑ e : {e // ¬ p e}, term e.val) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    change M i e.val * f05SquareQuadraticExtend cap q e.val = 0
    rw [f05SquareQuadraticExtend, dite_eq_right e.property, mul_zero]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  change _ = M i e.val * f05SquareQuadraticExtend cap q e.val
  rw [f05SquareQuadraticExtend_on]

public theorem f05SquareKernelAt_mem (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) (q : F05SquareQuadraticIndex cap → K) :
    q ∈ f05SquareKernelAt cap u w ↔ f05SquareQuadraticExtend cap q ∈ f05QuadraticKernelAt cap u w := by
  unfold f05SquareKernelAt f05QuadraticKernelAt
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [squareKernel_mulVec]

/-- Multiplication in the two vectors is commutative in the actual
quotient. Thus this description of a kernel gives exactly the vanishing
equation used by the pair-incidence charts. -/
public theorem f05SquareKernelAt_pairZero (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) (q : F05SquareQuadraticIndex cap → K)
    (hq : q ∈ f05SquareKernelAt cap u w) :
    (f06LayerProductMatrix cap u (u + 2) (f05SupportedLayerRepresentative
      (Function.Embedding.subtype fun e : F06LayerIndex cap 2 => e.val ≤ f05SquareCap cap) q)).mulVec w = 0 := by
  have hz := (f05SquareKernelAt_mem cap u w q).mp hq
  change (f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).mulVec
    (f05SquareQuadraticExtend cap q) = 0 at hz
  funext i
  rw [f05SquareQuadraticRep_eq, f06LayerProductMatrix_mulVec, mul_comm, ← f06LayerProductMatrix_mulVec,
    hz]

/-- If the full kernel is supported on quadratic variables, restriction
and extension by zero are inverse linear maps on that same kernel. -/
public noncomputable def f05SquareKernelAt_equiv (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K)
    (h : ∀ v : f05QuadraticKernelAt cap u w, ∀ e, ¬ e.val ≤ f05SquareCap cap → v.val e = 0) :
    f05SquareKernelAt cap u w ≃ₗ[K] f05QuadraticKernelAt cap u w := by
  classical
  have hext (v : f05QuadraticKernelAt cap u w) :
      f05SquareQuadraticExtend cap (fun e => v.val e.val) = v.val := by
    funext e
    by_cases he : e.val ≤ f05SquareCap cap
    · rw [f05SquareQuadraticExtend, dite_eq_left he]
    · rw [f05SquareQuadraticExtend, dite_eq_right he, h v e he]
  refine {
    toFun := fun q => ⟨f05SquareQuadraticExtend cap q.val, (f05SquareKernelAt_mem cap u w q.val).mp q.property⟩
    invFun := fun v => ⟨fun e => v.val e.val, (f05SquareKernelAt_mem cap u w _).mpr (by
      rw [hext v]
      exact v.property)⟩
    left_inv := fun q => Subtype.ext (funext fun e => f05SquareQuadraticExtend_on cap q.val e)
    right_inv := fun v => Subtype.ext (hext v)
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    apply Subtype.ext
    funext e
    change f05SquareQuadraticExtend cap (x.val + y.val) e =
      f05SquareQuadraticExtend cap x.val e + f05SquareQuadraticExtend cap y.val e
    by_cases he : e.val ≤ f05SquareCap cap <;> simp [f05SquareQuadraticExtend, he]
  · intro s x
    apply Subtype.ext
    funext e
    change f05SquareQuadraticExtend cap (s • x.val) e = s • f05SquareQuadraticExtend cap x.val e
    by_cases he : e.val ≤ f05SquareCap cap <;> simp [f05SquareQuadraticExtend, he]

public noncomputable abbrev f05CubicQuadraticKernel (cap : F06Exponent n) (w : F06LayerIndex cap 3 → K) :=
  f05QuadraticKernelAt cap 3 w

public noncomputable abbrev f05CubicSquareKernel (cap : F06Exponent n) (w : F06LayerIndex cap 3 → K) :=
  f05SquareKernelAt cap 3 w

public theorem f05CubicQuadraticKernel_rank_add (cap : F06Exponent n) (w : F06LayerIndex cap 3 → K) :
    (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank +
      Module.finrank K (f05CubicQuadraticKernel cap w) = Fintype.card (F06LayerIndex cap 2) :=
  f05QuadraticKernelAt_rank_add cap 3 w

public theorem f05CubicSquareKernel_mem (cap : F06Exponent n) (w : F06LayerIndex cap 3 → K)
    (q : F05SquareQuadraticIndex cap → K) :
    q ∈ f05CubicSquareKernel cap w ↔ f05SquareQuadraticExtend cap q ∈ f05CubicQuadraticKernel cap w :=
  f05SquareKernelAt_mem cap 3 w q

public theorem f05CubicSquareKernel_pairZero (cap : F06Exponent n)
    (w : F06LayerIndex cap 3 → K) (q : F05SquareQuadraticIndex cap → K)
    (hq : q ∈ f05CubicSquareKernel cap w) :
    (f06LayerProductMatrix cap 3 5 (f05SupportedLayerRepresentative
      (Function.Embedding.subtype fun e : F06LayerIndex cap 2 => e.val ≤ f05SquareCap cap) q)).mulVec w = 0 :=
  f05SquareKernelAt_pairZero cap 3 w q hq

public noncomputable abbrev f05CubicSquareKernel_equiv (cap : F06Exponent n)
    (w : F06LayerIndex cap 3 → K)
    (h : ∀ v : f05CubicQuadraticKernel cap w, ∀ e, ¬ e.val ≤ f05SquareCap cap → v.val e = 0) :=
  f05SquareKernelAt_equiv cap 3 w h

/-- The square-only quadratic stratum in the cubic dual degree.
The strict inequality is the remaining numeric premise; its left side
counts exactly the chart budget `Q-k + H-L₀-1`. -/
public theorem f05CubicSquareStratum_avoid {ι : Type*} [Infinite K]
    [Fintype ι] [DecidableEq ι]
    (cap : F06Exponent n) (degrees : ι → Nat)
    (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2)
    (hfirst : ∀ i j, i ≤ j → cap j = 2 → cap i = 2)
    (eligible : (F06LayerIndex cap 3 → K) → Prop)
    (hstratum : ∀ w, w ≠ 0 → eligible w →
      0 < Module.finrank K (f05CubicQuadraticKernel cap w) ∧
      (∀ v : f05CubicQuadraticKernel cap w, ∀ e, ¬ e.val ≤ f05SquareCap cap → v.val e = 0))
    (hsmall : ∀ w, w ≠ 0 → eligible w →
      let q := (List.ofFn fun i => cap i).count 1
      let c := (List.ofFn fun i => cap i).count 2
      let k := Module.finrank K (f05CubicQuadraticKernel cap w)
      let L₀ := (n - 2).choose 3 + c * (n - 2 - 1)
      (q.choose 2 - k) + (Fintype.card (F06LayerIndex cap 3) - L₀ - 1) <
        (f05MixedSocleConstraints cap degrees 3 w).rank) :
    let L := F05SocleCoefficientIndex cap 3 degrees
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 →
        ∀ w, w ≠ 0 → eligible w → (f05MixedSocleConstraints cap degrees 3 w).mulVec (z ∘ f.symm) ≠ 0 := by
  classical
  let A := F05SquareQuadraticIndex cap
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  apply f05MixedSocleConstraints_avoidPairedFibers cap degrees 3 2
    (Function.Embedding.subtype fun e : F06LayerIndex cap 2 => e.val ≤ f05SquareCap cap) eligible
  intro w hw he
  obtain ⟨hpos, hfull⟩ := hstratum w hw he
  let U := f05CubicSquareKernel cap w
  have hU : Module.finrank K U = Module.finrank K (f05CubicQuadraticKernel cap w) :=
    (f05CubicSquareKernel_equiv cap w hfull).finrank_eq
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hU ▸ hpos : 0 < Module.finrank K U)
  obtain ⟨i, hi⟩ : ∃ i : A, u.val i ≠ 0 := by
    by_contra! hz
    exact hu (Subtype.ext (funext hz))
  let L : U →ₗ[K] K := (LinearMap.proj i).comp U.subtype
  have hL : L ≠ 0 := fun hz => hi (congrArg (fun g : U →ₗ[K] K => g u) hz)
  refine ⟨U, L, hL, fun v hv => ⟨f05CubicSquareKernel_pairZero cap w v.val v.property, ?_⟩⟩
  have hv' : v.val ≠ 0 := fun hz => hv (by change v.val i = 0; rw [hz]; rfl)
  have hR := (f05QuadraticLayer_rankBounds cap (f05SquareQuadraticExtend cap v.val)
    (f05SquareQuadraticExtend_ne_zero cap v.val hv') hpositive hcap hfirst).2
    (f05SquareQuadraticExtend_noCubic cap v.val)
  rw [f05SquareQuadraticRep_eq, f05SquareQuadratic_card, hU]
  exact (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.sub_le_sub_left hR _) 1) _).trans_lt (hsmall w hw he)

/-- The fiber-reduced bound for the stratum whose quadratic kernel
contains a form touching a cubic variable. A nonzero coefficient
of that kind is preserved when the other pivot coordinates are removed.
This does not assume an additional saving from the determinantal locus. -/
public theorem f05CubicTouchedStratum_avoid {ι : Type*} [Infinite K]
    [Fintype ι] [DecidableEq ι]
    (cap : F06Exponent n) (degrees : ι → Nat)
    (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2)
    (hfirst : ∀ i j, i ≤ j → cap j = 2 → cap i = 2)
    (eligible : (F06LayerIndex cap 3 → K) → Prop)
    (hstratum : ∀ w, w ≠ 0 → eligible w → ∃ v : f05CubicQuadraticKernel cap w,
      ∃ e : F06LayerIndex cap 2, v.val e ≠ 0 ∧ ∃ i ∈ e.val.support, cap i = 2)
    (hsmall : ∀ w, w ≠ 0 → eligible w →
      let c := (List.ofFn fun i => cap i).count 2
      let k := Module.finrank K (f05CubicQuadraticKernel cap w)
      let L₁ := (n - 1).choose 3 + (c - 1) * (n - 1 - 1)
      (Fintype.card (F06LayerIndex cap 2) - k) + (Fintype.card (F06LayerIndex cap 3) - L₁ - 1) <
        (f05MixedSocleConstraints cap degrees 3 w).rank) :
    let L := F05SocleCoefficientIndex cap 3 degrees
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 →
        ∀ w, w ≠ 0 → eligible w → (f05MixedSocleConstraints cap degrees 3 w).mulVec (z ∘ f.symm) ≠ 0 := by
  classical
  let A := F06LayerIndex cap 2
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  apply f05MixedSocleConstraints_avoidPairedFibers cap degrees 3 2 (Function.Embedding.refl A) eligible
  intro w hw he
  obtain ⟨q, e, hq, j, hj, hj'⟩ := hstratum w hw he
  let U := f05CubicQuadraticKernel cap w
  let L : U →ₗ[K] K := (LinearMap.proj e).comp U.subtype
  have hL : L ≠ 0 := fun hz => hq (congrArg (fun g : U →ₗ[K] K => g q) hz)
  refine ⟨U, L, hL, fun v hv => ⟨?_, ?_⟩⟩
  · have hz := v.property
    change (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).mulVec v.val = 0 at hz
    funext i
    change (f06LayerProductMatrix cap 3 5 (f06LayerRepresentative cap 2 v.val)).mulVec w i = _
    rw [f06LayerProductMatrix_mulVec, mul_comm, ← f06LayerProductMatrix_mulVec, hz]
  · have hv' : v.val ≠ 0 := fun hz => hv (by change v.val e = 0; rw [hz]; rfl)
    have hR := (f05QuadraticLayer_rankBounds cap v.val hv' hpositive hcap hfirst).1 ⟨e, hv, j, hj, hj'⟩
    exact (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.sub_le_sub_left hR _) 1) _).trans_lt (hsmall w hw he)

end PublicationFormalization.H1053
