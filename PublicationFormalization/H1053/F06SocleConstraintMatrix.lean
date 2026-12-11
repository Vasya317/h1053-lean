module

public import PublicationFormalization.H1053.F06SocleIncidence
public import PublicationFormalization.H1053.F06AffineKernelCharts

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {n : Nat}

public abbrev F06SocleCoefficientIndex (cap : F06Exponent n) (u m p : Nat) :=
  (Fin m × F06LayerIndex cap (u + 1)) ⊕ (Fin p × F06LayerIndex cap u)

public abbrev F06SocleConditionIndex (n m p : Nat) := (Fin m × Fin n) ⊕ (Fin p × Unit)

/-- The conditions on one coefficient vector, in flat coordinates.
Each entry is linear in w, so replacing w by its cleared numerators is
valid whenever its chart denominator is nonzero. -/
@[expose] public noncomputable def f06SocleConstraintMatrix {R : Type*} [Semiring R]
    (cap : F06Exponent n) (u m p : Nat) (w : F06LayerIndex cap u → R) :
    Matrix (F06SocleConditionIndex n m p) (F06SocleCoefficientIndex cap u m p) R :=
  fun i j => match i, j with
    | Sum.inl a, Sum.inl b => if a.1 = b.1 then f06LinearSocleConstraints cap u w a.2 b.2 else 0
    | Sum.inr a, Sum.inr b => if a.1 = b.1 then w b.2 else 0
    | _, _ => 0

public theorem f06SocleConstraintMatrix_map {R T : Type*} [Semiring R] [Semiring T]
    (f : R →+* T) (cap : F06Exponent n) (u m p : Nat) (w : F06LayerIndex cap u → R) :
    (f06SocleConstraintMatrix cap u m p w).map f =
      f06SocleConstraintMatrix cap u m p (fun i => f (w i)) := by
  classical
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.map_apply, f06SocleConstraintMatrix, apply_ite f, map_zero,
      f06LinearSocleConstraints, Matrix.transpose_apply, f06FixedWLinearMatrix, map_sum]

public theorem f06SocleConstraintMatrix_smul (cap : F06Exponent n) (u m p : Nat)
    (w : F06LayerIndex cap u → K) (c : K) :
    f06SocleConstraintMatrix cap u m p (c • w) = c • f06SocleConstraintMatrix cap u m p w := by
  classical
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.smul_apply, f06SocleConstraintMatrix, Pi.smul_apply, smul_eq_mul,
      f06LinearSocleConstraints, Matrix.transpose_apply, f06FixedWLinearMatrix,
      Finset.mul_sum, mul_ite, mul_zero]

private theorem mulVec_flat (cap : F06Exponent n) (u m p : Nat) (w : F06LayerIndex cap u → K)
    (v : F06SocleCoefficientIndex cap u m p → K) :
    let z := f06SocleConstraints cap u m p w
      (fun i t => v (Sum.inl (i, t)), fun i t => v (Sum.inr (i, t)))
    (f06SocleConstraintMatrix cap u m p w).mulVec v =
      fun i => i.elim (fun ij => z.1 ij.1 ij.2) (fun ij => z.2 ij.1 ij.2) := by
  classical
  funext i
  cases i with
  | inl ij =>
    change (∑ j, f06SocleConstraintMatrix cap u m p w (Sum.inl ij) j * v j) =
      ∑ t, f06LinearSocleConstraints cap u w ij.2 t * v (Sum.inl (ij.1, t))
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, f06SocleConstraintMatrix,
      ite_mul, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ij.1]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  | inr ij =>
    change (∑ j, f06SocleConstraintMatrix cap u m p w (Sum.inr ij) j * v j) =
      ∑ t, w t * v (Sum.inr (ij.1, t))
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, f06SocleConstraintMatrix,
      ite_mul, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single ij.1]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp

public theorem f06SocleConstraintMatrix_zero (cap : F06Exponent n) (u m p : Nat)
    (w : F06LayerIndex cap u → K) (v : F06SocleCoefficientIndex cap u m p → K) :
    (f06SocleConstraintMatrix cap u m p w).mulVec v = 0 ↔
    f06SocleConstraints cap u m p w
      (fun i t => v (Sum.inl (i, t)), fun i t => v (Sum.inr (i, t))) = 0 := by
  rw [mulVec_flat]
  constructor
  · intro h
    apply Prod.ext
    · funext i j
      exact congrFun h (Sum.inl (i, j))
    · funext i j
      exact congrFun h (Sum.inr (i, j))
  · intro h
    funext i
    cases i with
    | inl ij => exact congrArg (fun z => z.1 ij.1 ij.2) h
    | inr ij => exact congrArg (fun z => z.2 ij.1 ij.2) h

private def flattenEquiv (K A B C D : Type*) [Field K] :
    ((A × B) ⊕ (C × D) → K) ≃ₗ[K] ((A → B → K) × (C → D → K)) :=
  (LinearEquiv.sumPiEquivProdPi K (A × B) (C × D) fun _ => K).trans
    ((LinearEquiv.curry K K A B).prodCongr (LinearEquiv.curry K K C D))

public theorem f06SocleConstraintMatrix_rank (cap : F06Exponent n) (u m p : Nat)
    (w : F06LayerIndex cap u → K) (hw : w ≠ 0) :
    (f06SocleConstraintMatrix cap u m p w).rank =
      m * (n - Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin)) + p := by
  let A := f06SocleConstraintMatrix cap u m p w
  let C := f06SocleConstraints cap u m p w
  let E := flattenEquiv K (Fin m) (F06LayerIndex cap (u + 1)) (Fin p) (F06LayerIndex cap u)
  let R := flattenEquiv K (Fin m) (Fin n) (Fin p) Unit
  have hC (v : F06SocleCoefficientIndex cap u m p → K) : R (A.mulVecLin v) = C (E v) := by
    apply Prod.ext
    · funext i t
      exact congrFun (mulVec_flat cap u m p w v) (Sum.inl (i, t))
    · funext i t
      exact congrFun (mulVec_flat cap u m p w v) (Sum.inr (i, t))
  have hm : A.mulVecLin.range.map (R : _ →ₗ[K] _) = C.range := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨E v, (hC v).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨A.mulVecLin (E.symm v), ⟨E.symm v, rfl⟩, ?_⟩
      change R (A.mulVecLin (E.symm v)) = C v
      rw [hC, E.apply_symm_apply]
  have h := R.finrank_map_eq A.mulVecLin.range
  rw [hm] at h
  change Module.finrank K A.mulVecLin.range = _
  rw [← h]
  exact f06SocleConstraints_rank cap u m p w hw

/-- The exact strict-incidence inequality implies existence of a
surjective coefficient choice for the actual upper-early layer. The
witness charts are selected from finite index sets before avoidance. -/
public theorem f06TopLinearSurjective_of_strictIncidence [Infinite K]
    (cap : F06Exponent n) (u b d m p : Nat) (hb : u + b = f06Weight cap) (hd : u + 1 + d = f06Weight cap)
    (hsmall : ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
      let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
      let s := Module.finrank K U
      s * (n - s) + (Module.finrank K (f06LinearAnnihilator cap u U) - 1) < m * (n - s) + p) :
    ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
      Function.Surjective (f06TopLinearRelationMatrix cap u b d m p hb g a).mulVec := by
  classical
  let h := Fintype.card (F06LayerIndex cap u)
  let e : Fin h ≃ F06LayerIndex cap u := (Fintype.equivFin _).symm
  let L := F06SocleCoefficientIndex cap u m p
  let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin _).symm
  let I := Σ S : Finset (Fin n), Σ F : Finset (Fin h), F ×
    ((Fᶜ : Finset (Fin h)) ↪ S × F06LayerIndex cap (u + 1))
  let σ (i : I) := F06ProjectiveParameters (i.1 × (i.1ᶜ : Finset (Fin n))) i.2.2.1
  let _ (i : I) : Fintype (σ i) := by dsimp [σ]; infer_instance
  let P (i : I) : MvPolynomial (σ i) K × (Fin h → MvPolynomial (σ i) K) :=
    f06ProjectiveKernelFormula
      ((f06GrassmannAnnihilatorMatrix cap u i.1).submatrix id e) i.2.1 i.2.2.1 i.2.2.2
  let A (i : I) := (f06SocleConstraintMatrix cap u m p (fun j => (P i).2 (e.symm j))).submatrix id f
  obtain ⟨Q, _, ⟨v, hv⟩, ha⟩ := f06FinitePolynomialKernelsAvoided A
  let z : L → K := v ∘ f.symm
  let ec := f06SocleComplement cap (u + 1) d hd
  let ed := f06SocleComplement cap u b hb
  let g : Fin m → F06LayerIndex cap d → K := fun i t => z (Sum.inl (i, ec.symm t))
  let a : Fin p → F06LayerIndex cap b → K := fun i t => z (Sum.inr (i, ed.symm t))
  refine ⟨g, a, (f06TopLinearRelationMatrix_surjective_iff cap u b d m p hb hd g a).mpr ?_⟩
  intro w hw hzero
  let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
  have hmem : w ∈ f06LinearAnnihilator cap u U := by
    change ∀ t : U, f06LinearForm t.val * f06LayerRepresentative cap u w ∈ f06CapIdeal cap
    intro t
    exact (f06FixedWLinearMatrix_mem_ker cap u w t.val).mp t.property
  let wU : f06LinearAnnihilator cap u U := ⟨w, hmem⟩
  have hwU : wU ≠ 0 := fun h => hw (congrArg Subtype.val h)
  obtain ⟨S, F, j, r, c, y, hc, hs, hcount, hden, hcoords⟩ :=
    f06GrassmannProjectiveAnnihilator_covers cap u h U e wU hwU
  let i : I := ⟨S, F, j, r⟩
  let q : K := MvPolynomial.eval y (P i).1
  have hq : q ≠ 0 := hden
  have hq' : q * c ≠ 0 := mul_ne_zero hq hc
  have hval (t : F06LayerIndex cap u) :
      MvPolynomial.eval y ((P i).2 (e.symm t)) = (q * c) * w t := by
    have heq := congrFun hcoords (e.symm t)
    change c * w (e (e.symm t)) = MvPolynomial.eval y ((P i).2 (e.symm t)) / q at heq
    rw [e.apply_symm_apply] at heq
    calc
      _ = (c * w t) * q := ((eq_div_iff hq).mp heq).symm
      _ = _ := by ac_rfl
  let R := f06SocleConstraintMatrix cap u m p w
  have hA : (A i).map (MvPolynomial.eval y) = (q * c) • R.submatrix id f := by
    have hmap : (A i).map (MvPolynomial.eval y) =
        ((f06SocleConstraintMatrix cap u m p (fun j => (P i).2 (e.symm j))).map
          (MvPolynomial.eval y)).submatrix id f := rfl
    rw [hmap, f06SocleConstraintMatrix_map]
    simp_rw [hval]
    rw [show (fun t => q * c * w t) = (q * c) • w from rfl, f06SocleConstraintMatrix_smul]
    rfl
  have hr : Fintype.card (σ i) < ((A i).map (MvPolynomial.eval y)).rank := by
    rw [hA, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hq'),
      show R.submatrix id f = R.submatrix (Equiv.refl _) f from rfl, Matrix.rank_submatrix]
    rw [show Fintype.card (σ i) = _ from hcount, hs]
    exact (hsmall w hw).trans_eq (f06SocleConstraintMatrix_rank cap u m p w hw).symm
  apply ha v hv i y hr
  have hz : R.mulVec z = 0 := by
    apply (f06SocleConstraintMatrix_zero cap u m p w z).mpr
    change f06SocleConstraints cap u m p w (fun i t => g i (ec t), fun i t => a i (ed t)) = 0 at hzero
    simpa only [g, a, ec.symm_apply_apply, ed.symm_apply_apply] using hzero
  rw [hA, Matrix.smul_mulVec,
    show R.submatrix id f = R.submatrix (Equiv.refl _) f from rfl,
    Matrix.submatrix_mulVec_equiv]
  change (q * c) • (R.mulVec z) ∘ id = 0
  rw [hz]
  simp

/-- A surjective coefficient choice at every mixed profile with at least
`H` columns, with no upper degree cap. -/
public theorem f06TopLinearSurjective_mixed {K : Type*} [Field K] [Infinite K]
    (squares cubes u m p : Nat) (h2 : 2 ≤ u) (hN : 2 * u + 3 ≤ 2 * cubes + squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : u + (N - u) = N), f06PowerCount cs u ≤ m * cs.length + p →
      ∃ (g : Fin m → F06LayerIndex cap (N - (u + 1)) → K) (a : Fin p → F06LayerIndex cap (N - u) → K),
        Function.Surjective (f06TopLinearRelationMatrix cap u (N - u) (N - (u + 1)) m p hb g a).mulVec := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let cap := exponentOfList cs.length cs
  let N := f06Weight cap
  let n := cs.length
  let H := f06PowerCount cs u
  dsimp only
  intro hb hD
  have hlen : n = cubes + squares := by simp [cs, n]
  have hsum : N = 2 * cubes + squares := by
    rw [show N = f06Weight cap from rfl, f06Weight_capsList]
    simp [cs, Nat.mul_comm]
  have hcap (i : Fin n) : 1 ≤ cap i := (f06MixedCaps_bounds cubes squares i).1
  have hd : u + 1 + (N - (u + 1)) = N := by omega
  apply f06TopLinearSurjective_of_strictIncidence cap u (N - u) (N - (u + 1)) m p hb hd
  intro w hw
  let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
  let s := Module.finrank K U
  let W := f06LinearAnnihilator cap u U
  let A := Module.finrank K W
  change s * (n - s) + (A - 1) < m * (n - s) + p
  have hmem : w ∈ W := by
    change ∀ t : U, f06LinearForm t.val * f06LayerRepresentative cap u w ∈ f06CapIdeal cap
    intro t
    exact (f06FixedWLinearMatrix_mem_ker cap u w t.val).mp t.property
  have hpos : 0 < A := by
    by_contra! h
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hw hmem
  have hsu : s ≤ u := by
    by_contra! h
    exact (Nat.ne_of_gt hpos) (f06LinearAnnihilator_zero_above_dimension cap u U hcap h)
  by_cases hs : s = 0
  · have hAH : A ≤ H := by
      have hh := Submodule.finrank_le W
      rwa [Module.finrank_fintype_fun_eq_card, f06BaselineLayer_card] at hh
    change H ≤ m * n + p at hD
    rw [hs, zero_mul, zero_add, Nat.sub_zero]
    omega
  · have hspos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
    have hm := f06LinearStrictMargin_mixed_actual cubes squares u U h2 hN hspos hsu
    change (cubes + squares) * (s * (cubes + squares - s) + A - 1) < H * (cubes + squares - s) at hm
    rw [← hlen] at hm
    change H ≤ m * n + p at hD
    have hz : H * (n - s) ≤ n * (m * (n - s) + p) := by
      calc
        _ ≤ (m * n + p) * (n - s) := Nat.mul_le_mul_right _ hD
        _ = n * (m * (n - s)) + p * (n - s) := by ring
        _ ≤ n * (m * (n - s)) + p * n := Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.sub_le _ _)) _
        _ = _ := by ring
    have hparam : s * (n - s) + (A - 1) = s * (n - s) + A - 1 := by omega
    rw [hparam]
    by_contra! hbad
    exact (Nat.not_le_of_lt (hm.trans_le hz)) (Nat.mul_le_mul_left n hbad)

/-- Every required upper-linear mixed layer has a maximal-rank witness for every
number of linear and direct blocks. Below the target dimension, fill to
equality with additional direct columns and then restrict an independent
column family back to the original indices. -/
public theorem f06TopLinearMaximalRank_mixed {K : Type*} [Field K] [Infinite K]
    (squares cubes u m p : Nat) (h2 : 2 ≤ u) (hN : 2 * u + 3 ≤ 2 * cubes + squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : u + (N - u) = N),
      ∃ (g : Fin m → F06LayerIndex cap (N - (u + 1)) → K) (a : Fin p → F06LayerIndex cap (N - u) → K),
        (f06TopLinearRelationMatrix cap u (N - u) (N - (u + 1)) m p hb g a).rank =
          min (m * cs.length + p) (f06PowerCount cs u) := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let cap := exponentOfList cs.length cs
  let N := f06Weight cap
  let H := f06PowerCount cs u
  let D := m * cs.length + p
  dsimp only
  intro hb
  change ∃ (g : Fin m → F06LayerIndex cap (N - (u + 1)) → K) (a : Fin p → F06LayerIndex cap (N - u) → K),
    (f06TopLinearRelationMatrix cap u (N - u) (N - (u + 1)) m p hb g a).rank = min D H
  by_cases hD : H ≤ D
  · obtain ⟨g, a, h⟩ := f06TopLinearSurjective_mixed (K := K) squares cubes u m p h2 hN hb hD
    refine ⟨g, a, ?_⟩
    rw [min_eq_right hD]
    exact (Matrix.mulVec_surjective_iff_rank_eq_card.mp h).trans (f06BaselineLayer_card cs u)
  · have hDH : D ≤ H := Nat.le_of_lt (Nat.lt_of_not_ge hD)
    let q := H - D
    have hd : m * cs.length + (p + q) = H := by rw [← Nat.add_assoc]; omega
    obtain ⟨g, a, h⟩ := f06TopLinearSurjective_mixed (K := K) squares cubes u m (p + q) h2 hN hb hd.ge
    let B := f06TopLinearRelationMatrix cap u (N - u) (N - (u + 1)) m (p + q) hb (K := K) g a
    have hdim : Module.finrank K (((Fin m × Fin cs.length) ⊕ Fin (p + q)) → K) =
        Module.finrank K (F06LayerIndex cap u → K) := by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact hd.trans (f06BaselineLayer_card cs u).symm
    have hi : Function.Injective B.mulVec := by
      change Function.Injective B.mulVecLin
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr h
    let j : ((Fin m × Fin cs.length) ⊕ Fin p) → ((Fin m × Fin cs.length) ⊕ Fin (p + q)) :=
      Sum.map id (Fin.castAdd q)
    have hj : Function.Injective j := Sum.map_injective.mpr ⟨fun _ _ h => h, Fin.castAdd_injective p q⟩
    let a' : Fin p → F06LayerIndex cap (N - u) → K := a ∘ Fin.castAdd q
    let M := f06TopLinearRelationMatrix cap u (N - u) (N - (u + 1)) m p hb g a'
    have hcol : M.col = B.col ∘ j := by
      funext i t
      cases i <;> rfl
    have hI : Function.Injective M.mulVecLin := by
      apply Matrix.mulVec_injective_iff.mpr
      rw [hcol]
      exact (Matrix.mulVec_injective_iff.mp hi).comp j hj
    refine ⟨g, a', ?_⟩
    change M.rank = min D H
    rw [min_eq_left hDH, Matrix.rank, LinearMap.finrank_range_of_inj hI]
    simp only [D, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

public theorem f06TopLinearSurjective_B9 {K : Type*} [Field K] [Infinite K]
    (squares cubes u m p : Nat) (h2 : 2 ≤ u) (_h8 : u ≤ 8) (hN : 2 * u + 3 ≤ 2 * cubes + squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : u + (N - u) = N), f06PowerCount cs u ≤ m * cs.length + p →
      ∃ (g : Fin m → F06LayerIndex cap (N - (u + 1)) → K) (a : Fin p → F06LayerIndex cap (N - u) → K),
        Function.Surjective (f06TopLinearRelationMatrix cap u (N - u) (N - (u + 1)) m p hb g a).mulVec :=
  f06TopLinearSurjective_mixed (K := K) squares cubes u m p h2 hN

public theorem f06TopLinearMaximalRank_B9 {K : Type*} [Field K] [Infinite K]
    (squares cubes u m p : Nat) (h2 : 2 ≤ u) (_h8 : u ≤ 8) (hN : 2 * u + 3 ≤ 2 * cubes + squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : u + (N - u) = N),
      ∃ (g : Fin m → F06LayerIndex cap (N - (u + 1)) → K) (a : Fin p → F06LayerIndex cap (N - u) → K),
        (f06TopLinearRelationMatrix cap u (N - u) (N - (u + 1)) m p hb g a).rank =
          min (m * cs.length + p) (f06PowerCount cs u) :=
  f06TopLinearMaximalRank_mixed (K := K) squares cubes u m p h2 hN

public theorem f06TopLinearU8Surjective {K : Type*} [Field K] [Infinite K]
    (squares cubes m p : Nat) (hN : 19 ≤ 2 * cubes + squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : 8 + (N - 8) = N), f06PowerCount cs 8 ≤ m * cs.length + p →
      ∃ (g : Fin m → F06LayerIndex cap (N - 9) → K) (a : Fin p → F06LayerIndex cap (N - 8) → K),
        Function.Surjective (f06TopLinearRelationMatrix cap 8 (N - 8) (N - 9) m p hb g a).mulVec :=
  f06TopLinearSurjective_B9 squares cubes 8 m p (by decide) (by decide) hN

public theorem f06TopLinearU8MaximalRank {K : Type*} [Field K] [Infinite K]
    (squares cubes m p : Nat) (hN : 19 ≤ 2 * cubes + squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : 8 + (N - 8) = N),
      ∃ (g : Fin m → F06LayerIndex cap (N - 9) → K) (a : Fin p → F06LayerIndex cap (N - 8) → K),
        (f06TopLinearRelationMatrix cap 8 (N - 8) (N - 9) m p hb g a).rank =
          min (m * cs.length + p) (f06PowerCount cs 8) :=
  f06TopLinearMaximalRank_B9 squares cubes 8 m p (by decide) (by decide) hN

end PublicationFormalization.H1053
