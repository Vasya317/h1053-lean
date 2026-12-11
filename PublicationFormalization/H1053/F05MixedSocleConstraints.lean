module

public import PublicationFormalization.H1053.F06LefschetzRanks
public import Mathlib.Data.Matrix.Block

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {n : Nat}

/-- Dot products in a heterogeneous block diagonal matrix separate
occurrences even when several blocks have the same dimensions. -/
public theorem f05BlockDiagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R C : ι → Type*} [∀ i, Fintype (C i)] (M : ∀ i, Matrix (R i) (C i) K)
    (v : (Σ i, C i) → K) (i : ι) (r : R i) :
    (Matrix.blockDiagonal' M).mulVec v ⟨i, r⟩ = (M i).mulVec (fun j => v ⟨i, j⟩) r := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j _ h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
  · simp

/-- Rank is exactly the sum of genuine block ranks. This is not a rank
bound obtained by replacing each kernel with a generic one. -/
public theorem f05BlockDiagonal_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R C : ι → Type*} [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
    (M : ∀ i, Matrix (R i) (C i) K) :
    (Matrix.blockDiagonal' M).rank = ∑ i, (M i).rank := by
  classical
  let B := Matrix.blockDiagonal' M
  let U := LinearMap.ker B.mulVecLin
  let U' (i : ι) := LinearMap.ker (M i).mulVecLin
  let E : U ≃ₗ[K] (∀ i, U' i) := {
    toFun v i := ⟨fun j => v.val ⟨i, j⟩, LinearMap.mem_ker.mpr (by
      funext r
      have h := congrFun (LinearMap.mem_ker.mp v.property) (⟨i, r⟩ : Σ i, R i)
      change B.mulVec v.val ⟨i, r⟩ = 0 at h
      rwa [f05BlockDiagonal_mulVec] at h)⟩
    invFun v := ⟨fun s => (v s.1).val s.2, LinearMap.mem_ker.mpr (by
      funext s
      rcases s with ⟨i, r⟩
      change B.mulVec (fun s => (v s.1).val s.2) ⟨i, r⟩ = 0
      rw [f05BlockDiagonal_mulVec]
      exact congrFun (LinearMap.mem_ker.mp (v i).property) r)⟩
    left_inv v := by
      apply Subtype.ext
      funext s
      rcases s with ⟨i, j⟩
      rfl
    right_inv v := by funext i; apply Subtype.ext; rfl
    map_add' v w := by funext i; apply Subtype.ext; rfl
    map_smul' c v := by funext i; apply Subtype.ext; rfl }
  have hU := E.finrank_eq
  rw [Module.finrank_pi_fintype] at hU
  have hb := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at hb
  change B.rank + Module.finrank K U = _ at hb
  rw [hU] at hb
  have hL (i : ι) : (M i).rank + Module.finrank K (U' i) = Fintype.card (C i) := by
    have h := (M i).mulVecLin.finrank_range_add_finrank_ker
    rwa [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at h
  have hS := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hL i)
  rw [Finset.sum_add_distrib] at hS
  change B.rank = ∑ i, (M i).rank
  omega

public theorem f05SocleDifference_mem (cap : F06Exponent n) (a u : Nat)
    (r : F06LayerIndex cap a) (t : F06LayerIndex cap (u + a)) (h : r.val ≤ t.val) :
    t.val - r.val ∈ f06Support cap u := by
  obtain ⟨hcap, ht⟩ := (f06MemSupport cap t.val _).mp t.property
  have hr := ((f06MemSupport cap r.val a).mp r.property).2
  refine (f06MemSupport cap _ _).mpr ⟨tsub_le_self.trans hcap, ?_⟩
  rw [f06WeightSub _ _ h, ht, hr]
  omega

/-- Coefficient conditions on a single generator, indexed by complementary
monomials. Each nonzero entry is exactly one coefficient of `w`. -/
@[expose] public noncomputable def f05SocleBlock {R : Type*} [Zero R]
    (cap : F06Exponent n) (a u : Nat) (w : F06LayerIndex cap u → R) :
    Matrix (F06LayerIndex cap a) (F06LayerIndex cap (u + a)) R := by
  classical
  exact fun r t => if h : r.val ≤ t.val then w ⟨t.val - r.val, f05SocleDifference_mem cap a u r t h⟩ else 0

public theorem f05SocleBlock_transpose (cap : F06Exponent n) (a u : Nat)
    (w : F06LayerIndex cap u → K) :
    f05SocleBlock cap a u w = (f06LayerProductMatrix cap a (u + a) (f06LayerRepresentative cap u w))ᵀ := by
  classical
  funext r t
  change f05SocleBlock cap a u w r t =
    (f06LayerRepresentative cap u w * MvPolynomial.monomial r.val 1).coeff t.val
  rw [mul_comm, MvPolynomial.coeff_monomial_mul']
  by_cases h : r.val ≤ t.val
  · rw [f05SocleBlock, dite_eq_left h, ite_eq_left h, one_mul]
    exact (f06LayerRepresentative_coeff cap u w ⟨_, f05SocleDifference_mem cap a u r t h⟩).symm
  · rw [f05SocleBlock, dite_eq_right h, ite_eq_right h]

public abbrev F05SocleConditionIndex (cap : F06Exponent n) {ι : Type*} (a : ι → Nat) :=
  Σ i : ι, F06LayerIndex cap (a i)

public abbrev F05SocleCoefficientIndex (cap : F06Exponent n) (u : Nat) {ι : Type*} (a : ι → Nat) :=
  Σ i : ι, F06LayerIndex cap (u + a i)

@[expose] public noncomputable def f05MixedSocleConstraints {R : Type*} [Zero R]
    (cap : F06Exponent n) {ι : Type*} [DecidableEq ι] (a : ι → Nat) (u : Nat)
    (w : F06LayerIndex cap u → R) :
    Matrix (F05SocleConditionIndex cap a) (F05SocleCoefficientIndex cap u a) R :=
  Matrix.blockDiagonal' fun i => f05SocleBlock cap (a i) u w

public theorem f05MixedSocleConstraints_rank (cap : F06Exponent n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → Nat) (u : Nat) (w : F06LayerIndex cap u → K) :
    (f05MixedSocleConstraints cap a u w).rank = ∑ i,
      (f06LayerProductMatrix cap (a i) (u + a i) (f06LayerRepresentative cap u w)).rank := by
  rw [f05MixedSocleConstraints, f05BlockDiagonal_rank]
  simp only [f05SocleBlock_transpose, Matrix.rank_transpose]

private theorem directBlock_rank (cap : F06Exponent n) (u : Nat) (w : F06LayerIndex cap u → K)
    (hw : w ≠ 0) : (f05SocleBlock cap 0 u w).rank = 1 := by
  classical
  let z : F06LayerIndex cap 0 := ⟨0, (f06MemSupport _ _ _).mpr ⟨zero_le, by simp [f06Weight]⟩⟩
  have hz (j : F06LayerIndex cap 0) : j = z := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    have h : j.val i ≤ f06Weight j.val := Finset.single_le_sum (fun k _ => Nat.zero_le (j.val k)) (Finset.mem_univ i)
    rw [((f06MemSupport cap _ _).mp j.property).2] at h
    exact Nat.eq_zero_of_le_zero h
  let E : Unit ≃ F06LayerIndex cap 0 :=
    { toFun := fun _ => z, invFun := fun _ => (), left_inv := fun _ => rfl, right_inv := fun j => (hz j).symm }
  have he : (f05SocleBlock cap 0 u w).submatrix E (Equiv.refl _) = f06DirectSocleConstraints cap u w := by
    funext i t
    change f05SocleBlock cap 0 u w z t = w t
    rw [f05SocleBlock, dite_eq_left (show z.val ≤ t.val from zero_le)]
    apply congrArg w
    apply Subtype.ext
    exact tsub_zero t.val
  have h := congrArg Matrix.rank he
  rw [Matrix.rank_submatrix, f06DirectSocleConstraints_rank cap u w hw] at h
  exact h

/-- Each indexed occurrence contributes one quadratic, linear or direct
block. In particular no occurrence with repeated degree is collapsed. -/
@[expose] public def f05QuadraticMixedDegrees (m l p : Nat) : Fin m ⊕ (Fin l ⊕ Fin p) → Nat
  | Sum.inl _ => 2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

public theorem f05QuadraticMixedConstraints_rank (cap : F06Exponent n) (u m l p : Nat)
    (w : F06LayerIndex cap u → K) (hw : w ≠ 0) :
    (f05MixedSocleConstraints cap (f05QuadraticMixedDegrees m l p) u w).rank =
      m * (f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).rank +
      l * (f06LayerProductMatrix cap 1 (u + 1) (f06LayerRepresentative cap u w)).rank + p := by
  rw [f05MixedSocleConstraints, f05BlockDiagonal_rank]
  simp only [Fintype.sum_sum_type]
  change (∑ _ : Fin m, (f05SocleBlock cap 2 u w).rank) +
    ((∑ _ : Fin l, (f05SocleBlock cap 1 u w).rank) + (∑ _ : Fin p, (f05SocleBlock cap 0 u w).rank)) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, directBlock_rank cap u w hw, mul_one]
  simp only [f05SocleBlock_transpose, Matrix.rank_transpose, Nat.add_assoc, Nat.cast_id]

public theorem f05MixedSocleConstraints_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (cap : F06Exponent n) {ι : Type*} [DecidableEq ι] (a : ι → Nat) (u : Nat)
    (w : F06LayerIndex cap u → R) :
    (f05MixedSocleConstraints cap a u w).map f = f05MixedSocleConstraints cap a u (fun i => f (w i)) := by
  classical
  rw [f05MixedSocleConstraints, f05MixedSocleConstraints, Matrix.blockDiagonal'_map _ f (map_zero f)]
  congr 1
  funext i r t
  change f (f05SocleBlock cap (a i) u w r t) = f05SocleBlock cap (a i) u (fun j => f (w j)) r t
  by_cases h : r.val ≤ t.val <;> simp [f05SocleBlock, h]

public theorem f05MixedSocleConstraints_smul (cap : F06Exponent n) {ι : Type*} [DecidableEq ι]
    (a : ι → Nat) (u : Nat) (w : F06LayerIndex cap u → K) (c : K) :
    f05MixedSocleConstraints cap a u (c • w) = c • f05MixedSocleConstraints cap a u w := by
  classical
  rw [f05MixedSocleConstraints, f05MixedSocleConstraints, ← Matrix.blockDiagonal'_smul]
  congr 1
  funext i r t
  change f05SocleBlock cap (a i) u (c • w) r t = c * f05SocleBlock cap (a i) u w r t
  by_cases h : r.val ≤ t.val <;> simp [f05SocleBlock, h, Pi.smul_apply]

@[expose] public noncomputable def f05MixedFamily (cap : F06Exponent n) {ι : Type*}
    (a d : ι → Nat) (u : Nat) (hd : ∀ i, u + a i + d i = f06Weight cap)
    (v : F05SocleCoefficientIndex cap u a → K) (i : ι) : MvPolynomial (Fin n) K :=
  f06LayerRepresentative cap (d i)
    (fun z => v ⟨i, (f06SocleComplement cap (u + a i) (d i) (hd i)).symm z⟩)

public theorem f05MixedFamily_homogeneous (cap : F06Exponent n) {ι : Type*}
    (a d : ι → Nat) (u : Nat) (hd : ∀ i, u + a i + d i = f06Weight cap)
    (v : F05SocleCoefficientIndex cap u a → K) (i : ι) : (f05MixedFamily cap a d u hd v i).IsHomogeneous (d i) :=
  f06LayerRepresentative_homogeneous cap (d i) _

/-- A true degree-layer relation matrix, with target and coefficient
indices reindexed by socle complementation. Row `t` is the retained
coefficient at the complement of `t`, not in a proxy layer. -/
@[expose] public noncomputable def f05MixedRelationMatrix (cap : F06Exponent n) {ι : Type*}
    (a d : ι → Nat) (u T : Nat) (hT : u + T = f06Weight cap)
    (hd : ∀ i, u + a i + d i = f06Weight cap) (v : F05SocleCoefficientIndex cap u a → K) :
    Matrix (F06LayerIndex cap u) (F05SocleConditionIndex cap a) K :=
  fun t j => (MvPolynomial.monomial j.2.val 1 * f05MixedFamily cap a d u hd v j.1).coeff
    (f06SocleComplement cap u T hT t).val

/-- Reindexing by complements leaves the rank of the actual polynomial
relations in the ordinary layer unchanged. The row and column bijections
are explicit, so this result applies to the Hilbert-series assembly. -/
public theorem f05MixedRelationMatrix_rank_eq_relations (cap : F06Exponent n) {ι : Type*}
    [Fintype ι] (a d : ι → Nat) (u T : Nat) (hT : u + T = f06Weight cap)
    (hd : ∀ i, u + a i + d i = f06Weight cap) (v : F05SocleCoefficientIndex cap u a → K) :
    (f05MixedRelationMatrix cap a d u T hT hd v).rank =
      Module.finrank K (f06LayerRelations cap T (f05MixedFamily cap a d u hd v) d) := by
  classical
  let R := f06SocleComplement cap u T hT
  have hactive (i : ι) : d i ≤ T := by have h := hd i; omega
  have heq (i : ι) : a i = T - d i := by have h := hd i; omega
  let I := (Equiv.subtypeUnivEquiv hactive).symm
  let C : F05SocleConditionIndex cap a ≃ F06ActiveColumn cap d T :=
    Equiv.sigmaCongr I (fun i => Equiv.cast (congrArg (F06LayerIndex cap) (heq i)))
  have hcast {s₁ s₂ : Nat} (h : s₁ = s₂) (x : F06LayerIndex cap s₁) :
      (Equiv.cast (congrArg (F06LayerIndex cap) h) x).val = x.val := by cases h; rfl
  let g := f05MixedFamily cap a d u hd v
  let A := (f06SharedCoefficientMatrix cap d T).map (MvPolynomial.eval (f06PointOfFamily cap d g))
  have hm : A.submatrix R C = f05MixedRelationMatrix cap a d u T hT hd v := by
    funext t j
    rcases j with ⟨i, s⟩
    change MvPolynomial.eval (f06PointOfFamily cap d g) (f06SharedCoefficientMatrix cap d T (R t)
      (C ⟨i, s⟩)) = (MvPolynomial.monomial s.val 1 * g i).coeff (R t).val
    rw [f06SharedCoefficientMatrix_eval_witness, f06LayerProjection_apply]
    change (MvPolynomial.monomial (Equiv.cast (congrArg (F06LayerIndex cap) (heq i)) s).val 1 * g i).coeff
      (R t).val = _
    rw [hcast (heq i) s]
  rw [← hm, Matrix.rank_submatrix]
  exact f06EvaluatedMatrixRank_eq_relations cap d T g (f05MixedFamily_homogeneous cap a d u hd v)

/-- A fixed nonzero dual vector annihilates the actual relation columns
exactly when its independent coefficient constraints vanish. -/
public theorem f05MixedRelationMatrix_dual (cap : F06Exponent n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a d : ι → Nat) (u T : Nat) (hT : u + T = f06Weight cap)
    (hd : ∀ i, u + a i + d i = f06Weight cap) (v : F05SocleCoefficientIndex cap u a → K)
    (w : F06LayerIndex cap u → K) :
    (f05MixedRelationMatrix cap a d u T hT hd v)ᵀ.mulVec w =
      (f05MixedSocleConstraints cap a u w).mulVec v := by
  classical
  funext j
  rcases j with ⟨i, r⟩
  let J := MvPolynomial.monomial r.val (1 : K)
  let W := f06LayerRepresentative cap u w
  let G := f06LayerRepresentative cap (d i)
    (fun z => v ⟨i, (f06SocleComplement cap (u + a i) (d i) (hd i)).symm z⟩)
  let Eu := f06SocleComplement cap u T hT
  let E := f06SocleComplement cap (u + a i) (d i) (hd i)
  have hpair : (∑ t, (J * G).coeff (Eu t).val * w t) = ((J * G) * W).coeff cap := by
    have hrev : T + u = f06Weight cap := by rw [Nat.add_comm]; exact hT
    rw [f06SoclePairing_retain cap T u hrev]
    apply Fintype.sum_equiv Eu
    intro t
    have hcomp : f06SocleComplement cap T u hrev (Eu t) = t := by
      apply Subtype.ext
      change (f06SocleComplement cap T u hrev (Eu t)).val = t.val
      rw [f06SocleComplement_val, show (Eu t).val = cap - t.val from f06SocleComplement_val cap u T hT t,
        tsub_tsub_cancel_of_le ((f06MemSupport cap t.val u).mp t.property).1]
    rw [hcomp]
  have hblock := f05BlockDiagonal_mulVec (fun k => f05SocleBlock cap (a k) u w) v i r
  change _ = (Matrix.blockDiagonal' (fun k => f05SocleBlock cap (a k) u w)).mulVec v ⟨i, r⟩
  rw [hblock, f05SocleBlock_transpose]
  change (∑ t, (J * G).coeff (Eu t).val * w t) = ∑ t : F06LayerIndex cap (u + a i), (W * J).coeff t.val * v ⟨i, t⟩
  rw [hpair, show (J * G) * W = (W * J) * G by ac_rfl]
  rw [show ((W * J) * G).coeff cap = ∑ t : F06LayerIndex cap (u + a i),
    (W * J).coeff t.val * v ⟨i, E.symm (E t)⟩ from f06SoclePairing_retain cap (u + a i) (d i) (hd i) _ _]
  simp only [E.symm_apply_apply]

/-- Surjectivity in the actual degree layer is precisely the absence of
annihilators among the nonzero dual vectors. -/
public theorem f05MixedRelationMatrix_surjective_iff (cap : F06Exponent n) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a d : ι → Nat) (u T : Nat) (hT : u + T = f06Weight cap)
    (hd : ∀ i, u + a i + d i = f06Weight cap) (v : F05SocleCoefficientIndex cap u a → K) :
    Function.Surjective (f05MixedRelationMatrix cap a d u T hT hd v).mulVec ↔
      ∀ w : F06LayerIndex cap u → K, w ≠ 0 → (f05MixedSocleConstraints cap a u w).mulVec v ≠ 0 := by
  let M := f05MixedRelationMatrix cap a d u T hT hd v
  have h := (Mᵀ.mulVecLin).finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card] at h
  change Function.Surjective M.mulVec ↔ _
  rw [Matrix.mulVec_surjective_iff_rank_eq_card]
  have hr : M.rank = Fintype.card (F06LayerIndex cap u) ↔
      Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
  rw [hr, Submodule.finrank_eq_zero]
  constructor
  · intro hk w hw hz
    have hzero : Mᵀ.mulVec w = 0 := (f05MixedRelationMatrix_dual cap a d u T hT hd v w).trans hz
    have hmem : w ∈ LinearMap.ker Mᵀ.mulVecLin := LinearMap.mem_ker.mpr hzero
    rw [hk, Submodule.mem_bot] at hmem
    exact hw hmem
  · intro hgood
    apply le_antisymm _ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hn
    exact hgood w hn ((f05MixedRelationMatrix_dual cap a d u T hT hd v w).symm.trans (LinearMap.mem_ker.mp hw))

/-- On a nonempty principal open set of coefficients, all the nonzero
vectors of the given stratum are excluded by their exact constraints.
The chart may provide a rational numerator with a nonzero scalar factor. -/
public theorem f05MixedSocleConstraints_genericAvoid_of_charts {ι J : Type*}
    [Infinite K] [Fintype ι] [DecidableEq ι] [Finite J] {σ : J → Type*}
    [∀ j, Fintype (σ j)]
    (cap : F06Exponent n) (a : ι → Nat) (u : Nat) (eligible : (F06LayerIndex cap u → K) → Prop)
    (Q : ∀ j, F06LayerIndex cap u → MvPolynomial (σ j) K)
    (hcover : ∀ w : F06LayerIndex cap u → K, w ≠ 0 → eligible w →
      ∃ (j : J) (x : σ j → K) (c : K), c ≠ 0 ∧
        (∀ t, MvPolynomial.eval x (Q j t) = c * w t) ∧
        Fintype.card (σ j) < (f05MixedSocleConstraints cap a u w).rank) :
    let L := F05SocleCoefficientIndex cap u a
    let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 →
        ∀ w, w ≠ 0 → eligible w → (f05MixedSocleConstraints cap a u w).mulVec (z ∘ e.symm) ≠ 0 := by
  classical
  let L := F05SocleCoefficientIndex cap u a
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let B (j : J) := (f05MixedSocleConstraints cap a u (Q j)).submatrix (Equiv.refl _) e
  obtain ⟨P, hP, hpoint, havoid⟩ := f06FinitePolynomialKernelsAvoided B
  refine ⟨P, hP, hpoint, fun z hz w hw hpos hwzero => ?_⟩
  obtain ⟨j, x, c, hc, hQ, hsmall⟩ := hcover w hw hpos
  let R := f05MixedSocleConstraints cap a u w
  have hq : (fun t => MvPolynomial.eval x (Q j t)) = c • w := funext hQ
  have heval : (B j).map (MvPolynomial.eval x) = c • R.submatrix (Equiv.refl _) e := by
    change ((f05MixedSocleConstraints cap a u (Q j)).map (MvPolynomial.eval x)).submatrix
      (Equiv.refl _) e = _
    rw [f05MixedSocleConstraints_map, hq, f05MixedSocleConstraints_smul]
    rfl
  have hr : Fintype.card (σ j) < ((B j).map (MvPolynomial.eval x)).rank := by
    rw [heval, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc),
      Matrix.rank_submatrix]
    exact hsmall
  apply havoid z hz j x hr
  rw [heval, Matrix.smul_mulVec, Matrix.submatrix_mulVec_equiv]
  change c • (R.mulVec (z ∘ e.symm)) ∘ id = 0
  rw [hwzero]
  simp

/-- If the finite charts cover every nonzero dual vector, generic
surjectivity follows in the actual mixed degree layer. -/
public theorem f05MixedRelationMatrix_generic_surjective_of_charts {ι J : Type*}
    [Infinite K] [Fintype ι] [DecidableEq ι] [Finite J] {σ : J → Type*}
    [∀ j, Fintype (σ j)]
    (cap : F06Exponent n) (a d : ι → Nat) (u T : Nat) (hT : u + T = f06Weight cap)
    (hd : ∀ i, u + a i + d i = f06Weight cap)
    (Q : ∀ j, F06LayerIndex cap u → MvPolynomial (σ j) K)
    (hcover : ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
      ∃ (j : J) (x : σ j → K) (c : K), c ≠ 0 ∧
        (∀ t, MvPolynomial.eval x (Q j t) = c * w t) ∧
        Fintype.card (σ j) < (f05MixedSocleConstraints cap a u w).rank) :
    let L := F05SocleCoefficientIndex cap u a
    let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 →
        Function.Surjective (f05MixedRelationMatrix cap a d u T hT hd (z ∘ e.symm)).mulVec := by
  obtain ⟨P, hP, hpoint, hgood⟩ :=
    f05MixedSocleConstraints_genericAvoid_of_charts cap a u (fun _ => True) Q (fun w hw _ => hcover w hw)
  exact ⟨P, hP, hpoint, fun z hz => (f05MixedRelationMatrix_surjective_iff cap a d u T hT hd _).mpr
    (fun w hw => hgood z hz w hw trivial)⟩

/-- Actual Grassmann/projective charts for any stratum whose linear
annihilator dimension estimate is strict. This also applies to a mixed
rank condition that includes quadratic or higher source blocks. -/
public theorem f05MixedSocleConstraints_avoidLinearStrata {ι : Type*}
    [Infinite K] [Fintype ι] [DecidableEq ι]
    (cap : F06Exponent n) (a : ι → Nat) (u : Nat) (eligible : (F06LayerIndex cap u → K) → Prop)
    (hsmall : ∀ w : F06LayerIndex cap u → K, w ≠ 0 → eligible w →
      let A := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
      let s := Module.finrank K A
      s * (n - s) + (Module.finrank K (f06LinearAnnihilator cap u A) - 1) <
        (f05MixedSocleConstraints cap a u w).rank) :
    let L := F05SocleCoefficientIndex cap u a
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 → ∀ w, w ≠ 0 → eligible w →
        (f05MixedSocleConstraints cap a u w).mulVec (z ∘ f.symm) ≠ 0 := by
  classical
  let h := Fintype.card (F06LayerIndex cap u)
  let e : Fin h ≃ F06LayerIndex cap u := (Fintype.equivFin _).symm
  let J := Σ S : Finset (Fin n), Σ F : Finset (Fin h), F ×
    ((Fᶜ : Finset (Fin h)) ↪ S × F06LayerIndex cap (u + 1))
  let σ (j : J) := F06ProjectiveParameters (j.1 × (j.1ᶜ : Finset (Fin n))) j.2.2.1
  let _ (j : J) : Fintype (σ j) := by dsimp [σ]; infer_instance
  let P (j : J) : MvPolynomial (σ j) K × (Fin h → MvPolynomial (σ j) K) :=
    f06ProjectiveKernelFormula
      ((f06GrassmannAnnihilatorMatrix cap u j.1).submatrix id e) j.2.1 j.2.2.1 j.2.2.2
  apply f05MixedSocleConstraints_genericAvoid_of_charts cap a u eligible (fun j t => (P j).2 (e.symm t))
  intro w hw hel
  let A := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
  have hmem : w ∈ f06LinearAnnihilator cap u A := by
    intro t
    exact (f06FixedWLinearMatrix_mem_ker cap u w t.val).mp t.property
  let v : f06LinearAnnihilator cap u A := ⟨w, hmem⟩
  have hv : v ≠ 0 := fun he => hw (congrArg Subtype.val he)
  obtain ⟨S, F, p, r, c, y, hc, hS, hcount, hden, hcoords⟩ :=
    f06GrassmannProjectiveAnnihilator_covers cap u h A e v hv
  let j : J := ⟨S, F, p, r⟩
  let b : K := MvPolynomial.eval y (P j).1
  have hb : b ≠ 0 := hden
  refine ⟨j, y, b * c, mul_ne_zero hb hc, fun t => ?_, ?_⟩
  · have ht := congrFun hcoords (e.symm t)
    change c * w (e (e.symm t)) = MvPolynomial.eval y ((P j).2 (e.symm t)) / b at ht
    rw [e.apply_symm_apply] at ht
    calc
      _ = (c * w t) * b := ((eq_div_iff hb).mp ht).symm
      _ = _ := by ac_rfl
  · rw [show Fintype.card (σ j) = _ from hcount, hS]
    exact hsmall w hw hel

/-- The ordinary degree-one source uses each of the original variables
once provided every cap is at least one. Its rank agrees with the matrix
already used to define the linear annihilator. -/
public theorem f05DegreeOne_rank_eq_linearKernel (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) (hcap : ∀ i, 1 ≤ cap i) :
    (f06LayerProductMatrix cap 1 (u + 1) (f06LayerRepresentative cap u w)).rank =
      n - Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin) := by
  classical
  let m (i : Fin n) : F06LayerIndex cap 1 := ⟨Finsupp.single i 1, (f06MemSupport _ _ _).mpr ⟨by
    intro j
    by_cases hej : j = i
    · subst j; simpa using hcap i
    · rw [Finsupp.single_eq_of_ne hej]; exact Nat.zero_le _, f06Weight_single _ _⟩⟩
  have hinj : Function.Injective m := fun _ _ h =>
    Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val h)
  have hsurj : Function.Surjective m := by
    intro r
    have he := ((f06MemSupport cap r.val 1).mp r.property).2
    have hs : r.val.sum (fun _ k => k) = 1 := by
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
      exact he
    obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff r.val).mp hs
    exact ⟨i, Subtype.ext hi.symm⟩
  let E := Equiv.ofBijective m ⟨hinj, hsurj⟩
  have hm : (f06LayerProductMatrix cap 1 (u + 1) (f06LayerRepresentative cap u w)).submatrix
      (Equiv.refl _) E = f06FixedWLinearMatrix cap u w := by
    funext r i
    change (f06LayerRepresentative cap u w * MvPolynomial.monomial (Finsupp.single i 1) 1).coeff r.val = _
    have hx : f06LinearForm (Pi.single i (1 : K)) = MvPolynomial.monomial (Finsupp.single i 1) 1 := by
      unfold f06LinearForm
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, MvPolynomial.monomial_zero]
      · simp
    rw [← hx, mul_comm, ← f06FixedWLinearMatrix_mulVec, Matrix.mulVec_single_one]
    rfl
  have he := congrArg Matrix.rank hm
  rw [Matrix.rank_submatrix] at he
  have hr := f06LinearSocleConstraints_rank cap u w
  rw [f06LinearSocleConstraints, Matrix.rank_transpose] at hr
  exact he.trans hr

/-- The positive-linear-kernel part of quadratic mixed incidence. The
required input is precisely the margin computed against the *actual*
quadratic rank and the linear-annihilator size. The full-linear-rank
strata are deliberately not covered by this theorem. -/
public theorem f05QuadraticMixed_avoidPositiveKernel [Infinite K]
    (cap : F06Exponent n) (u m l p : Nat) (hcap : ∀ i, 1 ≤ cap i)
    (hmargin : ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
      let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
      let s := Module.finrank K U
      0 < s → s * (n - s) + (Module.finrank K (f06LinearAnnihilator cap u U) - 1) <
        m * (f06LayerProductMatrix cap 2 (u + 2) (f06LayerRepresentative cap u w)).rank + l * (n - s) + p) :
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap u a
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ P : MvPolynomial (Fin (Fintype.card L)) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
        0 < Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin) →
        (f05MixedSocleConstraints cap a u w).mulVec (z ∘ f.symm) ≠ 0 := by
  apply f05MixedSocleConstraints_avoidLinearStrata
  intro w hw hs
  rw [f05QuadraticMixedConstraints_rank cap u m l p w hw, f05DegreeOne_rank_eq_linearKernel cap u w hcap]
  exact hmargin w hw hs

end PublicationFormalization.H1053
