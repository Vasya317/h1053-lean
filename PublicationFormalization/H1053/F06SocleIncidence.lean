module

public import PublicationFormalization.H1053.F06AnnihilatorMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

private noncomputable def complementIndex (cap : F06Exponent n) {a b : Nat} (hab : a + b = f06Weight cap)
    (e : F06LayerIndex cap a) : F06LayerIndex cap b := by
  have he := (f06MemSupport cap e.val a).mp e.property
  refine ⟨cap - e.val, (f06MemSupport cap _ b).mpr ⟨tsub_le_self, ?_⟩⟩
  rw [f06WeightSub _ _ he.1, ← hab, he.2]
  omega

/-- A standard monomial has a unique partner in complementary degree
whose product is the socle monomial. This is an equivalence of the actual
monomial index sets, including when one of the degrees is zero. -/
public noncomputable def f06SocleComplement (cap : F06Exponent n) (a b : Nat)
    (hab : a + b = f06Weight cap) : F06LayerIndex cap a ≃ F06LayerIndex cap b where
  toFun := complementIndex cap hab
  invFun := complementIndex cap (by omega : b + a = f06Weight cap)
  left_inv e := Subtype.ext (tsub_tsub_cancel_of_le ((f06MemSupport cap e.val a).mp e.property).1)
  right_inv e := Subtype.ext (tsub_tsub_cancel_of_le ((f06MemSupport cap e.val b).mp e.property).1)

public theorem f06SocleComplement_val (cap : F06Exponent n) (a b : Nat)
    (hab : a + b = f06Weight cap) (e : F06LayerIndex cap a) :
    (f06SocleComplement cap a b hab e).val = cap - e.val := by
  simp [f06SocleComplement, complementIndex]

public theorem f06SocleComplement_iff (cap : F06Exponent n) {a b : Nat}
    (hab : a + b = f06Weight cap) (e : F06LayerIndex cap a) (f : F06LayerIndex cap b) :
    e.val + f.val = cap ↔ f = f06SocleComplement cap a b hab e := by
  constructor
  · intro h
    apply Subtype.ext
    rw [f06SocleComplement_val]
    calc
      f.val = (e.val + f.val) - e.val := (add_tsub_cancel_left _ _).symm
      _ = cap - e.val := congrArg (fun x => x - e.val) h
  · rintro rfl
    rw [f06SocleComplement_val, add_comm, tsub_add_cancel_of_le
      ((f06MemSupport cap e.val a).mp e.property).1]

/-- The socle coefficient of a product is exactly the dot product after
complementing one of the monomial bases. In particular this pairs all
coordinates, not only a selected support. -/
public theorem f06SoclePairing_coeff (cap : F06Exponent n) (a b : Nat)
    (hab : a + b = f06Weight cap) (v : F06LayerIndex cap a → K) (w : F06LayerIndex cap b → K) :
    (f06LayerRepresentative cap a v * f06LayerRepresentative cap b w).coeff cap =
      ∑ e, v e * w (f06SocleComplement cap a b hab e) := by
  classical
  change ((∑ e : F06LayerIndex cap a, MvPolynomial.monomial e.val (v e)) *
    (∑ f : F06LayerIndex cap b, MvPolynomial.monomial f.val (w f))).coeff cap = _
  simp_rw [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_monomial, f06SocleComplement_iff cap hab]
  apply Finset.sum_congr rfl
  intro e _
  simp

/-- Only retained coefficients of the first factor can contribute to
the socle. This also applies when that factor is not in normal form. -/
public theorem f06SoclePairing_retain (cap : F06Exponent n) (a b : Nat)
    (hab : a + b = f06Weight cap) (P : MvPolynomial (Fin n) K)
    (g : F06LayerIndex cap b → K) :
    (P * f06LayerRepresentative cap b g).coeff cap =
      ∑ e, P.coeff e.val * g (f06SocleComplement cap a b hab e) := by
  classical
  let E := f06SocleComplement cap a b hab
  rw [mul_comm P]
  change ((∑ f : F06LayerIndex cap b, MvPolynomial.monomial f.val (g f)) * P).coeff cap = _
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial_mul', ite_eq_left ((f06MemSupport cap _ b).mp
    (Subtype.property _)).1]
  apply Fintype.sum_equiv E.symm
  intro f
  rw [E.apply_symm_apply, mul_comm]
  congr 2

/-- Matrix of multiplication by a fixed w of degree u, with input the
coefficients of one linear form and output the surviving degree-u+1 layer. -/
@[expose] public noncomputable def f06FixedWLinearMatrix {R : Type*} [Semiring R]
    (cap : F06Exponent n) (u : Nat) (w : F06LayerIndex cap u → R) :
    Matrix (F06LayerIndex cap (u + 1)) (Fin n) R := by
  classical
  exact fun t j => ∑ e : F06LayerIndex cap u, if Finsupp.single j 1 + e.val = t.val then w e else 0

public theorem f06FixedWLinearMatrix_mulVec (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) (a : Fin n → K) (t : F06LayerIndex cap (u + 1)) :
    (f06FixedWLinearMatrix cap u w).mulVec a t =
      (f06LinearForm a * f06LayerRepresentative cap u w).coeff t.val := by
  classical
  rw [← f06LinearAnnihilatorMatrix_mulVec cap u (fun _ : Unit => a) w ((), t)]
  change (∑ j, (∑ e : F06LayerIndex cap u,
    if Finsupp.single j 1 + e.val = t.val then w e else 0) * a j) =
    ∑ e : F06LayerIndex cap u,
      (∑ j : Fin n, if Finsupp.single j 1 + e.val = t.val then a j else 0) * w e
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm (w _) (a _)]

/-- This is Ann(w)_1 in honest coefficient coordinates. -/
public theorem f06FixedWLinearMatrix_mem_ker (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) (a : Fin n → K) :
    a ∈ LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin ↔
      f06LinearForm a * f06LayerRepresentative cap u w ∈ f06CapIdeal cap := by
  have he (t : F06LayerIndex cap (u + 1)) :
      (f06FixedWLinearMatrix cap u w).mulVec a t =
        (f06LinearAnnihilatorMatrix cap u (fun _ : Unit => a)).mulVec w ((), t) := by
    rw [f06FixedWLinearMatrix_mulVec, f06LinearAnnihilatorMatrix_mulVec]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  let A := f06LinearAnnihilatorMatrix cap u (fun _ : Unit => a)
  constructor
  · intro h
    have hw : A.mulVec w = 0 := by
      funext t
      cases t.1
      exact (he t.2).symm.trans (congrFun h t.2)
    exact (f06LinearAnnihilatorMatrix_mem_ker cap u (fun _ : Unit => a) w).mp
      (LinearMap.mem_ker.mpr hw) ()
  · intro h
    have hw : A.mulVec w = 0 := LinearMap.mem_ker.mp
      ((f06LinearAnnihilatorMatrix_mem_ker cap u (fun _ : Unit => a) w).mpr (fun _ => h))
    funext t
    exact (he t).trans (congrFun hw ((), t))

/-- Given a fixed dual witness w, the linear generator coefficients can
be listed in the basis complementary to degree u+1. In that order, their
constraints are precisely the transpose of multiplication by w. -/
@[expose] public noncomputable def f06LinearSocleConstraints {R : Type*} [Semiring R]
    (cap : F06Exponent n) (u : Nat) (w : F06LayerIndex cap u → R) :
    Matrix (Fin n) (F06LayerIndex cap (u + 1)) R := (f06FixedWLinearMatrix cap u w)ᵀ

public theorem f06LinearSocleConstraints_rank (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) :
    (f06LinearSocleConstraints cap u w).rank =
      n - Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin) := by
  have h := (f06FixedWLinearMatrix cap u w).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [f06LinearSocleConstraints, Matrix.rank_transpose, Matrix.rank]
  omega

public theorem f06LinearSocleConstraints_apply (cap : F06Exponent n) (u b : Nat)
    (h : u + 1 + b = f06Weight cap) (w : F06LayerIndex cap u → K)
    (g : F06LayerIndex cap b → K) (j : Fin n) :
    (f06LinearSocleConstraints cap u w).mulVec
      (fun t => g (f06SocleComplement cap (u + 1) b h t)) j =
    ((f06LinearForm (Pi.single j 1) * f06LayerRepresentative cap u w) *
      f06LayerRepresentative cap b g).coeff cap := by
  classical
  rw [f06SoclePairing_retain cap (u + 1) b h]
  change (∑ t, f06FixedWLinearMatrix cap u w t j * g (f06SocleComplement cap (u + 1) b h t)) = _
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  rw [← f06FixedWLinearMatrix_mulVec, Matrix.mulVec_single_one]
  rfl

/-- A direct generator, in the basis complementary to degree u, imposes
the one socle constraint with coefficients w. -/
@[expose] public def f06DirectSocleConstraints {R : Type*} (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → R) : Matrix Unit (F06LayerIndex cap u) R := fun _ j => w j

public theorem f06DirectSocleConstraints_apply (cap : F06Exponent n) (u b : Nat)
    (h : u + b = f06Weight cap) (w : F06LayerIndex cap u → K)
    (g : F06LayerIndex cap b → K) :
    (f06DirectSocleConstraints cap u w).mulVec
      (fun t => g (f06SocleComplement cap u b h t)) () =
    (f06LayerRepresentative cap u w * f06LayerRepresentative cap b g).coeff cap :=
  (f06SoclePairing_coeff cap u b h w g).symm

public theorem f06DirectSocleConstraints_rank (cap : F06Exponent n) (u : Nat)
    (w : F06LayerIndex cap u → K) (hw : w ≠ 0) : (f06DirectSocleConstraints cap u w).rank = 1 := by
  classical
  have hex : ∃ j, w j ≠ 0 := by
    by_contra h
    apply hw
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  have hs : Function.Surjective (f06DirectSocleConstraints cap u w).mulVecLin := by
    intro a
    refine ⟨Pi.single j (a () / w j), ?_⟩
    funext i
    cases i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single]
    change w j * (a () / w j) = a ()
    rw [mul_comm, div_mul_cancel₀ _ hj]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_unit]

/-- Each generator block uses its own coefficients. Pairing against one w
gives a block diagonal map with m linear blocks and p direct blocks. -/
@[expose] public noncomputable def f06SocleConstraints (cap : F06Exponent n) (u m p : Nat)
    (w : F06LayerIndex cap u → K) :
    ((Fin m → F06LayerIndex cap (u + 1) → K) × (Fin p → F06LayerIndex cap u → K)) →ₗ[K]
      ((Fin m → Fin n → K) × (Fin p → Unit → K)) :=
  ((f06LinearSocleConstraints cap u w).mulVecLin.compLeft (Fin m)).prodMap
    ((f06DirectSocleConstraints cap u w).mulVecLin.compLeft (Fin p))

/-- The codimension for fixed w is exactly m(n-s)+p; in particular the
proof does not assume that repeated blocks are independent without first
placing them in distinct coefficient spaces. -/
public theorem f06SocleConstraints_rank (cap : F06Exponent n) (u m p : Nat)
    (w : F06LayerIndex cap u → K) (hw : w ≠ 0) :
    Module.finrank K (LinearMap.range (f06SocleConstraints cap u m p w)) =
      m * (n - Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin)) + p := by
  classical
  let f := (f06LinearSocleConstraints cap u w).mulVecLin
  let g := (f06DirectSocleConstraints cap u w).mulVecLin
  let C := (f.rangeRestrict.compLeft (Fin m)).prodMap (g.rangeRestrict.compLeft (Fin p))
  let L := (f.range.subtype.compLeft (Fin m)).prodMap (g.range.subtype.compLeft (Fin p))
  have hf := LinearMap.range_eq_top.mp f.range_rangeRestrict
  have hg := LinearMap.range_eq_top.mp g.range_rangeRestrict
  have hC : Function.Surjective C := by
    intro a
    choose b hb using fun i : Fin m => hf (a.1 i)
    choose d hd using fun i : Fin p => hg (a.2 i)
    exact ⟨(b, d), Prod.ext (funext hb) (funext hd)⟩
  have hL : Function.Injective L := by
    intro a b h
    apply Prod.ext
    · funext i
      apply Subtype.ext
      exact congrFun (congrArg Prod.fst h) i
    · funext i
      apply Subtype.ext
      exact congrFun (congrArg Prod.snd h) i
  rw [show f06SocleConstraints cap u m p w = L.comp C from rfl, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr hC, Submodule.map_top, LinearMap.finrank_range_of_inj hL,
    Module.finrank_prod]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change m * (f06LinearSocleConstraints cap u w).rank + p * (f06DirectSocleConstraints cap u w).rank = _
  rw [f06LinearSocleConstraints_rank, f06DirectSocleConstraints_rank cap u w hw, mul_one]

/-- The upper-early layer's genuine relation matrix. Rows are reindexed
by their complementary degree-u monomial; the columns are the individual
linear monomial multiples and direct generators of the manuscript. -/
@[expose] public noncomputable def f06TopLinearRelationMatrix (cap : F06Exponent n)
    (u b d m p : Nat) (hb : u + b = f06Weight cap)
    (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K) :
    Matrix (F06LayerIndex cap u) ((Fin m × Fin n) ⊕ Fin p) K :=
  fun t j => (j.elim
    (fun ij => f06LinearForm (Pi.single ij.2 1) * f06LayerRepresentative cap d (g ij.1))
    (fun i => f06LayerRepresentative cap b (a i))).coeff (f06SocleComplement cap u b hb t).val

private theorem f06SoclePairing_reverse (cap : F06Exponent n) (u b : Nat)
    (hb : u + b = f06Weight cap) (P : MvPolynomial (Fin n) K)
    (w : F06LayerIndex cap u → K) :
    ∑ t, P.coeff (f06SocleComplement cap u b hb t).val * w t =
      (P * f06LayerRepresentative cap u w).coeff cap := by
  classical
  have h' : b + u = f06Weight cap := by omega
  rw [f06SoclePairing_retain cap b u h']
  apply Fintype.sum_equiv (f06SocleComplement cap u b hb)
  intro t
  congr 1
  exact congrArg w ((f06SocleComplement cap u b hb).symm_apply_apply t).symm

/-- The actual relation columns are annihilated by w exactly when its
block-diagonal coefficient conditions vanish. -/
public theorem f06TopLinearRelationMatrix_annihilates_iff (cap : F06Exponent n)
    (u b d m p : Nat) (hb : u + b = f06Weight cap) (hd : u + 1 + d = f06Weight cap)
    (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K)
    (w : F06LayerIndex cap u → K) :
    (f06TopLinearRelationMatrix cap u b d m p hb g a)ᵀ.mulVec w = 0 ↔
    f06SocleConstraints cap u m p w
      (fun i t => g i (f06SocleComplement cap (u + 1) d hd t),
        fun i t => a i (f06SocleComplement cap u b hb t)) = 0 := by
  classical
  let M := f06TopLinearRelationMatrix cap u b d m p hb g a
  let C := f06SocleConstraints cap u m p w
      (fun i t => g i (f06SocleComplement cap (u + 1) d hd t),
        fun i t => a i (f06SocleComplement cap u b hb t))
  have hl (i : Fin m) (j : Fin n) : Mᵀ.mulVec w (Sum.inl (i, j)) = C.1 i j := by
    change (∑ t, (f06LinearForm (Pi.single j 1) * f06LayerRepresentative cap d (g i)).coeff
      (f06SocleComplement cap u b hb t).val * w t) =
      (f06LinearSocleConstraints cap u w).mulVec
        (fun t => g i (f06SocleComplement cap (u + 1) d hd t)) j
    rw [f06SoclePairing_reverse, f06LinearSocleConstraints_apply cap u d hd]
    congr 1
    ac_rfl
  have hr (i : Fin p) : Mᵀ.mulVec w (Sum.inr i) = C.2 i () := by
    change (∑ t, (f06LayerRepresentative cap b (a i)).coeff
      (f06SocleComplement cap u b hb t).val * w t) =
      (f06DirectSocleConstraints cap u w).mulVec
        (fun t => a i (f06SocleComplement cap u b hb t)) ()
    rw [f06SoclePairing_reverse, f06DirectSocleConstraints_apply cap u b hb, mul_comm]
  change Mᵀ.mulVec w = 0 ↔ C = 0
  constructor
  · intro h
    apply Prod.ext
    · funext i j
      exact (hl i j).symm.trans (congrFun h (Sum.inl (i, j)))
    · funext i j
      cases j
      exact (hr i).symm.trans (congrFun h (Sum.inr i))
  · intro h
    funext j
    cases j with
    | inl ij => exact (hl ij.1 ij.2).trans (congrArg (fun x => x.1 ij.1 ij.2) h)
    | inr i => exact (hr i).trans (congrArg (fun x => x.2 i ()) h)

/-- Surjectivity of the manuscript's degree-layer map is equivalent to
the absence of any nonzero solution to the dual coefficient constraints. -/
public theorem f06TopLinearRelationMatrix_surjective_iff (cap : F06Exponent n)
    (u b d m p : Nat) (hb : u + b = f06Weight cap) (hd : u + 1 + d = f06Weight cap)
    (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K) :
    Function.Surjective (f06TopLinearRelationMatrix cap u b d m p hb g a).mulVec ↔
      ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
        f06SocleConstraints cap u m p w
          (fun i t => g i (f06SocleComplement cap (u + 1) d hd t),
            fun i t => a i (f06SocleComplement cap u b hb t)) ≠ 0 := by
  let M := f06TopLinearRelationMatrix cap u b d m p hb g a
  have h := (Mᵀ.mulVecLin).finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card] at h
  change Function.Surjective M.mulVec ↔ _
  rw [Matrix.mulVec_surjective_iff_rank_eq_card]
  have hr : M.rank = Fintype.card (F06LayerIndex cap u) ↔
      Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
  rw [hr, Submodule.finrank_eq_zero]
  constructor
  · intro hk w hw hzero
    have hmem : w ∈ LinearMap.ker Mᵀ.mulVecLin := LinearMap.mem_ker.mpr
      ((f06TopLinearRelationMatrix_annihilates_iff cap u b d m p hb hd g a w).mpr hzero)
    rw [hk, Submodule.mem_bot] at hmem
    exact hw hmem
  · intro hz
    apply le_antisymm _ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hn
    exact hz w hn ((f06TopLinearRelationMatrix_annihilates_iff cap u b d m p hb hd g a w).mp
      (LinearMap.mem_ker.mp hw))

end PublicationFormalization.H1053
