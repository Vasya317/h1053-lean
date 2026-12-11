module

public import PublicationFormalization.H1053.F06ArchiveIndexing
public import PublicationFormalization.H1053.F06CapGradedTransfer

open scoped BigOperators Matrix DirectSum

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K]

public noncomputable def f06ArchiveAssemblyDomain (K : Type*) [Field K] (caps counts : List Nat) :
    (F06ArchiveColIndex caps counts → K) ≃ₗ[K]
      (⨁ j : F02Blocks counts, f06CapLayer K (exponentOfList caps.length caps) (f02SourceDegree counts j)) := by
  classical
  let cap := exponentOfList caps.length caps
  let C := f06ArchiveF02ColumnOrder caps counts
  exact (LinearEquiv.funCongrLeft K K C.symm).trans <|
    (LinearEquiv.piCurry K (fun (_ : F02Blocks counts) _ => K)).trans <|
    (LinearEquiv.piCongrRight fun j => f06CapLayerEquiv K cap (f02SourceDegree counts j)).trans <|
      (DirectSum.linearEquivFunOnFintype K (F02Blocks counts)
        (fun j => f06CapLayer K cap (f02SourceDegree counts j))).symm

private theorem archiveDomain_single (caps counts : List Nat) [DecidableEq (F06F02Column caps counts)]
    (i : F06ArchiveColIndex caps counts) :
    let j := f06ArchiveF02ColumnOrder caps counts i
    let cap := exponentOfList caps.length caps
    f06ArchiveAssemblyDomain K caps counts (Pi.single i 1) =
      DirectSum.lof K (F02Blocks counts) (fun t => f06CapLayer K cap (f02SourceDegree counts t))
        j.1 (f06CapLayerEquiv K cap (f02SourceDegree counts j.1) (Pi.single j.2 1)) := by
  classical
  let C := f06ArchiveF02ColumnOrder caps counts
  let j := C i
  let cap := exponentOfList caps.length caps
  let L (t : F02Blocks counts) : Type _ := ↥(f06CapLayer K cap (f02SourceDegree counts t))
  let S := DirectSum.linearEquivFunOnFintype K (F02Blocks counts) L
  let v : F06ArchiveColIndex caps counts → K := Pi.single i 1
  let E (t : F02Blocks counts) := f06CapLayerEquiv K cap (f02SourceDegree counts t)
  change f06ArchiveAssemblyDomain K caps counts v = DirectSum.lof K _ L j.1 (E j.1 (Pi.single j.2 1))
  apply S.injective
  rw [DirectSum.linearEquivFunOnFintype_lof]
  change S (S.symm (fun t => E t (fun q => v (C.symm ⟨t, q⟩)))) = _
  rw [S.apply_symm_apply]
  funext t
  by_cases ht : t = j.1
  · subst t
    rw [Pi.single_eq_same]
    congr 1
    funext q
    by_cases hq : q = j.2
    · subst q
      change v (C.symm (C i)) = _
      rw [C.symm_apply_apply]
      simp [v]
    · have hs : C.symm ⟨j.1, q⟩ ≠ i := by
        intro h
        have hh := congrArg C h
        rw [C.apply_symm_apply] at hh
        exact hq (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)
      simp only [v, Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hq]
  · rw [Pi.single_eq_of_ne ht, ← map_zero (E t)]
    congr 1
    funext q
    have hs : C.symm ⟨t, q⟩ ≠ i := by
      intro h
      have hh := congrArg C h
      rw [C.apply_symm_apply] at hh
      exact ht (congrArg Sigma.fst hh)
    simp [v, Pi.single_eq_of_ne hs]

public noncomputable def f06ArchiveAssemblyTarget (K : Type*) [Field K] (caps : List Nat) (u : Nat)
    (hu : u ≤ caps.sum) : (F06ArchiveRowIndex caps u → K) ≃ₗ[K]
      f06CapLayer K (exponentOfList caps.length caps) (caps.sum - u) :=
  (LinearEquiv.funCongrLeft K K
    (Equiv.ofBijective (f06TargetPosition caps u hu) (f06TargetPosition_bijective caps u hu)).symm).trans
    (f06CapLayerEquiv K (exponentOfList caps.length caps) (caps.sum - u))

public noncomputable def f06ArchiveF02Coefficient (K : Type*) [Field K] (caps counts : List Nat) (u seed : Nat)
    (j : F02Blocks counts) : f06CapLayer K (exponentOfList caps.length caps) (caps.sum - u - f02SourceDegree counts j) := by
  let a := f06ArchiveFormOrder counts j
  let P := f06ArchiveGenerator K caps counts u seed a
  have hp := f06ArchiveGenerator_homogeneous K caps counts u seed a
  change P.IsHomogeneous (caps.sum - u - a.1.val) at hp
  rw [show a.1.val = f02SourceDegree counts j from f06ArchiveFormOrder_degree counts j] at hp
  exact ⟨Ideal.Quotient.mk (f06CapIdeal _) P, (f06CapLayer_mem _ _ _).mpr ⟨P, hp, rfl⟩⟩

public theorem f06ArchiveF02Coefficient_val (caps counts : List Nat) (u seed : Nat) (j : F02Blocks counts) :
    (f06ArchiveF02Coefficient K caps counts u seed j).val = Ideal.Quotient.mk (f06CapIdeal _)
      (f06ArchiveGenerator K caps counts u seed (f06ArchiveFormOrder counts j)) := by
  unfold f06ArchiveF02Coefficient
  rfl

/-- Exact entry-by-entry conjugacy. The F06 archive matrix and the F02
direct-sum map have the same domain, target, and action after reindexing. -/
public theorem f06ArchiveAssembly_eq_matrix (caps counts : List Nat) (u seed : Nat) (hu : u ≤ caps.sum)
    (hbound : ∀ j, f02SourceDegree counts j ≤ caps.sum - u) :
    (F06CapArchiveAssembly K caps counts u hbound (f06ArchiveF02Coefficient K caps counts u seed)).comp
      (f06ArchiveAssemblyDomain K caps counts).toLinearMap =
    (f06ArchiveAssemblyTarget K caps u hu).toLinearMap.comp
      (((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).mulVecLin) := by
  classical
  let cap := exponentOfList caps.length caps
  let T := caps.sum - u
  let A := f06CapLayer K cap
  let g := f06ArchiveF02Coefficient K caps counts u seed
  let R := f06ArchiveAssemblyTarget K caps u hu
  let E := Equiv.ofBijective (f06TargetPosition caps u hu) (f06TargetPosition_bijective caps u hu)
  let M := (f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)
  apply (Pi.basisFun K (F06ArchiveColIndex caps counts)).ext
  intro i
  simp only [Pi.basisFun_apply, LinearMap.comp_apply]
  change (F06CapArchiveAssembly K caps counts u hbound g) (f06ArchiveAssemblyDomain K caps counts (Pi.single i 1)) =
    R (M.mulVecLin (Pi.single i 1))
  rw [archiveDomain_single, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  let j := f06ArchiveF02ColumnOrder caps counts i
  let F := f06CapLayerEquiv K cap T
  let P := f06ArchiveGenerator K caps counts u seed (f06ArchiveFormOrder counts j.1)
  have hp := f06ArchiveGenerator_homogeneous K caps counts u seed (f06ArchiveFormOrder counts j.1)
  rw [f06ArchiveFormOrder_degree] at hp
  have hg : g j.1 = ⟨Ideal.Quotient.mk (f06CapIdeal cap) P,
      (f06CapLayer_mem cap (T - f02SourceDegree counts j.1) _).mpr ⟨P, hp, rfl⟩⟩ :=
    Subtype.ext (f06ArchiveF02Coefficient_val caps counts u seed j.1)
  change (f02ArchivedAssembly A (f06CapLayer_mul K cap) T counts hbound g)
    (DirectSum.lof K _ _ j.1 (f06CapLayerEquiv K cap _ (Pi.single j.2 1))) = R (M.col i)
  rw [f02ArchivedAssembly, DirectSum.toModule_lof, hg,
    f06CapGradedMul_coordinates cap _ T (hbound j.1) P hp, Matrix.mulVec_single_one]
  change F ((f06LayerProductMatrix cap (f02SourceDegree counts j.1) T P).col j.2) =
    F (fun t => M (E.symm t) i)
  congr 1
  funext t
  have hE : f06TargetPosition caps u hu (E.symm t) = t := E.apply_symm_apply t
  obtain ⟨hdeg, hblock, hq⟩ := f06ArchiveF02ColumnOrder_coordinates caps counts i
  change (P * MvPolynomial.monomial j.2.val 1).coeff t.val =
    (Int.castRingHom K) (f06ArchiveIntegralMatrix caps counts u seed (E.symm t) i)
  rw [f06ArchiveIntegralMatrix_entry, ← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial,
    (Int.castRingHom K).map_one]
  have ht := (f06TargetPosition_val caps u hu (E.symm t)).symm.trans
    (congrArg Subtype.val hE)
  rw [ht]
  change (f06ArchiveFormOrder counts j.1).1.val = (columnAt caps counts i).1 at hdeg
  change (f06ArchiveFormOrder counts j.1).2.val = (columnAt caps counts i).2.1 at hblock
  change j.2.val = exponentOfList caps.length (columnAt caps counts i).2.2 at hq
  simp only [P, f06ArchiveGenerator, hq, hblock, hdeg]

/-- Full row and full column rank of the actual archived matrix are
exactly the two initial-witness predicates used by F02. -/
public theorem f06ArchiveAssembly_rank_iff (caps counts : List Nat) (u seed : Nat) (hu : u ≤ caps.sum)
    (hbound : ∀ j, f02SourceDegree counts j ≤ caps.sum - u) :
    let S := F06CapArchiveAssembly K caps counts u hbound (f06ArchiveF02Coefficient K caps counts u seed)
    let M := (f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)
    (Function.Surjective S ↔ M.rank = Fintype.card (F06ArchiveRowIndex caps u)) ∧
      (Function.Injective S ↔ M.rank = Fintype.card (F06ArchiveColIndex caps counts)) := by
  let S := F06CapArchiveAssembly K caps counts u hbound (f06ArchiveF02Coefficient K caps counts u seed)
  let M := (f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)
  let D := f06ArchiveAssemblyDomain K caps counts
  let R := f06ArchiveAssemblyTarget K caps u hu
  have h (x : F06ArchiveColIndex caps counts → K) : S (D x) = R (M.mulVecLin x) := by
    have he := f06ArchiveAssembly_eq_matrix (K := K) caps counts u seed hu hbound
    exact DFunLike.congr_fun he x
  have hs : Function.Surjective S ↔ Function.Surjective M.mulVec := by
    constructor
    · intro H y
      obtain ⟨w, hw⟩ := H (R y)
      obtain ⟨x, rfl⟩ := D.surjective w
      exact ⟨x, R.injective ((h x).symm.trans hw)⟩
    · intro H w
      obtain ⟨y, rfl⟩ := R.surjective w
      obtain ⟨x, hx⟩ := H y
      exact ⟨D x, (h x).trans (congrArg R hx)⟩
  have hi : Function.Injective S ↔ Function.Injective M.mulVecLin := by
    constructor
    · intro H x y he
      apply D.injective
      apply H
      exact (h x).trans ((congrArg R he).trans (h y).symm)
    · intro H w z he
      obtain ⟨x, rfl⟩ := D.surjective w
      obtain ⟨y, rfl⟩ := D.surjective z
      exact congrArg D (H (R.injective ((h x).symm.trans (he.trans (h y)))))
  change (Function.Surjective S ↔ M.rank = Fintype.card (F06ArchiveRowIndex caps u)) ∧
      (Function.Injective S ↔ M.rank = Fintype.card (F06ArchiveColIndex caps counts))
  refine ⟨hs.trans Matrix.mulVec_surjective_iff_rank_eq_card, ?_⟩
  have hn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hn
  rw [hi, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- A full-row-rank F06 minor now starts the archived F02 cover direction
without an independently assumed surjective assembled map. -/
public theorem f06ArchiveFullRowRank_transfer [CharZero K] (caps witness target : List Nat) (u H D C seed : Nat)
    (hu : u ≤ caps.sum) (he : f02CheckEdge caps u H D C witness target true = true)
    (hr : ((f06ArchiveIntegralMatrix caps witness u seed).map (Int.castRingHom K)).rank =
      Fintype.card (F06ArchiveRowIndex caps u)) :
    ∃ t : ∀ j : F02Blocks target, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree target j),
      Function.Surjective (F06CapArchiveAssembly K caps target u
        (f02CheckEdge_degree_bounds caps u H D C witness target true he).2 t) := by
  let hd := (f02CheckEdge_degree_bounds caps u H D C witness target true he).1
  exact f06CapArchiveCover caps witness target u H D C he (f06ArchiveF02Coefficient K caps witness u seed)
    ((f06ArchiveAssembly_rank_iff (K := K) caps witness u seed hu hd).1.mpr hr)

public theorem f06ArchiveFullColRank_transfer [CharZero K] (caps witness target : List Nat) (u H D C seed : Nat)
    (hu : u ≤ caps.sum) (he : f02CheckEdge caps u H D C witness target false = true)
    (hr : ((f06ArchiveIntegralMatrix caps witness u seed).map (Int.castRingHom K)).rank =
      Fintype.card (F06ArchiveColIndex caps witness)) :
    ∃ t : ∀ j : F02Blocks target, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree target j),
      Function.Injective (F06CapArchiveAssembly K caps target u
        (f02CheckEdge_degree_bounds caps u H D C witness target false he).2 t) := by
  let hd := (f02CheckEdge_degree_bounds caps u H D C witness target false he).1
  exact f06CapArchiveInjection caps witness target u H D C he (f06ArchiveF02Coefficient K caps witness u seed)
    ((f06ArchiveAssembly_rank_iff (K := K) caps witness u seed hu hd).2.mpr hr)

private noncomputable def archivePolynomialMatrix (caps counts : List Nat) (u : Nat)
    (g : F02Blocks counts → MvPolynomial (Fin caps.length) K) :
    Matrix (F06LayerIndex (exponentOfList caps.length caps) (caps.sum - u))
      (F06ArchiveColIndex caps counts) K :=
  fun e j => let a := f06ArchiveF02ColumnOrder caps counts j
             (g a.1 * MvPolynomial.monomial a.2.val 1).coeff e.val

private noncomputable def polynomialAssemblyCoefficient (caps counts : List Nat) (u : Nat)
    (g : F02Blocks counts → MvPolynomial (Fin caps.length) K)
    (hg : ∀ i, (g i).IsHomogeneous (caps.sum - u - f02SourceDegree counts i)) (i : F02Blocks counts) :
    f06CapLayer K (exponentOfList caps.length caps) (caps.sum - u - f02SourceDegree counts i) :=
  ⟨Ideal.Quotient.mk (f06CapIdeal _) (g i), (f06CapLayer_mem _ _ _).mpr ⟨g i, hg i, rfl⟩⟩

private theorem polynomialAssembly_eq_matrix (caps counts : List Nat) (u : Nat)
    (hd : ∀ i, f02SourceDegree counts i ≤ caps.sum - u)
    (g : F02Blocks counts → MvPolynomial (Fin caps.length) K)
    (hg : ∀ i, (g i).IsHomogeneous (caps.sum - u - f02SourceDegree counts i)) :
    (F06CapArchiveAssembly K caps counts u hd (polynomialAssemblyCoefficient caps counts u g hg)).comp
      (f06ArchiveAssemblyDomain K caps counts).toLinearMap =
    (f06CapLayerEquiv K (exponentOfList caps.length caps) (caps.sum - u)).toLinearMap.comp
      (archivePolynomialMatrix caps counts u g).mulVecLin := by
  classical
  apply (Pi.basisFun K (F06ArchiveColIndex caps counts)).ext
  intro j
  simp only [Pi.basisFun_apply, LinearMap.comp_apply]
  change (F06CapArchiveAssembly K caps counts u hd (polynomialAssemblyCoefficient caps counts u g hg))
    (f06ArchiveAssemblyDomain K caps counts (Pi.single j 1)) =
    (f06CapLayerEquiv K (exponentOfList caps.length caps) (caps.sum - u))
      ((archivePolynomialMatrix caps counts u g).mulVecLin (Pi.single j 1))
  rw [archiveDomain_single, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  let cap := exponentOfList caps.length caps
  let T := caps.sum - u
  let a := f06ArchiveF02ColumnOrder caps counts j
  change (f02ArchivedAssembly (f06CapLayer K cap) (f06CapLayer_mul K cap) T counts hd
    (polynomialAssemblyCoefficient caps counts u g hg)) (DirectSum.lof K _ _ a.1
      (f06CapLayerEquiv K cap (f02SourceDegree counts a.1) (Pi.single a.2 1))) = _
  rw [f02ArchivedAssembly, DirectSum.toModule_lof]
  change f02GradedMul (f06CapLayer K cap) (f06CapLayer_mul K cap) (f02SourceDegree counts a.1) T (hd a.1)
    ⟨Ideal.Quotient.mk (f06CapIdeal cap) (g a.1), _⟩
      (f06CapLayerEquiv K cap (f02SourceDegree counts a.1) (Pi.single a.2 1)) = _
  rw [f06CapGradedMul_coordinates cap _ T (hd a.1) (g a.1) (hg a.1), Matrix.mulVec_single_one]
  rfl

private theorem polynomialMatrix_rank_eq_relations (caps counts : List Nat) (u : Nat)
    (hd : ∀ i, f02SourceDegree counts i ≤ caps.sum - u)
    (g : F02Blocks counts → MvPolynomial (Fin caps.length) K) :
    (archivePolynomialMatrix caps counts u g).rank =
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) (caps.sum - u) g
        (fun i => caps.sum - u - f02SourceDegree counts i)) := by
  let cap := exponentOfList caps.length caps
  let T := caps.sum - u
  let E := f06ArchiveF02ColumnOrder caps counts
  let C := archivePolynomialMatrix caps counts u g
  suffices hm : Submodule.span K (Set.range C.col) = f06LayerRelations cap T g
      (fun i => T - f02SourceDegree counts i) by
    change C.rank = _
    rw [Matrix.rank_eq_finrank_span_cols, hm]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨j, rfl⟩
    let a := E j
    have ha : T - (T - f02SourceDegree counts a.1) = f02SourceDegree counts a.1 := Nat.sub_sub_self (hd a.1)
    apply Submodule.subset_span
    refine ⟨a.1, a.2.val, by rw [ha]; exact a.2.property, ?_⟩
    funext e
    rw [f06LayerProjection_apply, mul_comm]
    rfl
  · rintro _ ⟨i, q, hq, rfl⟩
    have ha : T - (T - f02SourceDegree counts i) = f02SourceDegree counts i := Nat.sub_sub_self (hd i)
    rw [ha] at hq
    let a : F06F02Column caps counts := ⟨i, ⟨q, hq⟩⟩
    apply Submodule.subset_span
    refine ⟨E.symm a, ?_⟩
    funext e
    change (g (E (E.symm a)).1 * MvPolynomial.monomial (E (E.symm a)).2.val 1).coeff e.val = _
    rw [E.apply_symm_apply, f06LayerProjection_apply, mul_comm]

/-- A transported F02 family yields an ordinary polynomial family in the
same cap quotient. Its relation rank is full in precisely the available
direction, without requiring the transported coefficients to keep the seed. -/
public theorem f06Assembly_polynomialRank (caps counts : List Nat) (u : Nat)
    (hd : ∀ i, f02SourceDegree counts i ≤ caps.sum - u)
    (v : ∀ i : F02Blocks counts, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree counts i)) :
    ∃ g : F02Blocks counts → MvPolynomial (Fin caps.length) K,
      (∀ i, (g i).IsHomogeneous (caps.sum - u - f02SourceDegree counts i)) ∧
      let R := f06LayerRelations (exponentOfList caps.length caps) (caps.sum - u) g
        (fun i => caps.sum - u - f02SourceDegree counts i)
      (Function.Surjective (F06CapArchiveAssembly K caps counts u hd v) →
        Module.finrank K R = f06PowerCount caps (caps.sum - u)) ∧
      (Function.Injective (F06CapArchiveAssembly K caps counts u hd v) →
        Module.finrank K R = (f06Columns caps counts).length) := by
  classical
  let cap := exponentOfList caps.length caps
  let T := caps.sum - u
  choose g hg hq using fun i => (f06CapLayer_mem cap (T - f02SourceDegree counts i) (v i).val).mp (v i).property
  have heq : polynomialAssemblyCoefficient caps counts u g hg = v := by
    funext i
    exact Subtype.ext (hq i)
  let M := archivePolynomialMatrix caps counts u g
  let D := f06ArchiveAssemblyDomain K caps counts
  let E := f06CapLayerEquiv K cap T
  let S := F06CapArchiveAssembly K caps counts u hd v
  have hv (x : F06ArchiveColIndex caps counts → K) : S (D x) = E (M.mulVec x) := by
    have he := polynomialAssembly_eq_matrix caps counts u hd g hg
    rw [heq] at he
    exact DFunLike.congr_fun he x
  refine ⟨g, hg, ?_, ?_⟩
  · intro hs
    have hm : Function.Surjective M.mulVec := by
      intro y
      obtain ⟨w, hw⟩ := hs (E y)
      obtain ⟨x, rfl⟩ := D.surjective w
      exact ⟨x, E.injective ((hv x).symm.trans hw)⟩
    rw [← polynomialMatrix_rank_eq_relations caps counts u hd g,
      Matrix.mulVec_surjective_iff_rank_eq_card.mp hm, f06BaselineLayer_card]
  · intro hi
    have hinj : Function.Injective M.mulVecLin := by
      intro x y hc
      apply D.injective
      apply hi
      exact (hv x).trans ((congrArg E hc).trans (hv y).symm)
    rw [← polynomialMatrix_rank_eq_relations caps counts u hd g, Matrix.rank,
      LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end PublicationFormalization.H1053
