module

public import PublicationFormalization.H1053.F05RankEnvelopeIncidence
public import PublicationFormalization.H1053.F06KernelPivotMinor
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Basis

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix

section Minors

variable {K ρ τ : Type*} [Field K] [Fintype ρ] [Fintype τ]

/-- A nonzero minor has size equal to the actual rank, also when the
row and column coordinate types are not `Fin`. -/
public theorem f05Rank_has_maximalMinor (A : Matrix ρ τ K) :
    ∃ (rows : Fin A.rank → ρ) (cols : Fin A.rank → τ), (A.submatrix rows cols).det ≠ 0 := by
  classical
  let e := Fintype.equivFin τ
  let B := A.submatrix (Equiv.refl ρ) e.symm
  have hr : B.rank = A.rank := Matrix.rank_submatrix A (Equiv.refl ρ) e.symm
  let F := f06LinearPivotSet (LinearMap.ker B.mulVecLin)
  let S := (Fᶜ : Finset (Fin (Fintype.card τ)))
  obtain ⟨rows,hdet⟩ := f06KernelPivotMinorFintype B
  have hcard : Fintype.card S = A.rank := by
    have h := B.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr] at h
    rw [Fintype.card_coe, show S.card = _ from Finset.card_compl F, Fintype.card_fin]
    rw [f06LinearPivotSet_card]
    omega
  let f : Fin A.rank ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨rows ∘ f, e.symm ∘ Subtype.val ∘ f,?_⟩
  change (((B.submatrix rows Subtype.val).submatrix f f).det ≠ 0)
  rw [Matrix.det_submatrix_equiv_self]
  exact hdet

/-- Exact equations for a rank sublevel. Using all sizes above the
threshold avoids assumptions about rectangular or empty dimensions. -/
public theorem f05Rank_le_iff_largerMinors_zero (A : Matrix ρ τ K) (t : Nat) :
    A.rank ≤ t ↔ ∀ (q : Nat) (rows : Fin q → ρ) (cols : Fin q → τ),
      t < q → (A.submatrix rows cols).det = 0 := by
  constructor
  · intro h q rows cols ht
    by_contra hn
    have hl := Matrix.rank_submatrix_le A rows cols
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hl
    omega
  · intro h
    by_contra! ht
    obtain ⟨rows,cols,hn⟩ := f05Rank_has_maximalMinor A
    exact hn (h _ rows cols ht)

end Minors

section PolynomialEquations

variable {K ρ ι τ : Type*} [Field K] [Fintype ρ] [Fintype ι] [Fintype τ]

/-- Polynomial matrix representing the same bilinear contraction as
the full-fiber argument in §359. -/
@[expose] public noncomputable def f05PolynomialEnvelopeMatrix
    (a : ρ → ι → τ → K) : Matrix ρ τ (MvPolynomial ι K) :=
  fun s j => ∑ i, MvPolynomial.C (a s i j) * MvPolynomial.X i

omit [Fintype ρ] [Fintype τ] in
private theorem polynomialEnvelopeMatrix_homogeneous (a : ρ → ι → τ → K) (s : ρ) (j : τ) :
    (f05PolynomialEnvelopeMatrix a s j).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i)

omit [Fintype ρ] [Fintype τ] in
public theorem f05PolynomialEnvelopeMatrix_aeval {L : Type*} [Field L] [Algebra K L]
    (a : ρ → ι → τ → K) (x : ι → L) :
    (f05PolynomialEnvelopeMatrix a).map (MvPolynomial.aeval x) = f05EnvelopeMatrix a x := by
  ext s j
  simp only [Matrix.map_apply, f05PolynomialEnvelopeMatrix, f05EnvelopeMatrix, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X]

omit [Fintype ρ] [Fintype τ] in
/-- The degree of every minor is its size, in the sense of
homogeneity, which includes a minor that vanishes identically. -/
public theorem f05PolynomialEnvelopeMinor_homogeneous (a : ρ → ι → τ → K)
    {q : Nat} (rows : Fin q → ρ) (cols : Fin q → τ) :
    ((f05PolynomialEnvelopeMatrix a).submatrix rows cols).det.IsHomogeneous q := by
  classical
  let M := (f05PolynomialEnvelopeMatrix a).submatrix rows cols
  change M.det.IsHomogeneous q
  rw [Matrix.det_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro p _
  have hprod : (∏ i, M (p i) i).IsHomogeneous q := by
    have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin q))
      (fun i => M (p i) i) (fun _ => 1)
      (fun i _ => polynomialEnvelopeMatrix_homogeneous a (rows (p i)) (cols i))
    simpa using h
  simp only [Units.smul_def]
  rw [← MvPolynomial.mem_homogeneousSubmodule] at hprod ⊢
  exact zsmul_mem hprod _

/-- All minors strictly above the threshold, as homogeneous equations
on the given coordinate space. -/
@[expose] public noncomputable def f05RankLocusIdeal
    (a : ρ → ι → τ → K) (t : Nat) : Ideal (MvPolynomial ι K) :=
  Ideal.span {p | ∃ (q : Nat) (_ : t < q) (rows : Fin q → ρ) (cols : Fin q → τ),
    p = ((f05PolynomialEnvelopeMatrix a).submatrix rows cols).det}

public theorem f05RankLocusIdeal_zeroLocus {L : Type*} [Field L] [Algebra K L]
    (a : ρ → ι → τ → K) (t : Nat) (x : ι → L) :
    x ∈ MvPolynomial.zeroLocus L (f05RankLocusIdeal a t) ↔ (f05EnvelopeMatrix a x).rank ≤ t := by
  classical
  rw [f05Rank_le_iff_largerMinors_zero]
  have he (q : Nat) (rows : Fin q → ρ) (cols : Fin q → τ) :
      MvPolynomial.aeval x ((f05PolynomialEnvelopeMatrix a).submatrix rows cols).det =
        ((f05EnvelopeMatrix a x).submatrix rows cols).det := by
    rw [show MvPolynomial.aeval x _ = (MvPolynomial.aeval x).toRingHom _ from rfl,
      RingHom.map_det]
    exact congrArg (fun M : Matrix ρ τ L => (M.submatrix rows cols).det)
      (f05PolynomialEnvelopeMatrix_aeval a x)
  constructor
  · intro hz q rows cols hq
    rw [← he]
    exact hz _ (Ideal.subset_span ⟨q,hq,rows,cols,rfl⟩)
  · intro h
    apply MvPolynomial.mem_zeroLocus_iff.mpr
    have hk : f05RankLocusIdeal a t ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨q,hq,rows,cols,rfl⟩
      change MvPolynomial.aeval x _ = 0
      exact (he q rows cols).trans (h q rows cols hq)
    exact fun p hp => hk hp

/-- On a probe where every nonzero point has rank above the threshold,
the restricted minor ideal contains a power of each coordinate. This
is the Nullstellensatz step in the sector codimension argument. -/
public theorem f05RankProbe_coordinatePower {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → ι → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 → t < (f05EnvelopeMatrix a x).rank) (i : ι) :
    ∃ d : Nat, MvPolynomial.X i ^ d ∈ f05RankLocusIdeal a t := by
  have hX : MvPolynomial.X i ∈ MvPolynomial.vanishingIdeal K
      (MvPolynomial.zeroLocus L (f05RankLocusIdeal a t)) := by
    intro x hx
    have hr := (f05RankLocusIdeal_zeroLocus a t x).mp hx
    have hx0 : x = 0 := by
      by_contra hn
      exact (Nat.not_lt_of_ge hr) (hprobe x hn)
    rw [MvPolynomial.aeval_X,hx0,Pi.zero_apply]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hX
  exact Ideal.mem_radical_iff.mp hX

attribute [local instance] MvPolynomial.gradedAlgebra

omit [Fintype ρ] [Fintype τ] in
public theorem f05RankLocusIdeal_homogeneous (a : ρ → ι → τ → K) (t : Nat) :
    (f05RankLocusIdeal a t).IsHomogeneous (MvPolynomial.homogeneousSubmodule ι K) := by
  classical
  apply Ideal.homogeneous_span
  rintro _ ⟨q,_,rows,cols,rfl⟩
  exact ⟨q, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (f05PolynomialEnvelopeMinor_homogeneous a rows cols)⟩

end PolynomialEquations

section ProbeRestriction

variable {K ρ ι κ τ : Type*} [Field K] [Fintype ι] [Fintype κ]

/-- Set complementary coordinates to zero while retaining independent
coordinates on the test space. -/
@[expose] public noncomputable def f05ProbeRestriction :
    MvPolynomial (ι ⊕ κ) K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun _ => 0))

omit [Fintype ι] [Fintype κ] in
public theorem f05ProbeRestriction_surjective :
    Function.Surjective (f05ProbeRestriction (K := K) (ι := ι) (κ := κ)) := by
  intro p
  refine ⟨MvPolynomial.rename Sum.inl p,?_⟩
  unfold f05ProbeRestriction
  rw [MvPolynomial.bind₁_rename]
  exact (AlgHom.congr_fun MvPolynomial.bind₁_X_left p)

omit [Fintype ι] [Fintype κ] in
private theorem f05ProbeRestriction_eq_killCompl :
    f05ProbeRestriction (K := K) (ι := ι) (κ := κ) =
      MvPolynomial.killCompl Sum.inl_injective := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl i =>
    rw [f05ProbeRestriction, MvPolynomial.bind₁_X_right, Sum.elim_inl]
    exact (MvPolynomial.killCompl_rename_app Sum.inl_injective (MvPolynomial.X i)).symm.trans
      (congrArg (MvPolynomial.killCompl Sum.inl_injective) (MvPolynomial.rename_X _ _))
  | inr i =>
    simp [f05ProbeRestriction, MvPolynomial.killCompl]

omit [Fintype ι] [Fintype κ] in
public theorem f05ProbeRestriction_homogeneousComponent (d : Nat)
    (p : MvPolynomial (ι ⊕ κ) K) :
    f05ProbeRestriction (MvPolynomial.homogeneousComponent d p) =
      MvPolynomial.homogeneousComponent d (f05ProbeRestriction p) := by
  rw [f05ProbeRestriction_eq_killCompl]
  ext s
  simp only [MvPolynomial.coeff_killCompl, MvPolynomial.coeff_homogeneousComponent,
    Finsupp.degree_mapDomain]

public theorem f05PolynomialEnvelopeMatrix_probeRestriction
    (a : ρ → (ι ⊕ κ) → τ → K) :
    (f05PolynomialEnvelopeMatrix a).map f05ProbeRestriction =
      f05PolynomialEnvelopeMatrix (fun s i j => a s (Sum.inl i) j) := by
  ext s j
  simp only [Matrix.map_apply, f05PolynomialEnvelopeMatrix, f05ProbeRestriction,
    Fintype.sum_sum_type, map_add, map_sum, map_mul, MvPolynomial.bind₁_C_right,
    MvPolynomial.bind₁_X_right, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
    add_zero]

public theorem f05RankLocusIdeal_probeRestriction (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat) :
    (f05RankLocusIdeal a t).map f05ProbeRestriction.toRingHom =
      f05RankLocusIdeal (fun s i j => a s (Sum.inl i) j) t := by
  classical
  let f := f05ProbeRestriction (K := K) (ι := ι) (κ := κ)
  have he (q : Nat) (rows : Fin q → ρ) (cols : Fin q → τ) :
      f ((f05PolynomialEnvelopeMatrix a).submatrix rows cols).det =
        ((f05PolynomialEnvelopeMatrix (fun s i j => a s (Sum.inl i) j)).submatrix rows cols).det := by
    change f.toRingHom _ = _
    rw [RingHom.map_det]
    exact congrArg (fun M : Matrix ρ τ (MvPolynomial ι K) => (M.submatrix rows cols).det)
      (f05PolynomialEnvelopeMatrix_probeRestriction a)
  unfold f05RankLocusIdeal
  rw [Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_,⟨q,hq,rows,cols,rfl⟩,rfl⟩
    exact ⟨q,hq,rows,cols,he q rows cols⟩
  · rintro ⟨q,hq,rows,cols,rfl⟩
    exact ⟨_,⟨q,hq,rows,cols,rfl⟩,he q rows cols⟩

variable [Fintype ρ] [Fintype τ]

/-- An origin-only section yields polynomial relations of the full
rank ideal specializing to powers of the corresponding coordinates. -/
public theorem f05RankProbe_liftCoordinatePower {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 →
      t < (f05EnvelopeMatrix (fun s j k => a s (Sum.inl j) k) x).rank) (i : ι) :
    ∃ (d : Nat) (p : MvPolynomial (ι ⊕ κ) K),
      p ∈ f05RankLocusIdeal a t ∧ f05ProbeRestriction p = MvPolynomial.X i ^ d := by
  obtain ⟨d,hd⟩ := f05RankProbe_coordinatePower (fun s j k => a s (Sum.inl j) k) t hprobe i
  rw [← f05RankLocusIdeal_probeRestriction a t] at hd
  obtain ⟨p,hp,he⟩ := (Ideal.mem_map_iff_of_surjective _
    (f05ProbeRestriction_surjective (K := K) (ι := ι) (κ := κ))).mp hd
  exact ⟨d,p,hp,he⟩

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The lifted relation can be chosen in exactly the degree of the
coordinate power. This excludes terms of equal or higher probe degree
that could otherwise prevent reduction over the complement. -/
public theorem f05RankProbe_liftHomogeneousCoordinatePower
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 →
      t < (f05EnvelopeMatrix (fun s j k => a s (Sum.inl j) k) x).rank) (i : ι) :
    ∃ (d : Nat) (p : MvPolynomial (ι ⊕ κ) K),
      p ∈ f05RankLocusIdeal a t ∧ p.IsHomogeneous d ∧
        f05ProbeRestriction p = MvPolynomial.X i ^ d := by
  obtain ⟨d,p,hp,he⟩ := f05RankProbe_liftCoordinatePower a t hprobe i
  refine ⟨d,MvPolynomial.homogeneousComponent d p,?_,
    MvPolynomial.homogeneousComponent_isHomogeneous d p,?_⟩
  · exact (MvPolynomial.mem_iff_homogeneousComponent_mem
      (f05RankLocusIdeal_homogeneous a t) p).mp hp d
  · rw [f05ProbeRestriction_homogeneousComponent, he]
    apply MvPolynomial.homogeneousComponent_eq_self
    simpa using (MvPolynomial.isHomogeneous_X (R := K) i).pow d

omit [Fintype ρ] [Fintype τ] in
private theorem probeDegree_add_complement
    (s : (ι ⊕ κ) →₀ Nat) :
    (s.comapDomain Sum.inl Sum.inl_injective.injOn).degree +
      (s.comapDomain Sum.inr Sum.inr_injective.injOn).degree = s.degree := by
  simp only [Finsupp.degree_eq_sum, Finsupp.comapDomain_apply, Fintype.sum_sum_type]

omit [Fintype ρ] [Fintype τ] in
/-- A homogeneous polynomial that vanishes under probe restriction has
strictly lower probe degree in each of its monomials. -/
public theorem f05ProbeRestriction_support_probeDegree_lt
    (p : MvPolynomial (ι ⊕ κ) K) (d : Nat)
    (hp : p.IsHomogeneous d) (hz : f05ProbeRestriction p = 0)
    (s : (ι ⊕ κ) →₀ Nat) (hs : s ∈ p.support) :
    (s.comapDomain Sum.inl Sum.inl_injective.injOn).degree < d := by
  classical
  have hnonzero : s.comapDomain Sum.inr Sum.inr_injective.injOn ≠ 0 := by
    intro h
    let l := s.comapDomain Sum.inl Sum.inl_injective.injOn
    have he : l.mapDomain Sum.inl = s := by
      have hh := Finsupp.comapDomain_sumElim_comapDomain s
      rw [h, Finsupp.sumElim_eq_add, Finsupp.mapDomain_zero, add_zero] at hh
      exact hh
    have hc : (f05ProbeRestriction p).coeff l = p.coeff s := by
      rw [f05ProbeRestriction_eq_killCompl, MvPolynomial.coeff_killCompl, he]
    rw [hz] at hc
    exact (MvPolynomial.mem_support_iff.mp hs) (by simpa using hc.symm)
  have hpos : 0 < (s.comapDomain Sum.inr Sum.inr_injective.injOn).degree :=
    Nat.pos_of_ne_zero (fun h => hnonzero (Finsupp.degree_eq_zero_iff _ |>.mp h))
  have hdeg := probeDegree_add_complement s
  have hsdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hs)
  rw [hsdeg] at hdeg
  omega

/-- The equations yield a reduction rule at every point in the rank
stratum, with lower probe degree on the right. -/
public theorem f05RankProbe_pointReduction
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 →
      t < (f05EnvelopeMatrix (fun s j k => a s (Sum.inl j) k) x).rank)
    (y : (ι ⊕ κ) → L) (hy : (f05EnvelopeMatrix a y).rank ≤ t) (i : ι) :
    ∃ (d : Nat) (r : MvPolynomial (ι ⊕ κ) K),
      MvPolynomial.aeval y r = y (Sum.inl i) ^ d ∧
      ∀ s ∈ r.support, (s.comapDomain Sum.inl Sum.inl_injective.injOn).degree < d := by
  obtain ⟨d,p,hp,hd,he⟩ := f05RankProbe_liftHomogeneousCoordinatePower a t hprobe i
  refine ⟨d,MvPolynomial.X (Sum.inl i) ^ d - p,?_,?_⟩
  · have hz := (f05RankLocusIdeal_zeroLocus a t y).mpr hy p hp
    simp [hz]
  · have hhom : (MvPolynomial.X (R := K) (Sum.inl i : ι ⊕ κ) ^ d).IsHomogeneous d := by
      simpa using (MvPolynomial.isHomogeneous_X (R := K) (Sum.inl i : ι ⊕ κ)).pow d
    have hsub : (MvPolynomial.X (R := K) (Sum.inl i) ^ d - p).IsHomogeneous d :=
      (MvPolynomial.homogeneousSubmodule (ι ⊕ κ) K d).sub_mem hhom hd
    have hz : f05ProbeRestriction (MvPolynomial.X (R := K) (Sum.inl i) ^ d - p) = 0 := by
      rw [map_sub, he, map_pow]
      simp [f05ProbeRestriction]
    exact f05ProbeRestriction_support_probeDegree_lt _ d hsub hz

/-- Every probe monomial lies in the span of the monomials whose
individual exponents are below the reduction exponents. -/
public theorem f05RankProbe_finitePowerSpan
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 →
      t < (f05EnvelopeMatrix (fun s j k => a s (Sum.inl j) k) x).rank)
    (y : (ι ⊕ κ) → L) (hy : (f05EnvelopeMatrix a y).rank ≤ t)
    (E : IntermediateField K L) (hE : ∀ j : κ, y (Sum.inr j) ∈ E) :
    ∃ S : Submodule E L, S.FG ∧ ∀ (i : ι) (n : Nat), y (Sum.inl i) ^ n ∈ S := by
  classical
  choose d r he hr using f05RankProbe_pointReduction a t hprobe y hy
  let m : (ι →₀ Nat) → L := fun s =>
    MvPolynomial.aeval (y ∘ Sum.inl) (MvPolynomial.monomial s (1 : K))
  let gen : (∀ i, Fin (d i)) → L := fun q =>
    m (Finsupp.equivFunOnFinite.symm (fun i => (q i : Nat)))
  let S := Submodule.span E (Set.range gen)
  refine ⟨S, Submodule.fg_span (Set.finite_range gen), ?_⟩
  have mAdd (u v : ι →₀ Nat) : m (u + v) = m u * m v := by
    simp only [m, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  have mPow (i : ι) (n : Nat) : m (Finsupp.single i n) = y (Sum.inl i) ^ n := by
    simp only [m, ← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.aeval_X,
      Function.comp_apply]
  let l : ((ι ⊕ κ) →₀ Nat) → (ι →₀ Nat) := fun s =>
    s.comapDomain Sum.inl Sum.inl_injective.injOn
  let b : ((ι ⊕ κ) →₀ Nat) → (κ →₀ Nat) := fun s =>
    s.comapDomain Sum.inr Sum.inr_injective.injOn
  let c (s : (ι ⊕ κ) →₀ Nat) (k : K) : E :=
    MvPolynomial.aeval (fun j => (⟨y (Sum.inr j), hE j⟩ : E))
      (MvPolynomial.monomial (b s) k)
  have term (s : (ι ⊕ κ) →₀ Nat) (k : K) :
      MvPolynomial.aeval y (MvPolynomial.monomial s k) = (c s k : L) * m (l s) := by
    have hs : (l s).mapDomain Sum.inl + (b s).mapDomain Sum.inr = s :=
      (Finsupp.sumElim_eq_add _ _).symm.trans (Finsupp.comapDomain_sumElim_comapDomain s)
    have hc : (c s k : L) =
        MvPolynomial.aeval (y ∘ Sum.inr) (MvPolynomial.monomial (b s) k) := by
      have hcomp :
          E.val.comp (MvPolynomial.aeval (fun j => (⟨y (Sum.inr j), hE j⟩ : E))) =
            (MvPolynomial.aeval (y ∘ Sum.inr) : MvPolynomial κ K →ₐ[K] L) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Function.comp_apply]
        rfl
      exact congrArg (fun f : MvPolynomial κ K →ₐ[K] L => f (MvPolynomial.monomial (b s) k)) hcomp
    simp only [m]
    rw [hc, ← MvPolynomial.aeval_rename, ← MvPolynomial.aeval_rename, ← map_mul]
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, add_comm, hs]
  have monomial_mem (s : ι →₀ Nat) : m s ∈ S := by
    induction s using (measure Finsupp.degree).wf.induction with
    | h s ih =>
      by_cases hsmall : ∀ i, s i < d i
      · apply Submodule.subset_span
        refine ⟨fun i => ⟨s i, hsmall i⟩, ?_⟩
        change m (Finsupp.equivFunOnFinite.symm fun i => s i) = m s
        congr 1
        exact Finsupp.equivFunOnFinite.symm_apply_apply s
      · push Not at hsmall
        obtain ⟨i,hi⟩ := hsmall
        let u := s - Finsupp.single i (d i)
        have hu : u + Finsupp.single i (d i) = s :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
        have hdegree : u.degree + d i = s.degree := by
          rw [← hu, map_add, Finsupp.degree_single]
        rw [← hu, mAdd, mPow, ← he i, (r i).as_sum, map_sum, Finset.mul_sum]
        refine S.sum_mem fun v hv => ?_
        rw [term, mul_left_comm, ← mAdd]
        change (c v ((r i).coeff v)) • m (u + l v) ∈ S
        apply S.smul_mem
        apply ih
        change (u + l v).degree < s.degree
        rw [map_add]
        have hlt : (l v).degree < d i := hr i v hv
        omega
  intro i n
  rw [← mPow]
  exact monomial_mem _

/-- No probe coordinate of a rank-stratum point contributes extra
transcendence over the complementary coordinates. -/
public theorem f05RankProbe_isAlgebraic
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 →
      t < (f05EnvelopeMatrix (fun s j k => a s (Sum.inl j) k) x).rank)
    (y : (ι ⊕ κ) → L) (hy : (f05EnvelopeMatrix a y).rank ≤ t)
    (E : IntermediateField K L) (hE : ∀ j : κ, y (Sum.inr j) ∈ E)
    (i : ι) : IsAlgebraic E (y (Sum.inl i)) := by
  obtain ⟨S,hS,hpow⟩ := f05RankProbe_finitePowerSpan a t hprobe y hy E hE
  by_contra hn
  have ht : Transcendental E (y (Sum.inl i)) := hn
  let f : Polynomial E →ₐ[E] L := Polynomial.aeval (y (Sum.inl i))
  have hinj : Function.Injective f := transcendental_iff_injective.mp ht
  have hli := (Polynomial.basisMonomials E).linearIndependent.map' f.toLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  rw [Polynomial.coe_basisMonomials] at hli
  have hli' : LinearIndependent E (fun n : Nat => y (Sum.inl i) ^ n) := by
    simpa [f, Function.comp_def, Polynomial.aeval_monomial] using hli
  let _ : Module.Finite E S := Module.Finite.of_fg hS
  have hf : Finite Nat := (hli'.codRestrict S (hpow i)).finite
  exact @not_finite Nat inferInstance hf

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The pointwise dimension bound for a linear rank locus avoided by
the probe subspace. The ambient field itself may have arbitrarily
large transcendence degree; only the field of the point is bounded. -/
public theorem f05RankProbe_trdeg_cardinal_le
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 →
      t < (f05EnvelopeMatrix (fun s j k => a s (Sum.inl j) k) x).rank)
    (y : (ι ⊕ κ) → L) (hy : (f05EnvelopeMatrix a y).rank ≤ t) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) ≤ (Fintype.card κ : Cardinal) := by
  let z : κ → L := y ∘ Sum.inr
  let E := IntermediateField.adjoin K (Set.range z)
  let D := IntermediateField.adjoin E (Set.range (y ∘ Sum.inl))
  let A := Algebra.adjoin K (Set.range z)
  have hE (j : κ) : y (Sum.inr j) ∈ E :=
    IntermediateField.subset_adjoin K _ ⟨j,rfl⟩
  let _ : Algebra.IsAlgebraic E D := IntermediateField.isAlgebraic_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (isAlgebraic_iff_isIntegral.mp (f05RankProbe_isAlgebraic a t hprobe y hy E hE i)))
  have hD : D.restrictScalars K = IntermediateField.adjoin K (Set.range y) := by
    change (IntermediateField.adjoin (IntermediateField.adjoin K (Set.range z))
      (Set.range (y ∘ Sum.inl))).restrictScalars K = _
    rw [IntermediateField.adjoin_adjoin_left]
    congr 1
    ext v
    constructor
    · rintro (⟨j,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨Sum.inr j,rfl⟩
      · exact ⟨Sum.inl i,rfl⟩
    · rintro ⟨i | j,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
      · exact Or.inl ⟨j,rfl⟩
  rw [← hD]
  change Algebra.trdeg K D ≤ _
  have hfirst : Algebra.trdeg K E = Algebra.trdeg K D := by
    simpa [trdeg_eq_zero (R := E) (A := D)] using trdeg_add_eq (A := D) K E
  have hsecond : Algebra.trdeg K A = Algebra.trdeg K E := by
    simpa [trdeg_eq_zero (R := A) (A := E)] using trdeg_add_eq (A := E) K A
  rw [← hfirst, ← hsecond]
  let f : MvPolynomial κ K →ₐ[K] A :=
    (MvPolynomial.aeval z).codRestrict A fun p => by
      change MvPolynomial.aeval z p ∈ Algebra.adjoin K (Set.range z)
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p,rfl⟩
  have hsurj : Function.Surjective f := by
    intro v
    have hv := v.property
    change v.val ∈ Algebra.adjoin K (Set.range z) at hv
    rw [Algebra.adjoin_range_eq_range_aeval] at hv
    obtain ⟨p,hp⟩ := hv
    exact ⟨p,Subtype.ext hp⟩
  have hb := lift_trdeg_le_of_surjective f hsurj
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_lift, Cardinal.mk_fintype,
    Cardinal.lift_natCast] at hb
  exact Cardinal.lift_le.mp (by simpa only [Cardinal.lift_natCast] using hb)

public theorem f05RankProbe_trdeg_le
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (a : ρ → (ι ⊕ κ) → τ → K) (t : Nat)
    (hprobe : ∀ x : ι → L, x ≠ 0 →
      t < (f05EnvelopeMatrix (fun s j k => a s (Sum.inl j) k) x).rank)
    (y : (ι ⊕ κ) → L) (hy : (f05EnvelopeMatrix a y).rank ≤ t) :
    (Algebra.trdeg K (IntermediateField.adjoin K (Set.range y))).toNat ≤ Fintype.card κ := by
  simpa using Cardinal.toNat_le_toNat (f05RankProbe_trdeg_cardinal_le a t hprobe y hy)
    Cardinal.natCast_lt_aleph0

end ProbeRestriction

section ProbeColumns

variable {K L ρ σ ι τ : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
  [Fintype ρ] [Fintype σ] [Fintype ι] [Fintype τ]

/-- Convert a rank-avoiding column family defined over the ground field
into a codimension bound, with avoidance tested over the larger field. -/
public theorem f05RankProbe_columns_codimension
    (A : ρ → σ → τ → K) (t : Nat) (p : ι → σ → K) (hp : LinearIndependent K p)
    (hprobe : ∀ x : ι → L, x ≠ 0 → t < (f05EnvelopeMatrix A
      (fun s => ∑ i, algebraMap K L (p i s) * x i)).rank)
    (z : σ → L) (hz : (f05EnvelopeMatrix A z).rank ≤ t) :
    (Algebra.trdeg K (IntermediateField.adjoin K (Set.range z))).toNat +
      Fintype.card ι ≤ Fintype.card σ := by
  classical
  let κ := ↥(Module.Basis.sumExtendIndex hp)
  let b : Module.Basis (ι ⊕ κ) K (σ → K) := Module.Basis.sumExtend hp
  have hbi (i : ι) : b (Sum.inl i) = p i := by
    simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  let _ : Finite (ι ⊕ κ) := b.linearIndependent.finite
  let _ : Finite κ := Finite.of_injective (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective
  let _ : Fintype κ := Fintype.ofFinite κ
  let u (s : σ) : σ → K := Pi.single s 1
  let y (q : ι ⊕ κ) : L := ∑ s, algebraMap K L (b.repr (u s) q) * z s
  have hcoord (s : σ) : (∑ q, algebraMap K L (b q s) * y q) = z s := by
    simp only [y, Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (v : σ) :
        (∑ q : ι ⊕ κ, b q s * b.repr (u v) q) = u v s := by
      have h := congrFun (b.sum_repr (u v)) s
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
    simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, he]
    simp [u, Pi.single_apply, apply_ite, ite_mul]
  let A' (i : ρ) (q : ι ⊕ κ) (j : τ) : K := ∑ s, A i s j * b q s
  have hmatrix (w : ι ⊕ κ → L) :
      f05EnvelopeMatrix A' w =
        f05EnvelopeMatrix A (fun s => ∑ q, algebraMap K L (b q s) * w q) := by
    ext i j
    simp only [f05EnvelopeMatrix, A', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have ht' (x : ι → L) (hxn : x ≠ 0) :
      t < (f05EnvelopeMatrix (fun i q j => A' i (Sum.inl q) j) x).rank := by
    let x' : ι ⊕ κ → L := Sum.elim x (fun _ => 0)
    have he : f05EnvelopeMatrix A' x' =
        f05EnvelopeMatrix (fun i q j => A' i (Sum.inl q) j) x := by
      ext i j
      simp only [f05EnvelopeMatrix, Fintype.sum_sum_type, x', Sum.elim_inl,
        Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← he, hmatrix]
    simpa only [Fintype.sum_sum_type, x', Sum.elim_inl, Sum.elim_inr, mul_zero,
      Finset.sum_const_zero, add_zero, hbi] using hprobe x hxn
  have hy : (f05EnvelopeMatrix A' y).rank ≤ t := by
    rw [hmatrix]
    simp only [hcoord]
    exact hz
  have hlim := f05RankProbe_trdeg_cardinal_le A' t ht' y hy
  have hfields : IntermediateField.adjoin K (Set.range z) ≤
      IntermediateField.adjoin K (Set.range y) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨s,rfl⟩
    rw [← hcoord s]
    apply Subalgebra.sum_mem
    intro q _
    apply mul_mem
    · exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin K _ ⟨q,rfl⟩
  have hm := trdeg_le_of_injective (IntermediateField.inclusion hfields)
    (IntermediateField.inclusion_injective hfields)
  have hlt : (Fintype.card κ : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
  have hh : (Algebra.trdeg K (IntermediateField.adjoin K (Set.range z))).toNat ≤ Fintype.card κ := by
    simpa using Cardinal.toNat_le_toNat (hm.trans hlim) hlt
  have hc : Fintype.card ι + Fintype.card κ = Fintype.card σ := by
    rw [← Fintype.card_sum, ← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  omega

end ProbeColumns

#print axioms f05Rank_has_maximalMinor
#print axioms f05PolynomialEnvelopeMinor_homogeneous
#print axioms f05RankLocusIdeal_zeroLocus
#print axioms f05RankProbe_coordinatePower
#print axioms f05RankLocusIdeal_homogeneous
#print axioms f05RankProbe_liftCoordinatePower
#print axioms f05RankProbe_liftHomogeneousCoordinatePower
#print axioms f05RankProbe_pointReduction
#print axioms f05RankProbe_finitePowerSpan
#print axioms f05RankProbe_isAlgebraic
#print axioms f05RankProbe_trdeg_le
#print axioms f05RankProbe_columns_codimension

end PublicationFormalization.H1053
