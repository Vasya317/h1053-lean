module

public import PublicationFormalization.H1053.F05MixedSocleConstraints

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {α ρ : Type*} [Fintype α] {h : Nat}

/-- The multiplication equations on the second projective vector,
written with linear coefficients in the first vector. -/
@[expose] public def f05PairSystem {R : Type*} [Semiring R]
    (B : ρ → Fin h → α → R) (q : α → R) : Matrix ρ (Fin h) R :=
  fun i j => ∑ a, B i j a * q a

public abbrev F05FirstChart (p : α) := {i : α // i ≠ p}

-- No normalization parameter is needed for the pivot coordinate.
private noncomputable def firstChart (p : α) : α → MvPolynomial (F05FirstChart p) K := by
  classical
  exact fun i => if hi : i = p then 1 else MvPolynomial.X ⟨i, hi⟩

private noncomputable def pairChart (B : ρ → Fin h → α → K) (p : α) :
    Matrix ρ (Fin h) (MvPolynomial (F05FirstChart p) K) :=
  f05PairSystem (fun i j a => MvPolynomial.C (B i j a)) (firstChart p)

public abbrev F05PairChartIndex (α ρ : Type*) (h : Nat) :=
  α × (Σ F : Finset (Fin h), F × ((Fᶜ : Finset (Fin h)) ↪ ρ))

public abbrev F05PairParameters (j : F05PairChartIndex α ρ h) :=
  F06ProjectiveParameters (F05FirstChart j.1) j.2.2.1

/-- Numerators of the second vector; their projective scale is nonzero at
the witness point. Multiplication equations remain actual equations. -/
public noncomputable def f05PairChartNumerators (B : ρ → Fin h → α → K)
    (j : F05PairChartIndex α ρ h) : Fin h → MvPolynomial (F05PairParameters j) K :=
  (f06ProjectiveKernelFormula (pairChart B j.1) j.2.1 j.2.2.1 j.2.2.2).2

set_option maxHeartbeats 750000 in
/-- Projective vectors `q,w` with `B(q)w=0` are covered by finitely many
explicit pivot charts. The second vector needs exactly one fewer parameter
than the dimension of its kernel; the first uses one fewer than its
coordinate-space dimension. This is the incidence bound before any
additional saving from the dimension of the projection fibers. -/
public theorem f05PairedIncidence_covers [Fintype ρ] [DecidableEq α]
    (B : ρ → Fin h → α → K) (q : α → K) (w : Fin h → K)
    (hq : q ≠ 0) (hw : w ≠ 0) (hz : (f05PairSystem B q).mulVec w = 0) :
    ∃ (j : F05PairChartIndex α ρ h) (y : F05PairParameters j → K) (c : K),
      c ≠ 0 ∧
        (∀ i, MvPolynomial.eval y (f05PairChartNumerators B j i) = c * w i) ∧
        Fintype.card (F05PairParameters j) =
          (Fintype.card α - 1) + (Module.finrank K (LinearMap.ker (f05PairSystem B q).mulVecLin) - 1) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, q p ≠ 0 := by
    by_contra! hn
    exact hq (funext hn)
  let x : F05FirstChart p → K := fun i => (q p)⁻¹ * q i.val
  let M := pairChart B p
  have heval (i : α) : MvPolynomial.eval x (firstChart p i) = (q p)⁻¹ * q i := by
    by_cases hi : i = p
    · subst i
      rw [firstChart, dite_eq_left rfl, map_one, inv_mul_cancel₀ hp]
    · rw [firstChart, dite_eq_right hi, MvPolynomial.eval_X]
  have hM : M.map (MvPolynomial.eval x) = (q p)⁻¹ • f05PairSystem B q := by
    ext i j
    simp only [M, pairChart, f05PairSystem, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, MvPolynomial.eval_C, heval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hker : LinearMap.ker (M.map (MvPolynomial.eval x)).mulVecLin =
      LinearMap.ker (f05PairSystem B q).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hM, Matrix.smul_mulVec]
    rw [smul_eq_zero, or_iff_right (inv_ne_zero hp)]
  let v : LinearMap.ker (M.map (MvPolynomial.eval x)).mulVecLin :=
    ⟨w, by rw [hker]; exact LinearMap.mem_ker.mpr hz⟩
  obtain ⟨F, a, r, t, y, ht, hdim, _, hden, hcoord⟩ :=
    f06ProjectiveKernelFormula_covers M x v (fun he => hw (congrArg Subtype.val he))
  let j : F05PairChartIndex α ρ h := ⟨p, F, a, r⟩
  let d := MvPolynomial.eval y (f06ProjectiveKernelFormula M F a r).1
  refine ⟨j, y, d * t, mul_ne_zero hden ht, fun i => ?_, ?_⟩
  · have H := congrFun hcoord i
    change t * w i = MvPolynomial.eval y (f05PairChartNumerators B j i) / d at H
    exact (((eq_div_iff hden).mp H).symm).trans (by ring)
  · change Fintype.card (F06ProjectiveParameters (F05FirstChart p) a) = _
    rw [hdim, hker]
    have hfirst : Fintype.card (F05FirstChart p) = Fintype.card α - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hfirst]

variable {n : Nat}

/-- A nonzero linear coordinate on a kernel is nonzero on some member of
its pivot-normalized basis. That member has all but one of the kernel's
pivot coefficients zero. This permits an incidence argument to retain a
required nonzero coefficient while discarding the other fiber coordinates. -/
public theorem f05KernelFiber_choosePivot [LinearOrder α]
    (U : Submodule K (α → K)) (L : U →ₗ[K] K) (hL : L ≠ 0) :
    ∃ (i : f06LinearPivotSet U) (v : U),
      L v ≠ 0 ∧ v.val i.val = 1 ∧
        (∀ j ∈ (f06LinearPivotSet U).erase i.val, v.val j = 0) ∧
        ((f06LinearPivotSet U).erase i.val).card = Module.finrank K U - 1 := by
  classical
  let S := f06LinearPivotSet U
  let R := f06LinearPivotRestriction U
  have hd : Module.finrank K U = Module.finrank K (S → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, f06LinearPivotSet_card]
  have hR := f06LinearPivotRestriction_injective U
  let E : U ≃ₗ[K] (S → K) :=
    LinearEquiv.ofBijective R ⟨hR, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hR⟩
  let basis := (Pi.basisFun K S).map E.symm
  obtain ⟨i, hi⟩ : ∃ i : S, L (basis i) ≠ 0 := by
    by_contra! hh
    exact hL (basis.ext fun i => by simpa only [LinearMap.zero_apply] using hh i)
  have hval (j : S) : (basis i).val j.val = (Pi.single i (1 : K) : S → K) j := by
    change (E (basis i)) j = _
    simp [basis]
  refine ⟨i, basis i, hi, ?_, ?_, ?_⟩
  · simpa only [Pi.single_eq_same] using hval i
  · intro j hj
    obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hj
    have hneq : (⟨j, hS⟩ : S) ≠ i := fun h => hne (congrArg Subtype.val h)
    rw [hval ⟨j, hS⟩]
    exact Pi.single_eq_of_ne hneq _
  · rw [Finset.card_erase_of_mem i.property, f06LinearPivotSet_card]

/-- The coefficients of the retained monomial product. Forbidden monomials
do not occur as row indices, so they do not supply spurious conditions. -/
@[expose] public noncomputable def f05PairLayerCoefficients (cap : F06Exponent n) (u a : Nat)
    (e : Fin h ≃ F06LayerIndex cap u)
    (t : F06LayerIndex cap (u + a)) (j : Fin h) (i : F06LayerIndex cap a) : K := by
  classical
  exact if i.val + (e j).val = t.val then 1 else 0

/-- A homogeneous polynomial with coefficients on exactly the admitted
monomial coordinates, with every excluded coefficient set to zero. -/
@[expose] public noncomputable def f05SupportedLayerRepresentative {cap : F06Exponent n} {a : Nat}
    (E : α ↪ F06LayerIndex cap a) (q : α → K) : MvPolynomial (Fin n) K :=
  ∑ i, MvPolynomial.monomial (E i).val (q i)

/-- Deleting zero coordinates is exact at the polynomial level. -/
public theorem f05SupportedLayerRepresentative_erase {cap : F06Exponent n} {a : Nat}
    [DecidableEq α] (E : α ↪ F06LayerIndex cap a) (S : Finset α) (q : α → K)
    (hq : ∀ i ∈ S, q i = 0) :
    f05SupportedLayerRepresentative
      ((Function.Embedding.subtype fun i => i ∉ S).trans E) (fun i => q i.val) =
      f05SupportedLayerRepresentative E q := by
  unfold f05SupportedLayerRepresentative
  change (∑ i : {i // i ∉ S}, MvPolynomial.monomial (E i.val).val (q i.val)) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : α => i ∉ S)
    (fun i => MvPolynomial.monomial (E i).val (q i))]
  have hz : (∑ i : {i : α // ¬ i ∉ S}, MvPolynomial.monomial (E i.val).val (q i.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hq i.val (not_not.mp i.property), map_zero]
  rw [hz, add_zero]

public theorem f05PairSystem_supported_layer (cap : F06Exponent n) (u a : Nat)
    (e : Fin h ≃ F06LayerIndex cap u) (E : α ↪ F06LayerIndex cap a) (q : α → K) :
    f05PairSystem (fun t j i => f05PairLayerCoefficients cap u a e t j (E i)) q =
      (f06LayerProductMatrix cap u (u + a) (f05SupportedLayerRepresentative E q)).submatrix id e := by
  classical
  funext t j
  change (∑ i, f05PairLayerCoefficients cap u a e t j (E i) * q i) =
    ((∑ i, MvPolynomial.monomial (E i).val (q i)) *
      MvPolynomial.monomial (e j).val 1).coeff t.val
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, f05PairLayerCoefficients]
  split <;> simp [*]

public theorem f05PairSystem_layer (cap : F06Exponent n) (u a : Nat)
    (e : Fin h ≃ F06LayerIndex cap u) (q : F06LayerIndex cap a → K) :
    f05PairSystem (f05PairLayerCoefficients cap u a e) q =
      (f06LayerProductMatrix cap u (u + a) (f06LayerRepresentative cap a q)).submatrix id e :=
  f05PairSystem_supported_layer cap u a e (Function.Embedding.refl _) q

/-- A strict incidence bound for pairs implies exact mixed-column
avoidance. The first vector is restricted to one of finitely many
admitted coordinate supports, not padded back to the full layer. -/
public theorem f05MixedSocleConstraints_avoidSupportedPairedLayer {ι J : Type*} [Infinite K]
    [Finite J] {β : J → Type*} [∀ j, Fintype (β j)]
    [Fintype ι] [DecidableEq ι]
    (cap : F06Exponent n) (degrees : ι → Nat) (u a : Nat)
    (E : ∀ j, β j ↪ F06LayerIndex cap a)
    (eligible : (F06LayerIndex cap u → K) → Prop)
    (hpairs : ∀ w : F06LayerIndex cap u → K, w ≠ 0 → eligible w →
      ∃ (j : J) (q : β j → K), q ≠ 0 ∧
        let M := f06LayerProductMatrix cap u (u + a) (f05SupportedLayerRepresentative (E j) q)
        M.mulVec w = 0 ∧
        (Fintype.card (β j) - 1) +
          (Fintype.card (F06LayerIndex cap u) - M.rank - 1) <
          (f05MixedSocleConstraints cap degrees u w).rank) :
    let L := F05SocleCoefficientIndex cap u degrees
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 →
        ∀ w, w ≠ 0 → eligible w → (f05MixedSocleConstraints cap degrees u w).mulVec (z ∘ f.symm) ≠ 0 := by
  classical
  let e : Fin (Fintype.card (F06LayerIndex cap u)) ≃ F06LayerIndex cap u := (Fintype.equivFin _).symm
  let B (j : J) := fun t i k => f05PairLayerCoefficients (K := K) cap u a e t i (E j k)
  let A := Σ j : J, F05PairChartIndex (β j) (F06LayerIndex cap (u + a)) (Fintype.card (F06LayerIndex cap u))
  let σ (j : A) := F05PairParameters j.2
  let _ (j : A) : Fintype (σ j) := by dsimp [σ]; infer_instance
  apply f05MixedSocleConstraints_genericAvoid_of_charts cap degrees u eligible
    (σ := σ) (fun j t => f05PairChartNumerators (B j.1) j.2 (e.symm t))
  intro w hw hel
  obtain ⟨j, q, hq, hz, hsmall⟩ := hpairs w hw hel
  let M := f06LayerProductMatrix cap u (u + a) (f05SupportedLayerRepresentative (E j) q)
  have hM : f05PairSystem (B j) q = M.submatrix (Equiv.refl _) e :=
    f05PairSystem_supported_layer cap u a e (E j) q
  have hzero : (f05PairSystem (B j) q).mulVec (w ∘ e) = 0 := by
    have hcomp : (w ∘ e) ∘ e.symm = w := funext fun i => congrArg w (e.apply_symm_apply i)
    rw [hM, Matrix.submatrix_mulVec_equiv, hcomp, show M.mulVec w = 0 from hz]
    rfl
  have hnonzero : w ∘ e ≠ 0 := by
    intro h
    apply hw
    funext i
    simpa only [Function.comp_apply, e.apply_symm_apply, Pi.zero_apply] using congrFun h (e.symm i)
  obtain ⟨i, y, c, hc, hcoord, hdim⟩ := f05PairedIncidence_covers (B j) q (w ∘ e) hq hnonzero hzero
  refine ⟨⟨j, i⟩, y, c, hc, fun i => ?_, ?_⟩
  · simpa only [Function.comp_apply, e.apply_symm_apply] using hcoord (e.symm i)
  · have hr := (f05PairSystem (B j) q).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, hM, Matrix.rank_submatrix] at hr
    change M.rank + Module.finrank K (LinearMap.ker (M.submatrix (Equiv.refl _) e).mulVecLin) =
      Fintype.card (Fin (Fintype.card (F06LayerIndex cap u))) at hr
    rw [← hM, Fintype.card_fin] at hr
    change Fintype.card (F05PairParameters i) < _
    rw [hdim]
    have hk : Module.finrank K (LinearMap.ker (f05PairSystem (B j) q).mulVecLin) =
        Fintype.card (F06LayerIndex cap u) - M.rank := by omega
    rw [hk]
    exact hsmall

set_option maxHeartbeats 800000 in
/-- Fiber-reduced pair incidence. From a k-dimensional kernel subspace,
eliminate k-1 coordinates while keeping the required linear functional
nonzero. The chart count uses `dim(first space) - k`. -/
public theorem f05MixedSocleConstraints_avoidPairedFibers {ι : Type*} [Infinite K]
    [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (cap : F06Exponent n) (degrees : ι → Nat) (u a : Nat)
    (E : α ↪ F06LayerIndex cap a)
    (eligible : (F06LayerIndex cap u → K) → Prop)
    (hfibers : ∀ w : F06LayerIndex cap u → K, w ≠ 0 → eligible w →
      ∃ (U : Submodule K (α → K)) (L : U →ₗ[K] K), L ≠ 0 ∧
        ∀ v : U, L v ≠ 0 →
          let M := f06LayerProductMatrix cap u (u + a) (f05SupportedLayerRepresentative E v.val)
          M.mulVec w = 0 ∧
          (Fintype.card α - Module.finrank K U) +
            (Fintype.card (F06LayerIndex cap u) - M.rank - 1) <
            (f05MixedSocleConstraints cap degrees u w).rank) :
    let L := F05SocleCoefficientIndex cap u degrees
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 →
        ∀ w, w ≠ 0 → eligible w → (f05MixedSocleConstraints cap degrees u w).mulVec (z ∘ f.symm) ≠ 0 := by
  classical
  let E' (S : Finset α) : {i // i ∉ S} ↪ F06LayerIndex cap a :=
    (Function.Embedding.subtype fun i => i ∉ S).trans E
  apply f05MixedSocleConstraints_avoidSupportedPairedLayer cap degrees u a E' eligible
  intro w hw he
  obtain ⟨U, L, hL, hgood⟩ := hfibers w hw he
  obtain ⟨i, v, hv, hvi, hvs, hcard⟩ := f05KernelFiber_choosePivot U L hL
  let S := (f06LinearPivotSet U).erase i.val
  let q : {j // j ∉ S} → K := fun j => v.val j.val
  have hi : i.val ∉ S := Finset.notMem_erase _ _
  have hq : q ≠ 0 := by
    intro hz
    have hz' := congrFun hz (⟨i.val, hi⟩ : {j // j ∉ S})
    change v.val i.val = 0 at hz'
    rw [hvi] at hz'
    exact one_ne_zero hz'
  have hv' : v ≠ 0 := fun hz => hv (by rw [hz, map_zero])
  have hpos : 0 < Module.finrank K U :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv'⟩
  have hp : f05SupportedLayerRepresentative (E' S) q = f05SupportedLayerRepresentative E v.val :=
    f05SupportedLayerRepresentative_erase E S v.val hvs
  have hc : Fintype.card {i // i ∉ S} - 1 = Fintype.card α - Module.finrank K U := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ S), Fintype.card_coe]
    change S.card = Module.finrank K U - 1 at hcard
    omega
  refine ⟨S, q, hq, ?_⟩
  dsimp only
  rw [hp, hc]
  exact hgood v hv

/-- Unrestricted pair incidence is the single support containing every
monomial of that layer. -/
public theorem f05MixedSocleConstraints_avoidPairedLayer {ι : Type*} [Infinite K]
    [Fintype ι] [DecidableEq ι]
    (cap : F06Exponent n) (degrees : ι → Nat) (u a : Nat)
    (eligible : (F06LayerIndex cap u → K) → Prop)
    (hpairs : ∀ w : F06LayerIndex cap u → K, w ≠ 0 → eligible w →
      ∃ q : F06LayerIndex cap a → K, q ≠ 0 ∧
        let M := f06LayerProductMatrix cap u (u + a) (f06LayerRepresentative cap a q)
        M.mulVec w = 0 ∧
        (Fintype.card (F06LayerIndex cap a) - 1) +
          (Fintype.card (F06LayerIndex cap u) - M.rank - 1) <
          (f05MixedSocleConstraints cap degrees u w).rank) :
    let L := F05SocleCoefficientIndex cap u degrees
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ p : MvPolynomial (Fin (Fintype.card L)) K, p ≠ 0 ∧ (∃ z, MvPolynomial.eval z p ≠ 0) ∧
      ∀ z, MvPolynomial.eval z p ≠ 0 →
        ∀ w, w ≠ 0 → eligible w → (f05MixedSocleConstraints cap degrees u w).mulVec (z ∘ f.symm) ≠ 0 :=
  f05MixedSocleConstraints_avoidSupportedPairedLayer cap degrees u a
    (fun _ : Unit => Function.Embedding.refl _) eligible
    (fun w hw he => let ⟨q, h⟩ := hpairs w hw he; ⟨(), q, h⟩)

end PublicationFormalization.H1053
