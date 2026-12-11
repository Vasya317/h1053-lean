module

public import PublicationFormalization.H1053.F06MonomialMatrices
public import PublicationFormalization.H1053.F06LefschetzRanks
public import PublicationFormalization.H1053.F03ConormalCount
public import PublicationFormalization.H1053.F03MinorDifferential
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Polynomial
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators

variable {n : Nat}

public theorem f03Complement_mem (cap : F06Exponent n) (d : Nat) (e : f06Support cap d) :
    cap - e.val ∈ f06Support cap (f06Weight cap - d) := by
  obtain ⟨hcap, hd⟩ := (f06MemSupport cap e.val d).mp e.property
  apply (f06MemSupport cap _ _).mpr
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · rw [f06WeightSub cap e.val hcap, hd]

/-- Componentwise complement in the box of surviving monomials. It is an
equivalence of opposite degree layers, not a count inferred from symmetry. -/
@[expose] public noncomputable def f03SocleComplement (cap : F06Exponent n)
    (d : Nat) (hd : d ≤ f06Weight cap) :
    f06Support cap d ≃ f06Support cap (f06Weight cap - d) where
  toFun e := ⟨cap - e.val, f03Complement_mem cap _ e⟩
  invFun e := ⟨cap - e.val, by
    have h := f03Complement_mem cap _ e
    rw [Nat.sub_sub_self hd] at h
    exact h⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    simp only [Finsupp.tsub_apply]
    have hi := ((f06MemSupport cap e.val d).mp e.property).1 i
    omega
  right_inv e := by
    apply Subtype.ext
    ext i
    simp only [Finsupp.tsub_apply]
    have hi := ((f06MemSupport cap e.val _).mp e.property).1 i
    omega

/-- In the truncated ring exactly one opposite-layer monomial can multiply
`e` to the socle monomial. -/
public theorem f03SocleComplement_iff (cap : F06Exponent n) (d : Nat)
    (hd : d ≤ f06Weight cap) (e : f06Support cap d)
    (b : f06Support cap (f06Weight cap - d)) :
    e.val + b.val = cap ↔ b = f03SocleComplement cap d hd e := by
  constructor
  · intro h
    apply Subtype.ext
    ext i
    have hi := congrArg (fun z : F06Exponent n => z i) h
    simp only [Finsupp.add_apply] at hi
    change b.val i = (cap - e.val) i
    rw [Finsupp.tsub_apply]
    omega
  · intro h
    subst b
    ext i
    change (e.val + (cap - e.val)) i = cap i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    have hi := ((f06MemSupport cap e.val d).mp e.property).1 i
    omega

/-- Identify the first layer with the dual of the opposite layer. On the
monomial bases the pairing matrix is exactly a permutation matrix. -/
public noncomputable def f03SocleDual (K : Type*) [Field K] (cap : F06Exponent n)
    (d : Nat) (hd : d ≤ f06Weight cap) :
    (f06Support cap d → K) ≃ₗ[K] Module.Dual K (f06Support cap (f06Weight cap - d) → K) := by
  classical
  exact (LinearEquiv.funCongrLeft K K (f03SocleComplement cap d hd).symm).trans
    (Pi.basisFun K _).toDualEquiv

public theorem f03SocleDual_apply_basis {K : Type*} [Field K] (cap : F06Exponent n)
    (d : Nat) (hd : d ≤ f06Weight cap) (f : f06Support cap d → K)
    (b : f06Support cap (f06Weight cap - d)) :
    f03SocleDual K cap d hd f ((Pi.basisFun K _) b) = f ((f03SocleComplement cap d hd).symm b) := by
  classical
  unfold f03SocleDual
  rw [LinearEquiv.trans_apply, Module.Basis.toDualEquiv_apply, Module.Basis.toDual_apply_left,
    Pi.basisFun_repr]
  rfl

/-- Explicit pairing of arbitrary elements. By `f03SocleComplement_iff`,
only complementary exponents can contribute to this socle coefficient. -/
public theorem f03SocleDual_apply {K : Type*} [Field K] (cap : F06Exponent n)
    (d : Nat) (hd : d ≤ f06Weight cap) (f : f06Support cap d → K)
    (g : f06Support cap (f06Weight cap - d) → K) :
    f03SocleDual K cap d hd f g =
      ∑ b, f ((f03SocleComplement cap d hd).symm b) * g b := by
  classical
  let B := Pi.basisFun K (f06Support cap (f06Weight cap - d))
  let l : Module.Dual K (f06Support cap (f06Weight cap - d) → K) := f03SocleDual K cap d hd f
  change l g = _
  calc
    l g = l (∑ b, B.repr g b • B b) := congrArg l (B.sum_repr g).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, l, B, f03SocleDual_apply_basis,
        Pi.basisFun_repr, mul_comm]

section MultiplicationConormal

variable {K : Type*} [Field K]

/-- A polynomial represents the functional whose coordinate at a
degree-`b` monomial is the coefficient at its socle complement. -/
public noncomputable def f03CappedProductFunctional (cap : F06Exponent n)
    (b c : Nat) (hbc : b + c = f06Weight cap) (P : MvPolynomial (Fin n) K) :
    Module.Dual K (F06LayerIndex cap b → K) :=
  ∑ q : F06LayerIndex cap b,
    P.coeff (f06SocleComplement cap b c hbc q).val • LinearMap.proj q

public theorem f03CappedProductFunctional_apply (cap : F06Exponent n)
    (b c : Nat) (hbc : b + c = f06Weight cap) (P : MvPolynomial (Fin n) K)
    (z : F06LayerIndex cap b → K) :
    f03CappedProductFunctional cap b c hbc P z =
      (P * f06LayerRepresentative cap b z).coeff cap := by
  classical
  rw [f06SoclePairing_retain cap c b (by omega)]
  unfold f03CappedProductFunctional
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply]
  apply Fintype.sum_equiv (f06SocleComplement cap b c hbc)
  intro q
  have he : f06SocleComplement cap c b (by omega)
      (f06SocleComplement cap b c hbc q) = q := by
    apply Subtype.ext
    rw [f06SocleComplement_val, f06SocleComplement_val]
    exact tsub_tsub_cancel_of_le ((f06MemSupport cap _ _).mp q.property).1
  rw [he]

public theorem f03CappedProductFunctional_basis (cap : F06Exponent n)
    (b c : Nat) (hbc : b + c = f06Weight cap) (P : MvPolynomial (Fin n) K)
    (q : F06LayerIndex cap b) :
    f03CappedProductFunctional cap b c hbc P (Pi.basisFun K _ q) =
      P.coeff (f06SocleComplement cap b c hbc q).val := by
  classical
  unfold f03CappedProductFunctional
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
    Pi.basisFun_apply, Pi.single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro j _ hne
    simp [hne]
  · simp

/-- Contract a direction matrix against a kernel vector and a covector
in socle-dual coordinates. The resulting functional is represented by
the actual product of the two vectors, not a free coefficient model. -/
public theorem f03CappedMultiplicationConormal_apply (cap : F06Exponent n)
    (a b c : Nat) (h : a+b+c = f06Weight cap)
    (u : F06LayerIndex cap a → K) (v : F06LayerIndex cap c → K)
    (z : F06LayerIndex cap b → K) :
    f03CappedProductFunctional cap b (a+c) (by omega)
        (f06LayerRepresentative cap a u * f06LayerRepresentative cap c v) z =
      ∑ t : F06LayerIndex cap (a+b),
        ((f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b z)).mulVec u) t *
          v (f06SocleComplement cap (a+b) c h t) := by
  rw [f03CappedProductFunctional_apply]
  conv_rhs => enter [2, t]; rw [f06LayerProductMatrix_mulVec]
  rw [← f06SoclePairing_retain cap (a+b) c h]
  congr 1
  ac_rfl

/-- The product of a kernel vector and the socle-dual cokernel vector
vanishes on any subspace of directions satisfying the indicated
first-order kernel-to-cokernel condition. -/
public theorem f03CappedMultiplicationConormal_mem (cap : F06Exponent n)
    (a b c : Nat) (h : a+b+c = f06Weight cap)
    (u : F06LayerIndex cap a → K) (v : F06LayerIndex cap c → K)
    (T : Subspace K (F06LayerIndex cap b → K))
    (hT : ∀ z ∈ T, (∑ t : F06LayerIndex cap (a+b),
        ((f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b z)).mulVec u) t *
          v (f06SocleComplement cap (a+b) c h t)) = 0) :
    f03CappedProductFunctional cap b (a+c) (by omega)
        (f06LayerRepresentative cap a u * f06LayerRepresentative cap c v) ∈ T.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro z hz
  rw [f03CappedMultiplicationConormal_apply cap a b c h]
  exact hT z hz

/-- Distinct socle complements of surviving leading products impose
independent equations on the directions of the multiplication family.
Each direction must satisfy the first-order contraction for the given
pairs; no conormal pivot or linear independence is assumed. -/
public theorem f03CappedConormalCard_of_leadingProducts (cap : F06Exponent n)
    (o : MonomialOrder (Fin n)) (a b c : Nat) (h : a+b+c = f06Weight cap)
    (T : Subspace K (F06LayerIndex cap b → K)) (hit : Finset (F06LayerIndex cap b))
    (hw : ∀ q ∈ hit, ∃ (u : F06LayerIndex cap a → K) (v : F06LayerIndex cap c → K),
      f06LayerRepresentative cap a u ≠ 0 ∧ f06LayerRepresentative cap c v ≠ 0 ∧
      o.degree (f06LayerRepresentative cap a u) + o.degree (f06LayerRepresentative cap c v) =
        (f06SocleComplement cap b (a+c) (by omega) q).val ∧
      ∀ z ∈ T, (∑ t : F06LayerIndex cap (a+b),
        ((f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b z)).mulVec u) t *
          v (f06SocleComplement cap (a+b) c h t)) = 0) :
    Module.finrank K T + hit.card ≤ Fintype.card (F06LayerIndex cap b) := by
  classical
  let E := f06SocleComplement cap b (a+c) (by omega)
  let _ : LinearOrder (F06LayerIndex cap b) :=
    LinearOrder.lift' (fun t => o.toSyn (E t).val)
      (o.toSyn.injective.comp (Subtype.val_injective.comp E.injective))
  let coord : Module.Dual K (F06LayerIndex cap b → K) →ₗ[K] (F06LayerIndex cap b → K) :=
    LinearMap.pi fun q => Module.Dual.eval K _ (Pi.basisFun K _ q)
  rw [← Module.finrank_fintype_fun_eq_card (R := K)]
  apply f03ConormalCard T coord hit
  intro q hq
  obtain ⟨u, v, hu, hv, hlead, hT⟩ := hw q hq
  let U := f06LayerRepresentative cap a u
  let V := f06LayerRepresentative cap c v
  let F := f03CappedProductFunctional cap b (a+c) (by omega) (U*V)
  have hdeg : o.degree (U*V) = (E q).val := (o.degree_mul hu hv).trans hlead
  have hF : F ∈ T.dualAnnihilator :=
    f03CappedMultiplicationConormal_mem cap a b c h u v T hT
  have hcoeff (j : F06LayerIndex cap b) : coord F j = (U*V).coeff (E j).val := by
    change F (Pi.basisFun K _ j) = _
    exact f03CappedProductFunctional_basis cap b (a+c) (by omega) (U*V) j
  refine ⟨⟨F,hF⟩, ?_, ?_⟩
  · change coord F q ≠ 0
    rw [hcoeff, ← hdeg]
    exact o.leadingCoeff_ne_zero_iff.mpr (mul_ne_zero hu hv)
  · intro j hj
    change o.toSyn (E q).val < o.toSyn (E j).val at hj
    change coord F j = 0
    rw [hcoeff]
    apply o.coeff_eq_zero_of_lt
    rwa [hdeg]

/-- Under the exact complementary monomial bases, the transpose of
multiplication on degree `a` acts as multiplication on degree `c`. -/
public theorem f03SocleDual_mulVec (cap : F06Exponent n)
    (a b c : Nat) (h : a+b+c = f06Weight cap)
    (w : MvPolynomial (Fin n) K) (v : F06LayerIndex cap c → K)
    (t : F06LayerIndex cap a) :
    ((f06LayerProductMatrix cap a (a+b) w).transpose.mulVec
      (v ∘ f06SocleComplement cap (a+b) c h)) t =
    (f06LayerProductMatrix cap c (b+c) w).mulVec v
      (f06SocleComplement cap a (b+c) (by omega) t) := by
  rw [← f06LayerProductMatrix_dual cap a (a+b) (b+c) c (by omega) h w]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv (f06SocleComplement cap (a+b) c h) _ _ (fun _ => rfl)

/-- For the actual multiplication matrix, the right kernel and its
socle-dual left kernel supply the leading conormal products. `hT`
is the first-order determinantal equation, not a dimension or pivot bound. -/
public theorem f03CappedConormalCard_of_kernelPivots (cap : F06Exponent n)
    (o : MonomialOrder (Fin n)) (a b c : Nat) (h : a+b+c = f06Weight cap)
    (w : MvPolynomial (Fin n) K)
    (T : Subspace K (F06LayerIndex cap b → K)) (hit : Finset (F06LayerIndex cap b))
    (hT : ∀ z ∈ T, ∀ (u : F06LayerIndex cap a → K) (v : F06LayerIndex cap (a+b) → K),
      (f06LayerProductMatrix cap a (a+b) w).mulVec u = 0 →
      (f06LayerProductMatrix cap a (a+b) w).transpose.mulVec v = 0 →
      (∑ t : F06LayerIndex cap (a+b),
        ((f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b z)).mulVec u) t *
          v t) = 0)
    (hw : ∀ q ∈ hit, ∃ (u : F06LayerIndex cap a → K) (v : F06LayerIndex cap c → K),
      (f06LayerProductMatrix cap a (a+b) w).mulVec u = 0 ∧
      (f06LayerProductMatrix cap c (b+c) w).mulVec v = 0 ∧
      f06LayerRepresentative cap a u ≠ 0 ∧ f06LayerRepresentative cap c v ≠ 0 ∧
      o.degree (f06LayerRepresentative cap a u) + o.degree (f06LayerRepresentative cap c v) =
        (f06SocleComplement cap b (a+c) (by omega) q).val) :
    Module.finrank K T + hit.card ≤ Fintype.card (F06LayerIndex cap b) := by
  apply f03CappedConormalCard_of_leadingProducts cap o a b c h T hit
  intro q hq
  obtain ⟨u,v,hu,hv,hu',hv',hlead⟩ := hw q hq
  refine ⟨u,v,hu',hv',hlead,fun z hz => hT z hz u _ hu ?_⟩
  funext t
  exact (f03SocleDual_mulVec cap a b c h w v t).trans
    (congrFun hv (f06SocleComplement cap a (b+c) (by omega) t))

end MultiplicationConormal

section RankDirections

open scoped IntermediateField.algebraAdjoinAdjoin

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- In characteristic zero, the coordinates of a transcendence basis
have independent coordinate derivations on the whole extension. -/
public theorem f03Derivations_at_transcendenceBasis [CharZero K] {ι : Type*} [DecidableEq ι]
    (x : ι → L) (hx : IsTranscendenceBasis K x) (i : ι) :
    ∃ D : Derivation K L L,
      ∀ j, D (x j) = if j = i then 1 else 0 := by
  classical
  let P := MvPolynomial ι K
  let A := Algebra.adjoin K (Set.range x)
  let F := IntermediateField.adjoin K (Set.range x)
  let e : P ≃ₐ[K] A := hx.1.aevalEquiv
  let _ : Algebra P F := ((algebraMap A F).comp e.toRingHom).toAlgebra
  let _ : Algebra P L := ((algebraMap F L).comp (algebraMap P F)).toAlgebra
  let _ : IsScalarTower P F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx_eval (p : P) : algebraMap P L p = MvPolynomial.aeval x p :=
    hx.1.algebraMap_aevalEquiv p
  let _ : IsScalarTower K P L := IsScalarTower.of_algebraMap_eq fun k => by
    rw [hx_eval]
    change algebraMap K L k = MvPolynomial.aeval x (MvPolynomial.C k)
    exact (MvPolynomial.aeval_C x k).symm
  let _ : IsFractionRing P F := IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ => rfl
  let _ : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let _ : Algebra.IsAlgebraic F L := hx.isAlgebraic_field
  let _ : CharZero F := Algebra.charZero_of_charZero K F
  let _ : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let _ : Algebra.FormallyEtale P L := Algebra.FormallyEtale.comp P F L
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K P L
  let B := ((KaehlerDifferential.mvPolynomialBasis K ι).baseChange L).map E
  let D := ((B.coord i).compDer (R := K)) (KaehlerDifferential.D K L)
  have hB (j : ι) : B j = KaehlerDifferential.D K L (x j) := by
    have he := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
      K P L (MvPolynomial.X j)
    rw [hx_eval, MvPolynomial.aeval_X] at he
    change E.symm (KaehlerDifferential.D K L (x j)) = _ at he
    rw [LinearEquiv.symm_apply_eq] at he
    simpa only [B, Module.Basis.map_apply, Module.Basis.baseChange_apply,
      KaehlerDifferential.mvPolynomialBasis_apply] using he.symm
  refine ⟨D,fun j => ?_⟩
  change B.coord i (KaehlerDifferential.D K L (x j)) = _
  rw [← hB]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

private theorem f03Derivation_layerCoeff (cap : F06Exponent n) (b : Nat)
    (D : Derivation K L L) (w : F06LayerIndex cap b → L) (e : F06Exponent n) :
    D ((f06LayerRepresentative cap b w).coeff e) =
      (f06LayerRepresentative cap b (D ∘ w)).coeff e := by
  classical
  change D ((∑ i : F06LayerIndex cap b, MvPolynomial.monomial i.val (w i)).coeff e) =
    ((∑ i : F06LayerIndex cap b, MvPolynomial.monomial i.val (D (w i))).coeff e)
  simp only [MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

private theorem f03Derivation_layerProductMatrix (cap : F06Exponent n) (a b : Nat)
    (D : Derivation K L L) (w : F06LayerIndex cap b → L) :
    (f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b w)).map D =
      f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b (D ∘ w)) := by
  ext t e
  change D ((f06LayerRepresentative cap b w * MvPolynomial.monomial e.val 1).coeff t.val) =
    (f06LayerRepresentative cap b (D ∘ w) * MvPolynomial.monomial e.val 1).coeff t.val
  rw [mul_comm (f06LayerRepresentative cap b w), mul_comm (f06LayerRepresentative cap b (D ∘ w))]
  simp only [MvPolynomial.coeff_monomial_mul', one_mul]
  split
  · exact f03Derivation_layerCoeff cap b D w _
  · exact map_zero D

/-- Directions obtained by differentiating a coefficient point over
its base field. The image is a vector subspace over `L`. -/
@[expose] public def f03CoordinateDerivations {τ : Type*}
    (w : τ → L) : Derivation K L L →ₗ[L] (τ → L) where
  toFun D := D ∘ w
  map_add' D E := by funext i; rfl
  map_smul' x D := by funext i; rfl

/-- Actual coefficient derivations carry at least one independent
direction for each selected transcendence-basis coordinate. -/
private theorem coordinateDerivations_finrank_ge_of_basis [CharZero K]
    {ι τ : Type*} [Fintype ι] [Fintype τ] (w : τ → L)
    (e : ι → τ) (he : IsTranscendenceBasis K (w ∘ e)) :
    (Algebra.trdeg K L).toNat ≤
      Module.finrank L (LinearMap.range (f03CoordinateDerivations (K := K) w)) := by
  classical
  let T := LinearMap.range (f03CoordinateDerivations (K := K) w)
  choose D hD using f03Derivations_at_transcendenceBasis (w ∘ e) he
  let g (i : ι) : T := ⟨D i ∘ w, ⟨D i, rfl⟩⟩
  let Ev : T →ₗ[L] (ι → L) :=
    LinearMap.pi fun i => (LinearMap.proj (e i)).comp T.subtype
  have hg : Ev ∘ g = ⇑(Pi.basisFun L ι) := by
    funext i j
    change D i (w (e j)) = Pi.basisFun L ι i j
    rw [show D i (w (e j)) = _ from hD i j, Pi.basisFun_apply, Pi.single_apply]
  have hli : LinearIndependent L g := LinearIndependent.of_comp Ev (hg ▸ (Pi.basisFun L ι).linearIndependent)
  have hc := congrArg Cardinal.toNat he.lift_cardinalMk_eq_trdeg
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift, Cardinal.mk_fintype ι, Cardinal.toNat_natCast] at hc
  rw [← hc]
  exact hli.fintype_card_le_finrank

public theorem f03CoordinateDerivations_finrank_ge [CharZero K] {τ : Type*} [Fintype τ]
    (w : τ → L) [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L] :
    (Algebra.trdeg K L).toNat ≤
      Module.finrank L (LinearMap.range (f03CoordinateDerivations (K := K) w)) := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range w)
  let _ : Fintype s := ((Set.finite_range w).subset hs).fintype
  choose e he using (fun j : s => hs j.property)
  have heq : w ∘ e = (fun j : s => j.val) := funext he
  exact coordinateDerivations_finrank_ge_of_basis w e (by rw [heq]; exact hb)

@[expose] public def f03CoefficientDirections (cap : F06Exponent n) (b : Nat)
    (w : F06LayerIndex cap b → L) : Derivation K L L →ₗ[L] (F06LayerIndex cap b → L) :=
  f03CoordinateDerivations w

public theorem f03CoefficientDirections_finrank_ge [CharZero K] {ι : Type*} [Fintype ι]
    (cap : F06Exponent n) (b : Nat) (w : F06LayerIndex cap b → L)
    (e : ι → F06LayerIndex cap b) (he : IsTranscendenceBasis K (w ∘ e)) :
    (Algebra.trdeg K L).toNat ≤
      Module.finrank L (LinearMap.range (f03CoefficientDirections (K := K) cap b w)) :=
  coordinateDerivations_finrank_ge_of_basis w e he

/-- The actual differentiated coefficient directions satisfy the
kernel-to-cokernel constraint. The field need not be algebraically closed. -/
public theorem f03CappedDerivationRank_contraction (cap : F06Exponent n) (a b : Nat)
    (w : F06LayerIndex cap b → L) (D : Derivation K L L)
    (u : F06LayerIndex cap a → L) (v : F06LayerIndex cap (a+b) → L)
    (hu : (f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b w)).mulVec u = 0)
    (hv : (f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b w)).transpose.mulVec v = 0) :
    (∑ t : F06LayerIndex cap (a+b),
      ((f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b (D ∘ w))).mulVec u) t *
        v t) = 0 := by
  have h := f03Derivation_mulVec_contract D _ u v hu hv
  rw [f03Derivation_layerProductMatrix] at h
  exact h

/-- A dimension bound on the image of actual coefficient derivations.
The determinantal first-order equation is now proved rather than
assumed; only the surviving leading products need to be supplied. -/
public theorem f03CappedDerivationRankBound (cap : F06Exponent n)
    (o : MonomialOrder (Fin n)) (a b c : Nat) (h : a+b+c = f06Weight cap)
    (w : F06LayerIndex cap b → L) (hit : Finset (F06LayerIndex cap b))
    (hw : ∀ q ∈ hit, ∃ (u : F06LayerIndex cap a → L) (v : F06LayerIndex cap c → L),
      (f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b w)).mulVec u = 0 ∧
      (f06LayerProductMatrix cap c (b+c) (f06LayerRepresentative cap b w)).mulVec v = 0 ∧
      f06LayerRepresentative cap a u ≠ 0 ∧ f06LayerRepresentative cap c v ≠ 0 ∧
      o.degree (f06LayerRepresentative cap a u) + o.degree (f06LayerRepresentative cap c v) =
        (f06SocleComplement cap b (a+c) (by omega) q).val) :
    Module.finrank L (LinearMap.range (f03CoefficientDirections (K := K) cap b w)) +
      hit.card ≤ Fintype.card (F06LayerIndex cap b) := by
  apply f03CappedConormalCard_of_kernelPivots cap o a b c h _ _ hit _ hw
  intro z hz u v hu hv
  obtain ⟨D, rfl⟩ := hz
  exact f03CappedDerivationRank_contraction cap a b w D u v hu hv

/-- Actual affine bound for a coefficient point in characteristic zero.
The extension may be algebraic over the field generated by the full
coefficient point. No tangent-space dimension hypothesis is needed. -/
public theorem f03CappedRankPoint_trdeg_add_le [CharZero K] (cap : F06Exponent n)
    (o : MonomialOrder (Fin n)) (a b c : Nat) (h : a+b+c = f06Weight cap)
    (w : F06LayerIndex cap b → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L]
    (hit : Finset (F06LayerIndex cap b))
    (hw : ∀ q ∈ hit, ∃ (u : F06LayerIndex cap a → L) (v : F06LayerIndex cap c → L),
      (f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b w)).mulVec u = 0 ∧
      (f06LayerProductMatrix cap c (b+c) (f06LayerRepresentative cap b w)).mulVec v = 0 ∧
      f06LayerRepresentative cap a u ≠ 0 ∧ f06LayerRepresentative cap c v ≠ 0 ∧
      o.degree (f06LayerRepresentative cap a u) + o.degree (f06LayerRepresentative cap c v) =
        (f06SocleComplement cap b (a+c) (by omega) q).val) :
    (Algebra.trdeg K L).toNat + hit.card ≤ Fintype.card (F06LayerIndex cap b) := by
  have htr := f03CoordinateDerivations_finrank_ge (K := K) w
  exact (Nat.add_le_add_right htr _).trans (f03CappedDerivationRankBound (K := K) cap o a b c h w hit hw)

end RankDirections

#print axioms f03CappedProductFunctional_apply
#print axioms f03CappedMultiplicationConormal_apply
#print axioms f03CappedMultiplicationConormal_mem
#print axioms f03CappedConormalCard_of_leadingProducts
#print axioms f03SocleDual_mulVec
#print axioms f03CappedConormalCard_of_kernelPivots
#print axioms f03Derivations_at_transcendenceBasis
#print axioms f03CoefficientDirections_finrank_ge
#print axioms f03CappedDerivationRank_contraction
#print axioms f03CappedDerivationRankBound
#print axioms f03CappedRankPoint_trdeg_add_le

end PublicationFormalization.H1053
