module

public import PublicationFormalization.H1053.AllCubicUniformCoupling
public import PublicationFormalization.H1053.AllCubicMonomialIndex
public import PublicationFormalization.H1053.CappedLeadingShadow
public import PublicationFormalization.H1053.CappedShadowFromAveraging
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

/-- Every target index is the top complement of a unique monomial of
degree u. In particular we use the same uniform law on all h_u targets. -/
public noncomputable def h1053AllCubicComplement (n u : Nat) (hu : u ≤ 2*n) :
    H1053CubicTypedLayer n u ≃ F06LayerIndex (h1053AllCubicCap n) (2*n-u) :=
  (h1053AllCubicIndex n u).trans (f06SocleComplement _ _ _ (by
    rw [h1053AllCubicCap_weight]; omega))

/-- The manuscript's all-cubic shadow estimate for arbitrary subspaces
in the two true capped quotient layers. The premise states containment
on the standard monomial basis of A_e, which is sufficient by linearity. -/
public theorem h1053AllCubicShadow_manuscript
    {K : Type*} [Field K] {n B u a : Nat} (hB : 2*B < 2*n) (hu : u<B)
    (ha : a ≤ B-u) (o : MonomialOrder (Fin n))
    (U : Submodule K (F06LayerIndex (h1053AllCubicCap n) a → K))
    (S : Submodule K (F06LayerIndex (h1053AllCubicCap n) (2*n-u) → K))
    (closed : ∀ (v : F06LayerIndex (h1053AllCubicCap n) a → K), v ∈ U →
      ∀ q : F06LayerIndex (h1053AllCubicCap n) (2*n-u-a),
        (fun t => (f06LayerRepresentative _ a v * MvPolynomial.monomial q.val 1).coeff t.val) ∈ S)
    (ht : (Module.finrank K S : ℝ) / (Fintype.card (F06LayerIndex (h1053AllCubicCap n) u) : ℝ) < 1) :
    let v := (Module.finrank K U : ℝ) / (Fintype.card (F06LayerIndex (h1053AllCubicCap n) a) : ℝ)
    let t := (Module.finrank K S : ℝ) / (Fintype.card (F06LayerIndex (h1053AllCubicCap n) u) : ℝ)
    let L := (a : ℝ)*u/(((n : ℝ)-a)*((n : ℝ)-u))
    v ≤ L*t / (1-t+L*t) ∧ L < 1 ∧ (a=0 → L=0) := by
  classical
  intro v t L
  let cap := h1053AllCubicCap n
  have hsum : a+u<n := by omega
  let E := h1053AllCubicIndex n a
  let F := h1053AllCubicComplement n u (by omega)
  let P := h1053CappedPivot cap o U
  let Q := h1053CappedPivot cap o S
  let A := P.map E.symm.toEmbedding
  let D := Q.map F.symm.toEmbedding
  have hA : A.card = Module.finrank K U := by
    rw [Finset.card_map, h1053CappedPivot_card]
  have hD : D.card = Module.finrank K S := by
    rw [Finset.card_map, h1053CappedPivot_card]
  have heA := Fintype.card_congr E
  have heU := Fintype.card_congr (h1053AllCubicIndex n u)
  have hc := (h1053DisjointSupports_global_coefficients (s:=a) (j:=u) le_rfl le_rfl hsum)
  have hzero (y : H1053CubicTypedLayer n u) (hy : y ∉ D) :
      h1053CubicCoupling n a u (f05FiniteIndicator A) y = 0 := by
    apply h1053CubicCoupling_zero
    intro x hdis
    by_cases hx : x ∈ A
    · have hxp : E x∈P := by
        obtain ⟨z,hz,hzy⟩ := Finset.mem_map.mp hx
        simpa [←hzy] using hz
      have hxy : (E x).val ≤ (F y).val := by
        change (E x).val ≤ (f06SocleComplement _ _ _ _
          (h1053AllCubicIndex n u y)).val
        rw [f06SocleComplement_val]
        exact h1053AllCubicIndex_le_complement x y hdis
      have hyq := h1053CappedPivot_shadow cap o U S closed hxp hxy
      have hyD : y∈D := Finset.mem_map.mpr ⟨F y,hyq,F.symm_apply_apply _⟩
      exact (hy hyD).elim
    · simp [f05FiniteIndicator,hx]
  have hh := h1053Shadow_bound_of_averaging (h1053CubicCoupling n a u) hc.1
    (h1053CubicTypedLayer_positive (show a<n by omega))
    (h1053CubicTypedLayer_positive (show u<n by omega))
    (h1053CubicCoupling_contracts n a u hsum) A D hzero
    (by rw [hD,heU]; exact ht)
  dsimp only at hh
  rw [hA,hD,heA,heU] at hh
  refine ⟨hh,hc.2.2,?_⟩
  intro h
  simp [L,h]

#print axioms h1053AllCubicShadow_manuscript

end PublicationFormalization.H1053
