module

public import PublicationFormalization.H1053.F05B5AnnihilatorBounds
public import PublicationFormalization.H1053.F05SquareQuadraticStratum
public import PublicationFormalization.H1053.F05StandardMonomials
public import PublicationFormalization.H1053.F05MixedDirectPadding
public import PublicationFormalization.H1053.F06B9Assembly
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

local notation "cs" => (List.replicate 11 1)

public noncomputable def f05B5SquarefreeElevenCap : F06Exponent 11 := exponentOfList 11 cs

local notation "cap" => f05B5SquarefreeElevenCap

private theorem capsList : List.ofFn (fun i => cap i) = cs := listOfExponent (by decide)

public theorem f05B5SquarefreeEleven_weight : f06Weight cap = 11 :=
  (f06Weight_capsList (List.replicate 11 1)).trans (by decide +kernel)

private theorem cap_one (i : Fin 11) : cap i = 1 := by
  have hi : cap i = (cs[i.val]?).getD 0 :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin 11 => (cs[j.val]?).getD 0)) i
  rw [hi, List.getElem?_replicate_of_lt i.isLt, Option.getD_some]

private theorem card2 : Fintype.card (F06LayerIndex cap 2) = 55 := by
  rw [f05LayerCard_ofFn, capsList]
  decide +kernel

private theorem card3 : Fintype.card (F06LayerIndex cap 3) = 165 := by
  rw [f05LayerCard_ofFn, capsList]
  decide +kernel

private theorem residualRun : (f06Powers cs 3).all (fun d =>
    decide (28 ≤ ((f06CountVector (f06Complement cs d) 2)[2]?).getD 0)) = true := by
  decide +kernel

private theorem residual_ge (d : F06Exponent 11) (hd : d ∈ f06Support cap 3) :
    28 ≤ f06PowerCount (List.ofFn fun i => (cap - d) i) 2 := by
  have hm := (f06Powers_supportOfFn cap d 3).mpr hd
  rw [capsList] at hm
  have h : 28 ≤ ((f06CountVector (f06Complement cs (List.ofFn fun i => d i)) 2)[2]?).getD 0 :=
    of_decide_eq_true (List.all_eq_true.mp residualRun _ hm)
  rw [f06CountVector_at _ (show 2 ≤ 2 from le_rfl)] at h
  have hc : List.ofFn (fun i => (cap - d) i) = f06Complement cs (List.ofFn fun i => d i) := by
    rw [← capsList]
    unfold f06Complement
    apply List.ext_getElem (by simp)
    intro j _ _
    rw [List.getElem_ofFn, List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, Finsupp.tsub_apply]
  rwa [hc]

/-- A nonzero cubic vector gives quadratic rank at least 28; this uses
the residual degree-two layer of its leading monomial, not an extremal
shadow theorem. -/
public theorem f05B5SquarefreeEleven_quadraticRank_ge {K : Type*} [Field K]
    (w : F06LayerIndex cap 3 → K) (hw : w ≠ 0) :
    28 ≤ (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank := by
  let P := f06LayerRepresentative cap 3 w
  let o : MonomialOrder (Fin 11) := MonomialOrder.lex
  have hp : P ≠ 0 := f05Rep_ne_zero cap 3 w hw
  have h := f05RepSupport_mem cap 3 w _ ((o.degree_mem_support_iff P).mpr hp)
  have he := f05LeadingMonomial_residualCap_rankLower cap o 2 3 P hp
    (f06LayerRepresentative_homogeneous cap 3 w) ((f06MemSupport _ _ _).mp h).1
  rw [f05LayerCard_ofFn] at he
  exact (residual_ge _ h).trans he

/-- For at most two quadratic blocks, even this weaker leading-monomial
rank suffices for the squarefree exceptional stratum: a quadratic
kernel dimension at most 27 never exhausts the strict margin. -/
public theorem f05B5SquarefreeEleven_smallMargin (k m l p : Nat)
    (hk : k ≤ 27) (hm : m ≤ 2) (hD : 165 ≤ m * 55 + l * 11 + p) :
    (55 - k) + (165 - 84 - 1) < m * (55 - k) + l * 11 + p := by
  interval_cases m <;> omega

private theorem kernelRank {K : Type*} [Field K] (w : F06LayerIndex cap 3 → K) :
    (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank +
      Module.finrank K (f05CubicQuadraticKernel cap w) = 55 := by
  exact (f05CubicQuadraticKernel_rank_add cap w).trans card2

private theorem fullSquareSupport {K : Type*} [Field K]
    (w : F06LayerIndex cap 3 → K) (v : f05CubicQuadraticKernel cap w)
    (e : F06LayerIndex cap 2) (he : ¬ e.val ≤ f05SquareCap cap) : v.val e = 0 := by
  have hb : f05SquareCap cap = cap := by
    ext i
    rw [f05SquareCap_apply, cap_one i]
    rfl
  exact (he (hb.symm ▸ ((f06MemSupport _ _ 2).mp e.property).1)).elim

/-- The difficult square-only stratum is excluded for every cover of
width 165 with fewer than three quadratic blocks. No tangent estimate
or extremal-shadow result is used in this branch. -/
public theorem f05B5SquarefreeEleven_avoidSmallQuadraticKernel {K : Type*} [Field K] [Infinite K]
    (m l p : Nat) (hm : m ≤ 2) (hD : 165 ≤ m * 55 + l * 11 + p) :
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ P : MvPolynomial (Fin (Fintype.card L)) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
        Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) = 0 →
        0 < Module.finrank K (f05CubicQuadraticKernel cap w) →
        (f05MixedSocleConstraints cap a 3 w).mulVec (z ∘ f.symm) ≠ 0 := by
  let eligible (w : F06LayerIndex cap 3 → K) :=
    Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) = 0 ∧
      0 < Module.finrank K (f05CubicQuadraticKernel cap w)
  have hsmall (w : F06LayerIndex cap 3 → K) (hw : w ≠ 0) (he : eligible w) :
      let q := (List.ofFn fun i => cap i).count 1
      let c := (List.ofFn fun i => cap i).count 2
      let k := Module.finrank K (f05CubicQuadraticKernel cap w)
      (q.choose 2 - k) + (Fintype.card (F06LayerIndex cap 3) - ((11 - 2).choose 3 + c * (11 - 2 - 1)) - 1) <
        (f05MixedSocleConstraints cap (f05QuadraticMixedDegrees m l p) 3 w).rank := by
    dsimp only
    let k := Module.finrank K (f05CubicQuadraticKernel cap w)
    have hR := f05B5SquarefreeEleven_quadraticRank_ge w hw
    have hRank := kernelRank w
    have hk : k ≤ 27 := by dsimp [k]; omega
    have hs : Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) = 0 := he.1
    rw [f05QuadraticMixedConstraints_rank cap 3 m l p w hw,
      f05DegreeOne_rank_eq_linearKernel cap 3 w (fun i => (cap_one i).ge), hs, Nat.sub_zero]
    have hn : (List.count 1 cs).choose 2 = 55 := by decide +kernel
    have hL : (11 - 2).choose 3 + List.count 2 cs * (11 - 2 - 1) = 84 := by decide +kernel
    rw [capsList, card3, hn, hL]
    have hr : (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank = 55 - k := by
      dsimp [k]
      omega
    rw [hr]
    simpa only [Nat.mul_comm] using f05B5SquarefreeEleven_smallMargin k m l p hk hm hD
  obtain ⟨P, hP, hx, hAvoid⟩ := f05CubicSquareStratum_avoid cap (f05QuadraticMixedDegrees m l p)
    (fun i => (cap_one i).ge) (fun i => by rw [cap_one]; decide)
    (fun i j _ hj => (by rw [cap_one] at hj; contradiction)) eligible
    (fun w _ he => ⟨he.2, fullSquareSupport w⟩) hsmall
  exact ⟨P, hP, hx, fun z hz w hw hs hk => hAvoid z hz w hw ⟨hs,hk⟩⟩

private theorem avoidExtreme {K : Type*} [Field K] [Infinite K]
    (m l p : Nat) (hD : 165 ≤ m * 55 + l * 11 + p) :
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ P : MvPolynomial (Fin (Fintype.card L)) K, P ≠ 0 ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
        (0 < Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) ∨
          Module.finrank K (f05CubicQuadraticKernel cap w) = 0) →
        (f05MixedSocleConstraints cap a 3 w).mulVec (z ∘ f.symm) ≠ 0 := by
  let eligible (w : F06LayerIndex cap 3 → K) :=
    0 < Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) ∨
      Module.finrank K (f05CubicQuadraticKernel cap w) = 0
  have hbound (w : F06LayerIndex cap 3 → K) (hw : w ≠ 0) (he : eligible w) :
      let U := LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin
      let s := Module.finrank K U
      s * (11 - s) + (Module.finrank K (f06LinearAnnihilator cap 3 U) - 1) <
        (f05MixedSocleConstraints cap (f05QuadraticMixedDegrees m l p) 3 w).rank := by
    let U := LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin
    let s := Module.finrank K U
    let W := f06LinearAnnihilator cap 3 U
    let r := (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank
    change s * (11 - s) + (Module.finrank K W - 1) < _
    rw [f05QuadraticMixedConstraints_rank cap 3 m l p w hw,
      f05DegreeOne_rank_eq_linearKernel cap 3 w (fun i => (cap_one i).ge)]
    change _ < m * r + l * (11 - s) + p
    by_cases hs : 0 < s
    · have hmem : w ∈ W := by
        intro v
        exact (f06FixedWLinearMatrix_mem_ker cap 3 w v.val).mp v.property
      have hWpos : 0 < Module.finrank K W :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w,hmem⟩, fun e => hw (congrArg Subtype.val e)⟩
      have hs3 : s ≤ 3 := by
        by_contra! hs'
        exact (Nat.ne_of_gt hWpos) (f06LinearAnnihilator_zero_above_dimension cap 3 U
          (fun i => (cap_one i).ge) hs')
      have hu := f05B5LinearAnnihilator_upper cap 3 (by decide) (fun i => Or.inl (cap_one i)) U
      rw [capsList] at hu
      change Module.finrank K W ≤ f05B5CoordinateMax 11 0 3 s at hu
      have h54 : s * (11 - s) + (f05B5CoordinateMax 11 0 3 s - 1) ≤ 54 := by
        have ha : ∀ i : Fin 4, 0 < i.val →
            i.val * (11 - i.val) + (f05B5CoordinateMax 11 0 3 i.val - 1) ≤ 54 := by decide +kernel
        exact ha ⟨s, Nat.lt_succ_of_le hs3⟩ hs
      have hwr := Nat.sub_le_sub_right hu 1
      have hm := Nat.mul_le_mul_left m (f05B5SquarefreeEleven_quadraticRank_ge w hw)
      change m * 28 ≤ m * r at hm
      have hl := Nat.mul_le_mul_left l (show 8 ≤ 11 - s by omega)
      omega
    · have hs0 : s = 0 := by omega
      have hk : Module.finrank K (f05CubicQuadraticKernel cap w) = 0 := he.resolve_left hs
      have hr := kernelRank w
      change r + Module.finrank K (f05CubicQuadraticKernel cap w) = 55 at hr
      have hr' : r = 55 := by omega
      have hW := Submodule.finrank_le W
      rw [Module.finrank_fintype_fun_eq_card, card3] at hW
      rw [hs0, hr', Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      omega
  obtain ⟨P, hp, _, hAvoid⟩ := f05MixedSocleConstraints_avoidLinearStrata cap
    (f05QuadraticMixedDegrees m l p) 3 eligible hbound
  exact ⟨P, hp, hAvoid⟩

/-- At most two quadratic blocks: all nonzero cubic dual vectors are
avoided by a single coefficient choice for the actual mixed equations. -/
public theorem f05B5SquarefreeEleven_avoidSmallCover {K : Type*} [Field K] [Infinite K]
    (m l p : Nat) (hm : m ≤ 2) (hD : 165 ≤ m * 55 + l * 11 + p) :
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    let f : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    ∃ z : Fin (Fintype.card L) → K, ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
      (f05MixedSocleConstraints cap a 3 w).mulVec (z ∘ f.symm) ≠ 0 := by
  obtain ⟨P, hP, h₁⟩ := avoidExtreme (K := K) m l p hD
  obtain ⟨Q, hQ, _, h₂⟩ := f05B5SquarefreeEleven_avoidSmallQuadraticKernel (K := K) m l p hm hD
  have hex : ∃ z, MvPolynomial.eval z (P * Q) ≠ 0 := by
    by_contra! hz
    apply mul_ne_zero hP hQ
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    exact hz z
  obtain ⟨z, hz⟩ := hex
  rw [map_mul, mul_ne_zero_iff] at hz
  refine ⟨z, fun w hw => ?_⟩
  by_cases hs : 0 < Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin)
  · exact h₁ z hz.1 w hw (.inl hs)
  · by_cases hk : Module.finrank K (f05CubicQuadraticKernel cap w) = 0
    · exact h₁ z hz.1 w hw (.inr hk)
    · exact h₂ z hz.2 w hw (by omega) (Nat.pos_of_ne_zero hk)

/-- The checked avoidance is equivalent to surjectivity of the actual
degree-eight relation matrix, not just to a bound on an auxiliary system. -/
public theorem f05B5SquarefreeEleven_smallCoverSurjective {K : Type*} [Field K] [Infinite K]
    (m l p : Nat) (hm : m ≤ 2) (hD : 165 ≤ m * 55 + l * 11 + p)
    (d : Fin m ⊕ (Fin l ⊕ Fin p) → Nat) (hT : 3 + 8 = f06Weight cap)
    (hd : ∀ i, 3 + f05QuadraticMixedDegrees m l p i + d i = f06Weight cap) :
    let a := f05QuadraticMixedDegrees m l p
    ∃ z : F05SocleCoefficientIndex cap 3 a → K,
      Function.Surjective (f05MixedRelationMatrix cap a d 3 8 hT hd z).mulVec := by
  let a := f05QuadraticMixedDegrees m l p
  let L := F05SocleCoefficientIndex cap 3 a
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  obtain ⟨z, hz⟩ := f05B5SquarefreeEleven_avoidSmallCover (K := K) m l p hm hD
  exact ⟨z ∘ e.symm, (f05MixedRelationMatrix_surjective_iff cap a d 3 8 hT hd _).mpr hz⟩

private theorem smallColumnCard (m l p : Nat) :
    Fintype.card (F05SocleConditionIndex cap (f05QuadraticMixedDegrees m l p)) = m * 55 + l * 11 + p := by
  classical
  have hc₀ : Fintype.card (F06LayerIndex cap 0) = 1 := by
    rw [f05LayerCard_ofFn, capsList]
    decide +kernel
  have hc₁ : Fintype.card (F06LayerIndex cap 1) = 11 := by
    rw [f05LayerCard_ofFn, capsList]
    decide +kernel
  rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ _i : Fin m, Fintype.card (F06LayerIndex cap 2)) +
    ((∑ _i : Fin l, Fintype.card (F06LayerIndex cap 1)) + (∑ _i : Fin p, Fintype.card (F06LayerIndex cap 0))) = _
  rw [card2, hc₁, hc₀]
  simp [Finset.sum_const, add_assoc]

/-- The small-multiplicity construction now supplies full rank even when
the original list has fewer than 165 columns. -/
public theorem f05B5SquarefreeEleven_smallMaximalRank {K : Type*} [Field K] [Infinite K]
    (m l p : Nat) (hm : m ≤ 2)
    (d : Fin m ⊕ (Fin l ⊕ Fin p) → Nat) (hT : 3 + 8 = f06Weight cap)
    (hd : ∀ i, 3 + f05QuadraticMixedDegrees m l p i + d i = f06Weight cap) :
    let a := f05QuadraticMixedDegrees m l p
    ∃ z : F05SocleCoefficientIndex cap 3 a → K,
      (f05MixedRelationMatrix cap a d 3 8 hT hd z).rank = min 165 (m * 55 + l * 11 + p) := by
  let a := f05QuadraticMixedDegrees m l p
  have hcover (h : Nat) (hh : Fintype.card (F06LayerIndex cap 3) ≤
      Fintype.card (F05SocleConditionIndex cap a) + h) :
      ∃ v : F05SocleCoefficientIndex cap 3 (f05AppendDirectMultipliers a h) → K,
        Function.Surjective (f05MixedRelationMatrix cap (f05AppendDirectMultipliers a h)
          (f05AppendDirectDegrees d 8 h) 3 8 hT (f05AppendDirectWeight cap a d 3 8 h hT hd) v).mulVec := by
    let b := f05QuadraticMixedDegrees m l (p + h)
    let E : (Fin m ⊕ (Fin l ⊕ Fin p)) ⊕ Fin h ≃ Fin m ⊕ (Fin l ⊕ Fin (p + h)) :=
      (Equiv.sumAssoc _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).trans
          (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))
    have hb : ∀ i, b (E i) = f05AppendDirectMultipliers a h i := by
      rintro ((i | (i | i)) | i) <;> rfl
    have hw : 165 ≤ m * 55 + l * 11 + (p + h) := by
      rw [card3, smallColumnCard] at hh
      omega
    obtain ⟨v, hv⟩ := f05B5SquarefreeEleven_avoidSmallCover (K := K) m l (p + h) hm hw
    let e : Fin (Fintype.card (F05SocleCoefficientIndex cap 3 b)) ≃ F05SocleCoefficientIndex cap 3 b :=
      (Fintype.equivFin _).symm
    obtain ⟨z, hz⟩ := f05MixedAvoid_reindex cap (f05AppendDirectMultipliers a h) b 3 E hb (v ∘ e.symm) hv
    exact ⟨z, (f05MixedRelationMatrix_surjective_iff _ _ _ _ _ hT _ z).mpr hz⟩
  obtain ⟨z, hz⟩ := f05MixedMaximalRank_of_directCover cap a d 3 8 hT hd hcover
  rw [card3, smallColumnCard] at hz
  exact ⟨z, hz⟩

/-- The small-multiplicity rank theorem as the degree-eight witness of
the Hilbert-series assembly, for the three standard block families. -/
public theorem f05B5SquarefreeEleven_smallActiveWitness {K : Type*} [Field K] [Infinite K]
    (m l p : Nat) (hm : m ≤ 2) :
    F06LateRankWitness K cs (fun i => 3 + f05QuadraticMixedDegrees m l p i) 8 := by
  let a := f05QuadraticMixedDegrees m l p
  let d := fun i => 8 - a i
  have hT : 3 + 8 = f06Weight cap := f05B5SquarefreeEleven_weight.symm
  have hd : ∀ i, 3 + a i + d i = f06Weight cap := by
    rw [f05B5SquarefreeEleven_weight]
    rintro (i | (i | i)) <;> rfl
  obtain ⟨z, hz⟩ := f05B5SquarefreeEleven_smallMaximalRank (K := K) m l p hm d hT hd
  let g := f05MixedFamily cap a d 3 hd z
  have hdegree (i : Fin m ⊕ (Fin l ⊕ Fin p)) : List.sum cs - (3 + a i) = d i := by
    cases i with
    | inl i => rfl
    | inr i => cases i <;> rfl
  have hfn : (fun i => List.sum cs - (3 + a i)) = d := funext hdegree
  refine ⟨g, fun i => ?_, ?_⟩
  · change (g i).IsHomogeneous (List.sum cs - (3 + a i))
    rw [hdegree]
    exact f05MixedFamily_homogeneous cap a d 3 hd z i
  · change Module.finrank K (f06LayerRelations cap 8 g (fun i => List.sum cs - (3 + a i))) = _
    rw [hfn, ← f05MixedRelationMatrix_rank_eq_relations cap a d 3 8 hT hd z, hz]
    have h8 : f06PowerCount cs 8 = 165 := by decide +kernel
    rw [h8]
    congr 1
    unfold lateRankLoad
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change m * 55 + l * 11 + p =
      (∑ _i : Fin m, f06PowerCount cs 2) +
        ((∑ _i : Fin l, f06PowerCount cs 1) + (∑ _i : Fin p, f06PowerCount cs 0))
    have h0 : f06PowerCount cs 0 = 1 := by decide +kernel
    have h1 : f06PowerCount cs 1 = 11 := by decide +kernel
    have h2 : f06PowerCount cs 2 = 55 := by decide +kernel
    rw [h0, h1, h2]
    simp [Finset.sum_const, add_assoc]

end PublicationFormalization.H1053
