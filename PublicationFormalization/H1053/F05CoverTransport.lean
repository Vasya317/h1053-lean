module

public import PublicationFormalization.H1053.F05MixedDirectPadding
public import PublicationFormalization.H1053.F05MixedPointBridge

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- A coefficient choice with no nonzero annihilator in the actual
bounded layer. All generator occurrences have independent slots. -/
@[expose] public def F05LayerCoverPoint (K : Type*) [Field K] (cap : F06Exponent n) (u : Nat)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Nat) : Prop :=
  ∃ z : F05SocleCoefficientIndex cap u a → K,
    ∀ w : F06LayerIndex cap u → K, w ≠ 0 → (f05MixedSocleConstraints cap a u w).mulVec z ≠ 0

private theorem point_of_spanning_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cap : F06Exponent n) (u T : Nat) (a d : ι → Nat)
    (hT : u + T = f06Weight cap) (hd : ∀ i, u + a i + d i = f06Weight cap)
    (g : ι → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).IsHomogeneous (d i))
    (h : Fintype.card (F06LayerIndex cap u) ≤ Module.finrank K (f06LayerRelations cap T g d)) :
    F05LayerCoverPoint K cap u a := by
  obtain ⟨z,hz⟩ := f05MixedPoint_rank_of_family cap a d u T hT hd g hg
  refine ⟨z,(f05MixedRelationMatrix_surjective_iff cap a d u T hT hd z).mp ?_⟩
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  exact le_antisymm (Matrix.rank_le_card_height _) (hz ▸ h)

private theorem span_at_cover {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cap : F06Exponent n) (u T : Nat) (a d : ι → Nat)
    (hT : u + T = f06Weight cap) (hd : ∀ i, u + a i + d i = f06Weight cap)
    (z : F05SocleCoefficientIndex cap u a → K)
    (hz : ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
      (f05MixedSocleConstraints cap a u w).mulVec z ≠ 0) :
    Fintype.card (F06LayerIndex cap u) =
      Module.finrank K (f06LayerRelations cap T (f05MixedFamily cap a d u hd z) d) := by
  rw [← f05MixedRelationMatrix_rank_eq_relations cap a d u T hT hd z]
  exact (Matrix.mulVec_surjective_iff_rank_eq_card.mp
    ((f05MixedRelationMatrix_surjective_iff cap a d u T hT hd z).mpr hz)).symm

/-- Extra occurrences can be assigned zero. The retained family is an
exact degree-preserving embedding, not just a comparison of widths. -/
public theorem f05CoverPoint_embed {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cap : F06Exponent n) (u : Nat) (a : ι → Nat) (b : κ → Nat)
    (hN : u ≤ f06Weight cap) (hb : ∀ j, u + b j ≤ f06Weight cap)
    (E : ι ↪ κ) (hE : ∀ i, b (E i) = a i)
    (h : F05LayerCoverPoint K cap u a) : F05LayerCoverPoint K cap u b := by
  classical
  let T := f06Weight cap - u
  let d (i : ι) := T - a i
  let f (j : κ) := T - b j
  have hT : u + T = f06Weight cap := by dsimp only [T]; omega
  have hf (j : κ) : u + b j + f j = f06Weight cap := by
    have hh := hb j
    dsimp only [f,T]
    omega
  have hd (i : ι) : u + a i + d i = f06Weight cap := by
    simpa only [f,d,hE] using hf (E i)
  obtain ⟨z,hz⟩ := h
  let g := f05MixedFamily cap a d u hd z
  let G (j : κ) : MvPolynomial (Fin n) K := if hj : ∃ i, E i = j then g hj.choose else 0
  have hG (i : ι) : G (E i) = g i := by
    have hi : ∃ j, E j = E i := ⟨i,rfl⟩
    dsimp only [G]
    rw [dite_eq_left hi, E.injective hi.choose_spec]
  have hg (j : κ) : (G j).IsHomogeneous (f j) := by
    by_cases hj : ∃ i, E i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [hG,show f (E i) = d i by simp [f,d,hE]]
      exact f05MixedFamily_homogeneous cap a d u hd z i
    · dsimp only [G]
      rw [dite_eq_right hj]
      exact MvPolynomial.isHomogeneous_zero (Fin n) K _
  refine point_of_spanning_family cap u T b f hT hf G hg ?_
  rw [span_at_cover cap u T a d hT hd z hz]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,r,hr,rfl⟩
  apply Submodule.subset_span
  refine ⟨E i,r,?_,by rw [hG]⟩
  simpa only [f,d,hE] using hr

/-- Replace every occurrence of a discarded block by one direct column
for each of its old multipliers. The new homogeneous generator is exactly
that old monomial multiple. Every old column is retained verbatim as a
relation, so no independence premise (or shared seed) is needed. -/
public theorem f05CoverPoint_replace_by_direct {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cap : F06Exponent n) (u : Nat) (a : ι → Nat) (b : κ → Nat)
    (hN : u ≤ f06Weight cap) (ha : ∀ i, u + a i ≤ f06Weight cap) (hb : ∀ i, u + b i ≤ f06Weight cap)
    (h : F05LayerCoverPoint K cap u (Sum.elim a b)) :
    F05LayerCoverPoint K cap u (Sum.elim a (fun _ : F05SocleConditionIndex cap b => 0)) := by
  classical
  let Old : ι ⊕ κ → Nat := Sum.elim a b
  let New : ι ⊕ F05SocleConditionIndex cap b → Nat := Sum.elim a (fun _ => 0)
  let T := f06Weight cap - u
  let d (i : ι ⊕ κ) := T - Old i
  let e (i : ι ⊕ F05SocleConditionIndex cap b) := T - New i
  have hT : u + T = f06Weight cap := by dsimp only [T]; omega
  have hd (i : ι ⊕ κ) : u + Old i + d i = f06Weight cap := by
    have hi : u + Old i ≤ f06Weight cap := by cases i with
      | inl i => exact ha i
      | inr i => exact hb i
    dsimp only [d,T]
    omega
  have he (i : ι ⊕ F05SocleConditionIndex cap b) : u + New i + e i = f06Weight cap := by
    cases i with
    | inl i => exact hd (.inl i)
    | inr r => simpa [New,e] using hT
  obtain ⟨z,hz⟩ := h
  let g := f05MixedFamily cap Old d u hd z
  let G : (ι ⊕ F05SocleConditionIndex cap b) → MvPolynomial (Fin n) K :=
    Sum.elim (fun i => g (.inl i)) (fun r => MvPolynomial.monomial r.2.val 1 * g (.inr r.1))
  have hg (i : ι ⊕ F05SocleConditionIndex cap b) : (G i).IsHomogeneous (e i) := by
    rcases i with i | ⟨i,r⟩
    · exact f05MixedFamily_homogeneous cap Old d u hd z (.inl i)
    · have hw := ((f06MemSupport _ _ _).mp r.property).2
      have hw' : r.val.degree = b i := by rw [Finsupp.degree_eq_sum]; exact hw
      have hg' := (MvPolynomial.isHomogeneous_monomial (1 : K) hw').mul
        (f05MixedFamily_homogeneous cap Old d u hd z (.inr i))
      have hj := hb i
      have heq : b i + d (.inr i) = e (.inr ⟨i,r⟩) := by dsimp [d,e,Old,New,T]; omega
      rw [← heq]
      exact hg'
  refine point_of_spanning_family cap u T New e hT he G hg ?_
  rw [span_at_cover cap u T Old d hT hd z hz]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,r,hr,rfl⟩
  apply Submodule.subset_span
  rcases j with i | i
  · exact ⟨.inl i,r,hr,rfl⟩
  · have hi := hb i
    have hdeg : T - d (.inr i) = b i := by dsimp [d,Old,T]; omega
    rw [hdeg] at hr
    let I : F05SocleConditionIndex cap b := ⟨i,⟨r,hr⟩⟩
    have hz : (0 : F06Exponent n) ∈ f06Support cap (T - e (.inr I)) := by
      exact (f06MemSupport _ _ _).mpr ⟨zero_le, by simp [f06Weight,e,New]⟩
    refine ⟨.inr I,0,hz,?_⟩
    change _ = f06LayerProjection cap T (MvPolynomial.monomial 0 1 *
      (MvPolynomial.monomial r 1 * g (.inr i)))
    rw [MvPolynomial.monomial_zero',MvPolynomial.C_1,one_mul]

@[expose] public def F05ThreeBlockCoverPoint (K : Type*) [Field K] (cap : F06Exponent n)
    (u m l p : Nat) : Prop := F05LayerCoverPoint K cap u (f05QuadraticMixedDegrees m l p)

public theorem f05ThreeBlockCoverPoint_mono (cap : F06Exponent n) (u m l p M L P : Nat)
    (hN : u + 2 ≤ f06Weight cap) (hm : m ≤ M) (hl : l ≤ L) (hp : p ≤ P)
    (h : F05ThreeBlockCoverPoint K cap u m l p) : F05ThreeBlockCoverPoint K cap u M L P := by
  let E := (Fin.castLEEmb hm).sumMap ((Fin.castLEEmb hl).sumMap (Fin.castLEEmb hp))
  apply f05CoverPoint_embed cap u _ _ (by omega) _ E _ h
  · rintro (i | (i | i)) <;> simp only [f05QuadraticMixedDegrees] <;> omega
  · rintro (i | (i | i)) <;> rfl

private def splitLinear (m l r p : Nat) :
    (Fin m ⊕ (Fin l ⊕ Fin p)) ⊕ Fin r ≃ Fin m ⊕ (Fin (l + r) ⊕ Fin p) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (
      (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))))

/-- Replacing `r` linear blocks needs exactly `r` times the dimension of
the degree-one layer many direct blocks, not `r` replacement generators. -/
public theorem f05ThreeBlockCoverPoint_replaceLinear (cap : F06Exponent n) (u m l r p : Nat)
    (hN : u + 2 ≤ f06Weight cap) (h : F05ThreeBlockCoverPoint K cap u m (l + r) p) :
    F05ThreeBlockCoverPoint K cap u m l (p + r * Fintype.card (F06LayerIndex cap 1)) := by
  classical
  let a := f05QuadraticMixedDegrees m l p
  let b : Fin r → Nat := fun _ => 1
  let c := f05QuadraticMixedDegrees m (l + r) p
  have h₀ : F05LayerCoverPoint K cap u (Sum.elim a b) := by
    obtain ⟨v,hv⟩ := h
    exact f05MixedAvoid_reindex cap (Sum.elim a b) c u (splitLinear m l r p)
      (by rintro (((i | (i | i))) | i) <;> rfl) v hv
  have h₁ : F05LayerCoverPoint K cap u (Sum.elim a (fun _ : F05SocleConditionIndex cap b => 0)) :=
    f05CoverPoint_replace_by_direct cap u a b (by omega)
      (by rintro (i | (i | i)) <;> simp only [a,f05QuadraticMixedDegrees] <;> omega)
      (by intro i; dsimp only [b]; omega) h₀
  let count := r * Fintype.card (F06LayerIndex cap 1)
  let E : F05SocleConditionIndex cap b ≃ Fin count := Fintype.equivOfCardEq (by
    change Fintype.card (Σ _ : Fin r, F06LayerIndex cap 1) = Fintype.card (Fin count)
    rw [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id])
  let F : ((Fin m ⊕ (Fin l ⊕ Fin p)) ⊕ F05SocleConditionIndex cap b) ≃
      (Fin m ⊕ (Fin l ⊕ Fin (p + count))) :=
    (Equiv.sumCongr (Equiv.refl _) E).trans ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))))
  let d := f05QuadraticMixedDegrees m l (p + count)
  have hd (j) : d (F j) = Sum.elim a (fun _ : F05SocleConditionIndex cap b => 0) j := by
    rcases j with ((i | (i | i)) | i) <;> rfl
  obtain ⟨v,hv⟩ := h₁
  exact f05MixedAvoid_reindex cap d _ u F.symm (fun j => by simpa using (hd (F.symm j)).symm) v hv

end PublicationFormalization.H1053
