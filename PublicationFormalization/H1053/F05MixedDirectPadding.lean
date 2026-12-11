module

public import PublicationFormalization.H1053.F05MixedSocleConstraints
public import PublicationFormalization.H1053.F05CubicWindows

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K ι : Type*} [Field K]

/-- Appended direct blocks have multiplier degree zero and actual
homogeneous generator degree equal to the target. -/
@[expose] public def f05AppendDirectMultipliers (a : ι → Nat) (h : Nat) : ι ⊕ Fin h → Nat :=
  Sum.elim a (fun _ => 0)

@[expose] public def f05AppendDirectDegrees (d : ι → Nat) (T h : Nat) : ι ⊕ Fin h → Nat :=
  Sum.elim d (fun _ => T)

public theorem f05AppendDirectWeight (cap : F06Exponent n) (a d : ι → Nat) (u T h : Nat)
    (hT : u + T = f06Weight cap) (hd : ∀ i, u + a i + d i = f06Weight cap) :
    ∀ j, u + f05AppendDirectMultipliers a h j + f05AppendDirectDegrees d T h j = f06Weight cap := by
  rintro (i | i)
  · exact hd i
  · simpa only [f05AppendDirectMultipliers, f05AppendDirectDegrees, Sum.elim_inr, Nat.add_zero] using hT

private theorem layerZeroCard (cap : F06Exponent n) : Fintype.card (F06LayerIndex cap 0) = 1 := by
  rw [f05LayerCard_ofFn]
  have h (xs : List Nat) : f06PowerCount xs 0 = 1 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp [f06PowerCount, ih]
  exact h _

public theorem f05AppendDirectColumnCard [Fintype ι] (cap : F06Exponent n) (a : ι → Nat) (h : Nat) :
    Fintype.card (F05SocleConditionIndex cap (f05AppendDirectMultipliers a h)) =
      Fintype.card (F05SocleConditionIndex cap a) + h := by
  classical
  rw [Fintype.card_sigma, Fintype.card_sigma, Fintype.sum_sum_type]
  change (∑ i : ι, Fintype.card (F06LayerIndex cap (a i))) +
    (∑ _i : Fin h, Fintype.card (F06LayerIndex cap 0)) =
    (∑ i : ι, Fintype.card (F06LayerIndex cap (a i))) + h
  rw [layerZeroCard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact congrArg (fun z : Nat => (∑ i : ι, Fintype.card (F06LayerIndex cap (a i))) + z) (Nat.cast_id h)

/-- Restricting a padded coefficient tuple to the original occurrences
gives the exact original relation matrix as an injective column selection. -/
public theorem f05AppendDirectSubmatrix (cap : F06Exponent n) (a d : ι → Nat) (u T h : Nat)
    (hT : u + T = f06Weight cap) (hd : ∀ i, u + a i + d i = f06Weight cap)
    (v : F05SocleCoefficientIndex cap u (f05AppendDirectMultipliers a h) → K) :
    ∃ (j : F05SocleConditionIndex cap a ↪ F05SocleConditionIndex cap (f05AppendDirectMultipliers a h))
      (z : F05SocleCoefficientIndex cap u a → K),
      (f05MixedRelationMatrix cap (f05AppendDirectMultipliers a h) (f05AppendDirectDegrees d T h)
        u T hT (f05AppendDirectWeight cap a d u T h hT hd) v).submatrix id j =
          f05MixedRelationMatrix cap a d u T hT hd z := by
  let incl : ι ↪ ι ⊕ Fin h := ⟨Sum.inl, Sum.inl_injective⟩
  let j : F05SocleConditionIndex cap a ↪ F05SocleConditionIndex cap (f05AppendDirectMultipliers a h) :=
    incl.sigmaMap (fun i => Function.Embedding.refl (F06LayerIndex cap (a i)))
  let z : F05SocleCoefficientIndex cap u a → K := fun t => v ⟨Sum.inl t.1, t.2⟩
  exact ⟨j, z, rfl⟩

/-- If a covering list and its direct-column paddings have a surjective
witness, the original list has a maximal-rank witness in every width.
Below the target, use just enough direct columns to get a square
surjection, then retain the original independent columns. -/
public theorem f05MixedMaximalRank_of_directCover [Fintype ι]
    (cap : F06Exponent n) (a d : ι → Nat) (u T : Nat)
    (hT : u + T = f06Weight cap) (hd : ∀ i, u + a i + d i = f06Weight cap)
    (hcover : ∀ h, Fintype.card (F06LayerIndex cap u) ≤
          Fintype.card (F05SocleConditionIndex cap a) + h →
      ∃ v : F05SocleCoefficientIndex cap u (f05AppendDirectMultipliers a h) → K,
        Function.Surjective (f05MixedRelationMatrix cap (f05AppendDirectMultipliers a h)
          (f05AppendDirectDegrees d T h) u T hT (f05AppendDirectWeight cap a d u T h hT hd) v).mulVec) :
    ∃ z : F05SocleCoefficientIndex cap u a → K,
      (f05MixedRelationMatrix cap a d u T hT hd z).rank =
        min (Fintype.card (F06LayerIndex cap u)) (Fintype.card (F05SocleConditionIndex cap a)) := by
  let H := Fintype.card (F06LayerIndex cap u)
  let D := Fintype.card (F05SocleConditionIndex cap a)
  let h := H - D
  obtain ⟨v, hv⟩ := hcover h (by change H ≤ D + h; dsimp [h]; omega)
  obtain ⟨j, z, hz⟩ := f05AppendDirectSubmatrix cap a d u T h hT hd v
  let M := f05MixedRelationMatrix cap (f05AppendDirectMultipliers a h) (f05AppendDirectDegrees d T h)
    u T hT (f05AppendDirectWeight cap a d u T h hT hd) v
  let R := f05MixedRelationMatrix cap a d u T hT hd z
  have hM : M.rank = H := Matrix.mulVec_surjective_iff_rank_eq_card.mp hv
  have hR : M.submatrix id j = R := hz
  have hCard : Fintype.card (F05SocleConditionIndex cap (f05AppendDirectMultipliers a h)) = D + h :=
    f05AppendDirectColumnCard cap a h
  refine ⟨z, ?_⟩
  change R.rank = min H D
  by_cases hDH : H ≤ D
  · rw [min_eq_left hDH]
    have h0 : h = 0 := Nat.sub_eq_zero_of_le hDH
    have hb : Function.Bijective j :=
      (Fintype.bijective_iff_injective_and_card j).mpr ⟨j.injective, by rw [hCard, h0, Nat.add_zero]⟩
    let e := Equiv.ofBijective j hb
    have he : M.submatrix (Equiv.refl _) e = R := hR
    rw [← he, Matrix.rank_submatrix]
    exact hM
  · have hdim : Module.finrank K (F05SocleConditionIndex cap (f05AppendDirectMultipliers a h) → K) =
        Module.finrank K (F06LayerIndex cap u → K) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hCard]
      change D + h = H
      dsimp [h]
      omega
    have hMi : Function.Injective M.mulVec := by
      change Function.Injective M.mulVecLin
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hv
    have he : R.col = M.col ∘ j := by
      rw [← hR]
      rfl
    have hRi : Function.Injective R.mulVecLin := by
      apply Matrix.mulVec_injective_iff.mpr
      rw [he]
      exact (Matrix.mulVec_injective_iff.mp hMi).comp _ j.injective
    rw [min_eq_right (by omega : D ≤ H), Matrix.rank, LinearMap.finrank_range_of_inj hRi,
      Module.finrank_fintype_fun_eq_card]

private theorem castLayerVal (cap : F06Exponent n) {a b : Nat} (h : a = b) (e : F06LayerIndex cap a) :
    (Equiv.cast (congrArg (F06LayerIndex cap) h) e).val = e.val := by
  cases h
  rfl

/-- A degree-preserving permutation of occurrences transports exact
coefficient avoidance. Repeated degrees remain separate occurrences. -/
public theorem f05MixedAvoid_reindex {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cap : F06Exponent n) (a : ι → Nat) (b : κ → Nat) (u : Nat)
    (E : ι ≃ κ) (hE : ∀ i, b (E i) = a i)
    (v : F05SocleCoefficientIndex cap u b → K)
    (hv : ∀ w : F06LayerIndex cap u → K, w ≠ 0 → (f05MixedSocleConstraints cap b u w).mulVec v ≠ 0) :
    ∃ z : F05SocleCoefficientIndex cap u a → K,
      ∀ w : F06LayerIndex cap u → K, w ≠ 0 → (f05MixedSocleConstraints cap a u w).mulVec z ≠ 0 := by
  classical
  let C (i : ι) : F06LayerIndex cap (a i) ≃ F06LayerIndex cap (b (E i)) :=
    Equiv.cast (congrArg (F06LayerIndex cap) (hE i).symm)
  let D (i : ι) : F06LayerIndex cap (u + a i) ≃ F06LayerIndex cap (u + b (E i)) :=
    Equiv.cast (congrArg (F06LayerIndex cap) (congrArg (u + ·) (hE i).symm))
  let z : F05SocleCoefficientIndex cap u a → K := fun j => v ⟨E j.1, D j.1 j.2⟩
  refine ⟨z, fun w hw hz => hv w hw ?_⟩
  funext j
  rcases j with ⟨j,t⟩
  obtain ⟨i, rfl⟩ := E.surjective j
  obtain ⟨s, rfl⟩ := (C i).surjective t
  have h0 := congrFun hz ⟨i,s⟩
  rw [Pi.zero_apply] at h0
  suffices he :
      (f05MixedSocleConstraints cap a u w).mulVec z ⟨i,s⟩ =
        (f05MixedSocleConstraints cap b u w).mulVec v ⟨E i, C i s⟩ by
    rw [← he, h0, Pi.zero_apply]
  rw [f05MixedSocleConstraints, f05MixedSocleConstraints, f05BlockDiagonal_mulVec, f05BlockDiagonal_mulVec]
  change (∑ t : F06LayerIndex cap (u + a i), f05SocleBlock cap (a i) u w s t * v ⟨E i,D i t⟩) =
    (∑ t : F06LayerIndex cap (u + b (E i)), f05SocleBlock cap (b (E i)) u w (C i s) t * v ⟨E i,t⟩)
  apply Fintype.sum_equiv (D i)
  intro t
  have hs : (C i s).val = s.val := castLayerVal cap (hE i).symm s
  have ht : (D i t).val = t.val := castLayerVal cap (congrArg (u + ·) (hE i).symm) t
  rw [f05SocleBlock_transpose, f05SocleBlock_transpose]
  change (f06LayerRepresentative cap u w * MvPolynomial.monomial s.val 1).coeff t.val * _ =
    (f06LayerRepresentative cap u w * MvPolynomial.monomial (C i s).val 1).coeff (D i t).val * _
  rw [hs, ht]

end PublicationFormalization.H1053
