module

public import PublicationFormalization.H1053.F05CoverEndpoints

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Keep an arbitrary finite list of generator occurrences fixed, then add
`m` occurrences with multiplier degree `d` and `p` direct occurrences. -/
@[expose] public def f05FixedBlockDegrees (a : ι → Nat) (d m p : Nat) :
    (ι ⊕ (Fin m ⊕ Fin p)) → Nat := Sum.elim a (Sum.elim (fun _ => d) (fun _ => 0))

@[expose] public def F05FixedBlockCoverPoint (K : Type*) [Field K]
    (cap : F06Exponent n) (u : Nat) (a : ι → Nat) (d m p : Nat) : Prop :=
  F05LayerCoverPoint K cap u (f05FixedBlockDegrees a d m p)

omit [Fintype ι] [DecidableEq ι] in
private theorem slots_supported (cap : F06Exponent n) (u : Nat) (a : ι → Nat) (d m p : Nat)
    (hu : u ≤ f06Weight cap) (ha : ∀ i, u + a i ≤ f06Weight cap) (hd : u + d ≤ f06Weight cap) :
    ∀ j, u + f05FixedBlockDegrees a d m p j ≤ f06Weight cap := by
  rintro (i | (j | j))
  · exact ha i
  · exact hd
  · simpa only [f05FixedBlockDegrees, Sum.elim_inr, Nat.add_zero] using hu

public theorem f05FixedBlockCoverPoint_mono (cap : F06Exponent n) (u : Nat) (a : ι → Nat)
    (d m p M P : Nat) (hu : u ≤ f06Weight cap)
    (ha : ∀ i, u + a i ≤ f06Weight cap) (hd : u + d ≤ f06Weight cap)
    (hm : m ≤ M) (hp : p ≤ P) (old : F05FixedBlockCoverPoint K cap u a d m p) :
    F05FixedBlockCoverPoint K cap u a d M P := by
  let E := (Function.Embedding.refl ι).sumMap ((Fin.castLEEmb hm).sumMap (Fin.castLEEmb hp))
  exact f05CoverPoint_embed cap u _ _ hu (slots_supported cap u a d M P hu ha hd) E
    (by rintro (i | (j | j)) <;> rfl) old

/-- One removed block is replaced by as many direct generators as it had
allowed multipliers, retaining the old relations in their exact layer. -/
public theorem f05FixedBlockCoverPoint_replace (cap : F06Exponent n) (u : Nat) (a : ι → Nat)
    (d m r p : Nat) (hu : u ≤ f06Weight cap)
    (ha : ∀ i, u + a i ≤ f06Weight cap) (hd : u + d ≤ f06Weight cap)
    (old : F05FixedBlockCoverPoint K cap u a d (m+r) p) :
    F05FixedBlockCoverPoint K cap u a d m (p+r*Fintype.card (F06LayerIndex cap d)) := by
  classical
  let a₀ := f05FixedBlockDegrees a d m p
  let b : Fin r → Nat := fun _ => d
  let E : (ι ⊕ (Fin m ⊕ Fin p)) ⊕ Fin r ≃ ι ⊕ (Fin (m+r) ⊕ Fin p) :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (
      (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (
        (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))))
  have h : F05LayerCoverPoint K cap u (Sum.elim a₀ b) := by
    obtain ⟨z,hz⟩ := old
    exact f05MixedAvoid_reindex cap _ (f05FixedBlockDegrees a d (m+r) p) u E
      (by rintro ((i | (j | j)) | j) <;> rfl) z hz
  obtain ⟨z,hz⟩ := f05CoverPoint_replace_by_direct cap u a₀ b hu
    (slots_supported cap u a d m p hu ha hd) (fun _ => hd) h
  let total := r * Fintype.card (F06LayerIndex cap d)
  let Q : F05SocleConditionIndex cap b ≃ Fin total := Fintype.equivOfCardEq (by
    change Fintype.card (Σ _ : Fin r, F06LayerIndex cap d) = Fintype.card (Fin total)
    rw [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id])
  let G : ((ι ⊕ (Fin m ⊕ Fin p)) ⊕ F05SocleConditionIndex cap b) ≃
      ι ⊕ (Fin m ⊕ Fin (p + total)) :=
    (Equiv.sumCongr (Equiv.refl _) Q).trans ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))))
  let a₁ := f05FixedBlockDegrees a d m (p + total)
  have hG (j) : a₁ (G j) = Sum.elim a₀ (fun _ : F05SocleConditionIndex cap b => 0) j := by
    rcases j with ((i | (j | j)) | j) <;> rfl
  exact f05MixedAvoid_reindex cap a₁ _ u G.symm (fun j => by simpa using (hG (G.symm j)).symm) z hz

/-- For any fixed higher-degree blocks and capacity `X` still to be filled,
two threshold counts suffice for the selected block degree. Neither endpoint
can substitute for an exact full-rank or cover witness at that endpoint. -/
public theorem f05FixedBlockCoverPoint_of_endpoints (cap : F06Exponent n) (u : Nat) (a : ι → Nat)
    (d width X m p : Nat) (hu : u ≤ f06Weight cap)
    (ha : ∀ i, u+a i ≤ f06Weight cap) (hd : u+d ≤ f06Weight cap)
    (count : Fintype.card (F06LayerIndex cap d) = width) (cover : X ≤ m*width+p)
    (atFloor : F05FixedBlockCoverPoint K cap u a d (X/width) (X - (X/width)*width))
    (atCeil : F05FixedBlockCoverPoint K cap u a d (f05CeilDiv X width) 0) :
    F05FixedBlockCoverPoint K cap u a d m p := by
  let q := X/width
  by_cases hm : m ≤ q
  · let r := q-m
    have hr : m+r = q := by dsimp only [r]; omega
    have h₀ : F05FixedBlockCoverPoint K cap u a d (m+r) (X-q*width) := by
      simpa only [hr] using atFloor
    have h₁ := f05FixedBlockCoverPoint_replace cap u a d m r (X-q*width) hu ha hd h₀
    rw [count] at h₁
    have hq : q*width = m*width+r*width := by rw [← Nat.add_mul,hr]
    have hqle : q*width ≤ X := Nat.div_mul_le_self _ _
    exact f05FixedBlockCoverPoint_mono cap u a d m (X-q*width+r*width) m p hu ha hd rfl.le
      (by omega) h₁
  · have hc : f05CeilDiv X width ≤ q+1 := by unfold f05CeilDiv; split <;> omega
    exact f05FixedBlockCoverPoint_mono cap u a d _ 0 m p hu ha hd (by omega) (Nat.zero_le _) atCeil

end PublicationFormalization.H1053
