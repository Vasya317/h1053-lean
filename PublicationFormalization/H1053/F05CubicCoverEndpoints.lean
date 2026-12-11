module

public import PublicationFormalization.H1053.F05FixedBlockEndpoints

namespace PublicationFormalization.H1053

@[expose] public def f05CubicQuadraticDegrees (c m : Nat) : (Fin c ⊕ Fin m) → Nat :=
  Sum.elim (fun _ => 3) (fun _ => 2)

@[expose] public def F05FourBlockCoverPoint (K : Type*) [Field K] (cap : F06Exponent n)
    (u c m l p : Nat) : Prop :=
  F05FixedBlockCoverPoint K cap u (f05CubicQuadraticDegrees c m) 1 l p

private theorem ceilCoverWidth (H M : Nat) (hM : 0 < M) : H ≤ f05CeilDiv H M * M := by
  have h := Nat.div_add_mod' H M
  have hm := Nat.mod_lt H hM
  unfold f05CeilDiv
  split <;> simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul] <;> omega

private theorem clampCoverWidth (H M a tail : Nat) (hM : 0 < M) (hw : H ≤ a*M+tail) :
    H ≤ min a (f05CeilDiv H M)*M+tail := by
  by_cases ha : a ≤ f05CeilDiv H M
  · simpa only [min_eq_left ha] using hw
  · rw [min_eq_right (by omega : f05CeilDiv H M ≤ a)]
    exact (ceilCoverWidth H M hM).trans (Nat.le_add_right _ _)

/-- For up to cubic source blocks the finite search has two bounded higher
counts and at most two linear choices per pair. The resulting witness
covers arbitrary original block multiplicities on the same fixed base. -/
public theorem f05FourBlockCoverPoint_of_endpoints {K : Type*} [Field K]
    (cap : F06Exponent n) (u H W M P c m l p : Nat)
    (hN : u+3 ≤ f06Weight cap) (hW : 0 < W) (hM : 0 < M) (hP : 0 < P)
    (count₁ : Fintype.card (F06LayerIndex cap 1) = P) (cover : H ≤ c*W+m*M+l*P+p)
    (ends : ∀ a ≤ f05CeilDiv H W, ∀ b ≤ f05CeilDiv (H-a*W) M, ∀ j,
      (j = (H-a*W-b*M)/P ∨ j = f05CeilDiv (H-a*W-b*M) P) →
      F05FourBlockCoverPoint K cap u a b j (H-a*W-b*M-j*P)) :
    F05FourBlockCoverPoint K cap u c m l p := by
  let a := min c (f05CeilDiv H W)
  let b := min m (f05CeilDiv (H-a*W) M)
  let X := H-a*W-b*M
  have h₁ : H ≤ a*W+(m*M+l*P+p) := clampCoverWidth H W c _ hW (by omega)
  have h₂ : H-a*W ≤ b*M+(l*P+p) := clampCoverWidth (H-a*W) M m _ hM (by omega)
  have hX : X ≤ l*P+p := by dsimp only [X]; omega
  have ha : a ≤ f05CeilDiv H W := min_le_right _ _
  have hb : b ≤ f05CeilDiv (H-a*W) M := min_le_right _ _
  have hs (i : Fin a ⊕ Fin b) : u + f05CubicQuadraticDegrees a b i ≤ f06Weight cap := by
    rcases i with (i | i) <;> dsimp [f05CubicQuadraticDegrees] <;> omega
  have hcZero : X - f05CeilDiv X P * P = 0 := Nat.sub_eq_zero_of_le (ceilCoverWidth X P hP)
  have hpoint : F05FourBlockCoverPoint K cap u a b l p := by
    apply f05FixedBlockCoverPoint_of_endpoints cap u (f05CubicQuadraticDegrees a b) 1 P X l p
      (by omega) hs (by omega) count₁ hX
    · exact ends a ha b hb _ (Or.inl rfl)
    · rw [← hcZero]
      exact ends a ha b hb _ (Or.inr rfl)
  let E := ((Fin.castLEEmb (min_le_left c (f05CeilDiv H W))).sumMap
    (Fin.castLEEmb (min_le_left m (f05CeilDiv (H-a*W) M)))).sumMap
    (Function.Embedding.refl (Fin l ⊕ Fin p))
  apply f05CoverPoint_embed cap u _ _ (by omega) _ E _ hpoint
  · rintro ((i | i) | (j | j)) <;> dsimp [f05FixedBlockDegrees,f05CubicQuadraticDegrees] <;> omega
  · rintro ((i | i) | (j | j)) <;> rfl

end PublicationFormalization.H1053
