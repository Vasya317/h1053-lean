module

public import PublicationFormalization.H1053.F05B5ResidualCoverPlan

namespace PublicationFormalization.H1053

public theorem f05B5ConcreteMarginBounds_mono {n c a b d m l p : Nat}
    (ha : a ≤ m) (hb : b ≤ l) (hd : d ≤ p) (h : F05B5ConcreteMarginBounds n c a b d) :
    F05B5ConcreteMarginBounds n c m l p := by
  intro touch k hk ht hR hK
  exact (h touch k hk ht hR hK).trans_le
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)) hd)

private theorem residual_plan_mem (n c a b d : Nat) (h6 : 6 ≤ n) (h19 : n ≤ 19)
    (hc : c ≤ n) (hN : 11 ≤ n + c) (hE : c ∈ f05B5ExpectedDeficientExceptions n)
    (hOld : (n,c) ∉ ([(6,5),(7,4),(11,0)] : List (Nat × Nat)))
    (hcase : (a,b,d) ∈ f05B5ResidualCases n c) :
    (n,c,a,b,d) ∈ f05B5ResidualCoverPlan := by
  unfold f05B5ResidualCoverPlan
  apply List.mem_flatMap.mpr
  refine ⟨n - 6, List.mem_range.mpr (by omega), ?_⟩
  simp only [show n - 6 + 6 = n by omega]
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hc), ?_⟩, ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hN, decide_eq_true ⟨hE, hOld⟩⟩
  · exact List.mem_map.mpr ⟨(a,b,d), hcase, rfl⟩

/-- For every covering list on the formerly uncovered profiles, either
the exact incidence inequalities suffice or the list contains one of the
25 explicit residual targets. This is a genuine exhaustive reduction,
not a statistical classification of the small cases. -/
public theorem f05B5Cover_or_residual (n c m l p : Nat)
    (h6 : 6 ≤ n) (h19 : n ≤ 19) (hc : c ≤ n) (hN : 11 ≤ n + c)
    (hE : c ∈ f05B5ExpectedDeficientExceptions n)
    (hOld : (n,c) ∉ ([(6,5),(7,4),(11,0)] : List (Nat × Nat)))
    (hM : 0 < f05B5Hilbert (n - c) c 2)
    (hW : f05B5Hilbert (n - c) c 3 ≤ m * f05B5Hilbert (n - c) c 2 + l * n + p) :
    F05B5ConcreteMarginBounds n c m l p ∨
      ∃ a b d, (n,c,a,b,d) ∈ f05B5ResidualCoverPlan ∧ a ≤ m ∧ b ≤ l ∧ d ≤ p := by
  obtain ⟨a, b, d, hgrid, ha, hb, hd, _⟩ :=
    f05B5MinimalCoverGrid_subcounts n c m l p (by omega) hM hW
  cases h : f05B5ConcreteMarginsOK n c a b d with
  | true =>
    exact Or.inl (f05B5ConcreteMarginBounds_mono ha hb hd (f05B5ConcreteMarginsOK_sound n c a b d h))
  | false =>
    have hcase : (a,b,d) ∈ f05B5ResidualCases n c :=
      List.mem_filter.mpr ⟨hgrid, by simp [h]⟩
    exact Or.inr ⟨a, b, d, residual_plan_mem n c a b d h6 h19 hc hN hE hOld hcase, ha, hb, hd⟩

end PublicationFormalization.H1053
