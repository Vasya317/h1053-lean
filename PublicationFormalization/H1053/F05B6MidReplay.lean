module

public import PublicationFormalization.H1053.F05B6LargeHilbertSeries
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

@[expose] public def f05QuarticMidCheck (n c : Nat) : Bool :=
  let M := n.choose 2 + c
  let H := f05QuarticCount n c
  let R := (n - 4).choose 2 + c
  let Z := H - f05QuarticCount (n - 2) c - 1
  decide (M ≤ 2 * R ∧ 2 * (n.choose 3 + c * (n - 1) + 4 * n) ≤ H) &&
    (List.range (M - R)).all (fun j =>
      let k := j + 1
      (B5Grid.compact H M H).all fun a => decide (M - k + Z < f05CoverageCost H M (M - k) a))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
public theorem f05QuarticMidCheck_pass (n : Nat) (h15 : 15 ≤ n) (h23 : n ≤ 23) :
    ((List.range (n + 1)).all (f05QuarticMidCheck n)) = true := by
  interval_cases n <;> decide +kernel

public theorem f05B6Mid_coverChoices {K : Type*} [Field K] [Infinite K]
    (q c : Nat) (h15 : 15 ≤ q + c) (h23 : q + c ≤ 23) :
    F05QuadraticCoverChoices K (List.replicate c 2 ++ List.replicate q 1) 4 := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  let n := q + c
  let M := n.choose 2 + c
  let H := f05QuarticCount n c
  let R := (n - 4).choose 2 + c
  let Z := H - f05QuarticCount (n - 2) c - 1
  have he := List.all_eq_true.mp (f05QuarticMidCheck_pass n h15 h23) c (List.mem_range.mpr (by omega))
  unfold f05QuarticMidCheck at he
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp he
  have hp' : M ≤ 2 * R ∧ 2 * (n.choose 3 + c * (n - 1) + 4 * n) ≤ H := of_decide_eq_true hp
  have hMpos : 0 < M := by
    have h := Nat.choose_pos (show 2 ≤ n by omega)
    omega
  have hd (t : Nat) (ht : t ≤ 4) : f06PowerCount cs t = f05B5Hilbert q c t := by
    rw [f05B5Hilbert_eq _ _ _ ht]
    exact f05PowerCount_perm List.perm_append_comm _
  change F05QuadraticCoverChoices K cs 4
  dsimp only [F05QuadraticCoverChoices]
  intro m l p hw
  rw [hd 4 (by decide), hd 2 (by decide), hd 1 (by decide),(f05B5Hilbert_through_cubic q c).2.1] at hw
  apply f05QuarticCover_of_bounds q c m l p (by omega) hw
  · intro s hs hs4
    exact f05QuarticPositive_of_half q c s m l p (by omega) hs hs4 hp'.1 hp'.2 hw
  · intro k hk hkR
    rw [f05Hilbert_quartic, (f05B5Hilbert_through_cubic q c).2.2.1] at hw ⊢
    rw [(f05B5Hilbert_through_cubic q c).2.2.1] at hkR
    change H ≤ m * M + l * n + p at hw
    change k ≤ M - R at hkR
    change M - k + Z < m * (M - k) + l * n + p
    let a := min m (f05CeilDiv H M)
    obtain ⟨b,hb,hcost⟩ := f05NearestLinearCover H M (M - k) a hMpos (Nat.sub_le _ _)
    have hgrid : b ∈ B5Grid.compact H M H := by
      simpa only [B5Grid.compact, ite_eq_right (Nat.ne_of_gt hMpos), List.mem_cons,
        List.not_mem_nil, or_false] using hb
    have hrow := List.all_eq_true.mp hq (k - 1) (List.mem_range.mpr (by omega))
    rw [show k - 1 + 1 = k by omega] at hrow
    have hsmall : M - k + Z < f05CoverageCost H M (M - k) b :=
      of_decide_eq_true (List.all_eq_true.mp hrow b hgrid)
    exact (hsmall.trans_le hcost).trans_le (f05ClampFullLinearCover H M n (M - k) m l p hMpos hw)

public theorem f05B6Mid_lateRankWitness {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (q c : Nat) (h15 : 15 ≤ q + c) (h23 : q + c ≤ 23) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    let cs := List.replicate c 2 ++ List.replicate q 1
    F06LateRankWitness K cs b (cs.sum - 4) := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  have hsum : cs.sum = 2 * c + q := by simp [cs,Nat.mul_comm]
  exact f05QuadraticLateRankWitness_of_cover cs 4 (by omega) (f05B6Mid_coverChoices q c h15 h23) b hb

/-- No rank input or finite-profile hypothesis remains once n≥15. -/
public theorem f06MixedHilbertSeries_boundedBySix_of_fifteen_le {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c : Nat) (h15 : 15 ≤ q + c) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  by_cases h24 : 24 ≤ q + c
  · exact f06MixedHilbertSeries_boundedBySix_large q c h24 b hb
  · exact f05B6HilbertSeries_of_quarticWitness q c (by omega) b hb
      (f05B6Mid_lateRankWitness q c h15 (by omega) b hb)

end PublicationFormalization.H1053
