module

public import PublicationFormalization.H1053.F05B5DeficientMargins
public import PublicationFormalization.H1053.F05CubicWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

/-- Exact small-degree dimensions, also for the reduced coordinate lists in
the two quadratic-annihilator strata. -/
public theorem f05B5Hilbert_through_cubic (q c : Nat) :
    f05B5Hilbert q c 0 = 1 ∧ f05B5Hilbert q c 1 = q + c ∧
    f05B5Hilbert q c 2 = (q + c).choose 2 + c ∧
    f05B5Hilbert q c 3 = (q + c).choose 3 + c * (q + c - 1) := by
  simp only [f05B5Hilbert_eq _ _ _ (by decide : 0 ≤ 4), f05B5Hilbert_eq _ _ _ (by decide : 1 ≤ 4),
    f05B5Hilbert_eq _ _ _ (by decide : 2 ≤ 4), f05B5Hilbert_eq _ _ _ (by decide : 3 ≤ 4)]
  have hc : ∀ x ∈ List.replicate q 1 ++ List.replicate c 2, x ≤ 2 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [(List.mem_replicate.mp hx).2]
    · simp [(List.mem_replicate.mp hx).2]
  simpa [f05PositiveCaps, List.countP_replicate, List.count_append, List.count_replicate] using
    f05PowerCount_through_cubic _ hc

public theorem f05Twice_choose_pair (t : Nat) :
    2 * (t + 1).choose 2 = (t + 1) * t := by
  simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose (t + 1) 2).symm

public theorem f05Six_choose_triple (t : Nat) :
    6 * (t + 2).choose 3 = (t + 2) * (t + 1) * t := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose (t + 2) 3).symm
  simp only [Nat.factorial_succ, Nat.factorial_zero, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.add_sub_cancel, Nat.sub_zero, Nat.mul_one] at h
  rw [show t + 2 - 1 = t + 1 by omega] at h
  exact h.trans (by ring)

/-- Simultaneous arithmetic bounds used in both incidence strata. They are
uniform in the number of cubic coordinates, not a profile enumeration. -/
public theorem f05B5Large_arithmetic (n c : Nat) (hn : 20 ≤ n) (hc : c ≤ n) :
    let M := n.choose 2 + c
    let H := n.choose 3 + c * (n - 1)
    let R := (n - 3).choose 2 + c
    let L := (n - 2).choose 3
    0 < M ∧ n ≤ M ∧ M ≤ 2 * R ∧ M ≤ R + (3 * n - 6) ∧
      2 * (M + 3 * n) ≤ H ∧ 2 * H ≤ (n - 1) * M ∧
      2 * M + n * (3 * n - 6) ≤ 2 * L := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 20 := ⟨n - 20, by omega⟩
  set M := (t + 20).choose 2 + c
  set H := (t + 20).choose 3 + c * (t + 20 - 1)
  set R := (t + 20 - 3).choose 2 + c
  set L := (t + 20 - 2).choose 3
  have hM : 2 * M = (t + 20) * (t + 19) + 2 * c := by
    dsimp only [M]
    rw [Nat.mul_add, f05Twice_choose_pair (t + 19)]
  have hH : 6 * H = (t + 20) * (t + 19) * (t + 18) + 6 * (c * (t + 19)) := by
    dsimp only [H]
    rw [Nat.mul_add, f05Six_choose_triple (t + 18), show t + 20 - 1 = t + 19 by omega]
  have hR : 2 * R = (t + 17) * (t + 16) + 2 * c := by
    dsimp only [R]
    rw [Nat.mul_add, show t + 20 - 3 = t + 17 by omega, f05Twice_choose_pair (t + 16)]
  have hL : 6 * L = (t + 18) * (t + 17) * (t + 16) := by
    dsimp only [L]
    rw [show t + 20 - 2 = t + 18 by omega, f05Six_choose_triple (t + 16)]
  have hsub : 3 * (t + 20) - 6 = 3 * t + 54 := by omega
  have ht2 := Nat.zero_le (t * t)
  have ht3 := Nat.zero_le (t * t * t)
  have hct := Nat.zero_le (c * (t + 19))
  have hcm := Nat.mul_le_mul_right (t + 19) hc
  have hlargeM : t + 20 ≤ M := by nlinarith only [hM, ht2]
  refine ⟨by omega, hlargeM, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hM, hR, ht2]
  · rw [hsub]
    nlinarith only [hM, hR]
  · nlinarith only [hM, hH, hc, hct, ht2, ht3]
  · rw [show t + 20 - 1 = t + 19 by omega]
    have hm := congrArg (fun z : Nat => (t + 19) * z) hM
    nlinarith only [hH, hm, hcm, ht2, ht3]
  · rw [hsub]
    nlinarith only [hM, hL, hc, ht2, ht3]

/-- Killing a nonempty linear kernel lowers the residual degree in every
admissible coordinate split; it contributes at most the old quadratic width. -/
public theorem f05B5Large_coordinateMax_le (n c s : Nat) (hn : 20 ≤ n)
    (hc : c ≤ n) (hs : 1 ≤ s) :
    f05B5CoordinateMax (n - c) c 3 s ≤ n.choose 2 + c := by
  let M := n.choose 2 + c
  have hnM : n ≤ M := (f05B5Large_arithmetic n c hn hc).2.1
  have hdim (q' c' d : Nat) (hsize : q' + c' ≤ n) (hc' : c' ≤ c) (hd : d ≤ 2) :
      f05B5Hilbert q' c' d ≤ M := by
    obtain ⟨h0,h1,h2,_⟩ := f05B5Hilbert_through_cubic q' c'
    interval_cases d
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]
      exact Nat.add_le_add (Nat.choose_le_choose 2 hsize) hc'
  unfold f05B5CoordinateMax
  generalize List.range (s + 1) = xs
  have hfold (ys : List Nat) (start : Nat) (hstart : start ≤ M) :
      (ys.foldl (fun T j =>
        let i := s - j
        if i ≤ n - c ∧ j ≤ c ∧ i + 2 * j ≤ 3 then
          max T (f05B5Hilbert (n - c - i) (c - j) (3 - i - 2 * j))
        else T) start) ≤ M := by
    induction ys generalizing start with
    | nil => exact hstart
    | cons j ys ih =>
      rw [List.foldl_cons]
      apply ih
      dsimp only
      split
      · apply max_le hstart
        exact hdim _ _ _ (by omega) (Nat.sub_le _ _) (by omega)
      · exact hstart
  exact hfold xs 0 (Nat.zero_le _)

public theorem f05B5Large_positiveLinear_strict (n c s m l p : Nat)
    (hn : 20 ≤ n) (hc : c ≤ n) (hs : 1 ≤ s ∧ s ≤ 3) :
    let H := f05B5Hilbert (n - c) c 3
    let M := f05B5Hilbert (n - c) c 2
    let T := f05B5CoordinateMax (n - c) c 3 s
    H ≤ m * M + l * n + p → f05B5LinearStratumDimension n s T <
      (↑(m * ((n - 3).choose 2 + c) + l * (n - s) + p) : Int) := by
  dsimp only
  intro hw
  have hsum : n - c + c = n := Nat.sub_add_cancel hc
  obtain ⟨_,_, hM, hH⟩ := f05B5Hilbert_through_cubic (n - c) c
  rw [hsum] at hM hH
  rw [hM,hH] at hw
  obtain ⟨_,_,hhalf,_,hHlow,_,_⟩ := f05B5Large_arithmetic n c hn hc
  have h1 := Nat.mul_le_mul_left m hhalf
  have h2 := Nat.mul_le_mul_left l (show n ≤ 2 * (n - s) by omega)
  have hlt : n.choose 2 + c + 3 * n ≤ m * ((n - 3).choose 2 + c) + l * (n - s) + p := by
    nlinarith only [hw,hHlow,h1,h2]
  have hT := f05B5Large_coordinateMax_le n c s hn hc hs.1
  have hd := Nat.mul_le_mul hs.2 (Nat.sub_le n s)
  unfold f05B5LinearStratumDimension
  omega

private theorem reduced_cube_width (n c : Nat) (hn : 20 ≤ n) (hc : c ≤ n)
    (k : Nat) (touch : Bool) (ht : if touch then 0 < c else 2 ≤ n - c) :
    let M := n.choose 2 + c
    let H := n.choose 3 + c * (n - 1)
    ∃ S L : Nat, S ≤ M ∧ (n - 2).choose 3 ≤ L ∧ L ≤ H ∧
      ((if touch then k ≤ M else k ≤ (n - c).choose 2) →
        k ≤ S ∧ f05B5DeficientBudget n c k touch = S - k + (H - L - 1)) := by
  dsimp only
  unfold f05B5DeficientBudget
  have hM := (f05B5Hilbert_through_cubic (n - c) c).2.2.1
  have hH := (f05B5Hilbert_through_cubic (n - c) c).2.2.2
  rw [Nat.sub_add_cancel hc] at hM hH
  cases touch
  · change 2 ≤ n - c at ht
    have hL := (f05B5Hilbert_through_cubic (n - c - 2) c).2.2.2
    rw [show n - c - 2 + c = n - 2 by omega] at hL
    refine ⟨(n - c).choose 2, (n - 2).choose 3 + c * (n - 2 - 1), ?_, Nat.le_add_right .., ?_, ?_⟩
    · exact (Nat.choose_le_choose 2 (Nat.sub_le n c)).trans (Nat.le_add_right ..)
    · exact Nat.add_le_add (Nat.choose_le_choose 3 (Nat.sub_le n 2))
        (Nat.mul_le_mul_left c (by omega))
    · intro hk
      exact ⟨hk, by simp only [hH,hL,Bool.false_eq_true,↓reduceIte]⟩
  · change 0 < c at ht
    have hL := (f05B5Hilbert_through_cubic (n - c) (c - 1)).2.2.2
    rw [show n - c + (c - 1) = n - 1 by omega] at hL
    refine ⟨n.choose 2 + c, (n - 1).choose 3 + (c - 1) * (n - 1 - 1), le_rfl, ?_, ?_, ?_⟩
    · exact (Nat.choose_le_choose 3 (by omega)).trans (Nat.le_add_right ..)
    · exact Nat.add_le_add (Nat.choose_le_choose 3 (Nat.sub_le n 1))
        (Nat.mul_le_mul (Nat.sub_le c 1) (Nat.sub_le (n - 1) 1))
    · intro hk
      exact ⟨hk, by simp only [hH,hM,hL,↓reduceIte]⟩

/-- No finite test is used for the deficient quadratic strata at n ≥ 20. -/
public theorem f05B5Large_deficient_strict (n c k m l p : Nat) (touch : Bool)
    (hn : 20 ≤ n) (hc : c ≤ n) (hk : 1 ≤ k)
    (ht : if touch then 0 < c else 2 ≤ n - c) :
    let H := f05B5Hilbert (n - c) c 3
    let M := f05B5Hilbert (n - c) c 2
    k ≤ M - ((n - 3).choose 2 + c) →
    k ≤ (if touch then M else (n - c).choose 2) → H ≤ m * M + l * n + p →
      f05B5DeficientBudget n c k touch < m * (M - k) + l * n + p := by
  dsimp only
  obtain ⟨_,_, hM, hH⟩ := f05B5Hilbert_through_cubic (n - c) c
  rw [Nat.sub_add_cancel hc] at hM hH
  rw [hM,hH]
  set M := n.choose 2 + c
  set H := n.choose 3 + c * (n - 1)
  intro hR hK hw
  obtain ⟨_,_,_,htrim,_,hcap,hroom⟩ := f05B5Large_arithmetic n c hn hc
  change M ≤ (n - 3).choose 2 + c + (3 * n - 6) at htrim
  change 2 * H ≤ (n - 1) * M at hcap
  change 2 * M + n * (3 * n - 6) ≤ 2 * (n - 2).choose 3 at hroom
  let a := min m (n / 2)
  have hca := (Nat.mul_le_mul_right M (show n - 1 ≤ 2 * (n / 2) by omega))
  have hcover : H ≤ a * M + l * n + p := by
    by_cases hm : m ≤ n / 2
    · simpa only [a,min_eq_left hm] using hw
    · have hh : H ≤ (n / 2) * M := by nlinarith only [hcap,hca]
      dsimp only [a]
      rw [min_eq_right (by omega)]
      omega
  have hkM : k ≤ M := by omega
  have hka : k ≤ 3 * n - 6 := by omega
  have ha : a ≤ n / 2 := min_le_right _ _
  have hak := (Nat.mul_le_mul_right k (show 2 * a ≤ n by omega)).trans (Nat.mul_le_mul_left n hka)
  have hLmin : M + a * k ≤ (n - 2).choose 3 := by nlinarith only [hroom,hak]
  obtain ⟨S,L,hS,hL0,hLH,hbudget⟩ := reduced_cube_width n c hn hc k touch ht
  have hK' : if touch then k ≤ M else k ≤ (n - c).choose 2 := by
    cases touch <;> simpa only [↓reduceIte, Bool.false_eq_true] using hK
  obtain ⟨hkS,heq⟩ := hbudget hK'
  have haM : a * (M - k) + a * k = a * M := by rw [← Nat.mul_add, Nat.sub_add_cancel hkM]
  have hsmall : f05B5DeficientBudget n c k touch < a * (M - k) + l * n + p := by
    change L ≤ H at hLH
    rw [heq]
    change S - k + (H - L - 1) < a * (M - k) + l * n + p
    omega
  have htgt := Nat.mul_le_mul_right (M - k) (show a ≤ m from min_le_left _ _)
  exact hsmall.trans_le (by omega)

end PublicationFormalization.H1053
