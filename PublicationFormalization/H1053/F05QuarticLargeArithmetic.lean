module

public import PublicationFormalization.H1053.F05B5LargeArithmetic
public import PublicationFormalization.H1053.F05QuarticWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

private theorem choose_four_scaled (t : Nat) :
    24 * (t + 3).choose 4 = (t + 3) * (t + 2) * (t + 1) * t := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose (t + 3) 4).symm
  simp only [Nat.factorial_succ, Nat.factorial_zero, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.add_sub_cancel, Nat.sub_zero, Nat.mul_one] at h
  rw [show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega] at h
  exact h.trans (by ring)

set_option maxHeartbeats 600000 in
/-- Simultaneous large-profile bounds for the quartic incidence chart.
The last bound deliberately discards cubic contributions in the residual
space; it is strong enough uniformly for n ≥ 24. -/
public theorem f05QuarticLarge_arithmetic (n c : Nat) (hn : 24 ≤ n) (hc : c ≤ n) :
    let M := n.choose 2 + c
    let H := f05QuarticCount n c
    let R := (n - 4).choose 2 + c
    let H3 := n.choose 3 + c * (n - 1)
    M ≤ 2 * R ∧ M ≤ R + (4 * n - 10) ∧
      2 * (H3 + 4 * n) ≤ H ∧ 8 * H ≤ (n * n - 7) * M ∧
      8 * M + n * n * (4 * n - 10) ≤ 8 * (n - 2).choose 4 := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t + 24 := ⟨n - 24, by omega⟩
  let n := t + 24
  have h1 : n - 1 = t + 23 := by change t + 24 - 1 = t + 23; omega
  have h2 : n - 2 = t + 22 := by change t + 24 - 2 = t + 22; omega
  have h4 : n - 4 = t + 20 := by change t + 24 - 4 = t + 20; omega
  have hM := f05Twice_choose_pair (t + 23)
  have hM1 := f05Twice_choose_pair (t + 22)
  have hR := f05Twice_choose_pair (t + 19)
  have hH3 := f05Six_choose_triple (t + 22)
  have hH := choose_four_scaled (t + 21)
  have hL := choose_four_scaled (t + 19)
  have ht2 := Nat.zero_le (t * t)
  have ht3 := Nat.zero_le (t * t * t)
  have ht4 := Nat.zero_le (t * t * t * t)
  have hlin : 4 * n - 10 = 4 * t + 86 := by dsimp [n]; omega
  change n.choose 2 + c ≤ 2 * ((n - 4).choose 2 + c) ∧
    n.choose 2 + c ≤ (n - 4).choose 2 + c + (4 * n - 10) ∧
    2 * (n.choose 3 + c * (n - 1) + 4 * n) ≤ f05QuarticCount n c ∧
    8 * f05QuarticCount n c ≤ (n * n - 7) * (n.choose 2 + c) ∧
    8 * (n.choose 2 + c) + n * n * (4 * n - 10) ≤ 8 * (n - 2).choose 4
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h4]; dsimp only [n]
    nlinarith only [hM,hR,ht2]
  · rw [h4,hlin]; dsimp only [n]
    nlinarith only [hM,hR]
  · have hcc : 2 * (t + 23) ≤ (t + 23).choose 2 := by nlinarith only [hM1,ht2]
    have hmul := Nat.mul_le_mul_left c hcc
    unfold f05QuarticCount
    rw [h1]
    dsimp only [n]
    nlinarith only [hmul,hH,hH3,ht2,ht3,ht4]
  · have hcap1 := Nat.mul_le_mul_right ((t + 23).choose 2) hc
    have hcap2 := Nat.choose_le_choose 2 hc
    have hval : n * n - 7 = t * t + 48 * t + 569 := by
      change (t + 24) * (t + 24) - 7 = _
      have he : (t + 24) * (t + 24) = t * t + 48 * t + 576 := by ring
      rw [he]
      exact Nat.add_sub_assoc (by decide : 7 ≤ 576) _
    have hmul := congrArg (fun z : Nat => (t * t + 48 * t + 569) * z) hM
    have hmul1 := congrArg (fun z : Nat => (t + 24) * z) hM1
    have hu : 8 * (n.choose 4 + n * (t + 23).choose 2 + n.choose 2) ≤
        (t * t + 48 * t + 569) * n.choose 2 := by
      dsimp only [n]
      nlinarith only [hH,hM,hmul,hmul1,ht2,ht3,ht4]
    unfold f05QuarticCount
    rw [h1,hval]
    have hl := Nat.mul_le_mul_left 8 (Nat.add_le_add (Nat.add_le_add_left hcap1 (n.choose 4)) hcap2)
    exact (hl.trans hu).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  · rw [hlin,h2]; dsimp only [n]
    nlinarith only [hM,hL,hc,ht2,ht3,ht4]

/-- Every coordinate cut with a nonempty linear kernel lowers the degree
to ≤3 and cannot increase the quantities that count cubic monomials. -/
public theorem f05QuarticCoordinateMax_le (q c s : Nat) (hn : 6 ≤ q + c) (hs : 1 ≤ s) :
    f05B5CoordinateMax q c 4 s ≤ (q + c).choose 3 + c * (q + c - 1) := by
  let n := q + c
  let H := n.choose 3 + c * (n - 1)
  have hnM : n ≤ n.choose 2 + c := by
    have hh : n.choose 1 ≤ n.choose 2 := Nat.choose_le_succ_of_lt_half_left (by omega)
    rw [Nat.choose_one_right] at hh
    omega
  have hMH : n.choose 2 + c ≤ H := Nat.add_le_add
    (Nat.choose_le_succ_of_lt_half_left (by omega)) (Nat.le_mul_of_pos_right c (by omega))
  have hdim (a b d : Nat) (hab : a + b ≤ n) (hb : b ≤ c) (hd : d ≤ 3) : f05B5Hilbert a b d ≤ H := by
    obtain ⟨h0,h1,h2,h3⟩ := f05B5Hilbert_through_cubic a b
    interval_cases d
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; exact (Nat.add_le_add (Nat.choose_le_choose 2 hab) hb).trans hMH
    · rw [h3]; exact Nat.add_le_add (Nat.choose_le_choose 3 hab)
        (Nat.mul_le_mul hb (Nat.sub_le_sub_right hab 1))
  unfold f05B5CoordinateMax
  generalize List.range (s + 1) = xs
  have hf (xs : List Nat) (start : Nat) (hstart : start ≤ H) :
      (xs.foldl (fun T j =>
        let i := s - j
        if i ≤ q ∧ j ≤ c ∧ i + 2 * j ≤ 4 then
          max T (f05B5Hilbert (q - i) (c - j) (4 - i - 2 * j))
        else T) start) ≤ H := by
    induction xs generalizing start with
    | nil => exact hstart
    | cons j xs ih =>
      rw [List.foldl_cons]
      apply ih
      dsimp only
      split
      · exact max_le hstart (hdim _ _ _ (by omega) (Nat.sub_le _ _) (by omega))
      · exact hstart
  exact hf xs 0 (Nat.zero_le _)

public theorem f05QuarticPositive_of_half (q c s m l p : Nat) (hn : 8 ≤ q + c)
    (hs : 1 ≤ s) (hs4 : s ≤ 4)
    (hR : (q + c).choose 2 + c ≤ 2 * ((q + c - 4).choose 2 + c))
    (hH : 2 * ((q + c).choose 3 + c * (q + c - 1) + 4 * (q + c)) ≤ f05QuarticCount (q + c) c)
    (hw : f05B5Hilbert q c 4 ≤ m * f05B5Hilbert q c 2 + l * (q + c) + p) :
    s * (q + c - s) + f05B5CoordinateMax q c 4 s ≤
      m * ((q + c - 4).choose 2 + c) + l * (q + c - s) + p := by
  let n := q + c
  set M := n.choose 2 + c
  set H3 := n.choose 3 + c * (n - 1)
  set H := f05QuarticCount n c
  set R := (n - 4).choose 2 + c
  rw [f05Hilbert_quartic, (f05B5Hilbert_through_cubic q c).2.2.1] at hw
  change H ≤ m * M + l * n + p at hw
  change M ≤ 2 * R at hR
  change 2 * (H3 + 4 * n) ≤ H at hH
  have hm := Nat.mul_le_mul_left m hR
  have hl := Nat.mul_le_mul_left l (show n ≤ 2 * (n - s) by omega)
  have hcost : H3 + 4 * n ≤ m * R + l * (n - s) + p := by nlinarith only [hH,hm,hl,hw]
  have hs' : s * (n - s) ≤ 4 * n := Nat.mul_le_mul hs4 (Nat.sub_le _ _)
  have hT := f05QuarticCoordinateMax_le q c s (by omega) hs
  change f05B5CoordinateMax q c 4 s ≤ H3 at hT
  change s * (n - s) + f05B5CoordinateMax q c 4 s ≤ m * R + l * (n - s) + p
  exact (Nat.add_le_add hs' hT).trans (by omega)

public theorem f05QuarticLarge_positive (q c s m l p : Nat) (hn : 24 ≤ q + c)
    (hs : 1 ≤ s) (hs4 : s ≤ 4)
    (hw : f05B5Hilbert q c 4 ≤ m * f05B5Hilbert q c 2 + l * (q + c) + p) :
    s * (q + c - s) + f05B5CoordinateMax q c 4 s ≤
      m * ((q + c - 4).choose 2 + c) + l * (q + c - s) + p := by
  obtain ⟨hR,_,hH,_,_⟩ := f05QuarticLarge_arithmetic (q + c) c hn (by omega)
  exact f05QuarticPositive_of_half q c s m l p (by omega) hs hs4 hR hH hw

public theorem f05QuarticLarge_deficient (q c k m l p : Nat) (hn : 24 ≤ q + c) (hk : 1 ≤ k)
    (hR : k ≤ f05B5Hilbert q c 2 - ((q + c - 4).choose 2 + c))
    (hw : f05B5Hilbert q c 4 ≤ m * f05B5Hilbert q c 2 + l * (q + c) + p) :
    f05B5Hilbert q c 2 - k + (f05B5Hilbert q c 4 - f05QuarticCount (q + c - 2) c - 1) <
      m * (f05B5Hilbert q c 2 - k) + l * (q + c) + p := by
  let n := q + c
  rw [f05Hilbert_quartic, (f05B5Hilbert_through_cubic q c).2.2.1] at hw ⊢
  rw [(f05B5Hilbert_through_cubic q c).2.2.1] at hR
  set M := n.choose 2 + c
  set H := f05QuarticCount n c
  set L := f05QuarticCount (n - 2) c
  set R := (n - 4).choose 2 + c
  change H ≤ m * M + l * n + p at hw
  change k ≤ M - R at hR
  change M - k + (H - L - 1) < m * (M - k) + l * n + p
  obtain ⟨_,htrim,_,hcap,hroom⟩ := f05QuarticLarge_arithmetic n c (by omega) (by omega)
  change M ≤ R + (4 * n - 10) at htrim
  change 8 * H ≤ (n * n - 7) * M at hcap
  change 8 * M + n * n * (4 * n - 10) ≤ 8 * (n - 2).choose 4 at hroom
  let a := min m (n * n / 8)
  have hds := Nat.mul_le_mul_right M (show n * n - 7 ≤ 8 * (n * n / 8) by omega)
  have hcover : H ≤ a * M + l * n + p := by
    by_cases hm : m ≤ n * n / 8
    · simpa only [a,min_eq_left hm] using hw
    · have hh : H ≤ (n * n / 8) * M := by nlinarith only [hcap,hds]
      dsimp only [a]
      rw [min_eq_right (by omega)]
      omega
  have hkM : k ≤ M := by omega
  have hkb : k ≤ 4 * n - 10 := by omega
  have ha : a ≤ n * n / 8 := min_le_right _ _
  have hak := (Nat.mul_le_mul_right k (show 8 * a ≤ n * n by omega)).trans (Nat.mul_le_mul_left (n * n) hkb)
  have hL : M + a * k ≤ L := by
    have hp : M + a * k ≤ (n - 2).choose 4 := by nlinarith only [hroom,hak]
    exact hp.trans (by dsimp [L,f05QuarticCount]; omega)
  have hLH : L ≤ H := by
    dsimp only [L,H,f05QuarticCount]
    exact Nat.add_le_add (Nat.add_le_add (Nat.choose_le_choose 4 (Nat.sub_le n 2))
      (Nat.mul_le_mul_left c (Nat.choose_le_choose 2 (by omega)))) le_rfl
  have haM : a * (M - k) + a * k = a * M := by rw [← Nat.mul_add,Nat.sub_add_cancel hkM]
  have hsmall : M - k + (H - L - 1) < a * (M - k) + l * n + p := by omega
  have ht := Nat.mul_le_mul_right (M - k) (show a ≤ m from min_le_left _ _)
  exact hsmall.trans_le (by omega)

end PublicationFormalization.H1053
