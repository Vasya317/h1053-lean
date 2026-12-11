module

public import PublicationFormalization.H1053.F05B6MidReplay
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

@[expose] public def f05B6OneKindCheck (H M R n S L m l p : Nat) : Bool :=
  let v := min (M - R) S
  if 0 < v then
    let k := if m = 0 then 1 else v
    decide (S - k + (H - L - 1) < m * (M - k) + l * n + p)
  else true

/-- The full deficient-stratum check reduces to one integer endpoint:
the budget difference is monotone in the kernel dimension. -/
public theorem f05B6OneKindCheck_sound (H M R n S L m l p k : Nat)
    (hc : f05B6OneKindCheck H M R n S L m l p = true)
    (hk : 1 ≤ k) (hR : k ≤ M - R) (hS : k ≤ S) :
    S - k + (H - L - 1) < m * (M - k) + l * n + p := by
  let v := min (M - R) S
  have hkv : k ≤ v := le_min hR hS
  have hv : 0 < v := by omega
  unfold f05B6OneKindCheck at hc
  rw [ite_eq_left hv] at hc
  by_cases hm : m = 0
  · rw [ite_eq_left hm] at hc
    have h : S - 1 + (H - L - 1) < l * n + p := by
      simpa only [hm,Nat.zero_mul,Nat.zero_add] using of_decide_eq_true hc
    rw [hm, Nat.zero_mul, Nat.zero_add]
    omega
  · rw [ite_eq_right hm] at hc
    have h : S - v + (H - L - 1) < m * (M - v) + l * n + p := of_decide_eq_true hc
    let d := v - k
    have hvM : v ≤ M := (min_le_left _ _).trans (Nat.sub_le _ _)
    have hvS : v ≤ S := min_le_right _ _
    have hms : (M - v) + d = M - k := by dsimp only [d]; omega
    have hss : (S - v) + d = S - k := by dsimp only [d]; omega
    have hd := Nat.mul_le_mul_right d (show 1 ≤ m by omega)
    rw [Nat.one_mul] at hd
    rw [← hms, ← hss, Nat.mul_add]
    omega

@[expose] public def f05B6ListCheck (n c m l p : Nat) : Bool :=
  let H := f05QuarticCount n c
  let M := n.choose 2 + c
  let R := (n - 4).choose 2 + c
  let q := n - c
  let hz := (List.range 4).all fun i =>
    let s := i + 1
    let T := f05B5CoordinateMax q c 4 s
    decide (T = 0 ∨ s * (n - s) + T ≤ m * R + l * (n - s) + p)
  hz && f05B6OneKindCheck H M R n (q.choose 2) (f05QuarticCount (n - 2) c) m l p &&
    (if 0 < c then f05B6OneKindCheck H M R n M (f05QuarticCount (n - 1) (c - 1)) m l p else true)

public theorem f05B6ListCheck_sound (q c m l p : Nat) (hOK : f05B6ListCheck (q + c) c m l p = true) :
    let n := q + c
    let H := f05QuarticCount n c
    let M := n.choose 2 + c
    let R := (n - 4).choose 2 + c
    (∀ s, 1 ≤ s → s ≤ 4 → 0 < f05B5CoordinateMax q c 4 s →
      s * (n - s) + f05B5CoordinateMax q c 4 s ≤ m * R + l * (n - s) + p) ∧
    (∀ k, 1 ≤ k → k ≤ M - R → k ≤ q.choose 2 →
      q.choose 2 - k + (H - f05QuarticCount (n - 2) c - 1) < m * (M - k) + l * n + p) ∧
    (∀ k, 1 ≤ k → k ≤ M - R → 0 < c →
      M - k + (H - f05QuarticCount (n - 1) (c - 1) - 1) < m * (M - k) + l * n + p) := by
  let n := q + c
  let H := f05QuarticCount n c
  let M := n.choose 2 + c
  let R := (n - 4).choose 2 + c
  have hsq : n - c = q := Nat.add_sub_cancel ..
  unfold f05B6ListCheck at hOK
  obtain ⟨hmain,hcube⟩ := Bool.and_eq_true_iff.mp hOK
  obtain ⟨hpos,hsquare⟩ := Bool.and_eq_true_iff.mp hmain
  refine ⟨?_,?_,?_⟩
  · intro s hs hs4 ht
    have hrow := List.all_eq_true.mp hpos (s - 1) (List.mem_range.mpr (by omega))
    rw [show s - 1 + 1 = s by omega, hsq] at hrow
    have hz : f05B5CoordinateMax q c 4 s = 0 ∨
        s * (n - s) + f05B5CoordinateMax q c 4 s ≤ m * R + l * (n - s) + p := of_decide_eq_true hrow
    exact hz.resolve_left (by omega)
  · intro k hk hR hS
    change f05B6OneKindCheck H M R n ((n - c).choose 2) (f05QuarticCount (n - 2) c) m l p = true at hsquare
    rw [hsq] at hsquare
    exact f05B6OneKindCheck_sound H M R n (q.choose 2) (f05QuarticCount (n - 2) c)
      m l p k hsquare hk hR hS
  · intro k hk hR hc
    rw [ite_eq_left hc] at hcube
    exact f05B6OneKindCheck_sound H M R n M (f05QuarticCount (n - 1) (c - 1))
      m l p k hcube hk hR (hR.trans (Nat.sub_le _ _))

@[expose] public def f05B6Grid (n c : Nat) : List (Nat × Nat × Nat) :=
  f05MinimalCoverGrid (f05QuarticCount n c) (n.choose 2 + c) n

@[expose] public def f05B6ResidualAt (n c : Nat) : List (Nat × Nat × Nat) :=
  (f05B6Grid n c).filter fun (m,l,p) => !(f05B6ListCheck n c m l p)

@[expose] public def f05B6SmallExceptions (n : Nat) : List Nat :=
  (List.range (n + 1)).filter fun c => decide (13 ≤ n + c) && !(f05B6ResidualAt n c).isEmpty

@[expose] public def f05B6ExpectedSmallExceptions (n : Nat) : List Nat :=
  ([[6,7],[5,6,7,8],[4,5,6,7],[3,4,5],[2,3],[1,2,3],[0,1,2],[0,1]] :
    List (List Nat))[n - 7]?.getD []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
public theorem f05B6SmallExceptions_exact (n : Nat) (h7 : 7 ≤ n) (h14 : n ≤ 14) :
    f05B6SmallExceptions n = f05B6ExpectedSmallExceptions n := by
  interval_cases n <;> decide +kernel

public theorem f05B6ResidualAt_eq_nil (n c : Nat) (h7 : 7 ≤ n) (h14 : n ≤ 14)
    (hc : c ≤ n) (hN : 13 ≤ n + c) (h : c ∉ f05B6ExpectedSmallExceptions n) : f05B6ResidualAt n c = [] := by
  by_contra! hn
  apply h
  rw [← f05B6SmallExceptions_exact n h7 h14]
  apply List.mem_filter.mpr
  have hn' : (f05B6ResidualAt n c).isEmpty = false := by
    cases e : f05B6ResidualAt n c with
    | nil => exact (hn e).elim
    | cons _ _ => rfl
  exact ⟨List.mem_range.mpr (by omega), by simp [hN,hn']⟩

public theorem f05B6Small_coverChoices {K : Type*} [Field K] [Infinite K]
    (q c : Nat) (h7 : 7 ≤ q + c) (h14 : q + c ≤ 14) (hN : 13 ≤ 2 * c + q)
    (hclean : c ∉ f05B6ExpectedSmallExceptions (q + c)) :
    F05QuadraticCoverChoices K (List.replicate c 2 ++ List.replicate q 1) 4 := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  let n := q + c
  let H := f05QuarticCount n c
  let M := n.choose 2 + c
  let R := (n - 4).choose 2 + c
  have he : f05B6ResidualAt n c = [] := f05B6ResidualAt_eq_nil n c h7 h14 (by omega) (by omega) hclean
  have hbox (a b d : Nat) (hr : (a,b,d) ∈ f05B6Grid n c) : f05B6ListCheck n c a b d = true := by
    cases hh : f05B6ListCheck n c a b d with
    | true => rfl
    | false =>
      have hmem : (a,b,d) ∈ f05B6ResidualAt n c := List.mem_filter.mpr ⟨hr,by simp [hh]⟩
      rw [he] at hmem
      simp at hmem
  have hd (t : Nat) (ht : t ≤ 4) : f06PowerCount cs t = f05B5Hilbert q c t := by
    rw [f05B5Hilbert_eq _ _ _ ht]
    exact f05PowerCount_perm List.perm_append_comm _
  have h2 : f05B5Hilbert q c 2 = M := (f05B5Hilbert_through_cubic q c).2.2.1
  have h4 : f05B5Hilbert q c 4 = H := f05Hilbert_quartic q c
  have hM : 0 < M := by have h := Nat.choose_pos (show 2 ≤ n by omega); omega
  change F05QuadraticCoverChoices K cs 4
  dsimp only [F05QuadraticCoverChoices]
  intro m l p hw
  rw [hd 4 (by decide),hd 2 (by decide),hd 1 (by decide),(f05B5Hilbert_through_cubic q c).2.1] at hw
  have hw' : H ≤ m * M + l * n + p := by simpa only [h2,h4] using hw
  obtain ⟨a,b,d,hr,ha,hb,hdd,_⟩ := f05MinimalCoverGrid_subcounts H M n m l p (by omega) hM hw'
  obtain ⟨hpos,hsquare,hcube⟩ := f05B6ListCheck_sound q c a b d (hbox a b d hr)
  apply f05QuarticCover_of_split_bounds q c m l p (by omega) hw
  · intro s hs hs4 ht
    have hlow := hpos s hs hs4 ht
    exact hlow.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right R ha) (Nat.mul_le_mul_right (n - s) hb)) hdd)
  · intro k hk hR hS
    rw [h2] at hR ⊢
    rw [h4]
    have hls := hsquare k hk hR hS
    exact hls.trans_le (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right (M - k) ha) (Nat.mul_le_mul_right n hb)) hdd)
  · intro k hk hR hc
    rw [h2] at hR ⊢
    rw [h4]
    have hls := hcube k hk hR hc
    exact hls.trans_le (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right (M - k) ha) (Nat.mul_le_mul_right n hb)) hdd)

public theorem f06MixedHilbertSeries_boundedBySix_small_supported {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c : Nat) (h7 : 7 ≤ q + c) (h14 : q + c ≤ 14) (hN : 13 ≤ 2 * c + q)
    (hclean : c ∉ f05B6ExpectedSmallExceptions (q + c)) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  have hsum : cs.sum = 2 * c + q := by simp [cs,Nat.mul_comm]
  exact f05B6HilbertSeries_of_quarticWitness q c hN b hb
    (f05QuadraticLateRankWitness_of_cover cs 4 (by omega) (f05B6Small_coverChoices q c h7 h14 hN hclean) b hb)

end PublicationFormalization.H1053
