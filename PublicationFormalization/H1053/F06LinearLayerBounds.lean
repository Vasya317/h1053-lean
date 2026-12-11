module

public import PublicationFormalization.H1053.F06BaseHilbert
public import PublicationFormalization.H1053.F06CountVector
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

private theorem boundsTrans {e a b : List Nat}
    (hea : List.Forall₂ (· ≤ ·) e a) (hab : List.Forall₂ (· ≤ ·) a b) :
    List.Forall₂ (· ≤ ·) e b := by
  induction hea generalizing b with
  | nil => cases hab; exact List.Forall₂.nil
  | @cons x y es ys hxy _ ih =>
    cases hab with
    | cons hyz htail => exact List.Forall₂.cons (hxy.trans hyz) (ih htail)

public theorem f06PowerCount_mono_caps {a b : List Nat} (hab : List.Forall₂ (· ≤ ·) a b)
    (u : Nat) : f06PowerCount a u ≤ f06PowerCount b u := by
  rw [← f06Powers_count, ← f06Powers_count,
    ← List.toFinset_card_of_nodup (f06Powers_nodup a u),
    ← List.toFinset_card_of_nodup (f06Powers_nodup b u)]
  apply Finset.card_le_card
  intro e he
  obtain ⟨hbound, hdeg⟩ := (f06Powers_mem a e u).mp (List.mem_toFinset.mp he)
  exact List.mem_toFinset.mpr ((f06Powers_mem b e u).mpr ⟨boundsTrans hbound hab, hdeg⟩)

public theorem f06PowerCount_replicate_one (n u : Nat) :
    f06PowerCount (List.replicate n 1) u = n.choose u := by
  have hp : f06BaselinePolynomial (List.replicate n 1) = (1 + Polynomial.X) ^ n := by
    simpa using f06BaselinePolynomial_mixedChains 0 n
  have h := f06BaselinePolynomial_coeff (List.replicate n 1) u
  rw [hp, Polynomial.coeff_one_add_X_pow] at h
  exact Int.ofNat_inj.mp h.symm

private theorem capsAboveOnes (p q : Nat) :
    List.Forall₂ (· ≤ ·) (List.replicate (p + q) 1)
      (List.replicate p 2 ++ List.replicate q 1) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp, ?_⟩
  intro i h1 h2
  change ((List.replicate (p + q) 1)[i]'h1) ≤
    ((List.replicate p 2 ++ List.replicate q 1)[i]'h2)
  rw [List.getElem_replicate]
  by_cases h : i < p
  · rw [List.getElem_append_left (by simpa using h), List.getElem_replicate]
    decide
  · rw [List.getElem_append_right (by simpa using h), List.getElem_replicate]

private theorem chooseThreeIdentity (n : Nat) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  change (Nat.factorial 3) * n.choose 3 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
  ring

private theorem chooseThree_le_chooseEight {n : Nat} (h : 16 ≤ n) : n.choose 3 ≤ n.choose 8 := by
  calc n.choose 3 ≤ n.choose 4 := Nat.choose_le_succ_of_lt_half_left (by omega)
    _ ≤ n.choose 5 := Nat.choose_le_succ_of_lt_half_left (by omega)
    _ ≤ n.choose 6 := Nat.choose_le_succ_of_lt_half_left (by omega)
    _ ≤ n.choose 7 := Nat.choose_le_succ_of_lt_half_left (by omega)
    _ ≤ n.choose 8 := Nat.choose_le_succ_of_lt_half_left (by omega)

private theorem uEightLargeBound (p q : Nat) (h : 16 ≤ p + q) :
    8 * (p + q) * (p + q - 1) ≤
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) 8 * (p + q - 9) := by
  let n := p + q
  let H := f06PowerCount (List.replicate p 2 ++ List.replicate q 1) 8
  change 8 * n * (n - 1) ≤ H * (n - 9)
  have hH : n.choose 3 ≤ H := by
    have hcount := f06PowerCount_mono_caps (capsAboveOnes p q) 8
    rw [f06PowerCount_replicate_one] at hcount
    exact (chooseThree_le_chooseEight h).trans hcount
  have h48 : 48 ≤ (n - 2) * (n - 9) :=
    (show 48 ≤ 14 * 7 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  apply Nat.le_of_mul_le_mul_left (c := 6) _ (by decide)
  calc
    6 * (8 * n * (n - 1)) = n * (n - 1) * 48 := by ring
    _ ≤ n * (n - 1) * ((n - 2) * (n - 9)) := Nat.mul_le_mul_left _ h48
    _ = (6 * n.choose 3) * (n - 9) := by rw [chooseThreeIdentity]; ring
    _ ≤ 6 * (H * (n - 9)) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hH)

private def uEightFast (p q : Nat) : Nat :=
  ((f06CountVector (List.replicate p 2 ++ List.replicate q 1) 8)[8]?).getD 0

private theorem uEightFast_eq (p q : Nat) :
    uEightFast p q = f06PowerCount (List.replicate p 2 ++ List.replicate q 1) 8 := by
  exact f06CountVector_at _ le_rfl

private theorem uEightSmallTable : ∀ (j : Fin 6) (p : Fin 16),
    let n := 10 + j.val
    p.val ≤ n → 19 ≤ n + p.val →
      8 * n * (n - 1) ≤ uEightFast p.val (n - p.val) * (n - 9) := by
  decide +kernel

/-- Exact dimension inequality (5) of the linear layer for B=9, u=8.
The finite boundary and the unbounded range n>=16 are both verified in Lean. -/
public theorem f06LinearU8AmbientInequality (p q : Nat) (hN : 19 ≤ 2 * p + q) :
    8 * (p + q) * (p + q - 1) ≤
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) 8 * (p + q - 9) := by
  by_cases hn : 16 ≤ p + q
  · exact uEightLargeBound p q hn
  · let j : Fin 6 := ⟨p + q - 10, by omega⟩
    let p' : Fin 16 := ⟨p, by omega⟩
    have h : 10 + j.val = p + q := by dsimp [j]; omega
    have htab := uEightSmallTable j p'
    dsimp only at htab
    rw [h] at htab
    have hq : p + q - p'.val = q := by dsimp [p']; omega
    rw [hq, uEightFast_eq] at htab
    exact htab (by dsimp [p']; omega) (by dsimp [p']; omega)

private theorem nextChoose (n u s : Nat) (hu : u ≤ n) (hs : s < u) :
    (n - s) * (n - (s + 1)).choose (u - (s + 1)) =
      (u - s) * (n - s).choose (u - s) := by
  have h := Nat.add_one_mul_choose_eq (n - (s + 1)) (u - (s + 1))
  rw [show n - (s + 1) + 1 = n - s by omega, show u - (s + 1) + 1 = u - s by omega] at h
  exact h.trans (Nat.mul_comm _ _)

private theorem nestedChooseRatio (n u s : Nat) (hu : u < n) (hs0 : 1 ≤ s) (hs : s ≤ u) :
    (n - 1) * (n - s).choose (u - s) ≤ (n - s) * (n - 1).choose (u - 1) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hzero : s = 0
    · subst s
      rfl
    · have hprev := ih (by omega) (by omega)
      have hc := nextChoose n u s (Nat.le_of_lt hu) (by omega)
      apply Nat.le_of_mul_le_mul_left (c := n - s) _ (by omega)
      calc
        (n - s) * ((n - 1) * (n - (s + 1)).choose (u - (s + 1))) =
            (n - 1) * ((n - s) * (n - (s + 1)).choose (u - (s + 1))) := by ring
        _ = (u - s) * ((n - 1) * (n - s).choose (u - s)) := by rw [hc]; ring
        _ ≤ (u - s) * ((n - s) * (n - 1).choose (u - 1)) := Nat.mul_le_mul_left _ hprev
        _ ≤ (n - (s + 1)) * ((n - s) * (n - 1).choose (u - 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = (n - s) * ((n - (s + 1)) * (n - 1).choose (u - 1)) := by ring

/-- Inequality (4), with denominators cleared. Holds for the entire
range used by the linear stratum estimate, not just u=8. -/
public theorem f06LinearChooseRatio (n u s : Nat) (hu : u < n) (hs0 : 1 ≤ s) (hs : s ≤ u) :
    n * (n - 1) * (n - s).choose (u - s) ≤ u * (n - s) * n.choose u := by
  have h := Nat.mul_le_mul_left n (nestedChooseRatio n u s hu hs0 hs)
  have h₀ : n * (n - 1).choose (u - 1) = u * n.choose u := by
    simpa using nextChoose n u 0 (Nat.le_of_lt hu) (by omega)
  calc
    _ = n * ((n - 1) * (n - s).choose (u - s)) := by ring
    _ ≤ n * ((n - s) * (n - 1).choose (u - 1)) := h
    _ = (n - s) * (n * (n - 1).choose (u - 1)) := by ring
    _ = _ := by rw [h₀]; ring

/-- Denominator-free form of the implication from (2), (4), (5) to the
strict margin in §22. The projective dimension subtracts one. -/
public theorem f06LinearStrictMargin_of_ambient (n u s A H : Nat) (hn : u + 2 ≤ n)
    (hs0 : 1 ≤ s) (hs : s ≤ u) (hAmbient : u * n * (n - 1) ≤ H * (n - u - 1))
    (hAnn : A * n.choose u ≤ H * (n - s).choose (u - s)) :
    n * (s * (n - s) + A - 1) < H * (n - s) := by
  have hann : A * n * (n - 1) ≤ H * u * (n - s) := by
    apply Nat.le_of_mul_le_mul_right (c := n.choose u) _ (Nat.choose_pos (by omega))
    calc
      _ = (A * n.choose u) * (n * (n - 1)) := by ring
      _ ≤ (H * (n - s).choose (u - s)) * (n * (n - 1)) := Nat.mul_le_mul_right _ hAnn
      _ = H * (n * (n - 1) * (n - s).choose (u - s)) := by ring
      _ ≤ H * (u * (n - s) * n.choose u) := Nat.mul_le_mul_left _ (f06LinearChooseRatio n u s (by omega) hs0 hs)
      _ = _ := by ring
  have hamb : n * (n - 1) * s ≤ H * (n - u - 1) := by
    calc _ ≤ n * (n - 1) * u := Nat.mul_le_mul_left _ hs
      _ = u * n * (n - 1) := by ring
      _ ≤ _ := hAmbient
  have hweak : n * (s * (n - s) + A) ≤ H * (n - s) := by
    apply Nat.le_of_mul_le_mul_right (c := n - 1) _ (by omega)
    calc
      _ = (n * (n - 1) * s) * (n - s) + A * n * (n - 1) := by ring
      _ ≤ H * (n - u - 1) * (n - s) + H * u * (n - s) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hamb) hann
      _ = _ := by
        rw [← Nat.add_mul, ← Nat.mul_add, show n - u - 1 + u = n - 1 by omega]
        ring
  have hpos : 0 < s * (n - s) := Nat.mul_pos (by omega) (by omega)
  exact (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)).trans_le hweak

/-- The former u=8 result remains the exact special case. -/
public theorem f06LinearU8StrictMargin (p q s A : Nat) (hN : 19 ≤ 2 * p + q)
    (hs0 : 1 ≤ s) (hs : s ≤ 8)
    (hAnn : A * (p + q).choose 8 ≤
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) 8 * (p + q - s).choose (8 - s)) :
    (p + q) * (s * (p + q - s) + A - 1) <
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) 8 * (p + q - s) :=
  f06LinearStrictMargin_of_ambient (p + q) 8 s A _ (by omega) hs0 hs
    (f06LinearU8AmbientInequality p q hN) hAnn

private theorem smallLinearCount_eq (p q u : Nat) (hu : u ≤ 8) :
    ((f06CountVector (List.replicate p 2 ++ List.replicate q 1) 8)[u]?).getD 0 =
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u :=
  f06CountVector_at _ hu

private def smallLinearCase (n p u s : Nat) : Bool :=
  let H := ((f06CountVector (List.replicate p 2 ++ List.replicate (n - p) 1) 8)[u]?).getD 0
  decide (p ≤ n ∧ 2 ≤ u ∧ 2 * u + 3 ≤ n + p ∧ 1 ≤ s ∧ s ≤ u →
    n * (s * (n - s) + H * (n - s).choose (u - s) / n.choose u - 1) < H * (n - s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem smallLinearStrata : ∀ (j : Fin 12) (p : Fin 16) (u s : Fin 9),
    smallLinearCase (4 + j.val) p.val u.val s.val = true := by
  decide +kernel

private theorem chooseTwoIdentity (n : Nat) : 2 * n.choose 2 = n * (n - 1) := by
  change (Nat.factorial 2) * n.choose 2 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ, Nat.mul_comm]

private theorem linearAmbientLarge (p q u : Nat) (hn : 16 ≤ p + q) (h2 : 2 ≤ u) (h8 : u ≤ 8) :
    u * (p + q) * (p + q - 1) ≤ f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u *
      (p + q - u - 1) := by
  let n := p + q
  let H := f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u
  change u * n * (n - 1) ≤ H * (n - u - 1)
  have hcount := f06PowerCount_mono_caps (capsAboveOnes p q) u
  rw [f06PowerCount_replicate_one] at hcount
  change n.choose u ≤ H at hcount
  by_cases he : u = 2
  · have hfactor : 4 ≤ n - u - 1 := by omega
    calc
      _ = 2 * (n * (n - 1)) := by rw [he]; ring
      _ = 4 * n.choose 2 := by rw [← chooseTwoIdentity n]; ring
      _ ≤ (n - u - 1) * n.choose 2 := Nat.mul_le_mul_right _ hfactor
      _ ≤ _ := by rw [Nat.mul_comm (n - u - 1), ← he]; exact Nat.mul_le_mul_right _ hcount
  · have hchoose : ∀ k, 3 ≤ k → k ≤ 8 → n.choose 3 ≤ n.choose k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk hk8
        by_cases hc : k + 1 = 3
        · rw [hc]
        · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    have h3 := (hchoose u (by omega) h8).trans hcount
    have hfactor : 6 * u ≤ (n - 2) * (n - u - 1) :=
      (show 6 * u ≤ 14 * 7 by omega).trans (Nat.mul_le_mul (by omega) (by omega))
    apply Nat.le_of_mul_le_mul_left (c := 6) _ (by decide)
    calc
      _ = n * (n - 1) * (6 * u) := by ring
      _ ≤ n * (n - 1) * ((n - 2) * (n - u - 1)) := Nat.mul_le_mul_left _ hfactor
      _ = (6 * n.choose 3) * (n - u - 1) := by rw [chooseThreeIdentity]; ring
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)

/-- Strict numerical margin for every linear layer needed by B9-R1, with
no gap at the small mixed socles. The finite branch uses (2) with exact
integer division; it does not assume (5) where (5) can fail. -/
public theorem f06LinearStrictMargin_B9 (p q u s A : Nat) (h2 : 2 ≤ u) (h8 : u ≤ 8)
    (hN : 2 * u + 3 ≤ 2 * p + q) (hs0 : 1 ≤ s) (hs : s ≤ u)
    (hAnn : A * (p + q).choose u ≤
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u * (p + q - s).choose (u - s)) :
    (p + q) * (s * (p + q - s) + A - 1) <
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u * (p + q - s) := by
  let n := p + q
  let H := f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u
  have hnu : u + 2 ≤ n := by dsimp [n]; omega
  by_cases hn : 16 ≤ n
  · exact f06LinearStrictMargin_of_ambient n u s A H hnu hs0 hs
      (linearAmbientLarge p q u hn h2 h8) hAnn
  · let j : Fin 12 := ⟨n - 4, by omega⟩
    let p' : Fin 16 := ⟨p, by dsimp [n] at hn; omega⟩
    let u' : Fin 9 := ⟨u, by omega⟩
    let s' : Fin 9 := ⟨s, by omega⟩
    have hj : 4 + j.val = p + q := by dsimp [j, n]; omega
    have htab := smallLinearStrata j p' u' s'
    simp only [smallLinearCase, decide_eq_true_eq] at htab
    dsimp only [p', u', s'] at htab
    rw [hj, show p + q - p = q by omega, smallLinearCount_eq p q u h8] at htab
    have ht := htab ⟨by omega, h2, by omega, hs0, hs⟩
    have hdiv : A ≤ H * (n - s).choose (u - s) / n.choose u :=
      (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega))).mpr hAnn
    exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.add_le_add_left hdiv _) _)).trans_lt ht

private theorem chooseMonoToHalf {n a b : Nat} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Count just the monomials with exactly one squared cubic variable
and all other positive exponents equal to one. -/
public theorem f06MixedCount_oneSquare_le (p q u : Nat) (hu : 2 ≤ u) :
    p * (p + q - 1).choose (u - 2) ≤
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u := by
  induction p generalizing u with
  | zero => simp
  | succ p ih =>
    let n := p + q
    let cs := List.replicate p 2 ++ List.replicate q 1
    have hsplit : f06PowerCount (List.replicate (p+1) 2 ++ List.replicate q 1) u =
        (f06PowerCount cs u + f06PowerCount cs (u - 1)) + f06PowerCount cs (u - 2) := by
      rw [List.replicate_succ, List.cons_append]
      simp [cs, f06PowerCount, min_eq_left hu, List.range_succ, Nat.add_assoc]
    have hbin : n.choose (u - 2) ≤ f06PowerCount cs (u - 2) := by
      have hh := f06PowerCount_mono_caps (capsAboveOnes p q) (u - 2)
      rwa [f06PowerCount_replicate_one] at hh
    rw [hsplit, show p + 1 + q - 1 = n by dsimp [n]; omega]
    by_cases hp : p = 0
    · subst p
      simp only [Nat.zero_add, one_mul]
      exact hbin.trans (Nat.le_add_left _ _)
    · by_cases he : u = 2
      · subst u
        have hh := ih 2 (by decide)
        change p * (n-1).choose (2-2) ≤ f06PowerCount cs 2 at hh
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.mul_one] at hh hbin ⊢
        omega
      · have hprev := ih u hu
        have hprev' := ih (u - 1) (by omega)
        change p * (n - 1).choose (u - 2) ≤ f06PowerCount cs u at hprev
        change p * (n - 1).choose (u - 1 - 2) ≤ f06PowerCount cs (u - 1) at hprev'
        have hn : n - 1 + 1 = n := by dsimp [n]; omega
        have hadd := Nat.choose_succ_succ (n - 1) (u - 3)
        change (n - 1 + 1).choose (u - 3 + 1) =
          (n - 1).choose (u - 3) + (n - 1).choose (u - 3 + 1) at hadd
        rw [hn, show u - 3 + 1 = u - 2 by omega] at hadd
        have hpbin : p * n.choose (u - 2) ≤ f06PowerCount cs u + f06PowerCount cs (u - 1) := by
          rw [hadd, Nat.mul_add, show u - 3 = u - 1 - 2 by omega, Nat.add_comm]
          exact Nat.add_le_add hprev hprev'
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add hpbin hbin

private theorem linearAmbientUnbounded (p q u : Nat) (hn : 10 ≤ p + q)
    (h2 : 2 ≤ u) (hN : 2 * u + 3 ≤ 2 * p + q) :
    u * (p + q) * (p + q - 1) ≤ f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u *
      (p + q - u - 1) := by
  let n := p + q
  let H := f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u
  change u * n * (n - 1) ≤ H * (n - u - 1)
  have hn' : 10 ≤ n := hn
  have hnu : u + 2 ≤ n := by dsimp [n]; omega
  have hcount := f06PowerCount_mono_caps (capsAboveOnes p q) u
  rw [f06PowerCount_replicate_one] at hcount
  change n.choose u ≤ H at hcount
  by_cases he : u = 2
  · have hfactor : 4 ≤ n - u - 1 := by omega
    calc
      _ = 2 * (n * (n - 1)) := by rw [he]; ring
      _ = 4 * n.choose 2 := by rw [← chooseTwoIdentity n]; ring
      _ ≤ (n - u - 1) * n.choose 2 := Nat.mul_le_mul_right _ hfactor
      _ ≤ _ := by rw [Nat.mul_comm (n - u - 1), ← he]; exact Nat.mul_le_mul_right _ hcount
  by_cases hhalf : u ≤ n / 2
  · have hchoose := (chooseMonoToHalf (show 3 ≤ u by omega) hhalf).trans hcount
    have hfactor : 6 * u ≤ (n - 2) * (n - u - 1) := by
      rcases eq_or_lt_of_le (show 3 ≤ u by omega) with h | h
      · have hb := Nat.mul_le_mul (show 8 ≤ n - 2 by omega) (show 6 ≤ n - u - 1 by omega)
        omega
      · calc
          _ ≤ 8 * (u - 1) := by omega
          _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left (c := 6) _ (by decide)
    calc
      _ = n * (n - 1) * (6 * u) := by ring
      _ ≤ n * (n - 1) * ((n - 2) * (n - u - 1)) := Nat.mul_le_mul_left _ hfactor
      _ = (6 * n.choose 3) * (n - u - 1) := by rw [chooseThreeIdentity]; ring
      _ ≤ 6 * (H * (n - u - 1)) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hchoose)
  · let v := n - u - 1
    have hv : 1 ≤ v := by dsimp [v]; omega
    let a := n - 2 * v - 1
    have heq : n = a + 2 * v + 1 := by dsimp [a, v]; omega
    have hap : a + 2 ≤ p := by dsimp [a, v, n]; omega
    have hNext : n - 1 ≤ v * p := by
      calc
        _ = a + 2 * v := by omega
        _ ≤ v * a + 2 * v := Nat.add_le_add_right
          (by simpa using Nat.mul_le_mul_right a hv) _
        _ = v * (a + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left v hap
    have hsym : (n - 1).choose (v + 2) = (n - 1).choose (u - 2) :=
      Nat.choose_symm_of_eq_add (by dsimp [v]; omega)
    have hceil : 3 ≤ v + 2 := by omega
    have hhalf' : v + 2 ≤ (n - 1) / 2 ∨ u - 2 ≤ (n - 1) / 2 := by dsimp [v]; omega
    have hbin : (n - 1).choose 3 ≤ (n - 1).choose (u - 2) := by
      rcases hhalf' with h | h
      · rw [← hsym]
        exact chooseMonoToHalf hceil h
      · exact chooseMonoToHalf (by omega) h
    have hcb : n * (n - 2) ≤ (n - 1).choose 3 := by
      have hhead : 6 * n ≤ (n - 1) * (n - 3) :=
        (show 6 * n ≤ (n - 1) * 7 by omega).trans (Nat.mul_le_mul_left _ (by omega))
      apply Nat.le_of_mul_le_mul_left (c := 6) _ (by decide)
      rw [chooseThreeIdentity, show n - 1 - 1 = n - 2 by omega,
        show n - 1 - 2 = n - 3 by omega]
      calc
        _ = (6 * n) * (n - 2) := by ring
        _ ≤ ((n - 1) * (n - 3)) * (n - 2) := Nat.mul_le_mul_right _ hhead
        _ = _ := by ring
    have hcn : n * u ≤ (n - 1).choose (u - 2) :=
      (Nat.mul_le_mul_left n (by omega : u ≤ n - 2)).trans (hcb.trans hbin)
    have hm := f06MixedCount_oneSquare_le p q u h2
    change p * (n - 1).choose (u - 2) ≤ H at hm
    calc
      _ = (n - 1) * (n * u) := by ring
      _ ≤ (v * p) * (n - 1).choose (u - 2) := Nat.mul_le_mul hNext hcn
      _ = (p * (n - 1).choose (u - 2)) * v := by ring
      _ ≤ _ := Nat.mul_le_mul_right v hm

/-- Strict numerical margin for the upper linear layer for all mixed
square/cubic profiles, with no upper bound on the degree. -/
public theorem f06LinearStrictMargin_mixed (p q u s A : Nat) (h2 : 2 ≤ u)
    (hN : 2 * u + 3 ≤ 2 * p + q) (hs0 : 1 ≤ s) (hs : s ≤ u)
    (hAnn : A * (p + q).choose u ≤
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u * (p + q - s).choose (u - s)) :
    (p + q) * (s * (p + q - s) + A - 1) <
      f06PowerCount (List.replicate p 2 ++ List.replicate q 1) u * (p + q - s) := by
  by_cases hn : 10 ≤ p + q
  · exact f06LinearStrictMargin_of_ambient (p + q) u s A _ (by omega) hs0 hs
      (linearAmbientUnbounded p q u hn h2 hN) hAnn
  · exact f06LinearStrictMargin_B9 p q u s A h2 (by omega) hN hs0 hs hAnn

end PublicationFormalization.H1053
