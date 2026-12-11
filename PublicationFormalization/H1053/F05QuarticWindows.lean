module

public import PublicationFormalization.H1053.F05B5CubicLeadingBound
public import PublicationFormalization.H1053.F05B5FiniteIncidence

namespace PublicationFormalization.H1053

private theorem choose_pair_pred (n : Nat) :
    n.choose 2 = (n - 1).choose 2 + (n - 1) := by
  cases n with
  | zero => decide
  | succ n => rw [Nat.succ_sub_one, Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.add_comm]

/-- The three terms count four distinct variables, one squared cubic
variable with two other variables, or two squared cubic variables. -/
public theorem f05PowerCount_quartic (caps : List Nat) (hcap : ∀ c ∈ caps, c ≤ 2) :
    let n := f05PositiveCaps caps
    let c := caps.count 2
    f06PowerCount caps 4 = n.choose 4 + c * (n - 1).choose 2 + c.choose 2 := by
  induction caps with
  | nil => decide +kernel
  | cons a caps ih =>
    have ha := hcap a List.mem_cons_self
    have htail := fun x hx => hcap x (List.mem_cons_of_mem _ hx)
    let n := f05PositiveCaps caps
    let c := caps.count 2
    have h4 := ih htail
    obtain ⟨_,_,h2,h3⟩ := f05PowerCount_through_cubic caps htail
    change f06PowerCount caps 2 = n.choose 2 + c at h2
    change f06PowerCount caps 3 = n.choose 3 + c * (n - 1) at h3
    change f06PowerCount caps 4 = n.choose 4 + c * (n - 1).choose 2 + c.choose 2 at h4
    have hchoice := congrArg (fun z : Nat => c * z) (choose_pair_pred n)
    rw [Nat.mul_add] at hchoice
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · simpa [f06PowerCount, f05PositiveCaps,n,c] using h4
    · have hn : f05PositiveCaps (1 :: caps) = n + 1 := by simp [f05PositiveCaps,n,Nat.add_comm]
      have hc : (1 :: caps).count 2 = c := by simp [c]
      dsimp only
      rw [hn,hc,Nat.choose_succ_succ' n 3,Nat.add_sub_cancel]
      simp [f06PowerCount, List.range_succ, h3, h4]
      omega
    · have hn : f05PositiveCaps (2 :: caps) = n + 1 := by simp [f05PositiveCaps,n,Nat.add_comm]
      have hc : (2 :: caps).count 2 = c + 1 := by simp [c, Nat.add_comm]
      dsimp only
      rw [hn,hc,Nat.choose_succ_succ' n 3,Nat.choose_succ_succ' c 1,Nat.choose_one_right,Nat.add_sub_cancel,
        Nat.add_mul, Nat.one_mul]
      simp [f06PowerCount, List.range_succ, h2, h3, h4]
      omega

/-- Quartic formula also for the ordered square/cube profiles of the
incidence bounds, evaluated before choosing any coefficient vector. -/
public theorem f05Hilbert_quartic (q c : Nat) :
    f05B5Hilbert q c 4 = (q + c).choose 4 + c * (q + c - 1).choose 2 + c.choose 2 := by
  rw [f05B5Hilbert_eq _ _ _ (by decide)]
  have hcap : ∀ x ∈ List.replicate q 1 ++ List.replicate c 2, x ≤ 2 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [(List.mem_replicate.mp hx).2]
    · simp [(List.mem_replicate.mp hx).2]
  simpa [f05PositiveCaps,List.countP_replicate,List.count_append,List.count_replicate] using
    f05PowerCount_quartic _ hcap

/-- The quartic count depends only on the number of surviving coordinates and
the number of them that still have a cubic cap. -/
@[expose] public def f05QuarticCount (n c : Nat) : Nat :=
  n.choose 4 + c * (n - 1).choose 2 + c.choose 2

private theorem quarticSplittingLowerBound (n c : Nat) (hn : 3 ≤ n) (hc : 2 ≤ c) :
    f05QuarticCount (n - 1) (c - 1) ≤ f05QuarticCount n (c - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  unfold f05QuarticCount
  rw [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
    show d + 2 - 1 = d + 1 by omega, Nat.add_sub_cancel,
    Nat.choose_succ_succ' (m + 2) 3, Nat.choose_succ_succ' (m + 1) 2,
    Nat.choose_succ_succ' (m + 1) 1, Nat.choose_succ_succ' d 1, Nat.choose_one_right,
    Nat.choose_one_right, Nat.add_mul, Nat.one_mul, Nat.mul_add]
  have hg := Nat.le_mul_of_pos_right d (show 0 < m + 1 by omega)
  norm_num only [Nat.reduceAdd]
  omega

public theorem f05QuarticCount_remove_two_le_remove_cube (n c : Nat) (hn : 4 ≤ n) (hc : 0 < c) :
    f05QuarticCount (n - 2) c ≤ f05QuarticCount (n - 1) (c - 1) := by
  have h := quarticSplittingLowerBound (n - 1) (c + 1) (by omega) (by omega)
  rwa [show n - 1 - 1 = n - 2 by omega, Nat.add_sub_cancel,
    show c + 1 - 2 = c - 1 by omega] at h

/-- Leading residual-cap rank bound on the actual product from degree four
to degree six. Unlike a count of possible ranks, this certifies a minor. -/
public theorem f05QuadraticQuarticWindow_rankLower {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (P : MvPolynomial (Fin n) K)
    (hP : P ≠ 0) (hh : P.IsHomogeneous 2) (hlead : o.degree P ≤ cap)
    (hn : 3 ≤ n) (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2) :
    let c := (List.ofFn fun i => cap i).count 2
    (if ∃ i ∈ (o.degree P).support, cap i = 2 then
      f05QuarticCount (n - 1) (c - 1) else f05QuarticCount (n - 2) c) ≤
      (f06LayerProductMatrix cap 4 6 P).rank := by
  classical
  let d := o.degree P
  let c := (List.ofFn fun i => cap i).count 2
  let r := List.ofFn fun i => (cap - d) i
  have hd : f06Weight d = 2 := by
    rw [f06Weight, ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hh (show P.coeff d ≠ 0 from o.leadingCoeff_ne_zero_iff.mpr hP)
  have hp := f05Quadratic_residualProfiles cap d hpositive hcap hlead hd
  have hrc : ∀ x ∈ r, x ≤ 2 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (Nat.sub_le _ _).trans (hcap i)
  have hr := f05LeadingMonomial_residualCap_rankLower cap o 4 2 P hP hh hlead
  rw [f05LayerCard_ofFn] at hr
  change f06PowerCount r 4 ≤ (f06LayerProductMatrix cap 4 6 P).rank at hr
  rw [f05PowerCount_quartic r hrc] at hr
  change f05QuarticCount (f05PositiveCaps r) (r.count 2) ≤ _ at hr
  change (if ∃ i ∈ d.support, cap i = 2 then
    (f05PositiveCaps r = n - 1 ∧ r.count 2 = c - 1) ∨
      (f05PositiveCaps r = n ∧ r.count 2 = c - 2 ∧ 2 ≤ c ∧ 2 ≤ n)
    else f05PositiveCaps r = n - 2 ∧ r.count 2 = c) at hp
  change (if ∃ i ∈ d.support, cap i = 2 then _ else _) ≤ _
  by_cases ht : ∃ i ∈ d.support, cap i = 2
  · rw [ite_eq_left ht] at hp ⊢
    rcases hp with ⟨hN,hC⟩ | ⟨hN,hC,h2,_⟩
    · rwa [hN,hC] at hr
    · rw [hN,hC] at hr
      exact (quarticSplittingLowerBound n c hn h2).trans hr
  · rw [ite_eq_right ht] at hp ⊢
    rwa [hp.1,hp.2] at hr

/-- The paired-incidence window for a nonzero quadratic vector, detecting a
cubic coordinate in the literal bounded coefficient support. -/
public theorem f05QuadraticQuarticLayer_rankBounds {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (v : F06LayerIndex cap 2 → K) (hv : v ≠ 0)
    (hn : 3 ≤ n) (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2)
    (hfirst : ∀ i j, i ≤ j → cap j = 2 → cap i = 2) :
    let c := (List.ofFn fun i => cap i).count 2
    let C := ∃ e : F06LayerIndex cap 2, v e ≠ 0 ∧ ∃ i ∈ e.val.support, cap i = 2
    let R := (f06LayerProductMatrix cap 4 6 (f06LayerRepresentative cap 2 v)).rank
    (C → f05QuarticCount (n - 1) (c - 1) ≤ R) ∧ (¬ C → f05QuarticCount (n - 2) c ≤ R) := by
  classical
  let P := f06LayerRepresentative cap 2 v
  let o : MonomialOrder (Fin n) := MonomialOrder.lex
  have hp : P ≠ 0 := f05Rep_ne_zero cap 2 v hv
  have hw := f05RepSupport_mem cap 2 v (o.degree P) ((o.degree_mem_support_iff P).mpr hp)
  have hr := f05QuadraticQuarticWindow_rankLower cap o P hp
    (f06LayerRepresentative_homogeneous cap 2 v) ((f06MemSupport _ _ _).mp hw).1 hn hpositive hcap
  have he : (∃ a ∈ P.support, ∃ i ∈ a.support, cap i = 2) ↔
      ∃ e : F06LayerIndex cap 2, v e ≠ 0 ∧ ∃ i ∈ e.val.support, cap i = 2 := by
    constructor
    · rintro ⟨a,ha,hc⟩
      let e : F06LayerIndex cap 2 := ⟨a, f05RepSupport_mem cap 2 v a ha⟩
      have hv' : v e ≠ 0 := by
        rw [← f06LayerRepresentative_coeff cap 2 v e]
        exact MvPolynomial.mem_support_iff.mp ha
      exact ⟨e,hv',hc⟩
    · rintro ⟨e,he,hc⟩
      refine ⟨e.val,MvPolynomial.mem_support_iff.mpr ?_,hc⟩
      simpa only [P,f06LayerRepresentative_coeff] using he
  simp only [o, f05LexLeading_touchesCubic_iff cap P hp hfirst, he] at hr
  exact ⟨fun ht => by simpa only [ite_eq_left ht] using hr, fun ht => by simpa only [ite_eq_right ht] using hr⟩

end PublicationFormalization.H1053
