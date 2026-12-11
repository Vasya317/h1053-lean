module

public import PublicationFormalization.H1053.F05CubicWindows
public import PublicationFormalization.H1053.F05StandardMonomials

namespace PublicationFormalization.H1053

private theorem positive_add_two_count (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 2) :
    f05PositiveCaps xs + xs.count 2 = xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
      simp [f05PositiveCaps] at ht ⊢ <;> omega

private theorem subtraction_stats {cs ds : List Nat} (h : List.Forall₂ (· ≤ ·) ds cs)
    (hc : ∀ x ∈ cs, x ≤ 2) :
    let rs := List.zipWith (· - ·) cs ds
    (∀ x ∈ rs, x ≤ 2) ∧ rs.sum + ds.sum = cs.sum ∧ rs.count 2 ≤ cs.count 2 := by
  induction h with
  | nil => simp
  | @cons d c ds cs hdc _ ih =>
    have hcs := hc c List.mem_cons_self
    obtain ⟨ht, hs, hct⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    dsimp only [List.zipWith]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact ht x hx
    · simp only [List.sum_cons]
      omega
    · by_cases h₂ : c - d = 2
      · have he : c = 2 := by omega
        rw [h₂, he, List.count_cons_self, List.count_cons_self]
        omega
      · rw [List.count_cons_of_ne h₂]
        by_cases he : c = 2
        · rw [he, List.count_cons_self]
          omega
        · rwa [List.count_cons_of_ne he]

private theorem positive_caps_eq_length (cs : List Nat) (hc : ∀ x ∈ cs, 0 < x) :
    f05PositiveCaps cs = cs.length := by
  induction cs with
  | nil => decide
  | cons x xs ih =>
    have hx := hc x List.mem_cons_self
    have ht := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    rw [show f05PositiveCaps (x :: xs) = f05PositiveCaps xs + 1 by simp [f05PositiveCaps, hx], ht]
    rfl

private theorem choose_two_gain (n d : Nat) (hn : 0 < n) :
    n.choose 2 + d ≤ (n + d).choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    change n.choose 2 + (d + 1) ≤ (n + d + 1).choose 2
    rw [Nat.choose_succ_succ' (n + d) 1, Nat.choose_one_right]
    norm_num only [Nat.reduceAdd]
    omega

/-- A degree-u leading monomial cannot remove more than u from
the sum of the counts of surviving and still-cubic coordinates. Each
additional surviving coordinate compensates for a possible cubic loss
in the residual quadratic layer. -/
public theorem f05ResidualQuadraticLower (cs ds : List Nat) (u : Nat)
    (hcs : ∀ c ∈ cs, 1 ≤ c ∧ c ≤ 2) (hn : u < cs.length)
    (hd : List.Forall₂ (· ≤ ·) ds cs) (hw : ds.sum = u) :
    (cs.length - u).choose 2 + cs.count 2 ≤ f06PowerCount (List.zipWith (· - ·) cs ds) 2 := by
  let rs := List.zipWith (· - ·) cs ds
  let n := cs.length
  let R := f05PositiveCaps rs
  let c := cs.count 2
  let C := rs.count 2
  obtain ⟨hcap, hsum, hcounts⟩ := subtraction_stats hd (fun x hx => (hcs x hx).2)
  have hright : R + C = rs.sum := positive_add_two_count rs hcap
  have hleft : n + c = cs.sum := by
    dsimp only [n, c]
    rw [← positive_caps_eq_length cs (fun x hx => (hcs x hx).1)]
    exact positive_add_two_count cs (fun x hx => (hcs x hx).2)
  change rs.sum + ds.sum = cs.sum at hsum
  change C ≤ c at hcounts
  let a := n - u
  have hA : 0 < a := by dsimp [a, n]; omega
  have hr : R = a + (c - C) := by dsimp [a]; omega
  have hchoose := choose_two_gain a (c - C) hA
  rw [← hr] at hchoose
  rw [(f05PowerCount_through_cubic rs hcap).2.2.1]
  change a.choose 2 + c ≤ R.choose 2 + C
  omega

public theorem f05B5CubicResidualQuadraticLower (cs ds : List Nat)
    (hcs : ∀ c ∈ cs, 1 ≤ c ∧ c ≤ 2) (hn : 4 ≤ cs.length)
    (hd : List.Forall₂ (· ≤ ·) ds cs) (hw : ds.sum = 3) :
    (cs.length - 3).choose 2 + cs.count 2 ≤ f06PowerCount (List.zipWith (· - ·) cs ds) 2 :=
  f05ResidualQuadraticLower cs ds 3 hcs (by omega) hd hw

/-- For every nonzero homogeneous vector in the actual quadratic/cubic complete
intersection, the residual-cap count gives a lower bound for the rank of
multiplication on the quadratic layer. No extremal shadow theorem is used. -/
public theorem f05QuadraticRank_lower {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (u : Nat) (hn : u < n) (hc : ∀ i, 1 ≤ cap i ∧ cap i ≤ 2)
    (w : F06LayerIndex cap u → K) (hw : w ≠ 0) :
    (n - u).choose 2 + (List.ofFn fun i => cap i).count 2 ≤
      (f06LayerProductMatrix cap 2 (2 + u) (f06LayerRepresentative cap u w)).rank := by
  let P := f06LayerRepresentative cap u w
  let o : MonomialOrder (Fin n) := MonomialOrder.lex
  let d := o.degree P
  let cs := List.ofFn fun i => cap i
  let ds := List.ofFn fun i => d i
  have hp : P ≠ 0 := f05Rep_ne_zero cap u w hw
  have h := f05RepSupport_mem cap u w d ((o.degree_mem_support_iff P).mpr hp)
  have hmem : ds ∈ f06Powers cs u := (f06Powers_supportOfFn cap d u).mpr h
  obtain ⟨hds, hsum⟩ := (f06Powers_mem cs ds u).mp hmem
  have hcs : ∀ x ∈ cs, 1 ≤ x ∧ x ≤ 2 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hc i
  have hlo := f05ResidualQuadraticLower cs ds u hcs (by simpa [cs] using hn) hds hsum
  have he : List.ofFn (fun i => (cap - d) i) = List.zipWith (· - ·) cs ds := by
    apply List.ext_getElem (by simp [cs, ds])
    intro j _ _
    rw [List.getElem_ofFn, List.getElem_zipWith]
    simp [cs, ds, Finsupp.tsub_apply]
  have hr := f05LeadingMonomial_residualCap_rankLower cap o 2 u P hp
    (f06LayerRepresentative_homogeneous cap u w) ((f06MemSupport _ _ _).mp h).1
  rw [f05LayerCard_ofFn, he] at hr
  simpa [cs] using hlo.trans hr

public theorem f05B5CubicQuadraticRank_lower {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (hn : 4 ≤ n) (hc : ∀ i, 1 ≤ cap i ∧ cap i ≤ 2)
    (w : F06LayerIndex cap 3 → K) (hw : w ≠ 0) :
    (n - 3).choose 2 + (List.ofFn fun i => cap i).count 2 ≤
      (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank :=
  f05QuadraticRank_lower cap 3 (by omega) hc w hw

end PublicationFormalization.H1053
