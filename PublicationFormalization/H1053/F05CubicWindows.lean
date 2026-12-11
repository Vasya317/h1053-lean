module

public import PublicationFormalization.H1053.F05LeadingLayerRank
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.NodupEquivFin

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- Count only surviving variables. A cap of zero is retained as a
coordinate and contributes no positive-degree monomials. -/
@[expose] public def f05PositiveCaps (caps : List Nat) : Nat :=
  caps.countP fun x => 0 < x

private theorem cubicCount_le_positive (caps : List Nat) : caps.count 2 ≤ f05PositiveCaps caps := by
  induction caps with
  | nil => decide
  | cons c caps ih =>
    by_cases h : c = 2
    · subst c
      simpa [f05PositiveCaps, List.count_cons, List.countP_cons, Nat.add_comm] using Nat.succ_le_succ ih
    · by_cases hc : 0 < c
      · have h' : (c :: caps).count 2 = caps.count 2 := by simp [h]
        rw [h']
        exact ih.trans (by simp [f05PositiveCaps, hc])
      · have hz : c = 0 := by omega
        subst c
        simpa [f05PositiveCaps, List.count_cons, List.countP_cons] using ih

private theorem cubicCount_mul_pred_add (caps : List Nat) :
    caps.count 2 * (f05PositiveCaps caps - 1) + caps.count 2 = caps.count 2 * f05PositiveCaps caps := by
  by_cases h : 0 < f05PositiveCaps caps
  · rw [← Nat.mul_succ, show (f05PositiveCaps caps - 1).succ = f05PositiveCaps caps by omega]
  · have hc : caps.count 2 = 0 := by have hh := cubicCount_le_positive caps; omega
    simp [hc]

/-- Exact Hilbert numbers through degree three for any ordered list of
caps in `{0,1,2}`. The last term counts the choice of a squared cubic
variable and a different surviving variable. -/
public theorem f05PowerCount_through_cubic (caps : List Nat) (hcap : ∀ c ∈ caps, c ≤ 2) :
    let n := f05PositiveCaps caps
    let c := caps.count 2
    f06PowerCount caps 0 = 1 ∧ f06PowerCount caps 1 = n ∧
    f06PowerCount caps 2 = n.choose 2 + c ∧
    f06PowerCount caps 3 = n.choose 3 + c * (n - 1) := by
  induction caps with
  | nil => decide +kernel
  | cons a caps ih =>
    have ha := hcap a List.mem_cons_self
    obtain ⟨h0, h1, h2, h3⟩ := ih (fun c hc => hcap c (List.mem_cons_of_mem _ hc))
    let n := f05PositiveCaps caps
    let c := caps.count 2
    change f06PowerCount caps 1 = n at h1
    change f06PowerCount caps 2 = n.choose 2 + c at h2
    change f06PowerCount caps 3 = n.choose 3 + c * (n - 1) at h3
    have hm : c * (n - 1) + c = c * n := cubicCount_mul_pred_add caps
    have hs : (n + 1 - 1) = n := Nat.add_sub_cancel _ _
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · simp [f06PowerCount, List.range_succ, f05PositiveCaps, h0, h1, h2, h3, n, c]
    · have hnc : f05PositiveCaps (1 :: caps) = n + 1 := by simp [f05PositiveCaps, n, Nat.add_comm]
      have hcc : (1 :: caps).count 2 = c := by simp [c]
      dsimp only
      rw [hnc, hcc, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, hs, Nat.choose_one_right]
      simp [f06PowerCount, List.range_succ, h0, h1, h2, h3]
      omega
    · have hnc : f05PositiveCaps (2 :: caps) = n + 1 := by simp [f05PositiveCaps, n, Nat.add_comm]
      have hcc : (2 :: caps).count 2 = c + 1 := by simp [c, Nat.add_comm]
      dsimp only
      rw [hnc, hcc, Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, hs, Nat.choose_one_right,
        Nat.add_mul, Nat.one_mul]
      simp [f06PowerCount, List.range_succ, h0, h1, h2, h3]
      omega

/-- The indexed enumeration of a layer is an exact bijection, and each
index stores the exponent of its image in the original coordinate order. -/
public theorem f05LayerEnumeration {n : Nat} (cap : F06Exponent n) (t : Nat) :
    let powers := f06Powers (List.ofFn fun i => cap i) t
    ∃ E : Fin powers.length ≃ F06LayerIndex cap t,
      ∀ j : Fin powers.length, List.ofFn (fun i => (E j).val i) = powers[j.val] := by
  classical
  let cs := List.ofFn fun i => cap i
  let powers := f06Powers cs t
  let mk (e : F06LayerIndex cap t) : {x // x ∈ powers} :=
    ⟨List.ofFn fun i => e.val i, (f06Powers_supportOfFn cap e.val t).mpr e.property⟩
  have hinj : Function.Injective mk := by
    intro a b h
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective (congrArg Subtype.val h)) i
  have hsurj : Function.Surjective mk := by
    intro a
    have hmem := a.property
    have hlen : a.val.length = n := by
      rw [((f06Powers_mem cs a.val t).mp hmem).1.length_eq]
      simp [cs]
    let e := exponentOfList n a.val
    have he : List.ofFn (fun i => e i) = a.val := listOfExponent hlen
    have h : e ∈ f06Support cap t := (f06Powers_supportOfFn cap e t).mp (he.symm ▸ hmem)
    exact ⟨⟨e, h⟩, Subtype.ext he⟩
  let F := Equiv.ofBijective mk ⟨hinj, hsurj⟩
  let G := List.Nodup.getEquiv powers (f06Powers_nodup cs t)
  refine ⟨G.trans F.symm, fun j => ?_⟩
  exact congrArg Subtype.val (F.apply_symm_apply (G j))

/-- The size of any abstract coordinate layer equals the enumerated
coefficient, with no condition on the socle. -/
public theorem f05LayerCard_ofFn {n : Nat} (cap : F06Exponent n) (t : Nat) :
    Fintype.card (F06LayerIndex cap t) = f06PowerCount (List.ofFn fun i => cap i) t := by
  obtain ⟨E, _⟩ := f05LayerEnumeration cap t
  rw [← Fintype.card_congr E, Fintype.card_fin, f06Powers_count]

/-- For multiplication on degree three the rank bound from the leading
monomial can be expressed using only counts of surviving and cubic caps. -/
public theorem f05LeadingCubicWindow_rankLower {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (b : Nat)
    (P : MvPolynomial (Fin n) K) (hP : P ≠ 0) (hh : P.IsHomogeneous b)
    (hlead : o.degree P ≤ cap) (hcap : ∀ i, cap i ≤ 2) :
    let cs := List.ofFn fun i => (cap - o.degree P) i
    let m := f05PositiveCaps cs
    m.choose 3 + cs.count 2 * (m - 1) ≤ (f06LayerProductMatrix cap 3 (3 + b) P).rank := by
  let cs := List.ofFn fun i => (cap - o.degree P) i
  have hc : ∀ x ∈ cs, x ≤ 2 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (Nat.sub_le _ _).trans (hcap i)
  have hr := f05LeadingMonomial_residualCap_rankLower cap o 3 b P hP hh hlead
  rw [f05LayerCard_ofFn, (f05PowerCount_through_cubic cs hc).2.2.2] at hr
  exact hr

private theorem sumOnSupport {n : Nat} (d : F06Exponent n) :
    ∑ i ∈ d.support, d i = f06Weight d := by
  unfold f06Weight
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact Finsupp.notMem_support_iff.mp hi

/-- A quadratic exponent has one doubled coordinate, or two unit
coordinates. This is a classification of actual supported monomials. -/
public theorem f05QuadraticSupport_cases {n : Nat} (d : F06Exponent n) (hd : f06Weight d = 2) :
    (∃ i, d.support = {i} ∧ d i = 2) ∨
    (∃ i j, i ≠ j ∧ d.support = {i, j} ∧ d i = 1 ∧ d j = 1) := by
  classical
  have hs : ∑ i ∈ d.support, d i = 2 := (sumOnSupport d).trans hd
  have hu : d.support.card ≤ 2 := by
    calc
      _ = ∑ i ∈ d.support, (1 : Nat) := by simp
      _ ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ = _ := hs
  have hz : 0 < d.support.card := by
    by_contra! hn
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he, Finset.sum_empty] at hs
    omega
  rcases (show d.support.card = 1 ∨ d.support.card = 2 by omega) with h1 | h2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [hi, Finset.sum_singleton] at hs
    exact Or.inl ⟨i, hi, hs⟩
  · obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp h2
    have hsum : d i + d j = 2 := by
      rw [hpair, Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hs
      exact hs
    have hi : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hpair]; simp))
    have hj : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [hpair]; simp))
    exact Or.inr ⟨i, j, hij, hpair, by omega, by omega⟩

private theorem residualPositiveCount {n : Nat} (cap d : F06Exponent n) (hd : d ≤ cap) :
    f05PositiveCaps (List.ofFn fun i => (cap - d) i) =
      f05PositiveCaps (List.ofFn fun i => cap i) - (d.support.filter fun i => cap i = d i).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < cap i
  let L : Finset (Fin n) := d.support.filter fun i => cap i = d i
  have hsub : L ⊆ S := by
    intro i hi
    have hm := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hm.2]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm.1)⟩
  have he : (Finset.univ.filter fun i => 0 < (cap - d) i) = S \ L := by
    ext i
    simp only [S, L, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
    change 0 < cap i - d i ↔ 0 < cap i ∧ ¬ (d i ≠ 0 ∧ cap i = d i)
    have hi : d i ≤ cap i := hd i
    omega
  simpa only [f05PositiveCaps, List.countP_ofFn, decide_eq_true_eq, S, L] using
    (congrArg Finset.card he).trans (Finset.card_sdiff_of_subset hsub)

private theorem residualCubicCount {n : Nat} (cap d : F06Exponent n) (hcap : ∀ i, cap i ≤ 2) :
    (List.ofFn fun i => (cap - d) i).count 2 =
      (List.ofFn fun i => cap i).count 2 - (d.support.filter fun i => cap i = 2).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => cap i = 2
  let L : Finset (Fin n) := d.support.filter fun i => cap i = 2
  have hsub : L ⊆ S := fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have he : (Finset.univ.filter fun i => (cap - d) i = 2) = S \ L := by
    ext i
    simp only [S, L, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
    change cap i - d i = 2 ↔ cap i = 2 ∧ ¬ (d i ≠ 0 ∧ cap i = 2)
    have hi := hcap i
    omega
  simpa only [List.count_ofFn, S, L] using (congrArg Finset.card he).trans (Finset.card_sdiff_of_subset hsub)

private theorem positiveMixed {n : Nat} (cap : F06Exponent n) (hcap : ∀ i, 1 ≤ cap i) :
    f05PositiveCaps (List.ofFn fun i => cap i) = n := by
  classical
  have h : (Finset.univ.filter fun i => 0 < cap i) = Finset.univ := by
    ext i
    simp [show 0 < cap i from hcap i]
  simp only [f05PositiveCaps, List.countP_ofFn, decide_eq_true_eq, h, Finset.card_univ, Fintype.card_fin]

/-- The loss profile from a genuinely mixed quadratic leading exponent.
The first case corresponds to two quadratic variables; the two cubic cases
retain either one fewer surviving variable or two fewer cubic variables. -/
public theorem f05Quadratic_residualProfiles {n : Nat} (cap d : F06Exponent n)
    (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2) (hfit : d ≤ cap) (hdeg : f06Weight d = 2) :
    let c := (List.ofFn fun i => cap i).count 2
    let r := List.ofFn fun i => (cap - d) i
    if ∃ i ∈ d.support, cap i = 2 then
      (f05PositiveCaps r = n - 1 ∧ r.count 2 = c - 1) ∨
      (f05PositiveCaps r = n ∧ r.count 2 = c - 2 ∧ 2 ≤ c ∧ 2 ≤ n)
    else f05PositiveCaps r = n - 2 ∧ r.count 2 = c := by
  classical
  dsimp only
  rw [residualPositiveCount cap d hfit, residualCubicCount cap d hcap, positiveMixed cap hpositive]
  rcases f05QuadraticSupport_cases d hdeg with ⟨i, hs, hd⟩ | ⟨i, j, hij, hs, hi, hj⟩
  · have h := hfit i
    have hw : cap i = 2 := by have h' := hcap i; omega
    simp [hs, Finset.filter_singleton, hd, hw]
  · have hp (k : Fin n) : cap k = 1 ∨ cap k = 2 := by
      have h₁ := hpositive k
      have h₂ := hcap k
      omega
    rcases hp i with hc | hc <;> rcases hp j with hc' | hc'
    · simp [hs, Finset.filter_insert, Finset.filter_singleton, hc, hc', hi, hj, hij]
    · simp [hs, Finset.filter_insert, Finset.filter_singleton, hc, hc', hi, hj]
    · simp [hs, Finset.filter_insert, Finset.filter_singleton, hc, hc', hi, hj]
    · have hsub : ({i, j} : Finset (Fin n)) ⊆ (Finset.univ.filter fun k => cap k = 2) := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [hc]
        · have hk' := Finset.mem_singleton.mp hk
          simp [hk', hc']
      have hcard := Finset.card_le_card hsub
      have htwo : 2 ≤ (Finset.univ.filter fun k => cap k = 2).card := by
        simpa [hij] using hcard
      have hn : 2 ≤ n := by
        have hh := Finset.card_le_univ ({i, j} : Finset (Fin n))
        simpa [hij] using hh
      simp [hs, Finset.filter_insert, Finset.filter_singleton, hc, hc', hi, hj, hij, htwo, hn]

/-- Replacing one cubic cap by two quadratic caps cannot lower the third
coefficient. Here the counts describe the two different residual bases. -/
private theorem cubicSplittingLowerBound (n c : Nat) (hn : 2 ≤ n) (hc : 2 ≤ c) :
    (n - 1).choose 3 + (c - 1) * (n - 1 - 1) ≤ n.choose 3 + (c - 2) * (n - 1) := by
  let m := n - 1
  let k := c - 2
  have h₁ : m + 1 = n := by dsimp [m]; omega
  have h₂ : c - 1 = k + 1 := by dsimp [k]; omega
  have hx : m - 1 ≤ m.choose 2 := by
    cases m with
    | zero => decide
    | succ j =>
      rw [Nat.choose_succ_succ j 1, Nat.choose_one_right]
      omega
  change m.choose 3 + (c - 1) * (m - 1) ≤ n.choose 3 + k * m
  rw [h₂, ← h₁, Nat.choose_succ_succ' m 2, Nat.add_mul, Nat.one_mul]
  change m.choose 3 + (k * (m - 1) + (m - 1)) ≤ m.choose 2 + m.choose 3 + k * m
  have hmono := Nat.mul_le_mul_left k (Nat.sub_le m 1)
  omega

/-- The actual multiplication matrix has the L0/L1 lower bound of the
quadratic-stratum argument. The type here is that of the leading monomial
for the supplied order, not a claim about an arbitrary term order. -/
public theorem f05QuadraticCubicWindow_rankLower {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (P : MvPolynomial (Fin n) K)
    (hP : P ≠ 0) (hh : P.IsHomogeneous 2) (hlead : o.degree P ≤ cap)
    (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2) :
    let c := (List.ofFn fun i => cap i).count 2
    (if ∃ i ∈ (o.degree P).support, cap i = 2 then
      (n - 1).choose 3 + (c - 1) * (n - 1 - 1)
    else (n - 2).choose 3 + c * (n - 2 - 1)) ≤
      (f06LayerProductMatrix cap 3 5 P).rank := by
  classical
  let d := o.degree P
  let c := (List.ofFn fun i => cap i).count 2
  let r := List.ofFn fun i => (cap - d) i
  have hd : f06Weight d = 2 := by
    rw [f06Weight, ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hh (show P.coeff d ≠ 0 from o.leadingCoeff_ne_zero_iff.mpr hP)
  have hp := f05Quadratic_residualProfiles cap d hpositive hcap hlead hd
  change (if ∃ i ∈ d.support, cap i = 2 then
    (f05PositiveCaps r = n - 1 ∧ r.count 2 = c - 1) ∨
      (f05PositiveCaps r = n ∧ r.count 2 = c - 2 ∧ 2 ≤ c ∧ 2 ≤ n)
    else f05PositiveCaps r = n - 2 ∧ r.count 2 = c) at hp
  have hr : (f05PositiveCaps r).choose 3 + r.count 2 * (f05PositiveCaps r - 1) ≤
      (f06LayerProductMatrix cap 3 5 P).rank := f05LeadingCubicWindow_rankLower cap o 2 P hP hh hlead hcap
  change (if ∃ i ∈ d.support, cap i = 2 then (n - 1).choose 3 + (c - 1) * (n - 1 - 1)
    else (n - 2).choose 3 + c * (n - 2 - 1)) ≤ (f06LayerProductMatrix cap 3 5 P).rank
  by_cases ht : ∃ i ∈ d.support, cap i = 2
  · rw [ite_eq_left ht] at hp ⊢
    rcases hp with ⟨hN, hC⟩ | ⟨hN, hC, hc2, hn2⟩
    · rwa [hN, hC] at hr
    · rw [hN, hC] at hr
      exact (cubicSplittingLowerBound n c hn2 hc2).trans hr
  · rw [ite_eq_right ht] at hp ⊢
    rwa [hp.1, hp.2] at hr

/-- With cubic coordinates first, any support monomial using a cubic
coordinate forces the lexicographic leading monomial to use one as well.
There is no assumption that the original polynomial is a monomial. -/
public theorem f05LexLeading_touchesCubic_iff {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (P : MvPolynomial (Fin n) K) (hP : P ≠ 0)
    (hfirst : ∀ i j, i ≤ j → cap j = 2 → cap i = 2) :
    (∃ i ∈ ((MonomialOrder.lex (σ := Fin n)).degree P).support, cap i = 2) ↔
      ∃ e ∈ P.support, ∃ i ∈ e.support, cap i = 2 := by
  classical
  let o : MonomialOrder (Fin n) := MonomialOrder.lex
  let d := o.degree P
  change (∃ i ∈ d.support, cap i = 2) ↔ ∃ e ∈ P.support, ∃ i ∈ e.support, cap i = 2
  constructor
  · intro hd
    exact ⟨d, (o.degree_mem_support_iff P).mpr hP, hd⟩
  · rintro ⟨e, he, i, hei, hi⟩
    by_contra hd
    have hz (k : Fin n) (hk : cap k = 2) : d k = 0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun h => hd ⟨k, h, hk⟩
    let m := e.support.min' ⟨i, hei⟩
    have hm : m ∈ e.support := Finset.min'_mem _ _
    have hmcap : cap m = 2 := hfirst m i (Finset.min'_le _ _ hei) hi
    have hlex : o.toSyn d < o.toSyn e := by
      change Finsupp.Lex (· < ·) (· < ·) d e
      apply Finsupp.lex_def.mpr
      refine ⟨m, ?_, ?_⟩
      · intro k hk
        rw [hz k (hfirst k m (le_of_lt hk) hmcap)]
        apply Eq.symm
        apply Finsupp.notMem_support_iff.mp
        exact fun h => (not_le_of_gt hk) (Finset.min'_le _ _ h)
      · rw [hz m hmcap]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
    exact (not_le_of_gt hlex) (o.le_degree he)

/-- The mixed list used by the actual quotient assembly puts cubics first. -/
public theorem f05MixedCaps_cubicFirst (p q : Nat) :
    let cs := List.replicate p 2 ++ List.replicate q 1
    let cap := exponentOfList cs.length cs
    ∀ i j, i ≤ j → cap j = 2 → cap i = 2 := by
  let cs := List.replicate p 2 ++ List.replicate q 1
  let cap := exponentOfList cs.length cs
  dsimp only
  have hx (i : Fin cs.length) : cap i = if i.val < p then 2 else 1 := by
    have he : cap i = cs[i.val] := by
      simp [cap, exponentOfList]
    rw [he]
    by_cases hi : i.val < p
    · rw [ite_eq_left hi]
      change (List.replicate p 2 ++ List.replicate q 1)[i.val] = 2
      rw [List.getElem_append_left (by simpa using hi), List.getElem_replicate]
    · rw [ite_eq_right hi]
      change (List.replicate p 2 ++ List.replicate q 1)[i.val] = 1
      rw [List.getElem_append_right (by simpa using hi), List.getElem_replicate]
  intro i j hij h
  have hj : j.val < p := by
    rw [show exponentOfList cs.length cs j = cap j from rfl, hx j] at h
    by_contra hj
    rw [ite_eq_right hj] at h
    omega
  have hi : i.val < p := (show i.val ≤ j.val from hij).trans_lt hj
  exact (hx i).trans (ite_eq_left hi)

/-- The rank bounds apply to the two manuscript cases for arbitrary
quadratic forms in the truncated algebra, not just their monomials. -/
public theorem f05QuadraticForm_rankBounds {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (P : MvPolynomial (Fin n) K) (hP : P ≠ 0)
    (hh : P.IsHomogeneous 2) (hbox : ∀ e ∈ P.support, e ≤ cap)
    (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2)
    (hfirst : ∀ i j, i ≤ j → cap j = 2 → cap i = 2) :
    let c := (List.ofFn fun i => cap i).count 2
    (if ∃ e ∈ P.support, ∃ i ∈ e.support, cap i = 2 then
      (n - 1).choose 3 + (c - 1) * (n - 1 - 1)
    else (n - 2).choose 3 + c * (n - 2 - 1)) ≤
      (f06LayerProductMatrix cap 3 5 P).rank := by
  classical
  let o : MonomialOrder (Fin n) := MonomialOrder.lex
  have hl := hbox _ ((o.degree_mem_support_iff P).mpr hP)
  have hr := f05QuadraticCubicWindow_rankLower cap o P hP hh hl hpositive hcap
  simpa only [o, f05LexLeading_touchesCubic_iff cap P hP hfirst] using hr

/-- Both rank bounds stated for the actual quotient layer, with the
presence of a cubic coordinate read from its retained coefficients. -/
public theorem f05QuadraticLayer_rankBounds {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (v : F06LayerIndex cap 2 → K) (hv : v ≠ 0)
    (hpositive : ∀ i, 1 ≤ cap i) (hcap : ∀ i, cap i ≤ 2)
    (hfirst : ∀ i j, i ≤ j → cap j = 2 → cap i = 2) :
    let c := (List.ofFn fun i => cap i).count 2
    let C := ∃ e : F06LayerIndex cap 2, v e ≠ 0 ∧ ∃ i ∈ e.val.support, cap i = 2
    let R := (f06LayerProductMatrix cap 3 5 (f06LayerRepresentative cap 2 v)).rank
    (C → (n - 1).choose 3 + (c - 1) * (n - 1 - 1) ≤ R) ∧
    (¬ C → (n - 2).choose 3 + c * (n - 2 - 1) ≤ R) := by
  classical
  let P := f06LayerRepresentative cap 2 v
  have hP : P ≠ 0 := by
    intro hzero
    apply hv
    funext e
    have h := congrArg (fun Q : MvPolynomial (Fin n) K => Q.coeff e.val) hzero
    change (f06LayerRepresentative cap 2 v).coeff e.val = (0 : MvPolynomial (Fin n) K).coeff e.val at h
    rw [f06LayerRepresentative_coeff] at h
    simpa using h
  have hs (a : F06Exponent n) (ha : a ∈ P.support) : a ∈ f06Support cap 2 := by
    by_contra hn
    apply (MvPolynomial.mem_support_iff.mp ha)
    change (∑ e : F06LayerIndex cap 2, MvPolynomial.monomial e.val (v e)).coeff a = 0
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro e _
    have he : e.val ≠ a := fun h => hn (h ▸ e.property)
    simp [MvPolynomial.coeff_monomial, he]
  have htype : (∃ a ∈ P.support, ∃ i ∈ a.support, cap i = 2) ↔
      ∃ e : F06LayerIndex cap 2, v e ≠ 0 ∧ ∃ i ∈ e.val.support, cap i = 2 := by
    constructor
    · rintro ⟨a, ha, h⟩
      let e : F06LayerIndex cap 2 := ⟨a, hs a ha⟩
      have hv' : v e ≠ 0 := by
        rw [← f06LayerRepresentative_coeff cap 2 v e]
        exact MvPolynomial.mem_support_iff.mp ha
      exact ⟨e, hv', h⟩
    · rintro ⟨e, he, h⟩
      refine ⟨e.val, MvPolynomial.mem_support_iff.mpr ?_, h⟩
      rwa [f06LayerRepresentative_coeff]
  have h := f05QuadraticForm_rankBounds cap P hP (f06LayerRepresentative_homogeneous cap 2 v)
    (fun a ha => ((f06MemSupport _ _ _).mp (hs a ha)).1) hpositive hcap hfirst
  refine ⟨fun yes => ?_, fun no => ?_⟩
  · simpa only [ite_eq_left (htype.mpr yes)] using h
  · simpa only [ite_eq_right (mt htype.mp no)] using h

/-- The quadratic coefficients for which multiplication from degree three
has a kernel lie in a proper polynomial zero set. The witness is the
square of the Lefschetz element, whose full rank is already proved in the
actual truncated algebra. This is an algebraic containment, not a dimension
bound for the projected incidence space. -/
public theorem f05QuadraticKernel_in_properZeroSet {n : Nat} {K : Type*} [Field K] [CharZero K]
    (cap : F06Exponent n) (hN : 8 ≤ f06Weight cap) :
    let degree (_ : Unit) := 2
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 →
        Function.Injective (f06LayerProductMatrix cap 3 5 (f06FamilyFromCoefficients cap degree x ())).mulVec := by
  classical
  let degree (_ : Unit) := 2
  let A := f06SharedCoefficientMatrix (K := K) cap degree 5
  let E : F06ActiveColumn cap degree 5 ≃ F06LayerIndex cap 3 := {
    toFun j := j.2
    invFun j := ⟨⟨(), by decide⟩, j⟩
    left_inv j := by rcases j with ⟨⟨⟨⟩, _⟩, _⟩; rfl
    right_inv j := rfl }
  have hw (P : MvPolynomial (Fin n) K) :
      A.map (MvPolynomial.eval (f06PointOfFamily cap degree (fun _ => P))) =
        (f06LayerProductMatrix cap 3 5 P).submatrix (Equiv.refl _) E := by
    funext i j
    rw [show (A.map (MvPolynomial.eval (f06PointOfFamily cap degree (fun _ => P)))) i j =
      MvPolynomial.eval (f06PointOfFamily cap degree (fun _ => P)) (A i j) from rfl,
      f06SharedCoefficientMatrix_eval_witness, f06LayerProjection_apply, mul_comm]
    rfl
  have hx (x : F06CoefficientIndex cap degree → K) :
      A.map (MvPolynomial.eval x) = (f06LayerProductMatrix cap 3 5
        (f06FamilyFromCoefficients cap degree x ())).submatrix (Equiv.refl _) E := by
    funext i j
    change MvPolynomial.eval x (f06SharedCoefficientMatrix cap degree 5 i j) =
      (f06FamilyFromCoefficients cap degree x () * MvPolynomial.monomial j.2.val 1).coeff i.val
    rw [f06SharedCoefficientMatrix_eval, f06LayerProjection_apply, mul_comm]
  let P := f06LefschetzForm (K := K) n ^ 2
  let point := f06PointOfFamily cap degree (fun _ => P)
  have hi : Function.Injective (f06LayerProductMatrix cap 3 5 P).mulVecLin :=
    f06LefschetzMatrix_injective (K := K) cap 3 2 hN
  have hr : (A.map (MvPolynomial.eval point)).rank = Fintype.card (F06LayerIndex cap 3) := by
    rw [hw, Matrix.rank_submatrix, Matrix.rank, LinearMap.finrank_range_of_inj hi,
      Module.finrank_fintype_fun_eq_card]
  have hcard := Fintype.card_congr E
  have hheight := (A.map (MvPolynomial.eval point)).rank_le_card_height
  rw [hr, ← hcard] at hheight
  have hmax : (A.map (MvPolynomial.eval point)).rank =
      min (Fintype.card (F06LayerIndex cap 5)) (Fintype.card (F06ActiveColumn cap degree 5)) := by
    rw [min_eq_right hheight, hcard]
    exact hr
  obtain ⟨p, hp, hforce⟩ := maximalRankPolynomial _ _ hmax
  refine ⟨p, ⟨point, hp⟩, fun x hpx => ?_⟩
  have ht := hforce x hpx
  rw [hx, Matrix.rank_submatrix, min_eq_right hheight, hcard] at ht
  let M := f06LayerProductMatrix cap 3 5 (f06FamilyFromCoefficients cap degree x ())
  change Function.Injective M.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hd := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hd
  change M.rank = Fintype.card (F06LayerIndex cap 3) at ht
  omega

end PublicationFormalization.H1053
