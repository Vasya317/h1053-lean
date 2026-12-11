module

public import PublicationFormalization.H1053.F06BaseHilbert
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat}

private theorem positiveCoordinates_le_weight (e : F06Exponent n) :
    Fintype.card {i : Fin n // 0 < e i} ≤ f06Weight e := by
  classical
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < e i)
  rw [Fintype.card_subtype]
  change S.card ≤ f06Weight e
  calc
    _ = ∑ i ∈ S, (1 : Nat) := by simp
    _ ≤ ∑ i ∈ S, e i := Finset.sum_le_sum fun i h => (Finset.mem_filter.mp h).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem weight_leaves_zero_coordinates (e : F06Exponent n) :
    n - f06Weight e ≤ Fintype.card {i : Fin n // e i = 0} := by
  classical
  have hpos := positiveCoordinates_le_weight e
  have eqv : {i : Fin n // e i = 0} ≃ {i : Fin n // ¬ 0 < e i} :=
    Equiv.subtypeEquivRight (fun _ => by omega)
  rw [Fintype.card_congr eqv,
    Fintype.card_subtype_compl, Fintype.card_fin]
  exact Nat.sub_le_sub_left hpos n

private abbrev LowPairs (cap : F06Exponent n) (k : Nat) :=
  Σ e : F06LayerIndex cap k, {i : Fin n // e.val i = 0}

private abbrev HighPairs (cap : F06Exponent n) (k : Nat) :=
  Σ e : F06LayerIndex cap (k + 1), {i : Fin n // 0 < e.val i}

/-- An edge increments a zero coordinate to one. Retaining the coordinate
index makes this an injection into pairs consisting of an upper monomial
and one of its positive coordinates. -/
private noncomputable def incrementZero (cap : F06Exponent n) (k : Nat)
    (hcap : ∀ i, 1 ≤ cap i) (a : LowPairs cap k) : HighPairs cap k := by
  let e' := a.1.val + Finsupp.single a.2.val 1
  have he := (f06MemSupport cap a.1.val k).mp a.1.property
  have hb : e' ≤ cap := by
    intro i
    change a.1.val i + (Finsupp.single a.2.val 1) i ≤ cap i
    by_cases h : i = a.2.val
    · subst i
      simpa [a.2.property] using hcap a.2.val
    · simpa [Finsupp.single_eq_of_ne h] using he.1 i
  have hd : f06Weight e' = k + 1 := by
    have hsum : f06Weight e' = f06Weight a.1.val + f06Weight (Finsupp.single a.2.val 1) := by
      unfold f06Weight e'
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have hunit : f06Weight (Finsupp.single a.2.val 1) = 1 := by
      unfold f06Weight
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_single]
    rw [hsum, he.2, hunit]
  refine ⟨⟨e', (f06MemSupport cap e' (k + 1)).mpr ⟨hb, hd⟩⟩, a.2.val, ?_⟩
  change 0 < a.1.val a.2.val + (Finsupp.single a.2.val 1) a.2.val
  simp

private theorem incrementZero_injective (cap : F06Exponent n) (k : Nat)
    (hcap : ∀ i, 1 ≤ cap i) : Function.Injective (incrementZero cap k hcap) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  have hi := congrArg (fun a : HighPairs cap k => a.2.val) h
  change i.val = j.val at hi
  have he := congrArg (fun a : HighPairs cap k => a.1.val) h
  change e.val + Finsupp.single i.val 1 = f.val + Finsupp.single j.val 1 at he
  rw [hi] at he
  have hef : e = f := Subtype.ext (add_right_cancel he)
  subst f
  have hij : i = j := Subtype.ext hi
  subst j
  rfl

/-- Inequality (3) of §22, in denominator-free form. The proof counts
actual edges of the bounded monomial graph over arbitrary positive caps. -/
public theorem f06MonomialShadowGrowth (cap : F06Exponent n) (k : Nat) (hcap : ∀ i, 1 ≤ cap i) :
    Fintype.card (F06LayerIndex cap k) * (n - k) ≤
      Fintype.card (F06LayerIndex cap (k + 1)) * (k + 1) := by
  classical
  have hinj := Fintype.card_le_of_injective (incrementZero cap k hcap)
    (incrementZero_injective cap k hcap)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hinj
  calc
    _ = ∑ _ : F06LayerIndex cap k, (n - k) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    _ ≤ ∑ e : F06LayerIndex cap k, Fintype.card {i : Fin n // e.val i = 0} := by
      apply Finset.sum_le_sum
      intro e _
      have hz := weight_leaves_zero_coordinates e.val
      rwa [((f06MemSupport cap e.val k).mp e.property).2] at hz
    _ ≤ ∑ e : F06LayerIndex cap (k + 1), Fintype.card {i : Fin n // 0 < e.val i} := hinj
    _ ≤ ∑ _ : F06LayerIndex cap (k + 1), (k + 1) := by
      apply Finset.sum_le_sum
      intro e _
      have hp := positiveCoordinates_le_weight e.val
      rwa [((f06MemSupport cap e.val (k + 1)).mp e.property).2] at hp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

public theorem f06PowerCount_shadowGrowth (caps : List Nat) (k : Nat)
    (hcap : ∀ d ∈ caps, 1 ≤ d) :
    f06PowerCount caps k * (caps.length - k) ≤ f06PowerCount caps (k + 1) * (k + 1) := by
  let c := exponentOfList caps.length caps
  have hc (i : Fin caps.length) : 1 ≤ c i := by
    have hi : c i ∈ List.ofFn (fun j : Fin caps.length => c j) := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [listOfExponent rfl] at hi
    exact hcap _ hi
  have h := f06MonomialShadowGrowth c k hc
  rw [show Fintype.card (F06LayerIndex c k) = _ from f06BaselineLayer_card caps k,
    show Fintype.card (F06LayerIndex c (k + 1)) = _ from f06BaselineLayer_card caps (k + 1)] at h
  exact h

private theorem adjacentBinomialRatio (caps : List Nat) (k : Nat)
    (hcap : ∀ d ∈ caps, 1 ≤ d) :
    f06PowerCount caps k * caps.length.choose (k + 1) ≤
      f06PowerCount caps (k + 1) * caps.length.choose k := by
  let m := caps.length
  let f := f06PowerCount caps
  change f k * m.choose (k + 1) ≤ f (k + 1) * m.choose k
  apply Nat.le_of_mul_le_mul_right (c := k + 1) _ (Nat.succ_pos _)
  calc
    _ = f k * (m.choose (k + 1) * (k + 1)) := by ring
    _ = (f k * (m - k)) * m.choose k := by rw [Nat.choose_succ_right_eq]; ring
    _ ≤ (f (k + 1) * (k + 1)) * m.choose k :=
      Nat.mul_le_mul_right _ (f06PowerCount_shadowGrowth caps k hcap)
    _ = _ := by ring

/-- The ratio to the squarefree count is nondecreasing up to the number
of variables. All denominators are cleared in this statement. -/
public theorem f06PowerCount_binomialRatio (caps : List Nat) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ caps.length) (hcap : ∀ d ∈ caps, 1 ≤ d) :
    f06PowerCount caps a * caps.length.choose b ≤ f06PowerCount caps b * caps.length.choose a := by
  let m := caps.length
  let f := f06PowerCount caps
  change f a * m.choose b ≤ f b * m.choose a
  refine Nat.le_induction ?_ ?_ b hab hb
  · intro _
    exact le_rfl
  · intro k _ ih hk
    have hk' : k ≤ m := (Nat.le_succ k).trans hk
    have hpos : 0 < m.choose k := Nat.choose_pos hk'
    have hp := adjacentBinomialRatio caps k hcap
    apply Nat.le_of_mul_le_mul_right (c := m.choose k) _ hpos
    calc
      _ = (f a * m.choose k) * m.choose (k + 1) := by ring
      _ ≤ (f k * m.choose a) * m.choose (k + 1) := Nat.mul_le_mul_right _ (ih hk')
      _ = (f k * m.choose (k + 1)) * m.choose a := by ring
      _ ≤ (f (k + 1) * m.choose k) * m.choose a := Nat.mul_le_mul_right _ hp
      _ = _ := by ring

end PublicationFormalization.H1053
