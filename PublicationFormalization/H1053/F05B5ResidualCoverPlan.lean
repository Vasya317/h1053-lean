module

public import PublicationFormalization.H1053.F05B5DeficientMargins
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

/-- The exact paired-chart inequalities needed for one list, with no
uniform requirement on other multiplicities of that profile. -/
@[expose] public def F05B5ConcreteMarginBounds (n c m l p : Nat) : Prop :=
  let q := n - c
  let M := f05B5Hilbert q c 2
  ∀ (touch : Bool) (k : Nat), 1 ≤ k →
    (if touch then 0 < c else 2 ≤ q) →
    k ≤ M - ((n - 3).choose 2 + c) →
    k ≤ (if touch then M else q.choose 2) →
    f05B5DeficientBudget n c k touch < m * (M - k) + l * n + p

@[expose] public def f05B5ConcreteKindCheck (n c m l p : Nat) (touch : Bool) : Bool :=
  let q := n - c
  let M := f05B5Hilbert q c 2
  let bound := min (M - ((n - 3).choose 2 + c)) (if touch then M else q.choose 2)
  if (if touch then 0 < c else 2 ≤ q) then
    (List.range bound).all fun j =>
      let k := j + 1
      decide (f05B5DeficientBudget n c k touch < m * (M - k) + l * n + p)
  else true

@[expose] public def f05B5ConcreteMarginsOK (n c m l p : Nat) : Bool :=
  f05B5ConcreteKindCheck n c m l p false && f05B5ConcreteKindCheck n c m l p true

public theorem f05B5ConcreteMarginsOK_sound (n c m l p : Nat)
    (h : f05B5ConcreteMarginsOK n c m l p = true) : F05B5ConcreteMarginBounds n c m l p := by
  dsimp only [F05B5ConcreteMarginBounds]
  intro touch k hk ht hR hK
  have hc : f05B5ConcreteKindCheck n c m l p touch = true := by
    cases touch
    · exact (Bool.and_eq_true_iff.mp h).1
    · exact (Bool.and_eq_true_iff.mp h).2
  unfold f05B5ConcreteKindCheck at hc
  rw [ite_eq_left ht] at hc
  have hi : k - 1 < min (f05B5Hilbert (n - c) c 2 - ((n - 3).choose 2 + c))
      (if touch then f05B5Hilbert (n - c) c 2 else (n - c).choose 2) := by
    have hh := le_min hR hK
    omega
  have hr := List.all_eq_true.mp hc (k - 1) (List.mem_range.mpr hi)
  rw [show k - 1 + 1 = k by omega] at hr
  exact of_decide_eq_true hr

@[expose] public def f05MinimalCoverGrid (H M n : Nat) : List (Nat × Nat × Nat) :=
  (List.range (f05CeilDiv H M + 1)).flatMap fun m =>
    (List.range (f05CeilDiv (H - m * M) n + 1)).map fun l => (m, l, H - m * M - l * n)

@[expose] public def f05B5MinimalCoverGrid (n c : Nat) : List (Nat × Nat × Nat) :=
  f05MinimalCoverGrid (f05B5Hilbert (n - c) c 3) (f05B5Hilbert (n - c) c 2) n

@[expose] public def f05B5ResidualCases (n c : Nat) : List (Nat × Nat × Nat) :=
  (f05B5MinimalCoverGrid n c).filter fun (m,l,p) => !(f05B5ConcreteMarginsOK n c m l p)

private theorem ceil_covers (H M : Nat) (hM : 0 < M) : H ≤ f05CeilDiv H M * M := by
  unfold f05CeilDiv
  have h := Nat.div_add_mod' H M
  have ho := Nat.mod_lt H hM
  split
  · simp only [Nat.add_zero]; omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Every covering list contains a grid member with unchanged basis.
No repeated generator is identified with another occurrence. -/
public theorem f05MinimalCoverGrid_subcounts (H M n m l p : Nat)
    (hn : 0 < n) (hM : 0 < M) (hW : H ≤ m * M + l * n + p) :
    ∃ a b d, (a,b,d) ∈ f05MinimalCoverGrid H M n ∧ a ≤ m ∧ b ≤ l ∧ d ≤ p ∧
      H ≤ a * M + b * n + d := by
  let a := min m (f05CeilDiv H M)
  let b := min l (f05CeilDiv (H - a * M) n)
  let d := H - a * M - b * n
  have hd : d ≤ p := by
    by_cases hma : m ≤ f05CeilDiv H M
    · have ha : a = m := min_eq_left hma
      by_cases hlb : l ≤ f05CeilDiv (H - a * M) n
      · have hb : b = l := min_eq_left hlb
        dsimp only [d]
        rw [hb, ha]
        change H ≤ m * M + l * n + p at hW
        omega
      · have hb : b = f05CeilDiv (H - a * M) n := min_eq_right (by omega)
        have h := ceil_covers (H - a * M) n hn
        dsimp only [d]
        rw [hb]
        omega
    · have ha : a = f05CeilDiv H M := min_eq_right (by omega)
      have h := ceil_covers H M hM
      dsimp only [d]
      rw [ha]
      omega
  refine ⟨a, b, d, ?_, min_le_left _ _, min_le_left _ _, hd, ?_⟩
  · exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)),
      List.mem_map.mpr ⟨b, List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)), rfl⟩⟩
  · dsimp only [d]
    omega

public theorem f05B5MinimalCoverGrid_subcounts (n c m l p : Nat)
    (hn : 0 < n) (hM : 0 < f05B5Hilbert (n - c) c 2)
    (hW : f05B5Hilbert (n - c) c 3 ≤ m * f05B5Hilbert (n - c) c 2 + l * n + p) :
    ∃ a b d, (a,b,d) ∈ f05B5MinimalCoverGrid n c ∧ a ≤ m ∧ b ≤ l ∧ d ≤ p ∧
      f05B5Hilbert (n - c) c 3 ≤ a * f05B5Hilbert (n - c) c 2 + b * n + d :=
  f05MinimalCoverGrid_subcounts _ _ n m l p hn hM hW

@[expose] public def f05B5ResidualCoverPlan : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 14).flatMap fun i =>
    let n := i + 6
    ((List.range (n + 1)).filter fun c => decide (11 ≤ n + c) &&
      decide (c ∈ f05B5ExpectedDeficientExceptions n ∧
        (n,c) ∉ ([(6,5),(7,4),(11,0)] : List (Nat × Nat)))).flatMap fun c =>
      (f05B5ResidualCases n c).map fun (m,l,p) => (n,c,m,l,p)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
public theorem f05B5ResidualCoverPlan_exact : f05B5ResidualCoverPlan = [
    (6,6,2,0,8), (6,6,2,1,2), (6,6,3,0,0),
    (7,5,2,0,13), (7,5,2,1,6), (7,5,3,0,0), (7,6,3,0,0), (7,7,3,0,0),
    (8,3,2,0,15), (8,3,2,1,7), (8,3,2,2,0), (8,3,3,0,0),
    (8,4,3,0,0), (8,5,3,0,0), (8,6,3,0,0),
    (9,2,3,0,0), (9,3,3,0,0), (9,4,3,0,0),
    (10,1,3,0,0), (10,2,3,0,0), (11,1,3,0,7), (11,1,3,1,0),
    (12,0,3,0,22), (12,0,3,1,10), (12,0,3,2,0)] := by
  decide +kernel

end PublicationFormalization.H1053
