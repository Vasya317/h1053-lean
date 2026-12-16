module

public import PublicationFormalization.H1053.F06ArbitraryCapB4

namespace PublicationFormalization.H1053

/-- Degree-three Hilbert coefficient for `q,c,v` respectively of
cap one, cap two, and cap at least three. -/
@[expose] public def f06B4SmallTarget (q c v : Nat) : Nat :=
  let n := q+c+v
  n.choose 3 + (n-1)*(c+v) + v

/-- The six numerical pairs (annihilator dimension, projected budget)
from the small-type table. These are arithmetic bounds, not a geometric
proof that the corresponding annihilators obey those bounds. -/
@[expose] public def f06B4SmallStrata (q c v : Nat) : List (Nat × Nat) :=
  let n := q+c+v
  (if 0 < q then [(1, q+(n-1).choose 2+c+v-2)] else []) ++
  (if 0 < c then [(1, q+c+n-3)] else []) ++
  (if 0 < v then [(1, n-1)] else []) ++
  (if 2 ≤ q then [(2, 2*(q-2)+n-3)] else []) ++
  (if 0 < q ∧ 0 < c then [(2, 2*q+c-3)] else []) ++
  (if 3 ≤ q then [(3, 3*(q-3))] else [])

@[expose] public def f06B4SmallMinSlack (n : Nat) : Nat :=
  match n with
  | 3 => 2
  | 4 => 4
  | 5 => 15
  | 6 => 42
  | _ => 0

private theorem checkSmallStrata : ∀ q c v : Fin 7,
    let n := q.val+c.val+v.val
    3 ≤ n → n ≤ 6 → (n+c.val ≥ 9 ∨ 0 < v.val) →
    (f06B4SmallStrata q c v).all (fun entry =>
      decide (f06B4SmallMinSlack n ≤
        f06B4SmallTarget q c v * (n-entry.1) - n*entry.2)) = true := by
  decide +kernel

/-- Every admissible finite type has at least its claimed minimum
integer margin. In particular, no subtraction hides a failed strict test. -/
public theorem f06B4SmallFiniteMargins (q c v : Nat)
    (hlo : 3 ≤ q+c+v) (hhi : q+c+v ≤ 6) (hN : q+c+v+c ≥ 9 ∨ 0 < v)
    (entry : Nat × Nat) (he : entry ∈ f06B4SmallStrata q c v) :
    f06B4SmallMinSlack (q+c+v) ≤
      f06B4SmallTarget q c v * (q+c+v-entry.1) - (q+c+v)*entry.2 := by
  have h := checkSmallStrata ⟨q,by omega⟩ ⟨c,by omega⟩ ⟨v,by omega⟩ hlo hhi hN
  exact of_decide_eq_true (List.all_eq_true.mp h _ he)

private theorem exhibitSlack (n : Nat) (hlo : 3 ≤ n) (hhi : n ≤ 6) :
    ∃ q c v : Nat, q+c+v = n ∧ (n+c ≥ 9 ∨ 0 < v) ∧
      ∃ entry ∈ f06B4SmallStrata q c v,
        f06B4SmallTarget q c v * (n-entry.1) - n*entry.2 = f06B4SmallMinSlack n := by
  interval_cases n
  · exact ⟨2,0,1,by decide,by decide,(1,2),by decide,by decide⟩
  · exact ⟨3,0,1,by decide,by decide,(1,5),by decide,by decide⟩
  · exact ⟨4,0,1,by decide,by decide,(1,9),by decide,by decide⟩
  · exact ⟨5,0,1,by decide,by decide,(3,6),by decide,by decide⟩

public theorem f06B4SmallMinimumsSharp (n : Nat) (hlo : 3 ≤ n) (hhi : n ≤ 6) :
    0 < f06B4SmallMinSlack n ∧
      ∃ q c v : Nat, q+c+v = n ∧ (n+c ≥ 9 ∨ 0 < v) ∧
        ∃ entry ∈ f06B4SmallStrata q c v,
          f06B4SmallTarget q c v * (n-entry.1) - n*entry.2 = f06B4SmallMinSlack n := by
  refine ⟨?_,exhibitSlack n hlo hhi⟩
  interval_cases n <;> decide

/-- The form needed to feed a proved projected-stratum bound into the
incidence proof: strict inequality, with no truncated subtraction. -/
public theorem f06B4SmallFiniteStrict (q c v : Nat)
    (hlo : 3 ≤ q+c+v) (hhi : q+c+v ≤ 6) (hN : q+c+v+c ≥ 9 ∨ 0 < v)
    (entry : Nat × Nat) (he : entry ∈ f06B4SmallStrata q c v) :
    (q+c+v)*entry.2 < f06B4SmallTarget q c v * (q+c+v-entry.1) := by
  have hp := (f06B4SmallMinimumsSharp (q+c+v) hlo hhi).1
  have hb := f06B4SmallFiniteMargins q c v hlo hhi hN entry he
  omega

end PublicationFormalization.H1053
