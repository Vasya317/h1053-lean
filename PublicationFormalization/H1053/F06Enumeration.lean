module

public import PublicationFormalization.H1053.F06MonomialMatrices
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- Exact order convention of F06: loop over the first exponent in
ascending order and recurse on the remaining degree. -/
@[expose] public def f06Powers : List Nat → Nat → List (List Nat)
  | [], degree => if degree = 0 then [[]] else []
  | cap :: caps, degree =>
    (List.range (min cap degree + 1)).flatMap fun a =>
      (f06Powers caps (degree - a)).map (a :: ·)

public theorem f06Powers_mem (caps e : List Nat) (degree : Nat) :
    e ∈ f06Powers caps degree ↔ List.Forall₂ (· ≤ ·) e caps ∧ e.sum = degree := by
  induction caps generalizing e degree with
  | nil =>
    cases e <;> by_cases h : degree = 0 <;> simp [f06Powers, h, eq_comm]
  | cons c cs ih =>
    cases e with
    | nil => simp [f06Powers, List.mem_flatMap]
    | cons a es =>
      simp only [f06Powers, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, List.forall₂_cons, List.sum_cons]
      constructor
      · rintro ⟨j, hj, es', he, rfl, rfl⟩
        obtain ⟨hbound, hsum⟩ := (ih es' (degree - j)).mp he
        have hcap : j ≤ c := (Nat.le_of_lt_succ hj).trans (min_le_left _ _)
        have hdeg : j ≤ degree := (Nat.le_of_lt_succ hj).trans (min_le_right _ _)
        exact ⟨⟨hcap, hbound⟩, by omega⟩
      · rintro ⟨⟨hc, hs⟩, hsum⟩
        refine ⟨a, Nat.lt_succ_of_le (le_min hc (by omega)), es, ?_, rfl, rfl⟩
        exact (ih es (degree - a)).mpr ⟨hs, by omega⟩

public theorem f06Powers_lex (caps : List Nat) (degree : Nat) :
    (f06Powers caps degree).Pairwise (List.Lex (· < ·)) := by
  induction caps generalizing degree with
  | nil => by_cases h : degree = 0 <;> simp [f06Powers, h]
  | cons cap caps ih =>
    rw [f06Powers, List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact (ih (degree - a)).imp (fun h => List.Lex.cons h)
    · apply List.pairwise_lt_range.imp
      intro a b hab xs hxs ys hys
      obtain ⟨xs', _, rfl⟩ := List.mem_map.mp hxs
      obtain ⟨ys', _, rfl⟩ := List.mem_map.mp hys
      exact List.Lex.rel hab

public theorem f06Powers_nodup (caps : List Nat) (degree : Nat) :
    (f06Powers caps degree).Nodup :=
  (f06Powers_lex caps degree).imp (fun {a b} h eq => by
    subst b
    exact List.lex_irrefl (fun k : Nat => Nat.lt_irrefl k) a h)

@[expose] public def f06Complement (caps e : List Nat) : List Nat :=
  List.zipWith (· - ·) caps e

private theorem f06Complement_properties {caps e : List Nat}
    (h : List.Forall₂ (· ≤ ·) e caps) :
    List.Forall₂ (· ≤ ·) (f06Complement caps e) caps ∧
      (f06Complement caps e).sum + e.sum = caps.sum ∧
      f06Complement caps (f06Complement caps e) = e := by
  induction h with
  | nil => simp [f06Complement]
  | @cons a c es cs ha _ ih =>
    obtain ⟨hbound, hsum, htwice⟩ := ih
    have ht : c - (c - a) = a := by omega
    refine ⟨List.Forall₂.cons (Nat.sub_le _ _) hbound, ?_, ?_⟩
    · change c - a + (f06Complement cs es).sum + (a + es.sum) = c + cs.sum
      omega
    · change (c - (c - a)) :: f06Complement cs (f06Complement cs es) = a :: es
      rw [ht, htwice]

/-- F06 row order is the complement of the ascending deficit order. -/
@[expose] public def f06Targets (caps : List Nat) (u : Nat) : List (List Nat) :=
  (f06Powers caps u).map (f06Complement caps)

public theorem f06Targets_mem (caps e : List Nat) (u : Nat) (hu : u ≤ caps.sum) :
    e ∈ f06Targets caps u ↔
      List.Forall₂ (· ≤ ·) e caps ∧ e.sum = caps.sum - u := by
  rw [f06Targets, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hb, hs⟩ := (f06Powers_mem caps d u).mp hd
    obtain ⟨hc, hcSum, _⟩ := f06Complement_properties hb
    exact ⟨hc, by omega⟩
  · rintro ⟨hb, hs⟩
    obtain ⟨hc, hcSum, ht⟩ := f06Complement_properties hb
    exact ⟨f06Complement caps e, (f06Powers_mem _ _ _).mpr ⟨hc, by omega⟩, ht⟩

public theorem f06Targets_nodup (caps : List Nat) (u : Nat) :
    (f06Targets caps u).Nodup := by
  rw [f06Targets, List.nodup_map_iff_inj_on (f06Powers_nodup caps u)]
  intro a ha b hb hab
  have ha' := (f06Complement_properties ((f06Powers_mem caps a u).mp ha).1).2.2
  have hb' := (f06Complement_properties ((f06Powers_mem caps b u).mp hb).1).2.2
  rw [hab, hb'] at ha'
  exact ha'.symm

private theorem f06Complement_reversesLex {a b caps : List Nat}
    (h : List.Lex (· < ·) a b) (ha : List.Forall₂ (· ≤ ·) a caps)
    (hb : List.Forall₂ (· ≤ ·) b caps) :
    List.Lex (· < ·) (f06Complement caps b) (f06Complement caps a) := by
  induction h generalizing caps with
  | nil =>
    cases ha
    cases hb
  | rel h =>
    cases ha with
    | cons h₁ _ =>
      cases hb with
      | cons h₂ _ =>
        apply List.Lex.rel
        dsimp
        omega
  | cons _ ih =>
    cases ha with
    | cons _ ha =>
      cases hb with
      | cons _ hb =>
        exact List.Lex.cons (ih ha hb)

public theorem f06Targets_descending (caps : List Nat) (u : Nat) :
    (f06Targets caps u).Pairwise (fun a b => List.Lex (· < ·) b a) := by
  rw [f06Targets, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) (f06Powers_lex caps u)
  exact f06Complement_reversesLex h ((f06Powers_mem caps a u).mp ha).1
    ((f06Powers_mem caps b u).mp hb).1

public theorem f06Powers_supportOfFn {n : Nat} (caps e : F06Exponent n) (degree : Nat) :
    List.ofFn (fun i => e i) ∈ f06Powers (List.ofFn fun i => caps i) degree ↔
      e ∈ f06Support caps degree := by
  rw [f06Powers_mem, f06MemSupport, List.sum_ofFn, List.forall₂_iff_get]
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn, true_and]
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨fun i => hc i.val i.isLt i.isLt, hd⟩
  · rintro ⟨hc, hd⟩
    exact ⟨fun i hi _ => hc ⟨i, hi⟩, hd⟩

/-- Columns are ordered by degree, then block index, then ascending source
monomial. Repetition across blocks is intentional. -/
@[expose] public def f06Columns (caps counts : List Nat) :
    List (Nat × Nat × List Nat) :=
  counts.zipIdx.flatMap fun ⟨count, degree⟩ =>
    (List.range count).flatMap fun block =>
      (f06Powers caps degree).map fun e => (degree, block, e)

/-- Every column is precisely a valid block and a monomial of its degree.
The same monomial in different blocks denotes different parameters. -/
public theorem f06Columns_mem (caps counts : List Nat) (degree block : Nat) (e : List Nat) :
    (degree, block, e) ∈ f06Columns caps counts ↔
      ∃ h : degree < counts.length, block < counts[degree] ∧
        List.Forall₂ (· ≤ ·) e caps ∧ e.sum = degree := by
  simp only [f06Columns, List.mem_flatMap, List.exists_mem_zipIdx', List.mem_range,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd, j, hj, q, hq, rfl, rfl, rfl⟩
    exact ⟨hd, hj, (f06Powers_mem _ _ _).mp hq⟩
  · rintro ⟨h, hb, hc, hs⟩
    exact ⟨degree, h, block, hb, e, (f06Powers_mem _ _ _).mpr ⟨hc, hs⟩, rfl, rfl, rfl⟩

/-- Count by the same recursion without constructing the list of exponents. -/
@[expose] public def f06PowerCount : List Nat → Nat → Nat
  | [], degree => if degree = 0 then 1 else 0
  | cap :: caps, degree =>
    ((List.range (min cap degree + 1)).map (fun a => f06PowerCount caps (degree - a))).sum

public theorem f06Powers_count (caps : List Nat) (degree : Nat) :
    (f06Powers caps degree).length = f06PowerCount caps degree := by
  induction caps generalizing degree with
  | nil => by_cases h : degree = 0 <;> simp [f06Powers, f06PowerCount, h]
  | cons cap caps ih =>
    simp [f06Powers, f06PowerCount, List.length_flatMap, ih]

public theorem f06Targets_count (caps : List Nat) (u : Nat) :
    (f06Targets caps u).length = f06PowerCount caps u := by
  simp [f06Targets, f06Powers_count]

@[expose] public def f06ColumnCount (caps counts : List Nat) : Nat :=
  (counts.zipIdx.map (fun (count, degree) => count * f06PowerCount caps degree)).sum

public theorem f06Columns_count (caps counts : List Nat) :
    (f06Columns caps counts).length = f06ColumnCount caps counts := by
  simp [f06Columns, f06ColumnCount, List.length_flatMap, f06Powers_count, List.map_const']

end PublicationFormalization.H1053
