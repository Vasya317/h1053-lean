module

public import PublicationFormalization.H1053.F06CountVector
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

@[expose] public def f02DegreeList (counts : List Nat) : List Nat :=
  (List.range counts.length).reverse.flatMap fun a => List.replicate (counts[a]?.getD 0) a

public abbrev F02Blocks (counts : List Nat) := Fin (f02DegreeList counts).length

@[expose] public def f02SourceDegree (counts : List Nat) (i : F02Blocks counts) : Nat :=
  (f02DegreeList counts)[i.val]

public theorem f02SourceDegree_lt (counts : List Nat) (i : F02Blocks counts) :
    f02SourceDegree counts i < counts.length := by
  have hm : f02SourceDegree counts i ∈ f02DegreeList counts := List.getElem_mem i.isLt
  unfold f02DegreeList at hm
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hm
  rw [List.eq_of_mem_replicate he]
  exact List.mem_range.mp (List.mem_reverse.mp ha)

/-- Arithmetic hypotheses for the two directions of the strong-Lefschetz
transfer. This does not assert the source witness has full rank. -/
@[expose] public def F02PairConditions (N u a b : Nat) : Prop :=
  b ≤ a ∧ a < u ∧ a + b ≤ N ∧ u + a ≤ N ∧ N + a + b ≤ 2 * (N - u)

@[expose] public def f02CheckPair (N u a b : Nat) : Bool :=
  decide (b ≤ a ∧ a < u ∧ a + b ≤ N ∧ u + a ≤ N ∧ N + a + b ≤ 2 * (N - u))

private theorem f02CheckPair_sound {N u a b : Nat} (h : f02CheckPair N u a b = true) :
    F02PairConditions N u a b := by
  unfold f02CheckPair at h
  unfold F02PairConditions
  exact of_decide_eq_true h

@[expose] public def f02CheckMatching (N u : Nat) (larger smaller : List Nat) : Bool :=
  if h : smaller.length ≤ larger.length then
    (List.finRange smaller.length).all fun i =>
      f02CheckPair N u (larger[i.val]'(i.isLt.trans_le h)) smaller[i.val]
  else false

public theorem f02Matching_sound (N u : Nat) (larger smaller : List Nat)
    (h : f02CheckMatching N u larger smaller = true) :
    ∃ matchIndex : Fin smaller.length ↪ Fin larger.length,
      ∀ i : Fin smaller.length,
        F02PairConditions N u larger[(matchIndex i).val] smaller[i.val] := by
  unfold f02CheckMatching at h
  split at h
  next hlen =>
    refine ⟨⟨fun i => ⟨i.val, i.isLt.trans_le hlen⟩, ?_⟩, ?_⟩
    · intro i j hij
      apply Fin.ext
      exact congrArg (fun x : Fin larger.length => x.val) hij
    · intro i
      exact f02CheckPair_sound (List.all_eq_true.mp h i (List.mem_finRange i))
  next => contradiction

/-- The archived full-rank premise has to be supplied separately. A cover
uses a witness with enough columns, while an injection uses a square witness. -/
@[expose] public def f02CheckEdge (caps : List Nat) (u H D expectedTargetColumns : Nat)
    (witness target : List Nat) (cover : Bool) : Bool :=
  decide (witness.length = target.length ∧ 2 * (u + (witness.length - 1)) < caps.sum ∧
    f06FastDimensions caps witness u = (H, D) ∧
    f06FastDimensions caps target u = (H, expectedTargetColumns)) &&
  (if cover then
    decide (H ≤ D ∧ H ≤ expectedTargetColumns) &&
      f02CheckMatching caps.sum u (f02DegreeList target) (f02DegreeList witness)
   else
    decide (D = H ∧ expectedTargetColumns ≤ H) &&
      f02CheckMatching caps.sum u (f02DegreeList witness) (f02DegreeList target))

public theorem f02CheckEdge_dimensions (caps : List Nat) (u H D C : Nat)
    (witness target : List Nat) (cover : Bool) (h : f02CheckEdge caps u H D C witness target cover = true) :
    ((f06Targets caps u).length, (f06Columns caps witness).length) = (H, D) ∧
    ((f06Targets caps u).length, (f06Columns caps target).length) = (H, C) := by
  unfold f02CheckEdge at h
  have hd := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  rw [← f06FastDimensions_correct, ← f06FastDimensions_correct]
  exact hd.2.2

/-- The checked edge also fixes which side of the target dimension the
destination columns occupy. -/
public theorem f02CheckEdge_targetSide (caps : List Nat) (u H D C : Nat)
    (witness target : List Nat) (cover : Bool) (h : f02CheckEdge caps u H D C witness target cover = true) :
    if cover then H ≤ C else C ≤ H := by
  unfold f02CheckEdge at h
  have htail := (Bool.and_eq_true_iff.mp h).2
  cases cover
  · simp only [Bool.false_eq_true, ↓reduceIte] at htail ⊢
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp htail).1).2
  · simp only [↓reduceIte] at htail ⊢
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp htail).1).2

public theorem f02CheckEdge_degree_bounds (caps : List Nat) (u H D C : Nat)
    (witness target : List Nat) (cover : Bool) (h : f02CheckEdge caps u H D C witness target cover = true) :
    (∀ i : F02Blocks witness, f02SourceDegree witness i ≤ caps.sum - u) ∧
    (∀ i : F02Blocks target, f02SourceDegree target i ≤ caps.sum - u) := by
  unfold f02CheckEdge at h
  obtain ⟨hlen, hwin, _, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  constructor
  · intro i
    have hi := f02SourceDegree_lt witness i
    omega
  · intro i
    have hi := f02SourceDegree_lt target i
    omega

public theorem f02CheckEdge_cover_matching (caps : List Nat) (u H D C : Nat)
    (witness target : List Nat) (h : f02CheckEdge caps u H D C witness target true = true) :
    ∃ matchIndex : Fin (f02DegreeList witness).length ↪ Fin (f02DegreeList target).length,
      ∀ i : Fin (f02DegreeList witness).length,
        F02PairConditions caps.sum u (f02DegreeList target)[(matchIndex i).val]
          (f02DegreeList witness)[i.val] := by
  unfold f02CheckEdge at h
  simp only [↓reduceIte, Bool.and_eq_true] at h
  exact f02Matching_sound caps.sum u _ _ h.2.2

public theorem f02CheckEdge_injection_matching (caps : List Nat) (u H D C : Nat)
    (witness target : List Nat) (h : f02CheckEdge caps u H D C witness target false = true) :
    ∃ matchIndex : Fin (f02DegreeList target).length ↪ Fin (f02DegreeList witness).length,
      ∀ i : Fin (f02DegreeList target).length,
        F02PairConditions caps.sum u (f02DegreeList witness)[(matchIndex i).val]
          (f02DegreeList target)[i.val] := by
  unfold f02CheckEdge at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  exact f02Matching_sound caps.sum u _ _ h.2.2

end PublicationFormalization.H1053
