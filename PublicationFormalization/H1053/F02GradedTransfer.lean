module

public import PublicationFormalization.H1053.F02LinearTransfer
public import PublicationFormalization.H1053.F02DegreeDominance
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped DirectSum

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

@[expose] public def F02GradedMultiplication (A : Nat → Submodule K R) : Prop :=
  ∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, x * y ∈ A (i + j)

public theorem f02PowerInLayer (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (v : Nat) : (z.val ^ v : R) ∈ A v := by
  induction v with
  | zero => simpa using hOne
  | succ v ih =>
    rw [pow_succ]
    exact hA v 1 _ ih _ z.property

/-- Multiplication from degree `i` to `j` by a form in degree `j-i`. -/
public def f02GradedMul (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (i j : Nat) (hij : i ≤ j) (f : A (j - i)) : A i →ₗ[K] A j :=
  ((LinearMap.mulLeft K f.val).comp (A i).subtype).codRestrict (A j) fun x => by
    change (f.val * x.val) ∈ A j
    have h := hA (j - i) i _ f.property _ x.property
    rwa [Nat.sub_add_cancel hij] at h

@[simp] public theorem f02GradedMul_val (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (i j : Nat) (hij : i ≤ j) (f : A (j - i)) (x : A i) :
    (f02GradedMul A hA i j hij f x).val = f.val * x.val := by
  unfold f02GradedMul
  rfl

public def f02Shift (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (i j : Nat) (hij : i ≤ j) : A i →ₗ[K] A j :=
  f02GradedMul A hA i j hij ⟨z.val ^ (j - i), f02PowerInLayer A hA hOne z (j - i)⟩

@[simp] public theorem f02Shift_val (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (i j : Nat) (hij : i ≤ j) (x : A i) :
    (f02Shift A hA hOne z i j hij x).val = z.val ^ (j - i) * x.val := by
  unfold f02Shift
  rw [f02GradedMul_val]

/-- The precise block identity (4): multiplying the late coefficient by
the power of `z` is the same as shifting the earlier argument. -/
public theorem f02GradedBlockIdentity (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (T a b : Nat) (ha : a ≤ T) (hb : b ≤ a)
    (g : A (T - a)) :
    f02GradedMul A hA b T (hb.trans ha)
      (f02Shift A hA hOne z (T - a) (T - b) (by omega) g) =
    (f02GradedMul A hA a T ha g).comp (f02Shift A hA hOne z b a hb) := by
  ext x
  simp only [LinearMap.comp_apply, f02GradedMul_val, f02Shift_val]
  rw [show T - b - (T - a) = a - b by omega]
  ac_rfl

/-- The exact maximal-rank part of strong Lefschetz needed by F02.
For power quotients this is discharged by `f06CapLefschetzWindow`. -/
@[expose] public def F02LefschetzWindow (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (N : Nat) : Prop :=
  ∀ i j (hij : i ≤ j),
    (i + j ≤ N → Function.Injective (f02Shift A hA hOne z i j hij)) ∧
    (N ≤ i + j → Function.Surjective (f02Shift A hA hOne z i j hij))

public theorem f02PairMaps (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (N u a b : Nat)
    (h : F02PairConditions N u a b) (hL : F02LefschetzWindow A hA hOne z N) :
    (∃ hab : b ≤ a, Function.Injective (f02Shift A hA hOne z b a hab)) ∧
    (∃ hsub : N - u - a ≤ N - u - b,
      Function.Surjective (f02Shift A hA hOne z (N - u - a) (N - u - b) hsub)) := by
  unfold F02PairConditions at h
  obtain ⟨hab, _, hsum, _, hlate⟩ := h
  have hsub : N - u - a ≤ N - u - b := by omega
  exact ⟨⟨hab, (hL b a hab).1 (by omega)⟩,
    ⟨hsub, (hL _ _ hsub).2 (by omega)⟩⟩

section MatchedBlocks

variable {I J : Type*} [DecidableEq I] [DecidableEq J]
variable (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
  (hOne : (1 : R) ∈ A 0) (z : A 1) (N u : Nat)
  (e : I ↪ J) (b : I → Nat) (a : J → Nat)
  (hmatch : ∀ i, F02PairConditions N u (a (e i)) (b i))
  (hbound : ∀ j, a j ≤ N - u)

omit [DecidableEq I] [DecidableEq J] in
public theorem f02SmallDegreeBound (N u : Nat) (e : I ↪ J) (b : I → Nat) (a : J → Nat)
    (hmatch : ∀ i, F02PairConditions N u (a (e i)) (b i))
    (hbound : ∀ j, a j ≤ N - u) (i : I) : b i ≤ N - u :=
  (hmatch i).1.trans (hbound (e i))

private def sourceShifts (i : I) : A (b i) →ₗ[K] A (a (e i)) :=
  f02Shift A hA hOne z (b i) (a (e i)) (hmatch i).1

private def coefficientShifts (i : I) : A (N - u - a (e i)) →ₗ[K] A (N - u - b i) :=
  f02Shift A hA hOne z (N - u - a (e i)) (N - u - b i) (Nat.sub_le_sub_left (hmatch i).1 _)

/-- F02 cover direction on a graded algebra: if the specified small list
has a surjective witness, the specified larger list also has one. -/
public theorem f02GradedCover (hL : F02LefschetzWindow A hA hOne z N)
    (small : ∀ i, A (N - u - b i))
    (hs : Function.Surjective (DirectSum.toModule K I (A (N - u)) (fun i =>
      f02GradedMul A hA (b i) (N - u) (f02SmallDegreeBound N u e b a hmatch hbound i) (small i)))) :
    ∃ large : ∀ j, A (N - u - a j),
      Function.Surjective (DirectSum.toModule K J (A (N - u)) (fun j =>
        f02GradedMul A hA (a j) (N - u) (hbound j) (large j))) := by
  have hl (i : I) : Function.Surjective (coefficientShifts A hA hOne z N u e b a hmatch i) := by
    obtain ⟨_, hh⟩ := (f02PairMaps A hA hOne z N u (a (e i)) (b i) (hmatch i) hL).2
    exact hh
  obtain ⟨large, _, hsurj⟩ := f02LiftSurjectiveWitness e
    (sourceShifts A hA hOne z N u e b a hmatch)
    (fun i => f02GradedMul A hA (b i) (N - u) (f02SmallDegreeBound N u e b a hmatch hbound i))
    (fun j => f02GradedMul A hA (a j) (N - u) (hbound j))
    (fun i => coefficientShifts A hA hOne z N u e b a hmatch i) hl
    (fun i => f02GradedBlockIdentity A hA hOne z (N - u) (a (e i)) (b i) (hbound (e i)) (hmatch i).1)
    small hs
  exact ⟨large, hsurj⟩

/-- F02 injection direction on a graded algebra: a large witness gives an
injective map for the smaller degrees with only the matched coefficients. -/
public theorem f02GradedInjection (hL : F02LefschetzWindow A hA hOne z N)
    (large : ∀ j, A (N - u - a j))
    (hl : Function.Injective (DirectSum.toModule K J (A (N - u)) (fun j =>
      f02GradedMul A hA (a j) (N - u) (hbound j) (large j)))) :
    ∃ small : ∀ i, A (N - u - b i),
      Function.Injective (DirectSum.toModule K I (A (N - u)) (fun i =>
        f02GradedMul A hA (b i) (N - u) (f02SmallDegreeBound N u e b a hmatch hbound i) (small i))) := by
  have hs (i : I) : Function.Injective (sourceShifts A hA hOne z N u e b a hmatch i) := by
    obtain ⟨_, hh⟩ := (f02PairMaps A hA hOne z N u (a (e i)) (b i) (hmatch i) hL).1
    exact hh
  refine ⟨fun i => coefficientShifts A hA hOne z N u e b a hmatch i (large (e i)), ?_⟩
  exact f02RestrictInjectiveWitness e (sourceShifts A hA hOne z N u e b a hmatch) hs
    (fun i => f02GradedMul A hA (b i) (N - u) (f02SmallDegreeBound N u e b a hmatch hbound i))
    (fun j => f02GradedMul A hA (a j) (N - u) (hbound j))
    (fun i => coefficientShifts A hA hOne z N u e b a hmatch i)
    (fun i => f02GradedBlockIdentity A hA hOne z (N - u) (a (e i)) (b i) (hbound (e i)) (hmatch i).1)
    large hl

end MatchedBlocks

@[expose] public def f02ArchivedAssembly (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (T : Nat) (counts : List Nat) (hbound : ∀ j, f02SourceDegree counts j ≤ T)
    (coefficients : ∀ j : F02Blocks counts, A (T - f02SourceDegree counts j)) :
    (⨁ j : F02Blocks counts, A (f02SourceDegree counts j)) →ₗ[K] A T :=
  DirectSum.toModule K _ _ fun j => f02GradedMul A hA _ T (hbound j) (coefficients j)

/-- A verified cover edge in a frozen plan can be used directly, without
hand-authoring a matching between its individual blocks. -/
public theorem f02ArchiveCover (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (caps : List Nat) (u H D C : Nat)
    (witness target : List Nat) (he : f02CheckEdge caps u H D C witness target true = true)
    (hL : F02LefschetzWindow A hA hOne z caps.sum)
    (gs : ∀ j : F02Blocks witness, A (caps.sum - u - f02SourceDegree witness j))
    (hs : Function.Surjective (f02ArchivedAssembly A hA (caps.sum - u) witness
      (f02CheckEdge_degree_bounds caps u H D C witness target true he).1 gs)) :
    ∃ gt : ∀ j : F02Blocks target, A (caps.sum - u - f02SourceDegree target j),
      Function.Surjective (f02ArchivedAssembly A hA (caps.sum - u) target
        (f02CheckEdge_degree_bounds caps u H D C witness target true he).2 gt) := by
  obtain ⟨e, hm⟩ := f02CheckEdge_cover_matching caps u H D C witness target he
  exact f02GradedCover A hA hOne z caps.sum u e (f02SourceDegree witness) (f02SourceDegree target)
    hm (f02CheckEdge_degree_bounds caps u H D C witness target true he).2 hL gs hs

/-- The checked injection edge has the opposite direction: the witness
list contains the images of the target's smaller blocks. -/
public theorem f02ArchiveInjection (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (hOne : (1 : R) ∈ A 0) (z : A 1) (caps : List Nat) (u H D C : Nat)
    (witness target : List Nat) (he : f02CheckEdge caps u H D C witness target false = true)
    (hL : F02LefschetzWindow A hA hOne z caps.sum)
    (gs : ∀ j : F02Blocks witness, A (caps.sum - u - f02SourceDegree witness j))
    (hs : Function.Injective (f02ArchivedAssembly A hA (caps.sum - u) witness
      (f02CheckEdge_degree_bounds caps u H D C witness target false he).1 gs)) :
    ∃ gt : ∀ j : F02Blocks target, A (caps.sum - u - f02SourceDegree target j),
      Function.Injective (f02ArchivedAssembly A hA (caps.sum - u) target
        (f02CheckEdge_degree_bounds caps u H D C witness target false he).2 gt) := by
  obtain ⟨e, hm⟩ := f02CheckEdge_injection_matching caps u H D C witness target he
  exact f02GradedInjection A hA hOne z caps.sum u e (f02SourceDegree target) (f02SourceDegree witness)
    hm (f02CheckEdge_degree_bounds caps u H D C witness target false he).1 hL gs hs

end PublicationFormalization.H1053
