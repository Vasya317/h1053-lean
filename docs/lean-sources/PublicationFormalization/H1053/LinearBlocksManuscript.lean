module

public import PublicationFormalization.H1053.F06UpperLayerAssembly
public import PublicationFormalization.H1053.F06HilbertUnimodality

open scoped BigOperators

namespace PublicationFormalization.H1053

private theorem count_zero (caps : List Nat) : f06PowerCount caps 0 = 1 := by
  induction caps with
  | nil => rfl
  | cons _ _ ih => simp [f06PowerCount,ih]

private theorem count_one (caps : List Nat) (hc : ∀ a ∈ caps, 1 ≤ a) :
    f06PowerCount caps 1 = caps.length := by
  induction caps with
  | nil => rfl
  | cons a cs ih =>
    have ha := min_eq_right (hc a List.mem_cons_self)
    have hs : ∀ x ∈ cs, 1 ≤ x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    simp [f06PowerCount,ha,List.range_succ,ih hs,count_zero]

/-- In degree N-u, the generic rank from m linear-source and p direct
blocks on the fixed quadratic/cubic power quotient is min (m n + p) h_u.
The offset u+1 means source degree one, and u means source degree zero. -/
public theorem h1053LinearBlocksManuscript {K : Type*} [Field K] [Infinite K]
    (squares cubes u m p : Nat) (hu : 2 ≤ u) (hN : 2*u+3 ≤ 2*cubes+squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let b : Fin m ⊕ Fin p → Nat := Sum.elim (fun _ => u+1) (fun _ => u)
    let degree (i : Fin m ⊕ Fin p) := cs.sum - b i
    ∃ Q : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x Q ≠ 0) ∧
      ∀ x, MvPolynomial.eval x Q ≠ 0 →
        Module.finrank K (f06LayerRelations cap (cs.sum-u)
          (f06FamilyFromCoefficients cap degree x) degree) =
          min (m * cs.length + p) (f06PowerCount cs u) := by
  classical
  dsimp only
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let b : Fin m ⊕ Fin p → Nat := Sum.elim (fun _ => u+1) (fun _ => u)
  have hsum : cs.sum = 2*cubes+squares := by simp [cs,Nat.mul_comm]
  have hcap : ∀ a ∈ cs, 1 ≤ a := by
    intro a ha
    simp only [cs,List.mem_append,List.mem_replicate] at ha
    rcases ha with h | h <;> omega
  have hb (i : Fin m ⊕ Fin p) : b i ≤ u+1 := by cases i <;> simp [b]
  obtain ⟨Q,hQ,hRank⟩ := f06LateUpperLinearMixedMaximalRankOpen (K:=K) squares cubes u b hu hN hb
  refine ⟨Q,hQ,?_⟩
  intro x hx
  have hD₁ : cs.sum ≤ cs.sum-u+(u+1) := by omega
  have hD₀ : cs.sum ≤ cs.sum-u+u := by omega
  have hsub₁ : cs.sum-u-(cs.sum-(u+1)) = 1 := by omega
  have hload : lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b (cs.sum-u) = m * cs.length + p := by
    unfold lateRankLoad
    simp [Fintype.sum_sum_type,b,hD₁,hD₀,hsub₁,count_zero,count_one cs hcap]
  have hmirror := f06PowerCount_symmetric cs u (by omega : u ≤ cs.sum)
  have hh := hRank x hx
  change _ = min (f06PowerCount cs (cs.sum-u))
    (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b (cs.sum-u)) at hh
  rw [hmirror,hload,min_comm] at hh
  exact hh

#print axioms h1053LinearBlocksManuscript

end PublicationFormalization.H1053
