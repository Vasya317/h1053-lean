module

public import PublicationFormalization.H1053.RankReductionGeometricWitness
public import PublicationFormalization.H1053.RankReductionLateWitnessDescent
public import PublicationFormalization.H1053.F06TransferredWitness
public import PublicationFormalization.H1053.F06HilbertUnimodality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace PublicationFormalization.H1053

/-- Manuscript incidence reduction for a fixed degree layer on the monomial
base. The geometric premise is over the algebraic closure, on every
normalized affine chart of the projective rank loci for active blocks.
The conclusion is generic maximal rank over the original ground field,
on a single nonempty principal open of the actual coefficient space. -/
public theorem h1053RankReduction_manuscript
    {K I : Type} [Field K] [CharZero K] [Fintype I]
    (caps : List Nat) (u : Nat) (b : I → Nat)
    (hu : u ≤ caps.sum) (hb : ∀ i, b i ≤ caps.sum)
    (geometry :
      let cap := exponentOfList caps.length caps
      ∀ (i : {i // u ≤ b i}) j (r : Nat),
        let a := b i.val-u
        let Z := h1053ExactRankPrimeLocus (h1053RankReduction_matrix (AlgebraicClosure K) cap u a) j r
        Nonempty Z → ∃ d : Nat, Order.krullDim Z ≤ (d : WithBot ℕ∞) ∧
          Fintype.card (F06LayerIndex cap a) * (d+1) ≤
            Fintype.card (F06LayerIndex cap u) * r) :
    let cap := exponentOfList caps.length caps
    let T := caps.sum-u
    let δ (i : I) := caps.sum-b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap δ) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 →
        Module.finrank K (f06LayerRelations cap T (f06FamilyFromCoefficients cap δ x) δ) =
          min (f06PowerCount caps u) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T) := by
  classical
  let _ : Infinite K := Infinite.of_injective (fun n : Nat => (n : K)) Nat.cast_injective
  let A := {i // u ≤ b i}
  let a (i : A) := b i.val-u
  let T := caps.sum-u
  have he (i : A) : u+a i = b i.val := Nat.add_sub_of_le i.property
  have ha (i : A) : u+a i ≤ caps.sum := (he i).trans_le (hb i.val)
  have hC : F06LateRankWitness (AlgebraicClosure K) caps (fun i : A => u+a i) T :=
    h1053RankReduction_geometricWitness caps u a hu ha geometry
  have hK := h1053LateRankWitness_descends (K := K) caps _ T hC
  rw [show (fun i : A => u+a i) = (fun i : A => b i.val) from funext he] at hK
  have hfull := f06LateRankWitness_add_inactive caps b u hu hK
  obtain ⟨p,hp,hopen⟩ :=
    f06CommonMaximalRankOpen caps b {T} (fun s hs => by
      rw [Finset.mem_singleton.mp hs]
      exact hfull)
  refine ⟨p,hp,fun x hx => ?_⟩
  have hrank := hopen x hx T (Finset.mem_singleton_self _)
  change _ = min (f06PowerCount caps (caps.sum-u)) _ at hrank
  rw [f06PowerCount_symmetric caps u hu] at hrank
  exact hrank

#print axioms h1053RankReduction_manuscript

end PublicationFormalization.H1053
