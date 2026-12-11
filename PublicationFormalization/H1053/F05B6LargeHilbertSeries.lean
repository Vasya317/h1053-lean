module

public import PublicationFormalization.H1053.F05B5FullHilbertSeries
public import PublicationFormalization.H1053.F05QuarticIncidence
public import PublicationFormalization.H1053.F05QuarticLargeArithmetic

open scoped BigOperators

namespace PublicationFormalization.H1053

public theorem f05QuarticLarge_coverChoices {K : Type*} [Field K] [Infinite K]
    (q c : Nat) (hn : 24 ≤ q + c) : F05QuadraticCoverChoices K (List.replicate c 2 ++ List.replicate q 1) 4 := by
  dsimp only [F05QuadraticCoverChoices]
  intro m l p hw
  let cs := List.replicate c 2 ++ List.replicate q 1
  have hd (t : Nat) (ht : t ≤ 4) : f06PowerCount cs t = f05B5Hilbert q c t := by
    rw [f05B5Hilbert_eq _ _ _ ht]
    exact f05PowerCount_perm List.perm_append_comm _
  rw [hd 4 (by decide),hd 2 (by decide),hd 1 (by decide),(f05B5Hilbert_through_cubic q c).2.1] at hw
  exact f05QuarticCover_of_bounds q c m l p (by omega) hw
    (fun s hs hs4 => f05QuarticLarge_positive q c s m l p hn hs hs4 hw)
    (fun k hk hR => f05QuarticLarge_deficient q c k m l p hn hk hR hw)

public theorem f05B6Large_lateRankWitness {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (q c : Nat) (hn : 24 ≤ q + c) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    let cs := List.replicate c 2 ++ List.replicate q 1
    F06LateRankWitness K cs b (cs.sum - 4) := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  have hsum : cs.sum = 2 * c + q := by simp [cs,Nat.mul_comm]
  exact f05QuadraticLateRankWitness_of_cover cs 4 (by omega) (f05QuarticLarge_coverChoices q c hn) b hb

/-- The single-open-set positive truncation formula used in §439 and §736. -/
@[expose] public def F06MixedHilbertSumFormula (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (cs : List Nat) (b : ι → Nat) : Prop :=
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0

public theorem f05B6HilbertSeries_of_quarticWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c : Nat) (hN : 13 ≤ 2 * c + q) (b : ι → Nat) (hb : ∀ i, b i ≤ 6)
    (witness : let cs := List.replicate c 2 ++ List.replicate q 1
      F06LateRankWitness K cs b (cs.sum - 4)) :
    F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  have hsum : cs.sum = 2 * c + q := by simp [cs,Nat.mul_comm]
  by_cases hmax : ∃ i, b i = 6
  · have hC (u : Nat) (hu : 6 < 2 * u) (hu' : u + 1 < 6) : F06LateRankWitness K cs b (cs.sum - u) := by
      have he : u = 4 := by omega
      subst u
      exact witness
    obtain ⟨p,hp,hf⟩ := f06MixedHilbertSeries_of_nonlinearWitnesses (K := K) q c b 6 (by omega)
      hb hmax (by decide) (fun u hu hu' _ => hC u hu hu')
    refine ⟨p,hp,fun x hx T => ?_⟩
    exact (hf x hx T).trans (f06Baseline_positiveTruncation_product_eq_sum cs b (by omega) hb T)
  · apply f06MixedHilbertSeries_boundedByFive (K := K) q c b 5 (by omega) _ (by decide)
    intro i
    have hi := hb i
    have he : b i ≠ 6 := fun h => hmax ⟨i,h⟩
    omega

/-- All degrees simultaneously for the B≤6 branch of §439 at n≥24. -/
public theorem f06MixedHilbertSeries_boundedBySix_large {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c : Nat) (hn : 24 ≤ q + c) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b :=
  f05B6HilbertSeries_of_quarticWitness q c (by omega) b hb (f05B6Large_lateRankWitness q c hn b hb)

end PublicationFormalization.H1053
