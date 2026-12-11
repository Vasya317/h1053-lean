module

public import PublicationFormalization.H1053.F06JointRegularLargeDimension
public import PublicationFormalization.H1053.F05B6EndpointDimension12
public import PublicationFormalization.H1053.F05B6MidReplay

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K] [Infinite K] [Fintype ι]

/-- Reuse the exact sum formula of §736 as a monomial specialization.
The positive product truncation agrees with the sum truncation in all
degrees under the same strict socle hypothesis. -/
public theorem f06MonomialHilbertSum_to_jointRegular (cs : List Nat) (b : ι → Nat)
    (B : Nat) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B)
    (hMonomial : F06MixedHilbertSumFormula K cs b) : F06JointRegularHilbertFormula K cs b := by
  apply f06JointHilbertProduct_with_regular cs b
  apply f06MonomialHilbertProduct_to_joint cs b B hN hb
  obtain ⟨p,hp,hFormula⟩ := hMonomial
  exact ⟨p,hp,fun x hx T => (hFormula x hx T).trans
    (f06Baseline_positiveTruncation_product_eq_sum cs b hN hb T).symm⟩

/-- Both the regular sequence and the full joint Hilbert formula for
every permitted square/cube profile with declared B≤5. -/
public theorem f06JointRegularHilbert_boundedByFive [CharZero K]
    (q c : Nat) (b : ι → Nat) (B : Nat) (hN : 2*B < 2*c+q) (hb : ∀ i, b i ≤ B) (h5 : B ≤ 5) :
    F06JointRegularHilbertFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  apply f06MonomialHilbertSum_to_jointRegular _ b B (by simpa [Nat.mul_comm] using hN) hb
  exact f06MixedHilbertSeries_boundedByFive q c b B hN hb h5

/-- The complete dimension-12 B≤6 range transfers from its exact finite
certificates, without a premise about any sparse or dense case. -/
public theorem f06JointRegularHilbert_boundedBySix_at12 [CharZero K]
    (q c : Nat) (hd : q+c = 12) (hN : 13 ≤ 2*c+q) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    F06JointRegularHilbertFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  have h : 2*6 < 2*c+q := by omega
  apply f06MonomialHilbertSum_to_jointRegular _ b 6 (by simpa [Nat.mul_comm] using h) hb
  exact f06MixedHilbertSeries_boundedBySix_at12 q c hd hN b hb

/-- All B≤6 square/cube profiles of dimension at least 15. -/
public theorem f06JointRegularHilbert_boundedBySix_of_fifteen_le [CharZero K]
    (q c : Nat) (hd : 15 ≤ q+c) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    F06JointRegularHilbertFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  have h : 2*6 < 2*c+q := by omega
  apply f06MonomialHilbertSum_to_jointRegular _ b 6 (by simpa [Nat.mul_comm] using h) hb
  exact f06MixedHilbertSeries_boundedBySix_of_fifteen_le q c hd b hb

end PublicationFormalization.H1053
