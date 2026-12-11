module

public import PublicationFormalization.H1053.F05B6EndpointAssembly
public import PublicationFormalization.H1053.F05B6EndpointCase46
public import PublicationFormalization.H1053.F05B6EndpointCase47
public import PublicationFormalization.H1053.F05B6EndpointCase48
public import PublicationFormalization.H1053.F05B6EndpointCase49
public import PublicationFormalization.H1053.F05B6EndpointCase50
public import PublicationFormalization.H1053.F05B6EndpointCase51
public import PublicationFormalization.H1053.F05B6EndpointCase52
public import PublicationFormalization.H1053.F05B6EndpointCase53
public import PublicationFormalization.H1053.F05B6EndpointCase54
public import PublicationFormalization.H1053.F05B6EndpointCase55

namespace PublicationFormalization.H1053

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private def group : List F05B6EndpointShape := [(12, 1, 7, 6, 9), (12, 1, 7, 7, 0), (12, 1, 8, 1, 2), (12, 1, 8, 2, 0), (12, 1, 9, 0, 0), (12, 2, 8, 5, 2), (12, 2, 8, 6, 0), (12, 2, 9, 0, 0), (12, 3, 9, 3, 6), (12, 3, 10, 0, 0)]

private theorem exactGroup : f05B6EndpointPlan.filter (fun t => decide (t.1 = 12)) = group := by
  decide +kernel

public theorem f05B6EndpointRanksAt12 (K : Type*) [Field K] [CharZero K] :
    F05B6EndpointRanksOn K (f05B6EndpointPlan.filter (fun t => decide (t.1 = 12))) := by
  rw [exactGroup]
  exact f05B6EndpointRanksOn_cons (h1053B6Endpoint46Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint47Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint48Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint49Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint50Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint51Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint52Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint53Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint54Bound K).2 (f05B6EndpointRanksOn_cons (h1053B6Endpoint55Bound K).2 (f05B6EndpointRanksOn_nil))))))))))

public theorem f06MixedHilbertSeries_boundedBySix_at12 {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c : Nat) (hd : q+c = 12) (hN : 13 ≤ 2*c+q) (b : ι → Nat) (hb : ∀ i, b i ≤ 6) :
    F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b :=
  f06MixedHilbertSeries_boundedBySix_of_dimensionEndpointTable q c 12 hd (by decide) (by decide)
    hN b hb (f05B6EndpointRanksAt12 K)

#print axioms f06MixedHilbertSeries_boundedBySix_at12

end PublicationFormalization.H1053
