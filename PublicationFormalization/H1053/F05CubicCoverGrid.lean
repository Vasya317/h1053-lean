module

public import PublicationFormalization.H1053.F05CubicCoverEndpoints
public import PublicationFormalization.H1053.F05B6EndpointReplay

namespace PublicationFormalization.H1053

@[expose] public def f05CubicCoverGrid (H W M P : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (f05CeilDiv H W + 1)).flatMap fun a =>
    (List.range (f05CeilDiv (H-a*W) M + 1)).flatMap fun b =>
      let X := H-a*W-b*M
      (f05LinearCoverEndpoints X P).map fun j => (a,b,j,X-j*P)

public theorem f05CubicCoverGrid_mem (H W M P a b j : Nat)
    (ha : a ≤ f05CeilDiv H W) (hb : b ≤ f05CeilDiv (H-a*W) M)
    (hj : j = (H-a*W-b*M)/P ∨ j = f05CeilDiv (H-a*W-b*M) P) :
    (a,b,j,H-a*W-b*M-j*P) ∈ f05CubicCoverGrid H W M P := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le ha),
    List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (Nat.lt_succ_of_le hb),
      List.mem_map.mpr ⟨j,(f05LinearCoverEndpoints_mem _ _ _).mpr hj,rfl⟩⟩⟩

@[expose] public def f05CubicLayerCoverGrid (cs : List Nat) (u : Nat) :
    List (Nat × Nat × Nat × Nat) :=
  f05CubicCoverGrid (f06PowerCount cs u) (f06PowerCount cs 3) (f06PowerCount cs 2)
    (f06PowerCount cs 1)

/-- Exact finite certificate interface, in the actual capped layer and with
the actual degree widths. No numerical width alone is a rank certificate. -/
public theorem f05CubicLayerCover_of_grid {K : Type*} [Field K] (cs : List Nat) (u c m l p : Nat)
    (hN : u+3 ≤ cs.sum) (hW : 0 < f06PowerCount cs 3) (hM : 0 < f06PowerCount cs 2)
    (hP : 0 < f06PowerCount cs 1)
    (h : f06PowerCount cs u ≤ c*f06PowerCount cs 3 + m*f06PowerCount cs 2 + l*f06PowerCount cs 1 + p)
    (grid : ∀ a b j d, (a,b,j,d) ∈ f05CubicLayerCoverGrid cs u →
      F05FourBlockCoverPoint K (exponentOfList cs.length cs) u a b j d) :
    F05FourBlockCoverPoint K (exponentOfList cs.length cs) u c m l p := by
  apply f05FourBlockCoverPoint_of_endpoints _ _ (f06PowerCount cs u) (f06PowerCount cs 3)
    (f06PowerCount cs 2) (f06PowerCount cs 1) c m l p
    (by rwa [f06Weight_capsList]) hW hM hP (f06BaselineLayer_card cs 1) h
  intro a ha b hb j hj
  exact grid _ _ _ _ (f05CubicCoverGrid_mem _ _ _ _ _ _ _ ha hb hj)

end PublicationFormalization.H1053
