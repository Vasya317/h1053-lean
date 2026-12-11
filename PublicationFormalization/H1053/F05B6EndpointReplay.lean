module

public import PublicationFormalization.H1053.F05CoverEndpoints
public import PublicationFormalization.H1053.F05B6SmallReplay
public import PublicationFormalization.H1053.F05B5ArchivePointBridge

namespace PublicationFormalization.H1053

@[expose] public def f05LinearCoverEndpoints (X P : Nat) : List Nat :=
  let b := X / P
  let c := f05CeilDiv X P
  if b = c then [b] else [b,c]

public theorem f05LinearCoverEndpoints_mem (X P b : Nat) :
    b ∈ f05LinearCoverEndpoints X P ↔ b = X / P ∨ b = f05CeilDiv X P := by
  unfold f05LinearCoverEndpoints
  dsimp only
  split <;> simp_all

@[expose] public def f05B6EndpointGrid (n c : Nat) : List (Nat × Nat × Nat) :=
  let H := f05QuarticCount n c
  let M := n.choose 2 + c
  (List.range (f05CeilDiv H M + 1)).flatMap fun m =>
    (f05LinearCoverEndpoints (H - m * M) n).map fun l => (m,l,H - m * M - l * n)

@[expose] public def f05B6EndpointResidualAt (n c : Nat) : List (Nat × Nat × Nat) :=
  (f05B6EndpointGrid n c).filter fun (m,l,p) => !(f05B6ListCheck n c m l p)

@[expose] public def f05B6EndpointPlan : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 8).flatMap fun i =>
    let n := i + 7
    ((List.range (n + 1)).filter fun c => decide (13 ≤ n + c)).flatMap fun c =>
      (f05B6EndpointResidualAt n c).map fun (m,l,p) => (n,c,m,l,p)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
public theorem f05B6EndpointPlan_count : f05B6EndpointPlan.length = 68 := by
  decide +kernel

/-- This is the exact remaining obligation. A full-row rank certificate
at each residual endpoint proves all widths and all original lists. -/
public theorem f05B6Small_cover_of_endpointRanks {K : Type*} [Field K] [Infinite K] [CharZero K]
    (q c : Nat) (h7 : 7 ≤ q + c) (h14 : q + c ≤ 14) (hN : 13 ≤ 2 * c + q)
    (rank : ∀ m l p, (q + c,c,m,l,p) ∈ f05B6EndpointPlan →
      let cs := List.replicate c 2 ++ List.replicate q 1
      ∃ seed, ((f06ArchiveIntegralMatrix cs [p,l,m] 4 seed).map (Int.castRingHom K)).rank =
        f06PowerCount cs 4) :
    F05QuadraticCoverChoices K (List.replicate c 2 ++ List.replicate q 1) 4 := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  let cap := exponentOfList cs.length cs
  let n := q + c
  let H := f05QuarticCount n c
  let M := n.choose 2 + c
  have hsum : cs.sum = 2 * c + q := by simp [cs,Nat.mul_comm]
  have hweight : f06Weight cap = cs.sum := f06Weight_capsList cs
  have hcap : 4 + 2 ≤ f06Weight cap := by omega
  have hd (t : Nat) (ht : t ≤ 4) : f06PowerCount cs t = f05B5Hilbert q c t := by
    rw [f05B5Hilbert_eq _ _ _ ht]
    exact f05PowerCount_perm List.perm_append_comm _
  have h₂ : f05B5Hilbert q c 2 = M := (f05B5Hilbert_through_cubic q c).2.2.1
  have h₄ : f05B5Hilbert q c 4 = H := f05Hilbert_quartic q c
  have h₁ : f06PowerCount cs 1 = n := (hd 1 (by decide)).trans (f05B5Hilbert_through_cubic q c).2.1
  have hM : 0 < M := by have h := Nat.choose_pos (show 2 ≤ n by omega); omega
  change F05QuadraticCoverChoices K cs 4
  dsimp only [F05QuadraticCoverChoices]
  intro m l p hw
  rw [hd 4 (by decide), hd 2 (by decide), h₄, h₂, h₁] at hw
  change F05ThreeBlockCoverPoint K cap 4 m l p
  refine f05ThreeBlockCoverPoint_of_endpoints cap 4 H M n m l p hcap hM (by omega) ?_ hw ?_
  · rw [f06BaselineLayer_card, h₁]
  · intro a ha b hb
    let d := H - a * M - b * n
    change F05ThreeBlockCoverPoint K cap 4 a b d
    by_cases h : f05B6ListCheck n c a b d = true
    · have hw' : f05B5Hilbert q c 4 ≤ a * f05B5Hilbert q c 2 + b * n + d := by
        rw [h₄,h₂]; dsimp only [d]; omega
      obtain ⟨hpos,hsq,hcu⟩ := f05B6ListCheck_sound q c a b d h
      apply f05QuarticCover_of_split_bounds q c a b d (by omega) hw' hpos
      · simpa only [h₂,h₄] using hsq
      · simpa only [h₂,h₄] using hcu
    · have hmemGrid : (a,b,d) ∈ f05B6EndpointGrid n c := by
        apply List.mem_flatMap.mpr
        exact ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le ha),
          List.mem_map.mpr ⟨b,(f05LinearCoverEndpoints_mem _ _ _).mpr hb,rfl⟩⟩
      have hmem : (a,b,d) ∈ f05B6EndpointResidualAt n c := List.mem_filter.mpr ⟨hmemGrid,by simp [h]⟩
      have hplan : (n,c,a,b,d) ∈ f05B6EndpointPlan := by
        apply List.mem_flatMap.mpr
        refine ⟨n - 7,List.mem_range.mpr (by omega),?_⟩
        rw [show n - 7 + 7 = n by omega]
        apply List.mem_flatMap.mpr
        refine ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,?_⟩
        exact List.mem_map.mpr ⟨(a,b,d),hmem,rfl⟩
      obtain ⟨seed,hr⟩ := rank a b d hplan
      exact f05QuadraticArchiveFullRank_to_avoidance cs 4 a b d seed (by omega) hr

public theorem f06MixedHilbertSeries_boundedBySix_small_of_endpointRanks {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c : Nat) (h7 : 7 ≤ q + c) (h14 : q + c ≤ 14) (hN : 13 ≤ 2 * c + q) (b : ι → Nat) (hb : ∀ i, b i ≤ 6)
    (rank : ∀ m l p, (q + c,c,m,l,p) ∈ f05B6EndpointPlan →
      let cs := List.replicate c 2 ++ List.replicate q 1
      ∃ seed, ((f06ArchiveIntegralMatrix cs [p,l,m] 4 seed).map (Int.castRingHom K)).rank =
        f06PowerCount cs 4) : F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  let cs := List.replicate c 2 ++ List.replicate q 1
  have hsum : cs.sum = 2 * c + q := by simp [cs,Nat.mul_comm]
  exact f05B6HilbertSeries_of_quarticWitness q c hN b hb
    (f05QuadraticLateRankWitness_of_cover cs 4 (by omega) (f05B6Small_cover_of_endpointRanks q c h7 h14 hN rank) b hb)

end PublicationFormalization.H1053
