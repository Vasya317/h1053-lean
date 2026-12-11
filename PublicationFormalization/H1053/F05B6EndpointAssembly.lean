module

public import PublicationFormalization.H1053.F05B6EndpointReplay

namespace PublicationFormalization.H1053

/-- Exact ordered shape of a quartic endpoint: variables, cubic variables,
quadratic blocks, linear blocks, and direct blocks. -/
public abbrev F05B6EndpointShape := Nat × Nat × Nat × Nat × Nat

@[expose] public def F05B6EndpointRank (K : Type*) [Field K] (t : F05B6EndpointShape) : Prop :=
  let (n,c,m,l,p) := t
  let cs := List.replicate c 2 ++ List.replicate (n-c) 1
  ∃ seed, ((f06ArchiveIntegralMatrix cs [p,l,m] 4 seed).map (Int.castRingHom K)).rank =
    f06PowerCount cs 4

/-- Each certificate is attached to its shape. This admits incremental verified
batches, not a table of flags or a bare match on its length. -/
@[expose] public def F05B6EndpointRanksOn (K : Type*) [Field K] (ts : List F05B6EndpointShape) : Prop :=
  ∀ t ∈ ts, F05B6EndpointRank K t

public theorem f05B6EndpointRanksOn_cons {K : Type*} [Field K]
    {t : F05B6EndpointShape} {ts : List F05B6EndpointShape}
    (first : F05B6EndpointRank K t) (rest : F05B6EndpointRanksOn K ts) :
    F05B6EndpointRanksOn K (t :: ts) := by
  intro u hu
  rcases List.mem_cons.mp hu with he | hm
  · exact he.symm ▸ first
  · exact rest u hm

public theorem f05B6EndpointRanksOn_nil {K : Type*} [Field K] :
    F05B6EndpointRanksOn K [] := fun _ h => False.elim (List.not_mem_nil h)

public theorem f05B6EndpointRanksOn_append {K : Type*} [Field K]
    {xs ys : List F05B6EndpointShape}
    (left : F05B6EndpointRanksOn K xs) (right : F05B6EndpointRanksOn K ys) :
    F05B6EndpointRanksOn K (xs ++ ys) := by
  intro t h
  exact (List.mem_append.mp h).elim (left t) (right t)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
public theorem f05B6EndpointPlan_dimension {t : F05B6EndpointShape} (ht : t ∈ f05B6EndpointPlan) :
    7 ≤ t.1 ∧ t.1 ≤ 14 := by
  have all : (f05B6EndpointPlan.all (fun s => decide (7 ≤ s.1 ∧ s.1 ≤ 14))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all t ht)

public theorem f05B6EndpointRanksOn_of_dimensions {K : Type*} [Field K]
    (checked : ∀ n, 7 ≤ n → n ≤ 14 →
      F05B6EndpointRanksOn K (f05B6EndpointPlan.filter (fun t => decide (t.1 = n)))) :
    F05B6EndpointRanksOn K f05B6EndpointPlan := by
  intro t ht
  obtain ⟨h7,h14⟩ := f05B6EndpointPlan_dimension ht
  exact checked t.1 h7 h14 t (List.mem_filter.mpr ⟨ht, decide_eq_true rfl⟩)

/-- A dimension batch discharges the full formula in that dimension,
independently of other incomplete batches. -/
public theorem f06MixedHilbertSeries_boundedBySix_of_dimensionEndpointTable {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c n : Nat) (hd : q+c = n) (h7 : 7 ≤ n) (h14 : n ≤ 14)
    (hN : 13 ≤ 2*c+q) (b : ι → Nat) (hb : ∀ i, b i ≤ 6)
    (table : F05B6EndpointRanksOn K (f05B6EndpointPlan.filter (fun t => decide (t.1 = n)))) :
    F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  apply f06MixedHilbertSeries_boundedBySix_small_of_endpointRanks q c (by omega) (by omega) hN b hb
  intro m l p hm
  have cert := table (q+c,c,m,l,p) (List.mem_filter.mpr ⟨hm, decide_eq_true hd⟩)
  change (∃ seed, ((f06ArchiveIntegralMatrix (List.replicate c 2 ++ List.replicate (q+c-c) 1)
    [p,l,m] 4 seed).map (Int.castRingHom K)).rank =
      f06PowerCount (List.replicate c 2 ++ List.replicate (q+c-c) 1) 4) at cert
  rwa [Nat.add_sub_cancel] at cert

/-- All sizes, given only the exact residual endpoint certificates. The large
branch is independent of the finite certificate table. -/
public theorem f06MixedHilbertSeries_boundedBySix_of_completeEndpointTable {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (q c : Nat) (hN : 13 ≤ 2*c+q) (b : ι → Nat) (hb : ∀ i, b i ≤ 6)
    (table : F05B6EndpointRanksOn K f05B6EndpointPlan) :
    F06MixedHilbertSumFormula K (List.replicate c 2 ++ List.replicate q 1) b := by
  by_cases hl : 15 ≤ q+c
  · exact f06MixedHilbertSeries_boundedBySix_of_fifteen_le q c hl b hb
  · apply f06MixedHilbertSeries_boundedBySix_of_dimensionEndpointTable q c (q+c) rfl
      (by omega) (by omega) hN b hb
    exact fun t h => table t (List.mem_filter.mp h).1

end PublicationFormalization.H1053
