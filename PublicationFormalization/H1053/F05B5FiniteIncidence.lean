module

public import PublicationFormalization.H1053.F05Endpoints
public import PublicationFormalization.H1053.F06CountVector

namespace PublicationFormalization.H1053

/-- Divisibility in the fixed coordinate order, with length mismatch rejected. -/
@[expose] public def f05MonomialDivides : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a ≤ b) && f05MonomialDivides as bs
  | _, _ => false

public theorem f05MonomialDivides_iff (a b : List Nat) :
    f05MonomialDivides a b = true ↔ List.Forall₂ (· ≤ ·) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [f05MonomialDivides]
  | cons x xs ih => cases b <;> simp [f05MonomialDivides, List.forall₂_cons, ih]

/-- The frozen B=5 certificate orders quadratic caps before cubic caps.
`f06Targets_descending`, `f06Targets_nodup` and `f06Targets_mem` justify
reversing the list and taking the lexicographically first `j` late monomials.
This computes the shadow of that specific family, not a lower bound for
an arbitrary family without the separate shadow theorem. -/
@[expose] public def f05B5Shadow (caps : List Nat) (j : Nat) : Nat :=
  let late := (f06Targets caps 4).reverse.take j
  (f06Powers caps 2).countP fun w => late.any (f05MonomialDivides w)

@[expose] public def f05B5Hilbert (q c u : Nat) : Nat :=
  ((f06CountVector (List.replicate q 1 ++ List.replicate c 2) 4)[u]?).getD 0

public theorem f05B5Hilbert_eq (q c u : Nat) (hu : u ≤ 4) :
    f05B5Hilbert q c u = f06PowerCount (List.replicate q 1 ++ List.replicate c 2) u :=
  f06CountVector_at _ hu

/-- Numerical maximum over the two exact numbers of annihilating square or
cubic coordinates. Infeasible splits contribute zero. -/
@[expose] public def f05B5CoordinateMax (q c u s : Nat) : Nat :=
  (List.range (s + 1)).foldl (fun T j =>
    let i := s - j
    if i ≤ q ∧ j ≤ c ∧ i + 2 * j ≤ u then
      max T (f05B5Hilbert (q - i) (c - j) (u - i - 2 * j))
    else T) 0

/-- Signed integer projective dimensions retain empty bounds; no subtraction
in a dimension is silently clipped at zero. -/
@[expose] public def f05B5LinearStratumDimension (n s T : Nat) : Int :=
  ((s * (n - s) + T : Nat) : Int) - 1

@[expose] public def f05B5QuadraticOnlyDimension (n c H L Q k : Nat) : Int :=
  if n = 11 ∧ c = 0 then (H : Int) - 1 - 46 - k
  else (H : Int) - 1 - ((L : Int) - Q) - k

@[expose] public def f05B5QuadraticCubicDimension (H L M k : Nat) : Int :=
  (H : Int) - 2 - ((L : Int) - M) - k

/-- All finite arithmetic checks in the exact B=5 replay, including the
squarefree exception. The input is the literal mixed profile; neither
external shadow counts nor the published minima are trusted as input. -/
@[expose] public def f05B5ProfileMargins (n c : Nat) : List Int :=
  let q := n - c
  let caps := List.replicate q 1 ++ List.replicate c 2
  let H := f05B5Hilbert q c 3
  let M := f05B5Hilbert q c 2
  let H4 := f05B5Hilbert q c 4
  let late := (f06Targets caps 4).reverse.take n
  let quadratic := f06Powers caps 2
  let sig := (List.range 4).map fun s => quadratic.countP fun w =>
    (late.take (n - s)).any (f05MonomialDivides w)
  let countsM := List.range (f05CeilDiv H M + 1)
  let positiveS := (List.range 3).flatMap fun z =>
    let s := z + 1
    let T := f05B5CoordinateMax q c 3 s
    if T = 0 then [] else
      let d := f05B5LinearStratumDimension n s T
      countsM.flatMap fun m => (List.range (f05CeilDiv H n + 1)).map fun l =>
        ((m * sig[s]! + l * (n - s) + (H - m * M - l * n) : Nat) : Int) - d
  let zeroS := (List.range (M - sig[0]!)).flatMap fun z =>
    let k := z + 1
    countsM.flatMap fun m =>
      let r : Int := (f05CoverageCost H M (M - k) m : Nat)
      (if 2 ≤ q then
        [r - f05B5QuadraticOnlyDimension n c H (f05B5Hilbert (q - 2) c 3) (q.choose 2) k]
        else []) ++
      (if 0 < c then [r - f05B5QuadraticCubicDimension H (f05B5Hilbert q (c - 1) 3) M k] else [])
  let linearU4 := (List.range 4).flatMap fun z =>
    let s := z + 1
    let T := f05B5CoordinateMax q c 4 s
    if T = 0 then [] else
      (List.range (f05CeilDiv H4 n + 1)).map fun m =>
        ((f05CoverageCost H4 n (n - s) m : Nat) : Int) - f05B5LinearStratumDimension n s T
  positiveS ++ zeroS ++ linearU4

@[expose] public def f05B5ProfileOK (n c : Nat) : Bool :=
  if c ≤ n ∧ 11 ≤ n + c then
    let margins := f05B5ProfileMargins n c
    !margins.isEmpty && margins.all (fun x => decide (0 < x))
  else true

@[expose] public def f05B5AllAt (n : Nat) : Bool :=
  (List.range (n + 1)).all (f05B5ProfileOK n)

@[expose] public def f05B5ProfilesAt (n : Nat) : Nat :=
  (List.range (n + 1)).countP fun c => 11 ≤ n + c

@[expose] public def f05B5MarginsAt (n : Nat) : List Int :=
  ((List.range (n + 1)).filter fun c => 11 ≤ n + c).flatMap (f05B5ProfileMargins n)

/-- A kernel-checked minimum is a certificate for every recorded finite
margin in every admissible profile of that size. -/
public theorem f05B5Margin_of_checkedMin {n c : Nat} {low x : Int} (hc : c ≤ n)
    (hN : 11 ≤ n + c) (hmin : (f05B5MarginsAt n).min? = some low)
    (hx : x ∈ f05B5ProfileMargins n c) : low ≤ x := by
  apply (List.le_min?_iff hmin).mp (le_refl _)
  apply List.mem_flatMap.mpr
  exact ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hc), by simpa using hN⟩, hx⟩

end PublicationFormalization.H1053
