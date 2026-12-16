module

public import PublicationFormalization.H1053.F06AnnihilatorMatrix
public import PublicationFormalization.H1053.F06AnnihilatorPermute
public import PublicationFormalization.H1053.F06CapDegreeCutoff

open scoped Matrix BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

public abbrev F06SupportedChartParameters {n : Nat} (S W : Finset (Fin n)) :=
  S × (W \ S : Finset (Fin n))

/-- A normalized Grassmann chart on the permitted coordinates W.
No off-pivot parameter is allocated outside W. -/
@[expose] public def f06SupportedGrassmannVector {R : Type*} [Semiring R]
    (S W : Finset (Fin n)) (z : F06SupportedChartParameters S W → R)
    (i : S) (j : Fin n) : R :=
  if hs : j ∈ S then (Pi.single i (1 : R) : S → R) ⟨j,hs⟩
  else if hw : j ∈ W then z (i,⟨j,Finset.mem_sdiff.mpr ⟨hw,hs⟩⟩)
  else 0

public theorem f06SupportedGrassmannChart_covers (W : Finset (Fin n))
    (U : Submodule K (Fin n → K)) (hW : ∀ a : U, ∀ j ∉ W, a.val j = 0) :
    ∃ (S : Finset (Fin n)) (z : F06SupportedChartParameters S W → K),
      S ⊆ W ∧ S.card = Module.finrank K U ∧
      ∀ v : Fin n → K, v ∈ U ↔ ∃ a : S → K, v = fun j => ∑ i : S,
        a i * f06SupportedGrassmannVector S W z i j := by
  classical
  obtain ⟨S,z,hs,hspan⟩ := f06GrassmannChart_covers U
  have hvec (i : S) : f06GrassmannVector S z i ∈ U := by
    apply (hspan _).mpr
    refine ⟨Pi.single i 1,?_⟩
    funext j
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  have hsub : S ⊆ W := by
    intro i hi
    by_contra hw
    let p : S := ⟨i,hi⟩
    have hzero := hW ⟨f06GrassmannVector S z p,hvec p⟩ i hw
    have hone : f06GrassmannVector S z p i = 1 := by
      rw [show i = p.val from rfl, f06GrassmannVector_on_pivots, Pi.single_eq_same]
    exact one_ne_zero (hone.symm.trans hzero)
  let z' : F06SupportedChartParameters S W → K :=
    fun ij => z (ij.1, ⟨ij.2.val, Finset.mem_compl.mpr (Finset.mem_sdiff.mp ij.2.property).2⟩)
  have he (i : S) (j : Fin n) :
      f06SupportedGrassmannVector S W z' i j = f06GrassmannVector S z i j := by
    by_cases hj : j ∈ S
    · simp [f06SupportedGrassmannVector,f06GrassmannVector,hj]
    · by_cases hWj : j ∈ W
      · simp [f06SupportedGrassmannVector,f06GrassmannVector,hj,hWj,z']
      · have hz := hW ⟨f06GrassmannVector S z i,hvec i⟩ j hWj
        simpa only [f06SupportedGrassmannVector,dite_eq_right hj,dite_eq_right hWj]
          using hz.symm
  exact ⟨S,z',hsub,hs,by simp only [he]; exact hspan⟩

public theorem f06SupportedChartParameterCount {S W : Finset (Fin n)} (hSW : S ⊆ W) :
    Fintype.card (F06SupportedChartParameters S W) = S.card * (W.card-S.card) := by
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Finset.card_sdiff_of_subset hSW]

/-- Coefficients of actual multiplication, in a chart on W. -/
@[expose] public noncomputable def f06SupportedAnnihilatorMatrix (cap : F06Exponent n) (u : Nat)
    (S W : Finset (Fin n)) :
    Matrix (S × F06LayerIndex cap (u+1)) (F06LayerIndex cap u)
      (MvPolynomial (F06SupportedChartParameters S W) K) :=
  f06LinearAnnihilatorMatrix cap u (f06SupportedGrassmannVector S W MvPolynomial.X)

public theorem f06SupportedAnnihilatorMatrix_eval (cap : F06Exponent n) (u : Nat)
    (S W : Finset (Fin n)) (z : F06SupportedChartParameters S W → K) :
    (f06SupportedAnnihilatorMatrix cap u S W).map (MvPolynomial.eval z) =
      f06LinearAnnihilatorMatrix cap u (f06SupportedGrassmannVector S W z) := by
  rw [f06SupportedAnnihilatorMatrix,f06LinearAnnihilatorMatrix_map]
  congr 1
  funext i j
  by_cases hs : j ∈ S
  · simp only [f06SupportedGrassmannVector,dite_eq_left hs]
    simp only [Pi.single_apply,apply_ite (MvPolynomial.eval z),map_zero,map_one]
  · by_cases hw : j ∈ W
    · simp [f06SupportedGrassmannVector,hs,hw]
    · simp [f06SupportedGrassmannVector,hs,hw]

/-- Package any polynomial matrix specializing to the actual annihilator
as projective formulas, with the exact added parameter count. -/
public theorem f06ProjectiveAnnihilatorFromMatrix_covers
    {ρ σ : Type*} [Fintype ρ] [Fintype σ] (cap : F06Exponent n) (u h : Nat)
    (U : Submodule K (Fin n → K)) (e : Fin h ≃ F06LayerIndex cap u)
    (A : Matrix ρ (F06LayerIndex cap u) (MvPolynomial σ K)) (z : σ → K)
    (hker : LinearMap.ker ((A.map (MvPolynomial.eval z)).mulVecLin) = f06LinearAnnihilator cap u U)
    (v : f06LinearAnnihilator cap u U) (hv : v ≠ 0) :
    ∃ (F : Finset (Fin h)) (p : F) (r : (Fᶜ : Finset (Fin h)) ↪ ρ)
      (c : K) (y : F06ProjectiveParameters σ p → K),
      c ≠ 0 ∧
      Fintype.card (F06ProjectiveParameters σ p) =
        Fintype.card σ + (Module.finrank K (f06LinearAnnihilator cap u U)-1) ∧
      let P := f06ProjectiveKernelFormula (A.submatrix id e) F p r
      MvPolynomial.eval y P.1 ≠ 0 ∧
        (fun j => c * v.val (e j)) = fun j => MvPolynomial.eval y (P.2 j) / MvPolynomial.eval y P.1 := by
  classical
  let M := A.submatrix id e
  let E := LinearEquiv.funCongrLeft K K e
  let Z := f06LinearAnnihilator cap u U
  let T := LinearMap.ker ((M.map (MvPolynomial.eval z)).mulVecLin)
  change LinearMap.ker ((A.map (MvPolynomial.eval z)).mulVecLin) = Z at hker
  have hT : T = Z.map (E : (_ → K) →ₗ[K] (Fin h → K)) := by
    have heq : M.map (MvPolynomial.eval z) = (A.map (MvPolynomial.eval z)).submatrix id e := rfl
    rw [show T = LinearMap.ker (M.map (MvPolynomial.eval z)).mulVecLin from rfl,heq,
      Matrix.mulVecLin_submatrix]
    ext w
    simp only [Submodule.mem_map,LinearMap.mem_ker,LinearMap.comp_apply]
    constructor
    · intro hw
      refine ⟨E.symm w,?_,E.apply_symm_apply w⟩
      rw [← hker,LinearMap.mem_ker]
      exact hw
    · rintro ⟨w,hw,rfl⟩
      change w ∈ Z at hw
      rw [← hker,LinearMap.mem_ker] at hw
      exact (show _ = (A.map (MvPolynomial.eval z)).mulVecLin w from by
        change (A.map (MvPolynomial.eval z)).mulVecLin (E.symm (E w)) = _
        rw [E.symm_apply_apply]).trans hw
  let w : T := ⟨E v.val,hT.symm ▸ Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩⟩
  have hw : w ≠ 0 := by
    intro hz
    apply hv
    apply Subtype.ext
    apply E.injective
    exact (congrArg Subtype.val hz).trans (map_zero E).symm
  obtain ⟨F,p,r,c,y,hc,hcount,_,hp,hcoords⟩ := f06ProjectiveKernelFormula_covers M z w hw
  refine ⟨F,p,r,c,y,hc,?_,hp,hcoords⟩
  rw [hcount,
    show Module.finrank K T = Module.finrank K Z from hT ▸ E.finrank_map_eq Z]

/-- Projectivized null vectors over an exact support chart have parameter
count s(w-s)+dim(Ann(U))-1, including non-coordinate subspaces U. -/
public theorem f06SupportedProjectiveAnnihilator_covers (cap : F06Exponent n) (u h : Nat)
    (W : Finset (Fin n)) (U : Submodule K (Fin n → K))
    (hW : ∀ a : U, ∀ j ∉ W, a.val j = 0) (e : Fin h ≃ F06LayerIndex cap u)
    (v : f06LinearAnnihilator cap u U) (hv : v ≠ 0) :
    ∃ (S : Finset (Fin n)) (F : Finset (Fin h)) (p : F)
      (r : (Fᶜ : Finset (Fin h)) ↪ S × F06LayerIndex cap (u+1))
      (c : K) (y : F06ProjectiveParameters (F06SupportedChartParameters S W) p → K),
      c ≠ 0 ∧ S ⊆ W ∧ S.card = Module.finrank K U ∧
      Fintype.card (F06ProjectiveParameters (F06SupportedChartParameters S W) p) =
        S.card*(W.card-S.card) + (Module.finrank K (f06LinearAnnihilator cap u U)-1) ∧
      let P := f06ProjectiveKernelFormula
        ((f06SupportedAnnihilatorMatrix cap u S W).submatrix id e) F p r
      MvPolynomial.eval y P.1 ≠ 0 ∧
        (fun j => c * v.val (e j)) = fun j => MvPolynomial.eval y (P.2 j) / MvPolynomial.eval y P.1 := by
  obtain ⟨S,z,hSW,hcard,hspan⟩ := f06SupportedGrassmannChart_covers W U hW
  let A := f06SupportedAnnihilatorMatrix (K := K) cap u S W
  have hker : LinearMap.ker ((A.map (MvPolynomial.eval z)).mulVecLin) = f06LinearAnnihilator cap u U := by
    rw [show A = f06SupportedAnnihilatorMatrix cap u S W from rfl,f06SupportedAnnihilatorMatrix_eval]
    exact f06LinearAnnihilatorMatrix_ker_eq cap u U (f06SupportedGrassmannVector S W z) hspan
  obtain ⟨F,p,r,c,y,hc,hcount,hden,hcoords⟩ :=
    f06ProjectiveAnnihilatorFromMatrix_covers cap u h U e A z hker v hv
  exact ⟨S,F,p,r,c,y,hc,hSW,hcard,hcount.trans (by rw [f06SupportedChartParameterCount hSW]),hden,hcoords⟩

@[expose] public def f06SquareCoordinates (cap : F06Exponent n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => cap i = 1)

@[expose] public def f06NonSquareCoordinates (cap : F06Exponent n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 2 ≤ cap i)

/-- No permutation or enumeration of the remaining variables can increase
the number of nonsquare coordinates. -/
private theorem remainingNonsquares_le (cap : F06Exponent n) (S : Finset (Fin n)) :
    (f06RemainingCaps cap S).countP (fun a => decide (2 ≤ a)) ≤
      (f06NonSquareCoordinates cap).card := by
  classical
  let E := Fintype.equivFin {j : Fin n // j ∉ S}
  change (List.ofFn (fun i => cap (E.symm i).val)).countP (fun a => decide (2 ≤ a)) ≤ _
  rw [List.countP_ofFn,← Fintype.card_coe,← Fintype.card_coe]
  let T := Finset.univ.filter (fun i => decide (2 ≤ cap (E.symm i).val))
  change Fintype.card T ≤ Fintype.card (f06NonSquareCoordinates cap)
  let f (i : T) : f06NonSquareCoordinates cap :=
    ⟨(E.symm i.val).val, by
      have hi := (Finset.mem_filter.mp i.property).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true hi⟩⟩
  apply Fintype.card_le_of_injective f
  intro i j h
  apply Subtype.ext
  apply E.symm.injective
  exact Subtype.ext (congrArg (fun a : f06NonSquareCoordinates cap => a.val) h)

/-- The three square-supported annihilator bounds in degree three, using
exact retained quotient multiplication. -/
public theorem f06SquareSupportedAnnihilator_bounds (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i)
    (hW : ∀ a : U, ∀ j ∉ f06SquareCoordinates cap, a.val j = 0) :
    let s := Module.finrank K U
    let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
    (s = 1 → A ≤ (n-1).choose 2 + (f06NonSquareCoordinates cap).card) ∧
    (s = 2 → A ≤ n-2) ∧ (s = 3 → A ≤ 1) := by
  classical
  let S := f06LinearPivotSet U
  let s := Module.finrank K U
  let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
  let cs := f06RemainingCaps cap S
  change (s = 1 → A ≤ (n-1).choose 2 + (f06NonSquareCoordinates cap).card) ∧
    (s = 2 → A ≤ n-2) ∧ (s = 3 → A ≤ 1)
  have hsize : S.card = s := f06LinearPivotSet_card U
  have hS (i : Fin n) (hi : i ∈ S) : cap i = 1 := by
    obtain ⟨a,ha,_⟩ := (f06MemLinearPivotSet U i).mp hi
    have hm : i ∈ f06SquareCoordinates cap := by
      by_contra h
      exact ha (hW a i h)
    exact (Finset.mem_filter.mp hm).2
  have hw : (∑ i ∈ S, cap i) = s := by
    rw [← hsize]
    calc
      _ = ∑ _i ∈ S, (1 : Nat) := Finset.sum_congr rfl hS
      _ = _ := by simp
  have hlen : cs.length = n-s := by
    change (f06RemainingCaps cap S).length = _
    rw [f06RemainingCaps,List.length_ofFn,Fintype.card_subtype_compl (fun j => j ∈ S),
      Fintype.card_fin,Fintype.card_subtype,Finset.filter_univ_mem,hsize]
  have hpos : ∀ a ∈ cs, 1 ≤ a := by
    intro a ha
    change a ∈ List.ofFn _ at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hcap _
  have hfd (hs : s ≤ 3) : A ≤ f06PowerCount cs (3-s) := by
    have ht := f06LinearAnnihilator_finrank_le_coordinate cap 3 U
    change A ≤ Module.finrank K (f06CoordinateAnnihilator (K := K) cap S 3) at ht
    rw [f06CoordinateAnnihilatorCount,hw,ite_eq_left hs] at ht
    exact ht
  obtain ⟨h0,h1,h2,_⟩ := f06PowerCount_degreeThree_arbitrary cs hpos
  refine ⟨fun hs => ?_,fun hs => ?_,fun hs => ?_⟩
  · have ha := hfd (by omega)
    rw [hs] at ha hlen
    change A ≤ f06PowerCount cs 2 at ha
    rw [h2,hlen] at ha
    exact ha.trans (Nat.add_le_add_left (remainingNonsquares_le cap S) _)
  · have ha := hfd (by omega)
    rw [hs] at ha hlen
    change A ≤ f06PowerCount cs 1 at ha
    rw [h1,hlen] at ha
    exact ha
  · have ha := hfd (by omega)
    rw [hs] at ha
    change A ≤ f06PowerCount cs 0 at ha
    rwa [h0] at ha

/-- The three numerical bounds for the square-supported projective
families, in the exact form of rows 1, 4 and 6 of the B4 table. -/
public theorem f06B4SquareSupportedChartBudget (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hn : 3 ≤ n) (hcap : ∀ i, 1 ≤ cap i)
    (hW : ∀ a : U, ∀ j ∉ f06SquareCoordinates cap, a.val j = 0) :
    let q := (f06SquareCoordinates cap).card
    let r := (f06NonSquareCoordinates cap).card
    let s := Module.finrank K U
    let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
    (s = 1 → s*(q-s)+(A-1) ≤ q+(n-1).choose 2+r-2) ∧
    (s = 2 → s*(q-s)+(A-1) ≤ 2*(q-2)+n-3) ∧
    (s = 3 → s*(q-s)+(A-1) ≤ 3*(q-3)) := by
  let W := f06SquareCoordinates cap
  let q := W.card
  let r := (f06NonSquareCoordinates cap).card
  let s := Module.finrank K U
  let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
  change (s = 1 → s*(q-s)+(A-1) ≤ q+(n-1).choose 2+r-2) ∧
    (s = 2 → s*(q-s)+(A-1) ≤ 2*(q-2)+n-3) ∧ (s = 3 → s*(q-s)+(A-1) ≤ 3*(q-3))
  obtain ⟨S,_,hsub,hsize,_⟩ := f06SupportedGrassmannChart_covers W U hW
  have hsq : s ≤ q := by
    change Module.finrank K U ≤ W.card
    rw [← hsize]
    exact Finset.card_le_card hsub
  obtain ⟨h1,h2,h3⟩ := f06SquareSupportedAnnihilator_bounds cap U hcap hW
  refine ⟨fun hs => ?_,fun hs => ?_,fun hs => ?_⟩
  · have ha : A ≤ (n-1).choose 2+r := h1 hs
    have hp : 0 < (n-1).choose 2 := Nat.choose_pos (by omega)
    rw [hs,one_mul]
    omega
  · have ha : A ≤ n-2 := h2 hs
    rw [hs]
    omega
  · have ha : A ≤ 1 := h3 hs
    rw [hs]
    omega

/-- A nonzero coefficient in a nonsquare variable bounds a line's
actual annihilator by its singleton coordinate specialization. -/
public theorem f06NonsquareLineAnnihilator_bounds (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ j, 1 ≤ cap j)
    (hdim : Module.finrank K U = 1) (a : U) (i : Fin n) (ha : a.val i ≠ 0) :
    let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
    (cap i = 2 → A ≤ n-1) ∧ (3 ≤ cap i → A ≤ 1) := by
  classical
  let S : Finset (Fin n) := {i}
  let cs := f06RemainingCaps cap S
  let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
  have hsize : S.card = Module.finrank K U := by simp [S,hdim]
  have hlen : cs.length = n-1 := by
    change (f06RemainingCaps cap S).length = _
    rw [f06RemainingCaps,List.length_ofFn,Fintype.card_subtype_compl (fun j => j ∈ S),
      Fintype.card_fin,Fintype.card_subtype,Finset.filter_univ_mem,hsize,hdim]
  have hcs : ∀ c ∈ cs, 1 ≤ c := by
    intro c hc
    change c ∈ List.ofFn _ at hc
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact hcap _
  have hb := f06LinearAnnihilator_finrank_le_selectedCoordinates cap 3 U S hsize
    (f06CoordinateRestriction_singleton_surjective U i a ha)
  change A ≤ _ at hb
  rw [f06CoordinateAnnihilatorCount,show (∑ j ∈ S, cap j) = cap i from Finset.sum_singleton _ _] at hb
  obtain ⟨hc0,hc1,_,_⟩ := f06PowerCount_degreeThree_arbitrary cs hcs
  refine ⟨fun hi => ?_,fun hi => ?_⟩
  · rw [hi,ite_eq_left (by decide : 2 ≤ 3)] at hb
    change A ≤ f06PowerCount cs 1 at hb
    rwa [hc1,hlen] at hb
  · by_cases he : cap i = 3
    · rw [he,ite_eq_left le_rfl] at hb
      change A ≤ f06PowerCount cs 0 at hb
      rwa [hc0] at hb
    · rw [ite_eq_right (by omega : ¬cap i ≤ 3)] at hb
      exact hb.trans (Nat.zero_le _)

@[expose] public def f06CubicCoordinates (cap : F06Exponent n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => cap i = 2)

/-- The two nonsquare line bounds, rows 2 and 3. The cubic case uses a
support-restricted chart; the higher case needs only the full chart. -/
public theorem f06B4NonsquareLineChartBudgets (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hn : 3 ≤ n) (hcap : ∀ i, 1 ≤ cap i)
    (hdim : Module.finrank K U = 1) (a : U) (i : Fin n) (ha : a.val i ≠ 0) :
    let Q := f06SquareCoordinates cap
    let C := f06CubicCoordinates cap
    let W := Q ∪ C
    let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
    (cap i = 2 → W.card-1+(A-1) ≤ Q.card+C.card+n-3) ∧
    (3 ≤ cap i → n-1+(A-1) ≤ n-1) := by
  classical
  let Q := f06SquareCoordinates cap
  let C := f06CubicCoordinates cap
  let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
  change (cap i = 2 → (Q ∪ C).card-1+(A-1) ≤ Q.card+C.card+n-3) ∧
    (3 ≤ cap i → n-1+(A-1) ≤ n-1)
  obtain ⟨h2,h3⟩ := f06NonsquareLineAnnihilator_bounds cap U hcap hdim a i ha
  refine ⟨fun hi => ?_,fun hi => ?_⟩
  · have hD : Disjoint Q C := by
      apply Finset.disjoint_left.mpr
      intro j hQ hC
      have h1 : cap j = 1 := (Finset.mem_filter.mp hQ).2
      have h2' : cap j = 2 := (Finset.mem_filter.mp hC).2
      omega
    rw [Finset.card_union_of_disjoint hD]
    have hA : A ≤ n-1 := h2 hi
    have hpos : 0 < C.card := Finset.card_pos.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    omega
  · have hA : A ≤ 1 := h3 hi
    omega

end PublicationFormalization.H1053
