module

public import PublicationFormalization.H1053.F06ArbitraryCapB4Small
public import PublicationFormalization.H1053.F06ArbitraryCapB4Assembly
public import PublicationFormalization.H1053.F06MixedPlaneAnnihilatorChart
public import PublicationFormalization.H1053.F06ProjectiveSocleAvoidance

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K]

private theorem count_cap_types (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) :
    let q := cs.countP (fun a => decide (a = 1))
    let c := cs.countP (fun a => decide (a = 2))
    let v := cs.countP (fun a => decide (3 ≤ a))
    q+c+v = cs.length ∧
      cs.countP (fun a => decide (2 ≤ a)) = c+v ∧
      (v = 0 → cs.sum = cs.length+c) := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun b hb => hcs b (List.mem_cons_of_mem _ hb))
    have ap := hcs a List.mem_cons_self
    by_cases e1 : a = 1
    · subst a
      refine ⟨?_,?_,?_⟩
      · simp; omega
      · simp; omega
      · intro hv
        have h := h3 (by simpa using hv)
        simp; omega
    · by_cases e2 : a = 2
      · subst a
        refine ⟨?_,?_,?_⟩
        · simp; omega
        · simp; omega
        · intro hv
          have h := h3 (by simpa using hv)
          simp; omega
      · have h2a : 2 ≤ a := by omega
        have h3a : 3 ≤ a := by omega
        refine ⟨?_,?_,?_⟩
        · simp [e1,e2,h3a]; omega
        · simp [e2,h2a,h3a]; omega
        · intro hv
          simp [h3a] at hv

private theorem bind_small_cap_types (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hN : 9 ≤ cs.sum) :
    let n := cs.length
    let cap := exponentOfList n cs
    let q := (f06SquareCoordinates cap).card
    let c := (f06CubicCoordinates cap).card
    let v := (Finset.univ.filter (fun i => 3 ≤ cap i)).card
    q+c+v = n ∧ (n+c ≥ 9 ∨ 0 < v) ∧
      (f06NonSquareCoordinates cap).card = c+v ∧
      f06B4SmallTarget q c v = f06PowerCount cs 3 := by
  let n := cs.length
  let cap := exponentOfList n cs
  let q := (f06SquareCoordinates cap).card
  let c := (f06CubicCoordinates cap).card
  let v := (Finset.univ.filter (fun i => 3 ≤ cap i)).card
  have hcList : List.ofFn (fun i : Fin n => cap i) = cs := listOfExponent rfl
  have hcount (P : Nat → Prop) [DecidablePred P] :
      (Finset.univ.filter (fun i => P (cap i))).card = cs.countP (fun a => decide (P a)) := by
    rw [← hcList,List.countP_ofFn]
    simp only [decide_eq_true_eq]
  have hq : q = cs.countP (fun a => decide (a = 1)) := hcount (· = 1)
  have hc : c = cs.countP (fun a => decide (a = 2)) := hcount (· = 2)
  have hv : v = cs.countP (fun a => decide (3 ≤ a)) := hcount (3 ≤ ·)
  have hr : (f06NonSquareCoordinates cap).card = cs.countP (fun a => decide (2 ≤ a)) :=
    hcount (2 ≤ ·)
  obtain ⟨hl,hm,hs⟩ := count_cap_types cs hcs
  rw [← hq,← hc,← hv] at hl
  rw [← hr,← hc,← hv] at hm
  rw [← hv,← hc] at hs
  change q+c+v = n at hl
  change q+c+v = n ∧ (n+c ≥ 9 ∨ 0 < v) ∧
    (f06NonSquareCoordinates cap).card = c+v ∧ f06B4SmallTarget q c v = f06PowerCount cs 3
  refine ⟨hl,?_,hm,?_⟩
  · by_cases he : v = 0
    · left
      have hz := hs he
      change cs.sum = n+c at hz
      omega
    · exact Or.inr (Nat.pos_of_ne_zero he)
  · rw [(f06PowerCount_degreeThree_arbitrary cs hcs).2.2.2,← hr,← hv]
    change (q+c+v).choose 3 + (q+c+v-1)*(c+v)+v =
      n.choose 3 + (f06NonSquareCoordinates cap).card*(n-1)+v
    rw [hl,hm,Nat.mul_comm (n-1) (c+v)]

private abbrev B4SupportIndex {n : Nat} (cap : F06Exponent n) (h : Nat) :=
  Σ _W : Finset (Fin n), Σ S : Finset (Fin n), Σ F : Finset (Fin h),
    F × ((Fᶜ : Finset (Fin h)) ↪ S × F06LayerIndex cap 4)

private abbrev B4PlaneIndex {n : Nat} (cap : F06Exponent n) (h : Nat) :=
  Σ _i : Fin n, Σ _j : Fin n, Σ F : Finset (Fin h),
    F × ((Fᶜ : Finset (Fin h)) ↪ Fin 2 × F06LayerIndex cap 4)

private abbrev B4ChartIndex {n : Nat} (cap : F06Exponent n) (h : Nat) :=
  B4SupportIndex cap h ⊕ B4PlaneIndex cap h

private def b4Vars {n : Nat} {cap : F06Exponent n} {h : Nat} :
    B4ChartIndex cap h → Type
  | .inl i => F06ProjectiveParameters (F06SupportedChartParameters i.2.1 i.1) i.2.2.2.1
  | .inr i => F06ProjectiveParameters (F06MixedPlaneParameters cap i.1 i.2.1) i.2.2.2.1

private noncomputable instance {n : Nat} {cap : F06Exponent n} {h : Nat}
    (i : B4ChartIndex cap h) : Fintype (b4Vars i) := by
  cases i <;> dsimp [b4Vars] <;> infer_instance

private noncomputable def b4Chart {n : Nat} (cap : F06Exponent n) (h : Nat)
    (e : Fin h ≃ F06LayerIndex cap 3) :
    (i : B4ChartIndex cap h) →
      MvPolynomial (b4Vars i) K × (Fin h → MvPolynomial (b4Vars i) K)
  | .inl i => f06ProjectiveKernelFormula
      ((f06SupportedAnnihilatorMatrix cap 3 i.2.1 i.1).submatrix id e)
      i.2.2.1 i.2.2.2.1 i.2.2.2.2
  | .inr i => f06ProjectiveKernelFormula
      ((f06MixedPlaneAnnihilatorMatrix cap i.1 i.2.1).submatrix id e)
      i.2.2.1 i.2.2.2.1 i.2.2.2.2

private theorem smallB4ChartCoverage (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hlo : 3 ≤ cs.length) (hhi : cs.length ≤ 6) (hN : 9 ≤ cs.sum) (m p h : Nat)
    (hD : f06PowerCount cs 3 ≤ m*cs.length+p)
    (e : Fin h ≃ F06LayerIndex (exponentOfList cs.length cs) 3) :
    let cap := exponentOfList cs.length cs
    ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
      ∃ (i : B4ChartIndex cap h) (x : b4Vars i → K) (c : K),
        c ≠ 0 ∧ Fintype.card (b4Vars i) < (f06SocleConstraintMatrix cap 3 m p w).rank ∧
        ∀ t, MvPolynomial.eval x ((b4Chart cap h e i).2 (e.symm t)) = c*w t := by
  classical
  let n := cs.length
  let cap := exponentOfList n cs
  let Q := f06SquareCoordinates cap
  let C := f06CubicCoordinates cap
  let V := Finset.univ.filter (fun i => 3 ≤ cap i)
  let q := Q.card
  let c := C.card
  let v := V.card
  let H := f06PowerCount cs 3
  have hcap (i : Fin n) : 1 ≤ cap i := f06PositiveCapOfList cs hcs i
  obtain ⟨hparts,hType,hNon,hTarget⟩ := bind_small_cap_types cs hcs hN
  change q+c+v = n at hparts
  change n+c ≥ 9 ∨ 0 < v at hType
  change (f06NonSquareCoordinates cap).card = c+v at hNon
  change f06B4SmallTarget q c v = H at hTarget
  dsimp only
  intro w hw
  let U := LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin
  let s := Module.finrank K U
  let Z := f06LinearAnnihilator cap 3 U
  let A := Module.finrank K Z
  have hwmem : w ∈ Z := by
    change ∀ t : U, f06LinearForm t.val * f06LayerRepresentative cap 3 w ∈ f06CapIdeal cap
    intro t
    exact (f06FixedWLinearMatrix_mem_ker cap 3 w t.val).mp t.property
  let wU : Z := ⟨w,hwmem⟩
  have hwU : wU ≠ 0 := fun he => hw (congrArg Subtype.val he)
  have hApos : 0 < A := by
    by_contra! he
    have hb : Z = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    rw [hb,Submodule.mem_bot] at hwmem
    exact hw hwmem
  have hD' : H ≤ m*n+p := hD
  have hR : (f06SocleConstraintMatrix cap 3 m p w).rank = m*(n-s)+p :=
    f06SocleConstraintMatrix_rank cap 3 m p w hw
  have hfactor : H*(n-s) ≤ n*(m*(n-s)+p) := calc
    _ ≤ (m*n+p)*(n-s) := Nat.mul_le_mul_right _ hD'
    _ = n*(m*(n-s))+p*(n-s) := by ring
    _ ≤ n*(m*(n-s))+p*n := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    _ = _ := by ring
  have hBudget (D : Nat) (he : (s,D) ∈ f06B4SmallStrata q c v) :
      D < (f06SocleConstraintMatrix cap 3 m p w).rank := by
    have ht := f06B4SmallFiniteStrict q c v (by rw [hparts]; exact hlo)
      (by rw [hparts]; exact hhi) (by rw [hparts]; exact hType) (s,D) he
    change (q+c+v)*D < f06B4SmallTarget q c v*(q+c+v-s) at ht
    rw [hparts,hTarget] at ht
    rw [hR]
    by_contra! hh
    exact (not_le_of_gt (ht.trans_le hfactor)) (Nat.mul_le_mul_left n hh)
  have hemit (i : B4ChartIndex cap h) (x : b4Vars i → K) (d : K)
      (hd : d ≠ 0) (hCount : Fintype.card (b4Vars i) < (f06SocleConstraintMatrix cap 3 m p w).rank)
      (hden : MvPolynomial.eval x (b4Chart cap h e i).1 ≠ 0)
      (hcoord : ∀ k : Fin h, d*w (e k) =
        MvPolynomial.eval x ((b4Chart cap h e i).2 k) / MvPolynomial.eval x (b4Chart cap h e i).1) :
      ∃ (j : B4ChartIndex cap h) (y : b4Vars j → K) (f : K),
        f ≠ 0 ∧ Fintype.card (b4Vars j) < (f06SocleConstraintMatrix cap 3 m p w).rank ∧
        ∀ t, MvPolynomial.eval y ((b4Chart cap h e j).2 (e.symm t)) = f*w t := by
    let D := MvPolynomial.eval x (b4Chart cap h e i).1
    refine ⟨i,x,d*D,mul_ne_zero hd hden,hCount,?_⟩
    intro t
    have he := hcoord (e.symm t)
    rw [e.apply_symm_apply] at he
    have he' := (eq_div_iff hden).mp he
    rw [← he']
    ring
  have hSupported (W : Finset (Fin n)) (hW : ∀ a : U, ∀ j ∉ W, a.val j = 0)
      (hB : s*(W.card-s)+(A-1) < (f06SocleConstraintMatrix cap 3 m p w).rank) :
      ∃ (j : B4ChartIndex cap h) (y : b4Vars j → K) (f : K),
        f ≠ 0 ∧ Fintype.card (b4Vars j) < (f06SocleConstraintMatrix cap 3 m p w).rank ∧
        ∀ t, MvPolynomial.eval y ((b4Chart cap h e j).2 (e.symm t)) = f*w t := by
    obtain ⟨S,F,k,r,d,x,hd,_,hs,hc,hden,hcoord⟩ :=
      f06SupportedProjectiveAnnihilator_covers cap 3 h W U hW e wU hwU
    let j : B4ChartIndex cap h := Sum.inl ⟨W,S,F,k,r⟩
    change S.card = s at hs
    have hcount : Fintype.card (b4Vars j) < (f06SocleConstraintMatrix cap 3 m p w).rank := by
      change Fintype.card (F06ProjectiveParameters (F06SupportedChartParameters S W) k) < _
      rw [hc,hs]
      exact hB
    exact hemit j x d hd hcount hden (congrFun hcoord)
  by_cases hs0 : s = 0
  · have hAH : A ≤ H := by
      have ht := Submodule.finrank_le Z
      rwa [Module.finrank_fintype_fun_eq_card,f06BaselineLayer_card] at ht
    refine hSupported Finset.univ (fun _ j hj => (hj (Finset.mem_univ j)).elim) ?_
    rw [hR,hs0,zero_mul,zero_add,Nat.sub_zero]
    omega
  have hs3 : s ≤ 3 := by
    by_contra! he
    exact (Nat.ne_of_gt hApos) (f06LinearAnnihilator_zero_above_dimension cap 3 U hcap he)
  have hsn : s=1 ∨ s=2 ∨ s=3 := by omega
  have square (hs : s=1 ∨ s=2 ∨ s=3) (hQ : ∀ a : U, ∀ j ∉ Q, a.val j = 0) :
      s*(Q.card-s)+(A-1) < (f06SocleConstraintMatrix cap 3 m p w).rank := by
    obtain ⟨S,_,hsub,hcard,_⟩ := f06SupportedGrassmannChart_covers Q U hQ
    have hsq : s ≤ q := by
      change Module.finrank K U ≤ Q.card
      rw [← hcard]
      exact Finset.card_le_card hsub
    obtain ⟨hb1,hb2,hb3⟩ := f06B4SquareSupportedChartBudget cap U hlo hcap hQ
    rcases hs with h1|h2|h3
    · have hq : 0 < q := by omega
      have hnum := hb1 h1
      change s*(q-s)+(A-1) ≤ q+(n-1).choose 2+(f06NonSquareCoordinates cap).card-2 at hnum
      rw [hNon] at hnum
      apply (le_trans hnum (show q+(n-1).choose 2+(c+v)-2 ≤ q+(n-1).choose 2+c+v-2 by omega)).trans_lt
      apply hBudget
      simp [f06B4SmallStrata,hparts,hq,h1]
    · have hq : 2 ≤ q := by omega
      apply (hb2 h2).trans_lt
      apply hBudget (2*(q-2)+n-3)
      simp [f06B4SmallStrata,hparts,hq,h2]
    · have hq : 3 ≤ q := by omega
      apply (hb3 h3).trans_lt
      apply hBudget (3*(q-3))
      simp [f06B4SmallStrata,hparts,hq,h3]
  let hasCub : Prop := ∃ (a : U) (i : Fin n), cap i = 2 ∧ a.val i ≠ 0
  rcases hsn with h1|h2|h3
  · by_cases hex : ∃ (a : U) (i : Fin n), 3 ≤ cap i ∧ a.val i ≠ 0
    · obtain ⟨a,i,hi,ha⟩ := hex
      have hv : 0 < v := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      have hB := (f06B4NonsquareLineChartBudgets cap U hlo hcap h1 a i ha).2 hi
      refine hSupported Finset.univ (fun _ j hj => (hj (Finset.mem_univ j)).elim) ?_
      rw [h1,one_mul,Finset.card_univ,Fintype.card_fin]
      apply hB.trans_lt
      apply hBudget
      simp [f06B4SmallStrata,hparts,h1,hv]
    · have hW : ∀ a : U, ∀ j ∉ Q ∪ C, a.val j = 0 := by
        intro a j hj
        have hq : cap j ≠ 1 := fun h => hj
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        have hc : cap j ≠ 2 := fun h => hj
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        by_contra ha
        exact hex ⟨a,j,by have := hcap j; omega,ha⟩
      by_cases hcub : hasCub
      · obtain ⟨a,i,hi,ha⟩ := hcub
        have hc : 0 < c := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
        have hB := (f06B4NonsquareLineChartBudgets cap U hlo hcap h1 a i ha).1 hi
        refine hSupported (Q ∪ C) hW ?_
        rw [h1,one_mul]
        apply hB.trans_lt
        apply hBudget (q+c+n-3)
        simp [f06B4SmallStrata,hparts,h1,hc]
      · have hQ : ∀ a : U, ∀ j ∉ Q, a.val j = 0 := by
          intro a j hj
          by_cases hjC : j ∈ C
          · by_contra hne
            exact hcub ⟨a,j,(Finset.mem_filter.mp hjC).2,hne⟩
          · exact hW a j (fun hh => (Finset.mem_union.mp hh).elim hj hjC)
        exact hSupported Q hQ (square (Or.inl h1) hQ)
  · have hW := f06AnnihilatingPlane_support cap U hcap h2 hApos
    by_cases hcub : hasCub
    · obtain ⟨a,i,hi,ha⟩ := hcub
      obtain ⟨j,F,k,r,d,x,hj,hd,hcount,hden,hcoord⟩ :=
        f06B4MixedPlaneProjective_covers cap h U hcap h2 i hi a ha e wU hwU
      let l : B4ChartIndex cap h := Sum.inr ⟨i,j,F,k,r⟩
      have hq : 0 < q := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      have hc : 0 < c := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      refine hemit l x d hd ?_ hden (congrFun hcoord)
      change Fintype.card (F06ProjectiveParameters (F06MixedPlaneParameters cap i j) k) < _
      rw [hcount]
      apply hBudget (2*q+c-3)
      simp [f06B4SmallStrata,hparts,h2,hq,hc]
    · have hQ : ∀ a : U, ∀ j ∉ Q, a.val j = 0 := by
        intro a j hj
        by_cases hjC : j ∈ C
        · by_contra hne
          exact hcub ⟨a,j,(Finset.mem_filter.mp hjC).2,hne⟩
        · exact hW a j (fun hh => (Finset.mem_union.mp hh).elim hj hjC)
      exact hSupported Q hQ (square (Or.inr (Or.inl h2)) hQ)
  · have hQ : ∀ a : U, ∀ j ∉ Q, a.val j = 0 := by
      intro a j hj
      have hq : cap j ≠ 1 := fun he => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      exact f06Coordinate_eq_zero_of_pivotBudget cap 3 U hcap hApos j
        (by have := hcap j; change 3 < s-1+cap j; omega) a
    exact hSupported Q hQ (square (Or.inr (Or.inr h3)) hQ)

/-- The assembled six-stratum argument gives a surjective specialization
of the actual relation matrix when its width is at least the target. -/
public theorem f06TopLinearSurjective_B4_degreeThree_smallN [Infinite K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hlo : 3 ≤ cs.length) (hhi : cs.length ≤ 6) (hN : 9 ≤ cs.sum) (m p : Nat)
    (hD : f06PowerCount cs 3 ≤ m*cs.length+p) :
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : 3+(N-3) = N),
    ∃ (g : Fin m → F06LayerIndex cap (N-4) → K) (a : Fin p → F06LayerIndex cap (N-3) → K),
      Function.Surjective (f06TopLinearRelationMatrix cap 3 (N-3) (N-4) m p hb g a).mulVec := by
  let cap := exponentOfList cs.length cs
  let N := f06Weight cap
  let h := Fintype.card (F06LayerIndex cap 3)
  let e : Fin h ≃ F06LayerIndex cap 3 := (Fintype.equivFin _).symm
  have hw : N = cs.sum := f06Weight_capsList cs
  have hd : 3+1+(N-4) = N := by omega
  dsimp only
  intro hb
  exact f06TopLinearSurjective_of_projectiveCover cap 3 (N-3) (N-4) m p hb hd
    (fun i t => (b4Chart cap h e i).2 (e.symm t))
    (smallB4ChartCoverage cs hcs hlo hhi hN m p h hD e)

/-- Exact mixed-layer rank for all admissible 3--6 variable profiles,
including both sides of the width threshold. -/
public theorem f06TopLinearMaxRank_B4_degreeThree_smallN [Infinite K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hlo : 3 ≤ cs.length) (hhi : cs.length ≤ 6) (hN : 9 ≤ cs.sum) (m p : Nat) :
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : 3+(N-3) = N),
    ∃ (g : Fin m → F06LayerIndex cap (N-4) → K) (a : Fin p → F06LayerIndex cap (N-3) → K),
      (f06TopLinearRelationMatrix cap 3 (N-3) (N-4) m p hb g a).rank =
        min (m*cs.length+p) (f06PowerCount cs 3) := by
  dsimp only
  intro hb
  rw [← f06BaselineLayer_card cs 3]
  apply f06TopLinearMaxRank_of_surjectiveFamily
  intro q hq
  exact f06TopLinearSurjective_B4_degreeThree_smallN cs hcs hlo hhi hN m q
    ((f06BaselineLayer_card cs 3).ge.trans hq) hb

/-- The complete product-truncation formula for a genuinely attained
`B=4` on 3--6 variables. No rank witness is a hypothesis. -/
public theorem f06MonomialHilbert_attainedFour_smallN [Infinite K] [CharZero K]
    {ι : Type*} [Fintype ι] (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hlo : 3 ≤ cs.length) (hhi : cs.length ≤ 6) (hN : 8 < cs.sum)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 4) (hmax : ∃ i, b i = 4) :
    F06MonomialHilbertProductFormula K cs b := by
  apply f06GenericHilbertSeries_of_middleWitnesses cs b 4 hN hb hmax
  intro u h1 h2 _
  have hu : u=3 := by omega
  subst u
  exact f06LateRankWitness_of_topLinearRank cs hcs b 3 (by omega) hb
    (f06TopLinearMaxRank_B4_degreeThree_smallN cs hcs hlo hhi hN)

/-- Jointly generic base and late forms for attained `B=4` in every
dimension at least three; regularity and all Hilbert coefficients hold
on one nonempty open set. -/
public theorem f06JointRegularHilbert_attainedFour_of_three_le [Infinite K] [CharZero K]
    {ι : Type*} [Fintype ι] (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hn : 3 ≤ cs.length) (hN : 8 < cs.sum) (b : ι → Nat)
    (hb : ∀ i, b i ≤ 4) (hmax : ∃ i, b i = 4) :
    F06JointRegularHilbertFormula K cs b := by
  by_cases h7 : 7 ≤ cs.length
  · exact f06JointRegularHilbert_boundedByFour_largeN cs hcs h7 b 4 (by decide) hN hb
  · apply f06JointHilbertProduct_with_regular cs b
    apply f06MonomialHilbertProduct_to_joint cs b 4 hN hb
    exact f06MonomialHilbert_attainedFour_smallN cs hcs hn (by omega) hN b hb hmax

end PublicationFormalization.H1053
