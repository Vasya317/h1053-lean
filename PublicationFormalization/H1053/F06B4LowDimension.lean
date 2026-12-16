module

public import PublicationFormalization.H1053.F06SmallB3Rank
public import PublicationFormalization.H1053.F06LefschetzRanks

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

private noncomputable def low_dim_degree_one (cap : F06Exponent n) (hc : ∀ i, 1 ≤ cap i) :
    Fin n ≃ F06LayerIndex cap 1 := by
  classical
  let e (i : Fin n) : F06LayerIndex cap 1 := ⟨Finsupp.single i 1,
    (f06MemSupport cap _ 1).mpr ⟨by
      intro j
      by_cases h : i=j
      · subst j
        simpa using hc i
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
        exact Nat.zero_le _,f06Weight_single _ _⟩⟩
  refine Equiv.ofBijective e ⟨?_,?_⟩
  · intro i j h
    by_contra hn
    have he := congrArg (fun a : F06LayerIndex cap 1 => a.val i) h
    change (Finsupp.single i 1 : F06Exponent n) i = (Finsupp.single j 1 : F06Exponent n) i at he
    rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne hn] at he
    omega
  · intro a
    have ha := ((f06MemSupport cap a.val 1).mp a.property).2
    have he : a.val.sum (fun _ v => v) = 1 := by
      rw [Finsupp.sum_of_support_subset a.val (Finset.subset_univ _) _ (fun _ _ => rfl)]
      exact ha
    obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff a.val).mp he
    exact ⟨i,Subtype.ext hi.symm⟩

private theorem low_dim_degree_one_val (cap : F06Exponent n) (hc : ∀ i, 1 ≤ cap i) (i : Fin n) :
    (low_dim_degree_one cap hc i).val = Finsupp.single i 1 := rfl

private theorem singleton_linear_form (i : Fin n) :
    f06LinearForm (Pi.single i (1 : K)) = MvPolynomial.monomial (Finsupp.single i 1) 1 := by
  classical
  rw [f06LinearForm,Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

/-- Any nonzero supply of linear blocks fills a layer of size at most
the dimension of degree one. Its actual columns contain the Lefschetz
specialization, so this is not just a dimension count. -/
public theorem f06TopLinearSurjective_of_singleLefschetz [CharZero K]
    (cap : F06Exponent n) (hc : ∀ i, 1 ≤ cap i) (u b d m p : Nat)
    (hb : u+b = f06Weight cap) (hd : u+1+d = f06Weight cap)
    (hm : 0 < m) (hrows : Fintype.card (F06LayerIndex cap u) ≤ n) :
    ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
      Function.Surjective (f06TopLinearRelationMatrix cap u b d m p hb g a).mulVec := by
  classical
  let P := f06LefschetzForm (K := K) n ^ d
  let g : Fin m → F06LayerIndex cap d → K := fun _ => f06LayerProjection cap d P
  let a : Fin p → F06LayerIndex cap b → K := fun _ _ => 0
  let M := f06TopLinearRelationMatrix cap u b d m p hb g a
  let E := f06SocleComplement cap u b hb
  let e₁ := low_dim_degree_one cap hc
  let j : F06LayerIndex cap 1 → ((Fin m × Fin n) ⊕ Fin p) :=
    fun e => Sum.inl (⟨0,hm⟩, e₁.symm e)
  let T := f06LayerProductMatrix cap 1 b P
  have hbt : 1+d = b := by omega
  have hT : T.rank = Fintype.card (F06LayerIndex cap b) := by
    have hl := f06LefschetzMatrix_rank (K := K) cap 1 d (by omega)
    rw [hbt] at hl
    have hB : Fintype.card (F06LayerIndex cap b) ≤ Fintype.card (F06LayerIndex cap 1) := by
      rw [← Fintype.card_congr E,← Fintype.card_congr e₁,Fintype.card_fin]
      exact hrows
    exact hl.trans (min_eq_right hB)
  have heq : M.submatrix id j = T.submatrix E id := by
    ext t l
    change (f06LinearForm (Pi.single (e₁.symm l) 1) *
      f06LayerRepresentative cap d (f06LayerProjection cap d P)).coeff (E t).val =
      (P * MvPolynomial.monomial l.val 1).coeff (E t).val
    rw [singleton_linear_form]
    have he : (Finsupp.single (e₁.symm l) 1 : F06Exponent n) = l.val := by
      rw [← low_dim_degree_one_val cap hc (e₁.symm l)]
      exact congrArg Subtype.val (e₁.apply_symm_apply l)
    rw [he,mul_comm P,MvPolynomial.coeff_monomial_mul',MvPolynomial.coeff_monomial_mul']
    by_cases hle : l.val ≤ (E t).val
    · rw [ite_eq_left hle,ite_eq_left hle]
      obtain ⟨ht,htw⟩ := (f06MemSupport cap (E t).val b).mp (E t).property
      have hlw := ((f06MemSupport cap l.val 1).mp l.property).2
      let z := (E t).val-l.val
      have hzw : f06Weight z = d := by
        change f06Weight ((E t).val-l.val) = d
        rw [f06WeightSub _ _ hle,htw,hlw]
        omega
      let s : F06LayerIndex cap d := ⟨z,(f06MemSupport cap z d).mpr
        ⟨tsub_le_self.trans ht,hzw⟩⟩
      change 1*(f06LayerRepresentative cap d (f06LayerProjection cap d P)).coeff s.val =
        1*P.coeff s.val
      rw [f06LayerRepresentative_coeff,f06LayerProjection_apply]
    · rw [ite_eq_right hle,ite_eq_right hle]
  refine ⟨g,a,Matrix.mulVec_surjective_iff_rank_eq_card.mpr ?_⟩
  have hlow := Matrix.rank_submatrix_le M id j
  rw [heq,show T.submatrix E id = T.submatrix E (Equiv.refl _) from rfl,
    Matrix.rank_submatrix,hT,← Fintype.card_congr E] at hlow
  exact le_antisymm M.rank_le_card_height hlow

private theorem top_linear_direct_slots (cap : F06Exponent n) (u b d m p : Nat)
    (hb : u+b = f06Weight cap) (hp : Fintype.card (F06LayerIndex cap u) ≤ p) :
    ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
      Function.Surjective (f06TopLinearRelationMatrix cap u b d m p hb g a).mulVec := by
  classical
  let E := f06SocleComplement cap u b hb
  let J : F06LayerIndex cap u ↪ Fin p :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hp)
  let g : Fin m → F06LayerIndex cap d → K := fun _ _ => 0
  let a : Fin p → F06LayerIndex cap b → K := fun i t => if J (E.symm t) = i then 1 else 0
  let M := f06TopLinearRelationMatrix cap u b d m p hb g a
  let j : F06LayerIndex cap u → ((Fin m × Fin n) ⊕ Fin p) := fun t => Sum.inr (J t)
  have heq : M.submatrix id j = 1 := by
    ext l r
    change (f06LayerRepresentative cap b (a (J r))).coeff (E l).val = _
    rw [f06LayerRepresentative_coeff]
    change (if J (E.symm (E l)) = J r then 1 else 0) = _
    by_cases h : l=r
    · subst r
      simp [E.symm_apply_apply]
    · simp [E.symm_apply_apply,h,J.injective.ne h]
  refine ⟨g,a,Matrix.mulVec_surjective_iff_rank_eq_card.mpr ?_⟩
  have h := Matrix.rank_submatrix_le M id j
  rw [heq,Matrix.rank_one] at h
  exact le_antisymm M.rank_le_card_height h

private theorem saturation_two_dim (cap : F06Exponent 2) (u : Nat)
    (S : Finset (Fin 2)) (hs : S.Nonempty) :
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) ≤ 1 := by
  classical
  rw [f06CoordinateAnnihilator_finrank]
  apply Fintype.card_le_one_iff.mpr
  intro a b
  obtain ⟨i,hi⟩ := hs
  have h := (a.property i hi).trans (b.property i hi).symm
  have ha := ((f06MemSupport cap a.val.val u).mp a.val.property).2
  have hb := ((f06MemSupport cap b.val.val u).mp b.val.property).2
  unfold f06Weight at ha hb
  rw [Fin.sum_univ_two] at ha hb
  have hcoords : a.val.val 0 = b.val.val 0 ∧ a.val.val 1 = b.val.val 1 := by
    fin_cases i
    · change a.val.val 0 = b.val.val 0 at h
      exact ⟨h,by omega⟩
    · change a.val.val 1 = b.val.val 1 at h
      exact ⟨by omega,h⟩
  apply Subtype.ext
  apply Subtype.ext
  ext j
  fin_cases j
  · exact hcoords.1
  · exact hcoords.2

/-- The whole low-dimensional range needs no enumeration of powers:
full coordinate support is impossible below the socle, and any
nontrivial remaining annihilator is at most one-dimensional. -/
public theorem f06TopLinearSurjective_lowDimension [Infinite K] [CharZero K]
    (cap : F06Exponent n) (hn : n ≤ 2) (hc : ∀ i, 1 ≤ cap i)
    (u b d m p : Nat) (hb : u+b = f06Weight cap) (hd : u+1+d = f06Weight cap)
    (hD : Fintype.card (F06LayerIndex cap u) ≤ m*n+p) :
    ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
      Function.Surjective (f06TopLinearRelationMatrix cap u b d m p hb g a).mulVec := by
  classical
  let H := Fintype.card (F06LayerIndex cap u)
  change H ≤ m*n+p at hD
  by_cases hm : m=0
  · exact top_linear_direct_slots cap u b d m p hb (by rw [hm,zero_mul,zero_add] at hD; exact hD)
  by_cases hH : H ≤ n
  · exact f06TopLinearSurjective_of_singleLefschetz cap hc u b d m p hb hd (by omega) hH
  apply f06TopLinearSurjective_of_strictIncidence cap u b d m p hb hd
  intro w hw
  let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
  let s := Module.finrank K U
  let Z := f06LinearAnnihilator cap u U
  let A := Module.finrank K Z
  change s*(n-s)+(A-1) < m*(n-s)+p
  have hmem : w ∈ Z := by
    change ∀ a : U, f06LinearForm a.val * f06LayerRepresentative cap u w ∈ f06CapIdeal cap
    intro a
    exact (f06FixedWLinearMatrix_mem_ker cap u w a.val).mp a.property
  have hApos : 0 < A := by
    by_contra! he
    have hbot : Z = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    rw [hbot,Submodule.mem_bot] at hmem
    exact hw hmem
  by_cases hs0 : s=0
  · have hA : A ≤ H := by
      have he := Submodule.finrank_le Z
      rwa [Module.finrank_fintype_fun_eq_card] at he
    rw [hs0,zero_mul,zero_add,Nat.sub_zero]
    omega
  have hsn : s ≤ n := by
    have he := Submodule.finrank_le U
    rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  let S := f06LinearPivotSet U
  have hS : S.card = s := f06LinearPivotSet_card U
  have hAz : A ≤ Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) :=
    f06LinearAnnihilator_finrank_le_coordinate cap u U
  have hlt : s < n := by
    by_contra! hle
    have he : s=n := by omega
    have hfull : S = Finset.univ := S.eq_univ_of_card (hS.trans (he.trans (Fintype.card_fin _).symm))
    have hcost : (∑ i ∈ S, cap i) = f06Weight cap := by rw [hfull]; rfl
    rw [f06CoordinateAnnihilatorCount,hcost,ite_eq_right (by omega)] at hAz
    omega
  have hs1 : s=1 := by omega
  have hn2 : n=2 := by omega
  have hA : A ≤ 1 := by
    have hs := Finset.card_pos.mp (by omega : 0 < S.card)
    subst n
    exact hAz.trans (saturation_two_dim cap u S hs)
  have hD2 : H ≤ 2*m+p := by
    have he : m*n = 2*m := by rw [hn2,Nat.mul_comm]
    rwa [he] at hD
  have hmp : 2 ≤ m+p := by omega
  rw [hs1,hn2]
  omega

/-- Exact rank also when columns are fewer than target rows. -/
public theorem f06TopLinearMaxRank_lowDimension [Infinite K] [CharZero K]
    (cs : List Nat) (hn : cs.length ≤ 2) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (u : Nat) (hN : u+1 ≤ cs.sum) (m p : Nat) :
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ hb : u+(N-u) = N,
    ∃ (g : Fin m → F06LayerIndex cap (N-(u+1)) → K) (a : Fin p → F06LayerIndex cap (N-u) → K),
      (f06TopLinearRelationMatrix cap u (N-u) (N-(u+1)) m p hb g a).rank =
        min (m*cs.length+p) (f06PowerCount cs u) := by
  let cap := exponentOfList cs.length cs
  let N := f06Weight cap
  have hw : N = cs.sum := f06Weight_capsList cs
  have hd : u+1+(N-(u+1)) = N := by omega
  dsimp only
  intro hb
  rw [← f06BaselineLayer_card cs u]
  apply f06TopLinearMaxRank_of_surjectiveFamily
  intro q hq
  exact f06TopLinearSurjective_lowDimension cap hn (f06PositiveCapOfList cs hcs)
    u (N-u) (N-(u+1)) m q hb hd hq

/-- Complete truncated product in dimensions at most two for B≤4.
The linear/direct matrix handles the only middle layer when the
attained cutoff is 3 or 4. -/
public theorem f06MonomialHilbert_boundedByFour_lowDimension [Infinite K] [CharZero K]
    {ι : Type*} [Fintype ι] (cs : List Nat) (hn : cs.length ≤ 2)
    (hcs : ∀ a ∈ cs, 1 ≤ a) (b : ι → Nat) (B : Nat)
    (hB : B ≤ 4) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B) :
    F06MonomialHilbertProductFormula K cs b := by
  classical
  by_cases h4 : ∃ i, b i = 4
  · have hB4 : B=4 := by obtain ⟨i,hi⟩ := h4; have := hb i; omega
    subst B
    apply f06GenericHilbertSeries_of_middleWitnesses cs b 4 hN hb h4
    intro u h1 h2 _
    have hu : u=3 := by omega
    subst u
    exact f06LateRankWitness_of_topLinearRank cs hcs b 3 (by omega) hb
      (f06TopLinearMaxRank_lowDimension cs hn hcs 3 (by omega))
  · have hb3 (i : ι) : b i ≤ 3 := by
      have hi := hb i
      have hne : b i ≠ 4 := fun h => h4 ⟨i,h⟩
      omega
    by_cases h3 : ∃ i, b i = 3
    · have hB3 : 3 ≤ B := by obtain ⟨i,hi⟩ := h3; have := hb i; omega
      apply f06GenericHilbertSeries_of_middleWitnesses cs b 3 (by omega) hb3 h3
      intro u h1 h2 _
      have hu : u=2 := by omega
      subst u
      exact f06LateRankWitness_of_topLinearRank cs hcs b 2 (by omega) hb3
        (f06TopLinearMaxRank_lowDimension cs hn hcs 2 (by omega))
    · have hb2 (i : ι) : b i ≤ min B 2 := by
        have hi := hb3 i
        have hne : b i ≠ 3 := fun h => h3 ⟨i,h⟩
        exact Nat.le_min.mpr ⟨hb i,by omega⟩
      have hN2 := (Nat.mul_le_mul_left 2 (Nat.min_le_left B 2)).trans_lt hN
      exact f06GenericHilbertSeries_boundedByTwo cs b (min B 2) hN2 hb2 (Nat.min_le_right _ _)

/-- Full MONOMIAL-B4, with no restriction on dimension or on individual
positive caps, for every fixed finite list. -/
public theorem f06MonomialHilbert_boundedByFour [Infinite K] [CharZero K]
    {ι : Type*} [Fintype ι] (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (b : ι → Nat) (B : Nat) (hB : B ≤ 4) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B) :
    F06MonomialHilbertProductFormula K cs b := by
  classical
  by_cases hl : cs.length ≤ 2
  · exact f06MonomialHilbert_boundedByFour_lowDimension cs hl hcs b B hB hN hb
  by_cases h7 : 7 ≤ cs.length
  · exact f06MonomialHilbert_boundedByFour_largeN cs hcs h7 b B hB hN hb
  by_cases h4 : ∃ i, b i=4
  · have hB4 : B=4 := by obtain ⟨i,hi⟩ := h4; have := hb i; omega
    subst B
    exact f06MonomialHilbert_attainedFour_smallN cs hcs (by omega) (by omega) hN b hb h4
  have hb3 (i : ι) : b i ≤ 3 := by
    have hi := hb i
    have hne : b i ≠ 4 := fun h => h4 ⟨i,h⟩
    omega
  by_cases h3 : ∃ i, b i=3
  · have hB3 : 3 ≤ B := by obtain ⟨i,hi⟩ := h3; have := hb i; omega
    exact f06MonomialHilbert_attainedThree_of_three_le cs hcs (by omega) (by omega) b hb3 h3
  · have hb2 (i : ι) : b i ≤ min B 2 := by
      have hi := hb3 i
      have hne : b i ≠ 3 := fun h => h3 ⟨i,h⟩
      exact Nat.le_min.mpr ⟨hb i,by omega⟩
    have hN2 := (Nat.mul_le_mul_left 2 (Nat.min_le_left B 2)).trans_lt hN
    exact f06GenericHilbertSeries_boundedByTwo cs b (min B 2) hN2 hb2 (Nat.min_le_right _ _)

/-- Full product-truncation and regularity on the same joint open, in
the complete MONOMIAL-B4 range. -/
public theorem f06JointRegularHilbert_boundedByFour [Infinite K] [CharZero K]
    {ι : Type*} [Fintype ι] (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (b : ι → Nat) (B : Nat) (hB : B ≤ 4) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B) :
    F06JointRegularHilbertFormula K cs b :=
  f06JointHilbertProduct_with_regular cs b
    (f06MonomialHilbertProduct_to_joint cs b B hN hb
      (f06MonomialHilbert_boundedByFour cs hcs b B hB hN hb))

end PublicationFormalization.H1053
