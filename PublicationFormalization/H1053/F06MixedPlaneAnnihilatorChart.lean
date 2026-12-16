module

public import PublicationFormalization.H1053.F06SupportedAnnihilatorCharts

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

private theorem cross_pair_onto (U : Submodule K (Fin n → K)) (i j : Fin n)
    (a b : U) (hai : a.val i ≠ 0) (hbi : b.val i = 0) (hbj : b.val j ≠ 0) :
    Function.Surjective (f06CoordinateRestriction U ({i,j} : Finset (Fin n))) := by
  classical
  let S : Finset (Fin n) := {i,j}
  let I : S := ⟨i,Finset.mem_insert_self _ _⟩
  let J : S := ⟨j,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  intro y
  let x := y I / a.val i
  let t := (y J-x*a.val j) / b.val j
  refine ⟨x • a+t • b,?_⟩
  funext k
  have hk : k.val ∈ ({i,j} : Finset (Fin n)) := k.property
  rcases Finset.mem_insert.mp hk with he|he
  · have hki : k = I := Subtype.ext he
    rw [hki]
    change x*a.val i+t*b.val i = y I
    rw [hbi,mul_zero,add_zero]
    exact div_mul_cancel₀ _ hai
  · have hkj : k = J := Subtype.ext (Finset.mem_singleton.mp he)
    rw [hkj]
    change x*a.val j+t*b.val j = y J
    have ht : t*b.val j = y J-x*a.val j := div_mul_cancel₀ _ hbj
    rw [ht]
    ring

/-- Every nonzero degree-three annihilator of a plane forces that plane
to use only square and cubic coordinates. -/
public theorem f06AnnihilatingPlane_support (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i)
    (hdim : Module.finrank K U = 2)
    (hAnn : 0 < Module.finrank K (f06LinearAnnihilator cap 3 U)) :
    ∀ a : U, ∀ j ∉ f06SquareCoordinates cap ∪ f06CubicCoordinates cap, a.val j = 0 := by
  intro a j hj
  have h1 : cap j ≠ 1 := by
    intro h
    exact hj (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have h2 : cap j ≠ 2 := by
    intro h
    exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hp := hcap j
  exact f06Coordinate_eq_zero_of_pivotBudget cap 3 U hcap hAnn j (by omega) a

/-- A mixed annihilating plane has one square-only kernel direction
and a normalized lift of its cubic direction. The two chosen pivots
give full coordinate restriction and determine all other coefficients. -/
public theorem f06MixedAnnihilatingPlane_frame (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i)
    (hdim : Module.finrank K U = 2)
    (hAnn : 0 < Module.finrank K (f06LinearAnnihilator cap 3 U))
    (i : Fin n) (hi : cap i = 2) (a : U) (ha : a.val i ≠ 0) :
    ∃ (j : Fin n) (b₀ b₁ : U),
      cap j = 1 ∧
      b₀.val j = 1 ∧ b₀.val i = 0 ∧ b₁.val j = 0 ∧ b₁.val i = 1 ∧
      (∀ k ∉ f06SquareCoordinates cap, b₀.val k = 0) ∧
      (∀ k ∉ f06SquareCoordinates cap ∪ f06CubicCoordinates cap, b₁.val k = 0) ∧
      Function.Surjective (f06CoordinateRestriction U ({i,j} : Finset (Fin n))) ∧
      (∀ v : U, v = v.val j • b₀ + v.val i • b₁) := by
  classical
  let L : U →ₗ[K] K := (LinearMap.proj i).comp U.subtype
  have hLs : Function.Surjective L := by
    intro t
    refine ⟨(t/a.val i) • a,?_⟩
    change t/a.val i*a.val i = t
    exact div_mul_cancel₀ _ ha
  have hdimL : Module.finrank K L.range = 1 := by
    rw [LinearMap.range_eq_top.mpr hLs,finrank_top,Module.finrank_self]
  have hdimker := L.finrank_range_add_finrank_ker
  rw [hdimL,hdim] at hdimker
  have hker : L.ker ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hdimker
    omega
  obtain ⟨b,hb,hbn⟩ := (Submodule.ne_bot_iff L.ker).mp hker
  have hbi : b.val i = 0 := LinearMap.mem_ker.mp hb
  have hsupport (k : Fin n) (hk : k ∉ f06SquareCoordinates cap) : b.val k = 0 := by
    have hk1 : cap k ≠ 1 := by
      intro h
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    by_cases hk2 : cap k = 2
    · by_contra hne
      have hki : i ≠ k := by
        intro h
        exact hne (h ▸ hbi)
      exact f06CubicPair_restriction_not_surjective cap U hAnn i k hki
        (by omega) (by omega) (cross_pair_onto U i k a b ha hbi hne)
    · have hp := hcap k
      have hz : k ∉ f06SquareCoordinates cap ∪ f06CubicCoordinates cap := by
        intro hn
        rcases Finset.mem_union.mp hn with hq|hc
        · exact hk hq
        · exact hk2 (Finset.mem_filter.mp hc).2
      exact f06AnnihilatingPlane_support cap U hcap hdim hAnn b k hz
  have hex : ∃ j, b.val j ≠ 0 := by
    by_contra hnone
    apply hbn
    apply Subtype.ext
    funext j
    by_contra hne
    exact hnone ⟨j,hne⟩
  obtain ⟨j,hbj⟩ := hex
  have hj : cap j = 1 :=
    (Finset.mem_filter.mp (by by_contra h; exact hbj (hsupport j h) :
      j ∈ f06SquareCoordinates cap)).2
  have hij : i ≠ j := by
    intro h
    have he := congrArg (fun k => cap k) h
    omega
  let b₀ : U := (b.val j)⁻¹ • b
  let b₁ : U := (a.val i)⁻¹ • (a - a.val j • b₀)
  have hb0j : b₀.val j = 1 := inv_mul_cancel₀ hbj
  have hb0i : b₀.val i = 0 := by
    change (b.val j)⁻¹*b.val i = 0
    rw [hbi,mul_zero]
  have hb1j : b₁.val j = 0 := by
    change (a.val i)⁻¹*(a.val j-a.val j*b₀.val j) = 0
    rw [hb0j,mul_one,sub_self,mul_zero]
  have hb1i : b₁.val i = 1 := by
    change (a.val i)⁻¹*(a.val i-a.val j*b₀.val i) = 1
    rw [hb0i,mul_zero,sub_zero,inv_mul_cancel₀ ha]
  have hb0 : ∀ k ∉ f06SquareCoordinates cap, b₀.val k = 0 := by
    intro k hk
    change (b.val j)⁻¹*b.val k = 0
    rw [hsupport k hk,mul_zero]
  have hr := cross_pair_onto U i j a b ha hbi hbj
  refine ⟨j,b₀,b₁,hj,hb0j,hb0i,hb1j,hb1i,hb0,
    f06AnnihilatingPlane_support cap U hcap hdim hAnn b₁,hr,?_⟩
  have hinj : Function.Injective (f06CoordinateRestriction U ({i,j} : Finset (Fin n))) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hr
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_insert_of_notMem
      (by simp [hij]),Finset.card_singleton,hdim]
  intro v
  apply hinj
  funext k
  change v.val k.val = v.val j*b₀.val k.val + v.val i*b₁.val k.val
  have hk : k.val ∈ ({i,j} : Finset (Fin n)) := k.property
  rcases Finset.mem_insert.mp hk with he|he
  · rw [he,hb0i,hb1i,mul_zero,mul_one,zero_add]
  · rw [Finset.mem_singleton.mp he,hb0j,hb1j,mul_one,mul_zero,add_zero]

/-- Slots for the square kernel direction, followed by the square and
cubic entries in a normalized lift of the cubic direction. -/
public abbrev F06MixedPlaneParameters (cap : F06Exponent n) (i j : Fin n) :=
  ((f06SquareCoordinates cap).erase j : Finset (Fin n)) ⊕
    (((f06SquareCoordinates cap).erase j : Finset (Fin n)) ⊕
      ((f06CubicCoordinates cap).erase i : Finset (Fin n)))

public theorem f06MixedPlaneParameterCount (cap : F06Exponent n) (i j : Fin n)
    (hi : cap i = 2) (hj : cap j = 1) :
    Fintype.card (F06MixedPlaneParameters cap i j) =
      2*(f06SquareCoordinates cap).card+(f06CubicCoordinates cap).card-3 := by
  let Q := f06SquareCoordinates cap
  let C := f06CubicCoordinates cap
  have hq : j ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have hc : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have hp := Finset.card_pos.mpr (show Q.Nonempty from ⟨j,hq⟩)
  have ht := Finset.card_pos.mpr (show C.Nonempty from ⟨i,hc⟩)
  change Fintype.card ((Q.erase j : Finset (Fin n)) ⊕
    ((Q.erase j : Finset (Fin n)) ⊕ (C.erase i : Finset (Fin n)))) = 2*Q.card+C.card-3
  simp only [Fintype.card_sum,Fintype.card_coe,Finset.card_erase_of_mem hq,
    Finset.card_erase_of_mem hc]
  omega

@[expose] public def f06MixedPlaneVector {R : Type*} [Semiring R]
    (cap : F06Exponent n) (i j : Fin n) (z : F06MixedPlaneParameters cap i j → R)
    (row : Fin 2) (k : Fin n) : R :=
  if row = 0 then
    if k = j then 1
    else if hq : k ∈ (f06SquareCoordinates cap).erase j then z (Sum.inl ⟨k,hq⟩) else 0
  else
    if k = i then 1
    else if hq : k ∈ (f06SquareCoordinates cap).erase j then z (Sum.inr (Sum.inl ⟨k,hq⟩))
    else if hc : k ∈ (f06CubicCoordinates cap).erase i then z (Sum.inr (Sum.inr ⟨k,hc⟩))
    else 0

@[expose] public noncomputable def f06MixedPlaneAnnihilatorMatrix
    (cap : F06Exponent n) (i j : Fin n) :
    Matrix (Fin 2 × F06LayerIndex cap 4) (F06LayerIndex cap 3)
      (MvPolynomial (F06MixedPlaneParameters cap i j) K) :=
  f06LinearAnnihilatorMatrix cap 3 (f06MixedPlaneVector cap i j MvPolynomial.X)

public theorem f06MixedPlaneAnnihilatorMatrix_eval (cap : F06Exponent n) (i j : Fin n)
    (z : F06MixedPlaneParameters cap i j → K) :
    (f06MixedPlaneAnnihilatorMatrix cap i j).map (MvPolynomial.eval z) =
      f06LinearAnnihilatorMatrix cap 3 (f06MixedPlaneVector cap i j z) := by
  rw [f06MixedPlaneAnnihilatorMatrix,f06LinearAnnihilatorMatrix_map]
  congr 1
  funext row k
  by_cases hr : row = 0
  · by_cases hj : k = j <;> by_cases hq : k ∈ (f06SquareCoordinates cap).erase j <;>
      simp [f06MixedPlaneVector,hr,hj,hq]
  · by_cases hi : k = i <;> by_cases hq : k ∈ (f06SquareCoordinates cap).erase j <;>
      by_cases hc : k ∈ (f06CubicCoordinates cap).erase i <;>
      simp [f06MixedPlaneVector,hr,hi,hq,hc]

private theorem mixed_plane_annihilator_finrank_le_one (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ k, 1 ≤ cap k) (hdim : Module.finrank K U = 2)
    (i j : Fin n) (hi : cap i = 2) (hj : cap j = 1)
    (honto : Function.Surjective (f06CoordinateRestriction U ({i,j} : Finset (Fin n)))) :
    Module.finrank K (f06LinearAnnihilator cap 3 U) ≤ 1 := by
  classical
  let S : Finset (Fin n) := {i,j}
  have hij : i ≠ j := by
    intro he
    have h := congrArg (fun k => cap k) he
    omega
  have hnot : i ∉ ({j} : Finset (Fin n)) := by simp [hij]
  have hS : S.card = Module.finrank K U := by
    change (insert i {j} : Finset (Fin n)).card = _
    rw [Finset.card_insert_of_notMem hnot,Finset.card_singleton,hdim]
  have hw : (∑ k ∈ S, cap k) = 3 := by
    change (∑ k ∈ insert i ({j} : Finset (Fin n)), cap k) = _
    rw [Finset.sum_insert hnot,Finset.sum_singleton,hi,hj]
  let cs := f06RemainingCaps cap S
  have hc : ∀ k ∈ cs, 1 ≤ k := by
    intro k hk
    change k ∈ List.ofFn _ at hk
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hk
    exact hcap _
  have ha := f06LinearAnnihilator_finrank_le_selectedCoordinates cap 3 U S hS honto
  rw [f06CoordinateAnnihilatorCount,hw,ite_eq_left le_rfl] at ha
  have h0 := (f06PowerCount_degreeThree_arbitrary cs hc).1
  exact ha.trans h0.le

/-- The polynomial plane matrix actually specializes to the annihilator
of every mixed plane in this stratum. -/
public theorem f06MixedPlaneAnnihilatorMatrix_covers (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ k, 1 ≤ cap k) (hdim : Module.finrank K U = 2)
    (hAnn : 0 < Module.finrank K (f06LinearAnnihilator cap 3 U))
    (i : Fin n) (hi : cap i = 2) (a : U) (ha : a.val i ≠ 0) :
    ∃ (j : Fin n) (z : F06MixedPlaneParameters cap i j → K),
      cap j = 1 ∧ Module.finrank K (f06LinearAnnihilator cap 3 U) = 1 ∧
      LinearMap.ker ((f06MixedPlaneAnnihilatorMatrix cap i j).map (MvPolynomial.eval z)).mulVecLin =
        f06LinearAnnihilator cap 3 U := by
  classical
  obtain ⟨j,b₀,b₁,hj,hb0j,_,hb1j,hb1i,hb0,hb1,hR,hspan⟩ :=
    f06MixedAnnihilatingPlane_frame cap U hcap hdim hAnn i hi a ha
  have hA := mixed_plane_annihilator_finrank_le_one cap U hcap hdim i j hi hj hR
  let z : F06MixedPlaneParameters cap i j → K :=
    Sum.elim (fun k => b₀.val k.val)
      (Sum.elim (fun k => b₁.val k.val) (fun k => b₁.val k.val))
  have h0 (k : Fin n) : f06MixedPlaneVector cap i j z 0 k = b₀.val k := by
    by_cases hkj : k = j
    · subst k
      simp [f06MixedPlaneVector,hb0j]
    · by_cases hq : k ∈ (f06SquareCoordinates cap).erase j
      · simp [f06MixedPlaneVector,hkj,hq,z]
      · have hn : k ∉ f06SquareCoordinates cap :=
          fun h => hq (Finset.mem_erase.mpr ⟨hkj,h⟩)
        simp [f06MixedPlaneVector,hkj,hq,hb0 k hn]
  have h1 (k : Fin n) : f06MixedPlaneVector cap i j z 1 k = b₁.val k := by
    by_cases hki : k = i
    · subst k
      simp [f06MixedPlaneVector,hb1i]
    · by_cases hq : k ∈ (f06SquareCoordinates cap).erase j
      · simp [f06MixedPlaneVector,hki,hq,z]
      · by_cases hc : k ∈ (f06CubicCoordinates cap).erase i
        · simp [f06MixedPlaneVector,hki,hq,hc,z]
        · by_cases hkj : k = j
          · rw [f06MixedPlaneVector,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
              ite_eq_right hki,dite_eq_right hq,dite_eq_right hc,hkj,hb1j]
          · have hn : k ∉ f06SquareCoordinates cap ∪ f06CubicCoordinates cap := by
              intro h
              rcases Finset.mem_union.mp h with hq'|hc'
              · exact hq (Finset.mem_erase.mpr ⟨hkj,hq'⟩)
              · exact hc (Finset.mem_erase.mpr ⟨hki,hc'⟩)
            simp [f06MixedPlaneVector,hki,hq,hc,hb1 k hn]
  refine ⟨j,z,hj,by omega,?_⟩
  rw [f06MixedPlaneAnnihilatorMatrix_eval]
  apply f06LinearAnnihilatorMatrix_ker_eq cap 3 U
  intro w
  constructor
  · intro hw
    let v : U := ⟨w,hw⟩
    refine ⟨![w j,w i],?_⟩
    funext k
    have h := congrArg (fun b : U => b.val k) (hspan v)
    change w k = w j*b₀.val k+w i*b₁.val k at h
    simpa only [Fin.sum_univ_two,h0,h1,Matrix.cons_val_zero,Matrix.cons_val_one] using h
  · rintro ⟨t,ht⟩
    let v : U := t 0 • b₀+t 1 • b₁
    have he : w = v.val := by
      funext k
      change w k = t 0*b₀.val k+t 1*b₁.val k
      simpa only [Fin.sum_univ_two,h0,h1] using congrFun ht k
    rw [he]
    exact v.property

/-- Complete degree-three projective cover for row 5 of the B4 table,
with exactly the claimed number of free parameters. -/
public theorem f06B4MixedPlaneProjective_covers (cap : F06Exponent n) (h : Nat)
    (U : Submodule K (Fin n → K)) (hcap : ∀ k, 1 ≤ cap k) (hdim : Module.finrank K U = 2)
    (i : Fin n) (hi : cap i = 2) (a : U) (ha : a.val i ≠ 0)
    (e : Fin h ≃ F06LayerIndex cap 3) (v : f06LinearAnnihilator cap 3 U) (hv : v ≠ 0) :
    ∃ (j : Fin n) (F : Finset (Fin h)) (p : F)
      (r : (Fᶜ : Finset (Fin h)) ↪ Fin 2 × F06LayerIndex cap 4)
      (c : K) (y : F06ProjectiveParameters (F06MixedPlaneParameters cap i j) p → K),
      cap j = 1 ∧ c ≠ 0 ∧
      Fintype.card (F06ProjectiveParameters (F06MixedPlaneParameters cap i j) p) =
        2*(f06SquareCoordinates cap).card+(f06CubicCoordinates cap).card-3 ∧
      let P := f06ProjectiveKernelFormula
        ((f06MixedPlaneAnnihilatorMatrix cap i j).submatrix id e) F p r
      MvPolynomial.eval y P.1 ≠ 0 ∧
        (fun k => c*v.val (e k)) = fun k => MvPolynomial.eval y (P.2 k)/MvPolynomial.eval y P.1 := by
  have hAnn : 0 < Module.finrank K (f06LinearAnnihilator cap 3 U) := by
    by_contra! hbad
    have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hbad)
    apply hv
    apply Subtype.ext
    have he : ∀ w : F06LayerIndex cap 3 → K,
        w ∈ f06LinearAnnihilator cap 3 U ↔ w ∈ (⊥ : Submodule K (F06LayerIndex cap 3 → K)) :=
      SetLike.ext_iff.mp hbot
    have hb := (he v.val).mp v.property
    rwa [Submodule.mem_bot] at hb
  obtain ⟨j,z,hj,hA,hker⟩ := f06MixedPlaneAnnihilatorMatrix_covers
    cap U hcap hdim hAnn i hi a ha
  obtain ⟨F,p,r,c,y,hc,hcount,hden,hcoords⟩ :=
    f06ProjectiveAnnihilatorFromMatrix_covers cap 3 h U e
      (f06MixedPlaneAnnihilatorMatrix cap i j) z hker v hv
  refine ⟨j,F,p,r,c,y,hj,hc,?_,hden,hcoords⟩
  rw [hcount,hA,f06MixedPlaneParameterCount cap i j hi hj]
  rfl

end PublicationFormalization.H1053
