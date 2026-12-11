module

public import PublicationFormalization.H1053.F05QuarticWindows
public import PublicationFormalization.H1053.F05B5FiniteCubicMaxRank
public import PublicationFormalization.H1053.F05B5LargeArithmetic

namespace PublicationFormalization.H1053

/-- Pair charts on the actual quadratic kernel, split by its support.
Square-only kernels have fewer parameters; a genuinely mixed kernel
keeps a nonzero cubic-touching pivot when taking a projective fiber. -/
public theorem f05QuarticCover_of_split_bounds {K : Type*} [Field K] [Infinite K]
    (q c m l p : Nat) (hn : 5 ≤ q + c)
    (hw : f05B5Hilbert q c 4 ≤ m * f05B5Hilbert q c 2 + l * (q + c) + p)
    (hp : ∀ s, 1 ≤ s → s ≤ 4 → 0 < f05B5CoordinateMax q c 4 s →
      s * (q + c - s) + f05B5CoordinateMax q c 4 s ≤
        m * ((q + c - 4).choose 2 + c) + l * (q + c - s) + p)
    (hsq : ∀ k, 1 ≤ k → k ≤ f05B5Hilbert q c 2 - ((q + c - 4).choose 2 + c) →
      k ≤ q.choose 2 → q.choose 2 - k + (f05B5Hilbert q c 4 - f05QuarticCount (q + c - 2) c - 1) <
        m * (f05B5Hilbert q c 2 - k) + l * (q + c) + p)
    (hcu : ∀ k, 1 ≤ k → k ≤ f05B5Hilbert q c 2 - ((q + c - 4).choose 2 + c) →
      0 < c → f05B5Hilbert q c 2 - k + (f05B5Hilbert q c 4 - f05QuarticCount (q + c - 1) (c - 1) - 1) <
        m * (f05B5Hilbert q c 2 - k) + l * (q + c) + p) :
    let cs := List.replicate c 2 ++ List.replicate q 1
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    ∃ z : F05SocleCoefficientIndex cap 4 a → K,
      ∀ w : F06LayerIndex cap 4 → K, w ≠ 0 →
        (f05MixedSocleConstraints cap a 4 w).mulVec z ≠ 0 := by
  classical
  let cs := List.replicate c 2 ++ List.replicate q 1
  let n := cs.length
  let cap := exponentOfList n cs
  let a := f05QuadraticMixedDegrees m l p
  let H := f05B5Hilbert q c 4
  let M := f05B5Hilbert q c 2
  let R := (n - 4).choose 2 + c
  let L := F05SocleCoefficientIndex cap 4 a
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  have hlen : n = q + c := by simp [n,cs,Nat.add_comm]
  have hlist : List.ofFn (fun i => cap i) = cs := listOfExponent rfl
  have hcs1 : cs.count 1 = q := by simp [cs,List.count_append,List.count_replicate]
  have hcs2 : cs.count 2 = c := by simp [cs,List.count_append,List.count_replicate]
  have hc (i : Fin n) : 1 ≤ cap i ∧ cap i ≤ 2 := f06MixedCaps_bounds c q i
  have hmix (i : Fin n) : cap i = 1 ∨ cap i = 2 := by have hh := hc i; omega
  have hcard (u : Nat) (hu : u ≤ 4) : Fintype.card (F06LayerIndex cap u) = f05B5Hilbert q c u := by
    rw [f05LayerCard_ofFn, hlist, f05B5Hilbert_eq _ _ _ hu]
    exact f05PowerCount_perm List.perm_append_comm _
  let U (w : F06LayerIndex cap 4 → K) := LinearMap.ker (f06FixedWLinearMatrix cap 4 w).mulVecLin
  let s (w : F06LayerIndex cap 4 → K) := Module.finrank K (U w)
  let B := F06LayerIndex cap 2
  let Q (w : F06LayerIndex cap 4 → K) := f06LayerProductMatrix cap 2 6 (f06LayerRepresentative cap 4 w)
  let V (w : F06LayerIndex cap 4 → K) : Submodule K (B → K) := f05QuadraticKernelAt cap 4 w
  let k (w : F06LayerIndex cap 4 → K) := Module.finrank K (V w)
  let touched (w : F06LayerIndex cap 4 → K) := ∃ v : V w,
    ∃ i : B, v.val i ≠ 0 ∧ ∃ j ∈ i.val.support, cap j = 2
  have hrs (w : F06LayerIndex cap 4 → K) : (Q w).rank + k w = M := by
    exact (f05QuadraticKernelAt_rank_add cap 4 w).trans (hcard 2 (by decide))
  have hrmin (w : F06LayerIndex cap 4 → K) (hw' : w ≠ 0) : R ≤ (Q w).rank := by
    have hh := f05QuadraticRank_lower cap 4 (by omega) hc w hw'
    rwa [hlist,hcs2] at hh
  have targetRank (w : F06LayerIndex cap 4 → K) (hw' : w ≠ 0) :
      (f05MixedSocleConstraints cap a 4 w).rank = m * (Q w).rank + l * (n - s w) + p := by
    rw [f05QuadraticMixedConstraints_rank cap _ _ _ _ w hw',
      f05DegreeOne_rank_eq_linearKernel cap 4 w (fun i => (hc i).1)]
  have hkmax (w : F06LayerIndex cap 4 → K) (hw' : w ≠ 0) : k w ≤ M - R := by
    have h1 := hrs w
    have h2 := hrmin w hw'
    omega
  have hQrank (w : F06LayerIndex cap 4 → K) : (Q w).rank = M - k w := by
    have h := hrs w
    omega
  rw [← hlen] at hp hsq hcu hw
  change H ≤ m * M + l * n + p at hw
  obtain ⟨P,hP,_,hAvoidP⟩ := f05MixedSocleConstraints_avoidLinearStrata cap a 4
    (fun w => 0 < s w ∨ k w = 0) (by
    intro w hw' he
    let Z := f06LinearAnnihilator cap 4 (U w)
    let A := Module.finrank K Z
    have hmem : w ∈ Z := fun t => (f06FixedWLinearMatrix_mem_ker cap 4 w t.val).mp t.property
    have ha : 0 < A := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨w,hmem⟩,fun hz => hw' (congrArg Subtype.val hz)⟩
    change s w * (n - s w) + (A - 1) < _
    rw [targetRank w hw']
    by_cases hs : 0 < s w
    · have hb : s w ≤ 4 := by
        by_contra! hb
        exact (Nat.ne_of_gt ha) (f06LinearAnnihilator_zero_above_dimension cap 4 (U w) (fun i => (hc i).1) hb)
      have hA := f05B5LinearAnnihilator_upper cap 4 (by decide) hmix (U w)
      rw [hlist,hcs1,hcs2] at hA
      change A ≤ f05B5CoordinateMax q c 4 (s w) at hA
      have hsmall := hp (s w) hs hb (ha.trans_le hA)
      have hr := Nat.mul_le_mul_left m (hrmin w hw')
      change m * ((n - 4).choose 2 + c) ≤ m * (Q w).rank at hr
      omega
    · have hz : s w = 0 := by omega
      have hk := he.resolve_left hs
      have hM : (Q w).rank = M := by simpa [hk] using hrs w
      have hA := Submodule.finrank_le Z
      rw [Module.finrank_fintype_fun_eq_card, hcard 4 (by decide)] at hA
      change A ≤ H at hA
      rw [hz,hM,Nat.zero_mul,Nat.sub_zero,Nat.zero_add]
      omega)
  let S := F05SquareQuadraticIndex cap
  let _ : LinearOrder S := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  obtain ⟨D,hD,_,hAvoidD⟩ := f05MixedSocleConstraints_avoidPairedFibers cap a 4 2
    (Function.Embedding.subtype fun i : B => i.val ≤ f05SquareCap cap)
    (fun w => s w = 0 ∧ 0 < k w ∧ ¬ touched w) (by
    intro w hw' he
    let W := f05SquareKernelAt cap 4 w
    have hW : Module.finrank K W = k w := (f05SquareKernelAt_equiv cap 4 w (fun v =>
      f05SquareSupport_of_noCubic cap hmix v.val (fun h => he.2.2 ⟨v,h⟩))).finrank_eq
    obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hW ▸ he.2.1 : 0 < Module.finrank K W)
    obtain ⟨i,hi⟩ : ∃ i : S, v.val i ≠ 0 := by
      by_contra! hz
      exact hv (Subtype.ext (funext hz))
    let f : W →ₗ[K] K := (LinearMap.proj i).comp W.subtype
    have hf : f ≠ 0 := fun hz => hi (congrArg (fun z : W →ₗ[K] K => z v) hz)
    refine ⟨W, f, hf, fun v hv => ⟨f05SquareKernelAt_pairZero cap 4 w v.val v.property,?_⟩⟩
    have hv' : v.val ≠ 0 := fun hz => hv (by change v.val i = 0; rw [hz]; rfl)
    have hb := (f05QuadraticQuarticLayer_rankBounds cap (f05SquareQuadraticExtend cap v.val)
      (f05SquareQuadraticExtend_ne_zero cap v.val hv') (by omega) (fun i => (hc i).1)
      (fun i => (hc i).2) (f05MixedCaps_cubicFirst c q)).2 (f05SquareQuadraticExtend_noCubic cap v.val)
    rw [hlist,hcs2] at hb
    have hScard : Fintype.card S = q.choose 2 := by
      dsimp only [S]
      rw [f05SquareQuadratic_card,hlist,hcs1]
    have hsize := Submodule.finrank_le W
    rw [Module.finrank_fintype_fun_eq_card,hScard,hW] at hsize
    have hsmall := hsq (k w) he.2.1 (hkmax w hw') hsize
    rw [f05SquareQuadraticRep_eq,hScard,hW,hcard 4 (by decide),targetRank w hw', he.1,
      Nat.sub_zero,hQrank]
    exact (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.sub_le_sub_left hb _) 1) _).trans_lt hsmall)
  let _ : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  obtain ⟨C,hC,_,hAvoidC⟩ := f05MixedSocleConstraints_avoidPairedFibers cap a 4 2
    (Function.Embedding.refl B) (fun w => s w = 0 ∧ 0 < k w ∧ touched w) (by
    intro w hw' he
    obtain ⟨v,i,hi,j,hj,hj'⟩ := he.2.2
    let f : V w →ₗ[K] K := (LinearMap.proj i).comp (V w).subtype
    have hf : f ≠ 0 := fun hz => hi (congrArg (fun z : V w →ₗ[K] K => z v) hz)
    refine ⟨V w, f, hf, fun v hv => ⟨?_,?_⟩⟩
    · have hz := v.property
      change (Q w).mulVec v.val = 0 at hz
      change (f06LayerProductMatrix cap 4 6 (f06LayerRepresentative cap 2 v.val)).mulVec w = 0
      funext j
      rw [f06LayerProductMatrix_mulVec, mul_comm, ← f06LayerProductMatrix_mulVec, hz]
    · have hv' : v.val ≠ 0 := fun hz => hv (by change v.val i = 0; rw [hz]; rfl)
      have hb := (f05QuadraticQuarticLayer_rankBounds cap v.val hv' (by omega)
        (fun i => (hc i).1) (fun i => (hc i).2) (f05MixedCaps_cubicFirst c q)).1 ⟨i,hv,j,hj,hj'⟩
      rw [hlist,hcs2] at hb
      have hcpos : 0 < c := by
        rw [← hcs2,List.count_pos_iff,← hlist]
        exact List.mem_ofFn.mpr ⟨j,hj'⟩
      let T := (f06LayerProductMatrix cap 4 6 (f06LayerRepresentative cap 2 v.val)).rank
      have hq' := hcu (k w) he.2.1 (hkmax w hw') hcpos
      change Fintype.card B - k w + (Fintype.card (F06LayerIndex cap 4) - T - 1) < _
      rw [hcard 2 (by decide), hcard 4 (by decide), targetRank w hw', he.1, Nat.sub_zero, hQrank]
      exact (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.sub_le_sub_left hb _) 1) _).trans_lt hq')
  have hex : ∃ z, MvPolynomial.eval z (P * D * C) ≠ 0 := by
    by_contra! hz
    apply mul_ne_zero (mul_ne_zero hP hD) hC
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    exact hz z
  obtain ⟨z,hz⟩ := hex
  simp only [map_mul,mul_ne_zero_iff] at hz
  refine ⟨z ∘ e.symm, fun w hw' => ?_⟩
  by_cases he : 0 < s w ∨ k w = 0
  · exact hAvoidP z hz.1.1 w hw' he
  · by_cases ht : touched w
    · exact hAvoidC z hz.2 w hw' ⟨by omega,by omega,ht⟩
    · exact hAvoidD z hz.1.2 w hw' ⟨by omega,by omega,ht⟩

/-- The shared coarse bounds used in the middle and unbounded ranges. -/
public theorem f05QuarticCover_of_bounds {K : Type*} [Field K] [Infinite K]
    (q c m l p : Nat) (hn : 5 ≤ q + c)
    (hw : f05B5Hilbert q c 4 ≤ m * f05B5Hilbert q c 2 + l * (q + c) + p)
    (hp : ∀ s, 1 ≤ s → s ≤ 4 →
      s * (q + c - s) + f05B5CoordinateMax q c 4 s ≤
        m * ((q + c - 4).choose 2 + c) + l * (q + c - s) + p)
    (hq : ∀ k, 1 ≤ k → k ≤ f05B5Hilbert q c 2 - ((q + c - 4).choose 2 + c) →
      f05B5Hilbert q c 2 - k + (f05B5Hilbert q c 4 - f05QuarticCount (q + c - 2) c - 1) <
        m * (f05B5Hilbert q c 2 - k) + l * (q + c) + p) :
    let cs := List.replicate c 2 ++ List.replicate q 1
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    ∃ z : F05SocleCoefficientIndex cap 4 a → K,
      ∀ w : F06LayerIndex cap 4 → K, w ≠ 0 →
        (f05MixedSocleConstraints cap a 4 w).mulVec z ≠ 0 := by
  apply f05QuarticCover_of_split_bounds q c m l p hn hw (fun s hs hs4 _ => hp s hs hs4)
  · intro k hk hR _
    have hM : q.choose 2 ≤ f05B5Hilbert q c 2 := by
      rw [(f05B5Hilbert_through_cubic q c).2.2.1]
      exact (Nat.choose_le_choose 2 (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
    exact (Nat.add_le_add_right (Nat.sub_le_sub_right hM _) _).trans_lt (hq k hk hR)
  · intro k hk hR hc
    have hS := f05QuarticCount_remove_two_le_remove_cube (q + c) c (by omega) hc
    exact (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.sub_le_sub_left hS _) 1) _).trans_lt (hq k hk hR)

end PublicationFormalization.H1053
