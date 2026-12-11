module

public import PublicationFormalization.H1053.F05SquarefreeB7Envelope
public import PublicationFormalization.H1053.F03SoclePairing
public import PublicationFormalization.H1053.F05StandardMonomials

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix

/-- Squarefree monomials in the exact same exponent coordinates as the
truncated multiplication matrix. -/
@[expose] public noncomputable def f05SquarefreeCap (n : Nat) : F06Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

@[simp] public theorem f05SquarefreeCap_apply (n : Nat) (i : Fin n) :
    f05SquarefreeCap n i = 1 := rfl

@[simp] public theorem f05SquarefreeCap_weight (n : Nat) :
    f06Weight (f05SquarefreeCap n) = n := by simp [f06Weight]

private noncomputable def indicatorExponent {n : Nat} (S : Finset (Fin n)) : F06Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ S then 1 else 0)

@[simp] private theorem indicatorExponent_apply {n : Nat} (S : Finset (Fin n)) (i : Fin n) :
    indicatorExponent S i = if i ∈ S then 1 else 0 := rfl

@[simp] private theorem indicatorExponent_support {n : Nat} (S : Finset (Fin n)) :
    (indicatorExponent S).support = S := by
  ext i
  by_cases h : i ∈ S <;> simp [Finsupp.mem_support_iff, h]

private theorem indicatorExponent_le {n : Nat} (S : Finset (Fin n)) :
    indicatorExponent S ≤ f05SquarefreeCap n := by
  intro i
  by_cases h : i ∈ S <;> simp [h]

@[simp] private theorem indicatorExponent_weight {n : Nat} (S : Finset (Fin n)) :
    f06Weight (indicatorExponent S) = S.card := by
  simp [f06Weight]

private theorem indicatorExponent_support_eq {n : Nat} (e : F06Exponent n)
    (he : e ≤ f05SquarefreeCap n) : indicatorExponent e.support = e := by
  ext i
  have hi : e i ≤ 1 := (he i).trans_eq (f05SquarefreeCap_apply n i)
  by_cases h : e i = 0
  · simp [h, Finsupp.mem_support_iff]
  · have h' : e i = 1 := by omega
    simp [h', Finsupp.mem_support_iff]

/-- Exact identification of bounded monomial coordinates and the
finite layer used in the squarefree spectral estimate. -/
public noncomputable def f05SquarefreeLayerEquiv (n d : Nat) :
    F06LayerIndex (f05SquarefreeCap n) d ≃ ↥(f05SquarefreeLayer n d) where
  toFun e := ⟨e.val.support, by
    obtain ⟨he, hw⟩ := (f06MemSupport _ _ _).mp e.property
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← indicatorExponent_weight, indicatorExponent_support_eq _ he, hw]⟩
  invFun S := ⟨indicatorExponent S.val, (f06MemSupport _ _ _).mpr
    ⟨indicatorExponent_le _, (indicatorExponent_weight _).trans (Finset.mem_powersetCard.mp S.property).2⟩⟩
  left_inv e := Subtype.ext (indicatorExponent_support_eq _ ((f06MemSupport _ _ _).mp e.property).1)
  right_inv S := Subtype.ext (indicatorExponent_support S.val)

/-- Coordinates of the squarefree monomial represented by a subset. -/
public theorem f05SquarefreeLayerEquiv_symm_apply (n d : Nat)
    (S : ↥(f05SquarefreeLayer n d)) (i : Fin n) :
    ((f05SquarefreeLayerEquiv n d).symm S).val i = if i ∈ S.val then 1 else 0 := by
  unfold f05SquarefreeLayerEquiv
  exact indicatorExponent_apply S.val i

private theorem indicatorExponent_complementUnion {n : Nat} {p q : Finset (Fin n)}
    (hpq : Disjoint p q) :
    indicatorExponent p + indicatorExponent (Finset.univ \ (p ∪ q)) =
      f05SquarefreeCap n - indicatorExponent q := by
  ext i
  have hn (hp : i ∈ p) (hq : i ∈ q) : False := (Finset.disjoint_left.mp hpq hp hq)
  by_cases hp : i ∈ p <;> by_cases hq : i ∈ q
  · exact False.elim (hn hp hq)
  all_goals simp [Finsupp.tsub_apply, hp, hq]

private theorem squarefreeLayer_card (n d : Nat) : (f05SquarefreeLayer n d).card = n.choose d := by
  simp [f05SquarefreeLayer]

private theorem squarefreeIndex_card (n d : Nat) :
    Fintype.card (F06LayerIndex (f05SquarefreeCap n) d) = n.choose d := by
  rw [Fintype.card_congr (f05SquarefreeLayerEquiv n d), Fintype.card_coe, squarefreeLayer_card]

section KernelPivots

variable {n : Nat} {L : Type*} [Field L]

private abbrev squarefreeIndexOrder (o : MonomialOrder (Fin n)) (d : Nat) :
    LinearOrder (F06LayerIndex (f05SquarefreeCap n) d) :=
  LinearOrder.lift' (fun t => o.toSyn t.val) (o.toSyn.injective.comp Subtype.val_injective)

private noncomputable def squarefreeIndexEmbedding (d : Nat) :
    F06LayerIndex (f05SquarefreeCap n) d ↪ Finset (Fin n) :=
  (f05SquarefreeLayerEquiv n d).toEmbedding.trans (Function.Embedding.subtype _)

private noncomputable def squarefreeKernelPivots (o : MonomialOrder (Fin n)) (d b : Nat)
    (P : MvPolynomial (Fin n) L) : Finset (Finset (Fin n)) :=
  let _ : LinearOrder (F06LayerIndex (f05SquarefreeCap n) d) := squarefreeIndexOrder o d
  (f06LinearPivotSet
    (LinearMap.ker (f06LayerProductMatrix (f05SquarefreeCap n) d (d+b) P).mulVecLin)).map
      (squarefreeIndexEmbedding d)

private theorem squarefreeKernelPivots_subset (o : MonomialOrder (Fin n)) (d b : Nat)
    (P : MvPolynomial (Fin n) L) :
    squarefreeKernelPivots o d b P ⊆ f05SquarefreeLayer n d := by
  intro S hS
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hS
  exact ((f05SquarefreeLayerEquiv n d) p).property

private theorem squarefreeKernelPivots_card (o : MonomialOrder (Fin n)) (d b : Nat)
    (P : MvPolynomial (Fin n) L) :
    (squarefreeKernelPivots o d b P).card +
      (f06LayerProductMatrix (f05SquarefreeCap n) d (d+b) P).rank = n.choose d := by
  let cap := f05SquarefreeCap n
  let _ : LinearOrder (F06LayerIndex cap d) := squarefreeIndexOrder o d
  let A := f06LayerProductMatrix cap d (d+b) P
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, squarefreeIndex_card] at h
  unfold squarefreeKernelPivots
  rw [Finset.card_map, f06LinearPivotSet_card, add_comm]
  exact h

private theorem squarefreeKernelPivots_witness (o : MonomialOrder (Fin n)) (d b : Nat)
    (P : MvPolynomial (Fin n) L) {S : Finset (Fin n)} (hS : S ∈ squarefreeKernelPivots o d b P) :
    ∃ u : F06LayerIndex (f05SquarefreeCap n) d → L,
      (f06LayerProductMatrix (f05SquarefreeCap n) d (d+b) P).mulVec u = 0 ∧
      f06LayerRepresentative (f05SquarefreeCap n) d u ≠ 0 ∧
      o.degree (f06LayerRepresentative (f05SquarefreeCap n) d u) = indicatorExponent S := by
  let cap := f05SquarefreeCap n
  let _ : LinearOrder (F06LayerIndex cap d) := squarefreeIndexOrder o d
  let A := f06LayerProductMatrix cap d (d+b) P
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hS
  obtain ⟨u, hu, hmax⟩ := (f06MemLinearPivotSet (LinearMap.ker A.mulVecLin) p).mp hp
  refine ⟨u.val, LinearMap.mem_ker.mp u.property, f05Rep_ne_zero cap d u.val ?_, ?_⟩
  · exact fun h => hu (congrFun h p)
  · rw [f05LayerRepresentative_degree_of_pivot cap o d u.val p hu hmax]
    exact (indicatorExponent_support_eq p.val ((f06MemSupport _ _ _).mp p.property).1).symm

end KernelPivots

/-- The two actual multiplication kernels give the cardinalities and
codimension for squarefree incidence, before any numerical envelope is
chosen. This holds for any pair of degrees within the socle. -/
public theorem f05SquarefreeRankPoint_kernelData {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero K] {n a b : Nat} (hab : a+b ≤ n) (o : MonomialOrder (Fin n))
    (w : F06LayerIndex (f05SquarefreeCap n) b → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L] :
    let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
    ∃ U W : Finset (Finset (Fin n)),
      U ⊆ f05SquarefreeLayer n a ∧ W ⊆ f05SquarefreeLayer n (n-(a+b)) ∧
      U.card+r = n.choose a ∧ W.card = r ∧
      (Algebra.trdeg K L).toNat+(f05SquarefreeBoundaryHit b U W).card ≤ n.choose b := by
  classical
  dsimp only
  let cap := f05SquarefreeCap n
  let c := n-(a+b)
  let P := f06LayerRepresentative cap b w
  let r := (f06LayerProductMatrix cap a (a+b) P).rank
  have hcap : a+b+c = f06Weight cap := by simp [cap,c]; omega
  have hcap' : a+(c+b) = f06Weight cap := by omega
  let U := squarefreeKernelPivots o a b P
  let V := squarefreeKernelPivots o c b P
  let W := f05SquarefreeLayer n c \ V
  have hU : U ⊆ f05SquarefreeLayer n a := squarefreeKernelPivots_subset o a b P
  have hV : V ⊆ f05SquarefreeLayer n c := squarefreeKernelPivots_subset o c b P
  have hW : W ⊆ f05SquarefreeLayer n c := Finset.sdiff_subset
  have hUcount : U.card+r = n.choose a := squarefreeKernelPivots_card o a b P
  have hVr : (f06LayerProductMatrix cap c (c+b) P).rank = r := by
    have h := congrArg Matrix.rank (f06LayerProductMatrix_dual cap a (a+b) (c+b) c hcap' hcap P)
    rw [Matrix.rank_submatrix, Matrix.rank_transpose] at h
    exact h
  have hWcard : W.card = r := by
    have h := squarefreeKernelPivots_card o c b P
    change V.card + _ = _ at h
    rw [hVr] at h
    dsimp only [W]
    rw [Finset.card_sdiff_of_subset hV, squarefreeLayer_card]
    omega
  let J := f05SquarefreeBoundaryHit b U W
  have hJ : J ⊆ f05SquarefreeLayer n b := Finset.filter_subset _ _
  let E := f05SquarefreeLayerEquiv n b
  let hit := (Finset.univ : Finset (F06LayerIndex cap b)).filter (fun q => (E q).val ∈ J)
  have hJcard : hit.card = J.card := by
    apply Finset.card_bij (fun q _ => (E q).val)
    · exact fun q hq => (Finset.mem_filter.mp hq).2
    · exact fun _ _ _ _ h => E.injective (Subtype.ext h)
    · intro q hq
      let q' := E.symm ⟨q, hJ hq⟩
      refine ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa only [q', E.apply_symm_apply] using hq
      · simp only [q', E.apply_symm_apply]
  have hcodim := f03CappedRankPoint_trdeg_add_le (K := K) cap o a b c hcap w hit (by
    intro q hq
    have hq' : (E q).val ∈ J := (Finset.mem_filter.mp hq).2
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hq').2
    obtain ⟨hpU, hpq, hpW⟩ := Finset.mem_filter.mp hp
    let s := Finset.univ \ (p ∪ (E q).val)
    have hs : s ∈ f05SquarefreeLayer n c := by
      have hpc := (Finset.mem_powersetCard.mp (hU hpU)).2
      have hqc := (Finset.mem_powersetCard.mp ((E q).property)).2
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.subset_univ _, ?_⟩
      dsimp only [s]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hpq, hpc, hqc]
    have hsV : s ∈ V := by
      by_contra hs'
      exact hpW (Finset.mem_sdiff.mpr ⟨hs,hs'⟩)
    obtain ⟨u,hu,hu',du⟩ := squarefreeKernelPivots_witness o a b P hpU
    obtain ⟨v,hv,hv',dv⟩ := squarefreeKernelPivots_witness o c b P hsV
    refine ⟨u,v,hu, ?_,hu',hv', ?_⟩
    · change (f06LayerProductMatrix cap c (b+c) P).mulVec v = 0
      rw [Nat.add_comm b c]
      exact hv
    · rw [du, dv, f06SocleComplement_val]
      change indicatorExponent p + indicatorExponent (Finset.univ \ (p ∪ (E q).val)) =
        cap - q.val
      rw [indicatorExponent_complementUnion hpq]
      congr 1
      exact indicatorExponent_support_eq q.val ((f06MemSupport _ _ _).mp q.property).1)
  rw [hJcard, squarefreeIndex_card] at hcodim
  exact ⟨U,W,hU,hW,hUcount,hWcard,hcodim⟩

/-- The initial spectral envelope of §705 for an actual coefficient
point, in either orientation on the two squarefree boundary bases. -/
public theorem f05SquarefreeB9RankPointEnvelope {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero K] {n a b : Nat} (hn : n = 19 ∨ n = 20)
    (hab : (a = 2 ∧ b = 7) ∨ (a = 7 ∧ b = 2)) (o : MonomialOrder (Fin n))
    (w : F06LayerIndex (f05SquarefreeCap n) b → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L]
    (hr : (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank < n.choose a) :
    let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
    let ρ := ((n.choose a - r : Nat) : ℝ) / n.choose a
    let β := (r : ℝ) / n.choose 9
    (Algebra.trdeg K L).toNat ≤ ⌊(n.choose b : ℝ) *
      (1 - (max 0 (ρ-β))^2 / (ρ^2 + (1/9 : ℝ) * ρ * (1-ρ)))⌋₊ := by
  dsimp only
  let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
    (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
  have hsum : a+b=9 := by omega
  obtain ⟨U,W,hU,hW,hcount,hWcard,hcodim⟩ :=
    f05SquarefreeRankPoint_kernelData (K := K) (a := a) (show a+b ≤ n by omega) o w
  rw [hsum] at hW
  have hUcard : U.card = n.choose a-r := by change U.card+r = _ at hcount; omega
  have hUne : U.Nonempty := Finset.card_pos.mp (by rw [hUcard]; exact Nat.sub_pos_of_lt hr)
  let J := f05SquarefreeBoundaryHit b U W
  have hγ : 1 - (8/9 : ℝ) = 1/9 := by norm_num
  have hE := f03EnvelopeFloor J (n.choose b) (Algebra.trdeg K L).toNat
    (Nat.choose_pos (by omega)) hcodim (((n.choose a - r : Nat) : ℝ) / n.choose a)
    ((r : ℝ) / n.choose 9) (8/9) (by
      rw [hγ]
      have hsup := f05SquarefreeB9BoundarySupport hn hab U W hU hUne hW
      simpa only [hUcard, hWcard, squarefreeLayer_card, J] using hsup)
  simpa only [hγ] using hE

#print axioms f05SquarefreeRankPoint_kernelData
#print axioms f05SquarefreeB9RankPointEnvelope

/-- On the two squarefree boundaries the initial spectral estimate
already meets the final normalized bound. There is no reliance on
saved envelope numbers or on an unverified sector initialization. -/
public theorem f05SquarefreeB9RankPoint_normalized_le {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero K] {n : Nat} (hn : n = 19 ∨ n = 20)
    (o : MonomialOrder (Fin n)) (w : F06LayerIndex (f05SquarefreeCap n) 7 → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L] :
    n.choose 2 * (Algebra.trdeg K L).toNat ≤
      n.choose 7 * (f06LayerProductMatrix (f05SquarefreeCap n) 2 9
        (f06LayerRepresentative (f05SquarefreeCap n) 7 w)).rank := by
  let cap := f05SquarefreeCap n
  let M := n.choose 2
  let H := n.choose 7
  let T := n.choose 9
  let r := (f06LayerProductMatrix cap 2 9 (f06LayerRepresentative cap 7 w)).rank
  let d := (Algebra.trdeg K L).toNat
  change M*d ≤ H*r
  have hr : r ≤ M := by
    have h := Matrix.rank_le_card_width (f06LayerProductMatrix cap 2 9 (f06LayerRepresentative cap 7 w))
    rw [squarefreeIndex_card] at h
    exact h
  by_cases hsmall : r < M
  · let ρ : ℝ := ((M-r : Nat) : ℝ)/M
    let ν : ℝ := 1/(T : ℝ)
    have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hT : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hρ0 : 0 < ρ := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hsmall)) hM
    have hρ1 : ρ ≤ 1 := (div_le_one hM).mpr (Nat.cast_le.mpr (Nat.sub_le ..))
    have hρeq : ρ = 1 - (r : ℝ)/M := by
      dsimp only [ρ]
      rw [Nat.cast_sub hr, sub_div, div_self hM.ne']
    have hβ : ν * (M : ℝ) * (1-ρ) = (r : ℝ)/T := by
      rw [hρeq]
      dsimp only [ν]
      field_simp
      ring
    have hthreshold : 2 * ν * (M : ℝ) / (1-(1/9 : ℝ)) ≤ ρ := by
      have hlo : (1 : ℝ)/M ≤ ρ :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_pos_of_lt hsmall) hM.le
      apply le_trans _ hlo
      rcases hn with rfl | rfl
      · have hm : Nat.choose 19 2 = 171 := by decide
        have ht : Nat.choose 19 9 = 92378 := by decide
        norm_num [ν,M,T,hm,ht]
      · have hm : Nat.choose 20 2 = 190 := by decide
        have ht : Nat.choose 20 9 = 167960 := by decide
        norm_num [ν,M,T,hm,ht]
    have hprob := f03HybridMomentAtThreshold ρ ν M (1/9) hρ0 hρ1
      (by norm_num) (by norm_num) hthreshold
    rw [hβ] at hprob
    have he := f05SquarefreeB9RankPointEnvelope (K := K) hn
      (show (2 = 2 ∧ 7 = 7) ∨ (2 = 7 ∧ 7 = 2) from Or.inl ⟨rfl,rfl⟩) o w hsmall
    change d ≤ ⌊(H : ℝ) *
      (1 - (max 0 (ρ-(r : ℝ)/T))^2 / (ρ^2 + (1/9 : ℝ)*ρ*(1-ρ)))⌋₊ at he
    have hh : (H : ℝ) *
      (1 - (max 0 (ρ-(r : ℝ)/T))^2 / (ρ^2 + (1/9 : ℝ)*ρ*(1-ρ))) ≤
        (H : ℝ) * ((r : ℝ)/M) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg H)
      linarith only [hprob,hρeq]
    have hd := he.trans (Nat.floor_mono hh)
    have hd' : (d : ℝ) ≤ (H : ℝ)*((r : ℝ)/M) :=
      (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
    have hh' := (le_div_iff₀ hM).mp (by simpa only [mul_div_assoc] using hd' :
      (d : ℝ) ≤ (H : ℝ)*(r : ℝ)/M)
    exact_mod_cast (by simpa only [mul_comm (d : ℝ) (M : ℝ)] using hh' :
      (M : ℝ)*(d : ℝ) ≤ (H : ℝ)*(r : ℝ))
  · have hEq : r = M := le_antisymm hr (Nat.le_of_not_gt hsmall)
    have hd := f03CoordinateDerivations_finrank_ge (K := K) w
    have hcard : d ≤ H := by
      apply hd.trans
      change _ ≤ n.choose 7
      rw [← squarefreeIndex_card n 7, ← Module.finrank_fintype_fun_eq_card (R := L)]
      exact Submodule.finrank_le _
    rw [hEq, Nat.mul_comm H M]
    exact Nat.mul_le_mul_left M hcard

#print axioms f05SquarefreeB9RankPoint_normalized_le

end PublicationFormalization.H1053
