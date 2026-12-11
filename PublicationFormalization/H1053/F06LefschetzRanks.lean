module

public import PublicationFormalization.H1053.F06LefschetzOperators

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- Genuine multiplication columns in retained monomial coordinates. -/
@[expose] public noncomputable def f06LayerProductMatrix (cap : F06Exponent n) (a b : Nat)
    (P : MvPolynomial (Fin n) K) : Matrix (F06LayerIndex cap b) (F06LayerIndex cap a) K :=
  fun t e => (P * MvPolynomial.monomial e.val 1).coeff t.val

public theorem f06LayerProductMatrix_mulVec (cap : F06Exponent n) (a b : Nat)
    (P : MvPolynomial (Fin n) K) (v : F06LayerIndex cap a → K) (t : F06LayerIndex cap b) :
    (f06LayerProductMatrix cap a b P).mulVec v t = (P * f06LayerRepresentative cap a v).coeff t.val := by
  classical
  change (∑ e, (P * MvPolynomial.monomial e.val 1).coeff t.val * v e) =
    (P * ∑ e : F06LayerIndex cap a, MvPolynomial.monomial e.val (v e)).coeff t.val
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_comm P, mul_comm P, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  by_cases h : e.val ≤ t.val
  · simp [h, mul_comm]
  · simp [h]

/-- Socle duality in exact matrix entries: complements reverse divisibility
and preserve the exponent of the multiplier. -/
public theorem f06LayerProductMatrix_dual (cap : F06Exponent n) (a b a' b' : Nat)
    (ha : a + a' = f06Weight cap) (hb : b + b' = f06Weight cap) (P : MvPolynomial (Fin n) K) :
    (f06LayerProductMatrix cap b' a' P).submatrix (f06SocleComplement cap a a' ha)
      (f06SocleComplement cap b b' hb) = (f06LayerProductMatrix cap a b P)ᵀ := by
  classical
  ext e t
  change (P * MvPolynomial.monomial (f06SocleComplement cap b b' hb t).val 1).coeff
      (f06SocleComplement cap a a' ha e).val = (P * MvPolynomial.monomial e.val 1).coeff t.val
  rw [f06SocleComplement_val, f06SocleComplement_val, mul_comm P, mul_comm P,
    MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  have he := ((f06MemSupport cap e.val a).mp e.property).1
  have ht := ((f06MemSupport cap t.val b).mp t.property).1
  have hle : cap - t.val ≤ cap - e.val ↔ e.val ≤ t.val := by
    constructor <;> intro h i
    · have hl := h i
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply] at hl
      have h1 := he i
      have h2 := ht i
      omega
    · rw [Finsupp.tsub_apply, Finsupp.tsub_apply]
      exact Nat.sub_le_sub_left (h i) _
  have hd : cap - e.val - (cap - t.val) = t.val - e.val := by
    apply Finsupp.ext
    intro i
    simp only [Finsupp.tsub_apply]
    have h1 := he i
    have h2 := ht i
    omega
  simp only [hle, hd]

@[expose] public noncomputable def f06LefschetzForm (n : Nat) : MvPolynomial (Fin n) K :=
  ∑ i : Fin n, MvPolynomial.X i

public theorem f06LefschetzForm_homogeneous : (f06LefschetzForm (K := K) n).IsHomogeneous 1 := by
  change (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)).IsHomogeneous 1
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact MvPolynomial.isHomogeneous_X (R := K) i

/-- Strong Lefschetz injectivity below the middle sum-of-degrees bound
on the actual retained coefficient matrix. -/
public theorem f06LefschetzMatrix_injective [CharZero K] (cap : F06Exponent n) (a k : Nat)
    (h : 2 * a + k ≤ f06Weight cap) :
    Function.Injective (f06LayerProductMatrix cap a (a + k) (f06LefschetzForm (K := K) n ^ k)).mulVec := by
  classical
  let M := f06LayerProductMatrix cap a (a + k) (f06LefschetzForm (K := K) n ^ k)
  change Function.Injective M.mulVecLin
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro v hv
  let P := f06LayerRepresentative cap a v
  let w (e : F06BoxIndex cap) : K := P.coeff (f06BoxExponent e)
  have hP := f06LayerRepresentative_homogeneous cap a v
  have hw : F06BoxHomogeneous a w := by
    intro e he
    apply hP.coeff_eq_zero
    rw [Finsupp.degree_eq_sum, ← f06Weight, f06BoxExponent_weight]
    exact he
  let π := Ideal.Quotient.mk (f06CapIdeal (R := K) cap)
  have hπ : π (f06BoxRepresentative cap w) = π P := by
    apply Ideal.Quotient.eq.mpr
    apply (f06MemCapIdealIff cap _).mpr
    intro t ht
    let e : F06BoxIndex cap := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
    have he : f06BoxExponent e = t := Finsupp.ext (fun i => f06BoxExponent_apply e i)
    rw [← he, MvPolynomial.coeff_sub, f06BoxRepresentative_coeff]
    exact sub_self _
  have hprod : (f06LefschetzForm (K := K) n ^ k * P).IsHomogeneous (a + k) := by
    simpa only [one_mul, Nat.mul_one, Nat.add_comm] using (f06LefschetzForm_homogeneous (n := n) (K := K)).pow k |>.mul hP
  have hz : π (f06LefschetzForm (K := K) n ^ k * P) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (f06MemCapIdealIff cap _).mpr
    intro t ht
    by_cases ht' : t.degree = a + k
    · have hh : f06Weight t = a + k := by rwa [Finsupp.degree_eq_sum] at ht'
      let j : F06LayerIndex cap (a + k) := ⟨t, (f06MemSupport cap t _).mpr ⟨ht, hh⟩⟩
      exact (f06LayerProductMatrix_mulVec cap a (a + k) _ v j).symm.trans
        (congrFun (LinearMap.mem_ker.mp hv) j)
    · exact hprod.coeff_eq_zero ht'
  have hzero : π (f06LefschetzForm (K := K) n) ^ k * π (f06BoxRepresentative cap w) = 0 := by
    rw [hπ, ← map_pow, ← map_mul]
    exact hz
  have hwzero : w = 0 := f06Lefschetz_pow_eq_zero_lowSide cap a k hw h hzero
  rw [Submodule.mem_bot]
  funext t
  have hbound := ((f06MemSupport cap t.val a).mp t.property).1
  let e : F06BoxIndex cap := fun i => ⟨t.val i, Nat.lt_succ_of_le (hbound i)⟩
  have he : f06BoxExponent e = t.val := Finsupp.ext (fun i => f06BoxExponent_apply e i)
  have hh := congrFun hwzero e
  change P.coeff (f06BoxExponent e) = 0 at hh
  rw [he, f06LayerRepresentative_coeff] at hh
  exact hh

private theorem rank_of_injective {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β K)
    (hi : Function.Injective M.mulVec) : M.rank = Fintype.card β := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (f := M.mulVecLin) hi,
    Module.finrank_fintype_fun_eq_card]

/-- Strong Lefschetz surjectivity on the opposite side of the midpoint.
The dual matrix is the very same multiplication by the same power, in
complementary degrees, and hence is injective by the low-side result. -/
public theorem f06LefschetzMatrix_surjective [CharZero K] (cap : F06Exponent n) (a k : Nat)
    (h : f06Weight cap ≤ 2 * a + k) (ht : a + k ≤ f06Weight cap) :
    Function.Surjective (f06LayerProductMatrix cap a (a + k) (f06LefschetzForm (K := K) n ^ k)).mulVec := by
  let N := f06Weight cap
  let c := N - a
  let d := N - (a + k)
  let P := f06LefschetzForm (K := K) n ^ k
  let M := f06LayerProductMatrix cap a (a + k) P
  let B := f06LayerProductMatrix cap d c P
  have hc : a + c = N := by dsimp [c, N]; omega
  have hd : a + k + d = N := by dsimp [d, N]; omega
  have hs : d + k = c := by dsimp [d, c, N]; omega
  have hl : 2 * d + k ≤ N := by dsimp [d, N]; omega
  have hI : Function.Injective B.mulVec := by
    let W (i : Nat) := Function.Injective (f06LayerProductMatrix cap d i P).mulVec
    exact (congrArg W hs).mp (f06LefschetzMatrix_injective cap d k hl)
  let E := f06SocleComplement cap a c hc
  let F := f06SocleComplement cap (a + k) d hd
  have hB : B.submatrix E F = Mᵀ := f06LayerProductMatrix_dual cap a (a + k) c d hc hd P
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  calc
    M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
    _ = B.rank := by rw [← hB, Matrix.rank_submatrix]
    _ = Fintype.card (F06LayerIndex cap d) := rank_of_injective B hI
    _ = Fintype.card (F06LayerIndex cap (a + k)) := Fintype.card_congr F.symm

/-- This proves the full characteristic-zero maximal-rank assertion for
both regimes, including equality at the boundary. -/
public theorem f06LefschetzMatrix_rank [CharZero K] (cap : F06Exponent n) (a k : Nat)
    (h : a + k ≤ f06Weight cap) :
    (f06LayerProductMatrix cap a (a + k) (f06LefschetzForm (K := K) n ^ k)).rank =
      min (Fintype.card (F06LayerIndex cap a)) (Fintype.card (F06LayerIndex cap (a + k))) := by
  let M := f06LayerProductMatrix cap a (a + k) (f06LefschetzForm (K := K) n ^ k)
  change M.rank = _
  by_cases hl : 2 * a + k ≤ f06Weight cap
  · have hr := rank_of_injective M (f06LefschetzMatrix_injective cap a k hl)
    exact hr.trans (min_eq_left (hr ▸ M.rank_le_card_height)).symm
  · have hr : M.rank = Fintype.card (F06LayerIndex cap (a + k)) :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mp (f06LefschetzMatrix_surjective (K := K) cap a k (by omega) h)
    exact hr.trans (min_eq_right (hr ▸ M.rank_le_card_width)).symm

/-- One generator of excess index `B` already fills the layer when `2u ≤ B`.
The map is the power `L^(N-B)` from degree `B-u` to `N-u`, and the
Lefschetz surjectivity condition is exactly `N ≤ 2(B-u)+(N-B)`. -/
public theorem f06LowDualDegreeWitness [CharZero K] {ι : Type*} [Fintype ι]
    (caps : List Nat) (b : ι → Nat) (B : Nat) (hN : B ≤ caps.sum) (u : Nat) (hu : 2 * u ≤ B)
    (i0 : ι) (hb : b i0 = B) :
    let T := caps.sum - u
    ∃ g : ι → MvPolynomial (Fin caps.length) K,
      (∀ i, (g i).IsHomogeneous (caps.sum - b i)) ∧
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T g (fun i => caps.sum - b i)) =
        min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T) := by
  classical
  let cap := exponentOfList caps.length caps
  let N := caps.sum
  let T := N - u
  let a := B - u
  let k := N - B
  let degree (i : ι) := N - b i
  have hN' : B ≤ N := hN
  have hdeg : degree i0 = k := by simp [degree, k, hb]
  have ht : a + k = T := by dsimp [a, k, T]; omega
  have ha : T - degree i0 = a := by rw [hdeg, ← ht]; omega
  have hsum : f06Weight cap = N := f06Weight_capsList caps
  let Q := f06LefschetzForm (K := K) caps.length ^ k
  let g (i : ι) : MvPolynomial (Fin caps.length) K := if i = i0 then Q else 0
  have hg0 : g i0 = Q := by simp [g]
  have hg (i : ι) : (g i).IsHomogeneous (degree i) := by
    by_cases hi : i = i0
    · subst i
      rw [hg0, hdeg]
      simpa only [one_mul, Nat.mul_one] using (f06LefschetzForm_homogeneous (n := caps.length) (K := K)).pow k
    · rw [show g i = 0 from ite_eq_right hi]
      exact (MvPolynomial.homogeneousSubmodule (Fin caps.length) K (degree i)).zero_mem
  let M := f06LayerProductMatrix cap a T Q
  have hM : Function.Surjective M.mulVec := by
    let W (j : Nat) := Function.Surjective (f06LayerProductMatrix cap a j Q).mulVec
    have hmid : f06Weight cap ≤ 2 * a + k := by rw [hsum]; dsimp [a, k]; omega
    have htop : a + k ≤ f06Weight cap := by rw [ht, hsum]; exact Nat.sub_le _ _
    exact (congrArg W ht).mp (f06LefschetzMatrix_surjective (K := K) cap a k hmid htop)
  let R := f06LayerRelations cap T g degree
  have hle : Submodule.span K (Set.range M.col) ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj : j.val ∈ f06Support cap (T - degree i0) := by rw [ha]; exact j.property
    apply Submodule.subset_span
    refine ⟨i0, j.val, hj, ?_⟩
    funext t
    rw [f06LayerProjection_apply, hg0]
    exact congrArg (fun P : MvPolynomial (Fin caps.length) K => P.coeff t.val)
      (mul_comm Q (MvPolynomial.monomial j.val 1))
  have htop : R = ⊤ := by
    rw [← Matrix.range_mulVecLin] at hle
    have hsurj : Function.Surjective M.mulVecLin := hM
    rw [LinearMap.range_eq_top.mpr hsurj] at hle
    exact top_unique hle
  have hr : Module.finrank K R = f06PowerCount caps T := by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, f06BaselineLayer_card]
  have hload : f06PowerCount caps T ≤ lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T := by
    let A := (f06SharedCoefficientMatrix cap degree T).map (MvPolynomial.eval (f06PointOfFamily cap degree g))
    have hh := A.rank_le_card_width
    change A.rank ≤ Fintype.card (F06ActiveColumn cap degree T) at hh
    rw [show A.rank = Module.finrank K R from f06EvaluatedMatrixRank_eq_relations cap degree T g hg,
      hr, f06ActiveColumn_count] at hh
    exact hh
  exact ⟨g, hg, hr.trans (min_eq_left hload).symm⟩

/-- The original §736 low-dual-degree result is the `B=9` instance. -/
public theorem f06B9LowDualDegreeWitness [CharZero K] {ι : Type*} [Fintype ι]
    (caps : List Nat) (b : ι → Nat) (hN : 19 ≤ caps.sum) (u : Nat) (hu : u ≤ 4)
    (i0 : ι) (hb : b i0 = 9) :
    let T := caps.sum - u
    ∃ g : ι → MvPolynomial (Fin caps.length) K,
      (∀ i, (g i).IsHomogeneous (caps.sum - b i)) ∧
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T g (fun i => caps.sum - b i)) =
        min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T) :=
  f06LowDualDegreeWitness caps b 9 (by omega) u (by omega) i0 hb

end PublicationFormalization.H1053
