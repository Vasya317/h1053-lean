module

public import PublicationFormalization.H1053.F06CapDegreeCutoff
public import PublicationFormalization.H1053.F06SocleConstraintMatrix

namespace PublicationFormalization.H1053

open scoped BigOperators

public theorem f06PositiveCapOfList (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (i : Fin cs.length) : 1 ≤ exponentOfList cs.length cs i := by
  have hm : exponentOfList cs.length cs i ∈
      List.ofFn (fun j => exponentOfList cs.length cs j) := List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [listOfExponent rfl] at hm
  exact hcs _ hm

private theorem choose2_scaled (n : Nat) : 2 * n.choose 2 = n * (n - 1) := by
  rw [← show n.descFactorial 2 = 2 * n.choose 2 from Nat.descFactorial_eq_factorial_mul_choose n 2]
  rw [show n.descFactorial 2 = (n - 1) * n from by simp [Nat.descFactorial_succ]]
  exact Nat.mul_comm _ _

private theorem choose3_scaled (n : Nat) : 6 * n.choose 3 = n * ((n - 1) * (n - 2)) := by
  rw [← show n.descFactorial 3 = 6 * n.choose 3 from Nat.descFactorial_eq_factorial_mul_choose n 3]
  simp only [show n.descFactorial 3 = (n - 2) * n.descFactorial 2 from Nat.descFactorial_succ n 2,
    show n.descFactorial 2 = 2 * n.choose 2 from Nat.descFactorial_eq_factorial_mul_choose n 2,
    choose2_scaled]
  ring

private theorem b4MarginScale (n s A : Nat) (hn : 0 < n)
    (h : 6 * A < (n - 1) * (n - 2) * (n - s)) :
    n * A < n.choose 3 * (n - s) := by
  have hmul : 6 * (n * A) < 6 * (n.choose 3 * (n - s)) := calc
    _ = n * (6 * A) := by ring
    _ < n * ((n - 1) * (n - 2) * (n - s)) := Nat.mul_lt_mul_of_pos_left h hn
    _ = (6 * n.choose 3) * (n - s) := by rw [choose3_scaled]; ring
    _ = _ := by ring
  by_contra! hb
  exact (Nat.not_le_of_lt hmul) (Nat.mul_le_mul_left 6 hb)

/-- The three strict margins in manuscript equation (2), written without
fractions and checked over the natural numbers. -/
public theorem f06B4LargeNumeric (n : Nat) (hn : 7 ≤ n) :
    n * (n + n.choose 2 - 2) < n.choose 3 * (n - 1) ∧
    n * (3*n - 7) < n.choose 3 * (n - 2) ∧
    n * (3*n - 9) < n.choose 3 * (n - 3) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 7+t-1 = 6+t := by omega
  have h2 : 7+t-2 = 5+t := by omega
  have h3 : 7+t-3 = 4+t := by omega
  have hchoose := choose2_scaled (7+t)
  rw [h1] at hchoose
  have hA1 : 6 * (7+t + (7+t).choose 2 - 2) = 6*(5+t) + 3*((7+t)*(6+t)) := by omega
  have hA2 : 3*(7+t)-7 = 14 + 3*t := by omega
  have hA3 : 3*(7+t)-9 = 12 + 3*t := by omega
  refine ⟨b4MarginScale _ 1 _ (by omega) ?_, b4MarginScale _ 2 _ (by omega) ?_,
    b4MarginScale _ 3 _ (by omega) ?_⟩
  · rw [hA1,h1,h2]
    have he : (6+t)*(5+t)*(6+t) =
        (6*(5+t)+3*((7+t)*(6+t))) + (t^3+14*t^2+51*t+24) := by ring
    rw [he]
    omega
  · rw [hA2,h1,h2]
    have he : (6+t)*(5+t)*(5+t) =
        6*(14+3*t) + (t^3+16*t^2+67*t+66) := by ring
    rw [he]
    omega
  · rw [hA3,h1,h2,h3]
    have he : (6+t)*(5+t)*(4+t) =
        6*(12+3*t) + (t^3+15*t^2+56*t+48) := by ring
    rw [he]
    omega

private theorem quadraticEnvelope_exact (k : Nat) :
    f06PowerCount (List.replicate k 2) 0 = 1 ∧
    f06PowerCount (List.replicate k 2) 1 = k ∧
    f06PowerCount (List.replicate k 2) 2 = k.choose 2 + k := by
  have h := f06PowerCount_degreeThree_arbitrary (List.replicate k 2) (by
    intro a ha
    have he := (List.mem_replicate.mp ha).2
    simp [he])
  refine ⟨h.1, by simpa only [List.length_replicate] using h.2.1, ?_⟩
  simpa [List.countP_replicate] using h.2.2.1

private theorem b3MarginScale (n s A : Nat) (hn : 0 < n)
    (h : 2 * A < (n-1) * (n-s)) :
    n*A < n.choose 2 * (n-s) := by
  have hmul : 2*(n*A) < 2*(n.choose 2*(n-s)) := calc
    _ = n*(2*A) := by ring
    _ < n*((n-1)*(n-s)) := Nat.mul_lt_mul_of_pos_left h hn
    _ = (2*n.choose 2)*(n-s) := by rw [choose2_scaled]; ring
    _ = _ := by ring
  by_contra! hb
  exact (Nat.not_le_of_lt hmul) (Nat.mul_le_mul_left 2 hb)

private theorem b3LargeNumeric (n : Nat) (hn : 7 ≤ n) :
    n*(2*n-3) < n.choose 2*(n-1) ∧ n*(2*(n-2)) < n.choose 2*(n-2) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 7+t-1 = 6+t := by omega
  have h2 : 7+t-2 = 5+t := by omega
  have hA : 2*(7+t)-3 = 11+2*t := by omega
  refine ⟨b3MarginScale _ 1 _ (by omega) ?_,b3MarginScale _ 2 _ (by omega) ?_⟩
  · rw [h1,hA]
    have he : (6+t)*(6+t) = 2*(11+2*t) + (t^2+8*t+14) := by ring
    rw [he]
    omega
  · rw [h1,h2]
    have he : (6+t)*(5+t) = 2*(2*(5+t)) + (t^2+7*t+10) := by ring
    rw [he]
    omega

/-- Degree two, the only middle layer when the attained cutoff is three. -/
public theorem f06LinearStrictMargin_B3_degreeTwo {K : Type*} [Field K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (hn : 7 ≤ cs.length)
    (U : Submodule K (Fin cs.length → K)) (hpos : 0 < Module.finrank K U)
    (hsu : Module.finrank K U ≤ 2) :
    let n := cs.length
    let s := Module.finrank K U
    let A := Module.finrank K (f06LinearAnnihilator (exponentOfList n cs) 2 U)
    n*(s*(n-s)+(A-1)) < f06PowerCount cs 2*(n-s) := by
  let n := cs.length
  let s := Module.finrank K U
  let cap := exponentOfList n cs
  let A := Module.finrank K (f06LinearAnnihilator cap 2 U)
  change n*(s*(n-s)+(A-1)) < f06PowerCount cs 2*(n-s)
  have hA : A ≤ f06PowerCount (List.replicate (n-s) 2) (2-s) :=
    f06LinearAnnihilator_smallDegreeEnvelope cap 2 U (f06PositiveCapOfList cs hcs)
      hn (by decide) hpos hsu
  have hH : n.choose 2 ≤ f06PowerCount cs 2 := by
    change cs.length.choose 2 ≤ _
    rw [(f06PowerCount_degreeThree_arbitrary cs hcs).2.2.1]
    omega
  obtain ⟨h1,h2⟩ := b3LargeNumeric n hn
  have hc : s=1 ∨ s=2 := by
    change 0 < s at hpos
    change s ≤ 2 at hsu
    omega
  suffices h : n*(s*(n-s)+(A-1)) < n.choose 2*(n-s) from
    h.trans_le (Nat.mul_le_mul_right _ hH)
  rcases hc with hs|hs
  · simp only [hs,one_mul] at hA ⊢
    change A ≤ f06PowerCount (List.replicate (n-1) 2) 1 at hA
    rw [(quadraticEnvelope_exact (n-1)).2.1] at hA
    exact (Nat.mul_le_mul_left n (by omega)).trans_lt h1
  · simp only [hs] at hA ⊢
    change A ≤ f06PowerCount (List.replicate (n-2) 2) 0 at hA
    rw [(quadraticEnvelope_exact (n-2)).1] at hA
    exact (Nat.mul_le_mul_left n (by omega)).trans_lt h2

/-- The actual family of degree-three annihilators, without a cap on the
degrees of the monomial complete intersection. -/
public theorem f06LinearStrictMargin_B4_degreeThree {K : Type*} [Field K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (hn : 7 ≤ cs.length)
    (U : Submodule K (Fin cs.length → K)) (hpos : 0 < Module.finrank K U)
    (hsu : Module.finrank K U ≤ 3) :
    let n := cs.length
    let s := Module.finrank K U
    let A := Module.finrank K (f06LinearAnnihilator (exponentOfList n cs) 3 U)
    n * (s * (n - s) + (A - 1)) < f06PowerCount cs 3 * (n - s) := by
  let n := cs.length
  let s := Module.finrank K U
  let cap := exponentOfList n cs
  let A := Module.finrank K (f06LinearAnnihilator cap 3 U)
  change n * (s * (n - s) + (A - 1)) < f06PowerCount cs 3 * (n - s)
  have hcap (i : Fin n) : 1 ≤ cap i := f06PositiveCapOfList cs hcs i
  have hA : A ≤ f06PowerCount (List.replicate (n - s) 2) (3 - s) :=
    f06LinearAnnihilator_smallDegreeEnvelope cap 3 U hcap hn le_rfl hpos hsu
  have hH : n.choose 3 ≤ f06PowerCount cs 3 := by
    change cs.length.choose 3 ≤ _
    rw [(f06PowerCount_degreeThree_arbitrary cs hcs).2.2.2]
    omega
  obtain ⟨h1, h2, h3⟩ := f06B4LargeNumeric n hn
  have hc : s = 1 ∨ s = 2 ∨ s = 3 := by
    change 0 < s at hpos
    change s ≤ 3 at hsu
    omega
  suffices h : n * (s * (n - s) + (A - 1)) < n.choose 3 * (n - s) from
    h.trans_le (Nat.mul_le_mul_right _ hH)
  rcases hc with hs | hs | hs
  · simp only [hs, one_mul] at hA ⊢
    change A ≤ f06PowerCount (List.replicate (n - 1) 2) 2 at hA
    rw [(quadraticEnvelope_exact (n-1)).2.2] at hA
    have hc : (n-1).choose 2 + (n-1) = n.choose 2 := by
      have he := Nat.choose_succ_succ' (n-1) 1
      rw [show n-1+1 = n by omega, Nat.choose_one_right] at he
      change n.choose 2 = (n-1) + (n-1).choose 2 at he
      exact (Nat.add_comm _ _).trans he.symm
    rw [hc] at hA
    exact (Nat.mul_le_mul_left n (by omega)).trans_lt h1
  · simp only [hs] at hA ⊢
    change A ≤ f06PowerCount (List.replicate (n - 2) 2) 1 at hA
    rw [(quadraticEnvelope_exact (n-2)).2.1] at hA
    exact (Nat.mul_le_mul_left n (by omega)).trans_lt h2
  · simp only [hs] at hA ⊢
    change A ≤ f06PowerCount (List.replicate (n - 3) 2) 0 at hA
    rw [(quadraticEnvelope_exact (n-3)).1] at hA
    exact (Nat.mul_le_mul_left n (by omega)).trans_lt h3

/-- Apply the common incidence argument once for any dual degree, using
an exact bound on every positive-dimensional actual annihilator. -/
public theorem f06TopLinearSurjective_of_annihilatorMargin {K : Type*} [Field K] [Infinite K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (u : Nat) (hN : u+1 ≤ cs.sum) (m p : Nat)
    (hD : f06PowerCount cs u ≤ m * cs.length + p)
    (hMargin : ∀ U : Submodule K (Fin cs.length → K),
      0 < Module.finrank K U → Module.finrank K U ≤ u →
      let n := cs.length
      let s := Module.finrank K U
      let A := Module.finrank K (f06LinearAnnihilator (exponentOfList n cs) u U)
      n * (s*(n-s)+(A-1)) < f06PowerCount cs u * (n-s)) :
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : u + (N-u) = N),
    ∃ (g : Fin m → F06LayerIndex cap (N-(u+1)) → K) (a : Fin p → F06LayerIndex cap (N-u) → K),
      Function.Surjective (f06TopLinearRelationMatrix cap u (N-u) (N-(u+1)) m p hb g a).mulVec := by
  let n := cs.length
  let cap := exponentOfList n cs
  let N := f06Weight cap
  dsimp only
  intro hb
  have hcap (i : Fin n) : 1 ≤ cap i := f06PositiveCapOfList cs hcs i
  have hwN : N = cs.sum := f06Weight_capsList cs
  have hd : u + 1 + (N-(u+1)) = N := by omega
  apply f06TopLinearSurjective_of_strictIncidence cap u (N-u) (N-(u+1)) m p hb hd
  intro w hw
  let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
  let s := Module.finrank K U
  let W := f06LinearAnnihilator cap u U
  let A := Module.finrank K W
  let H := f06PowerCount cs u
  change s * (n-s) + (A-1) < m * (n-s) + p
  change H ≤ m*n+p at hD
  have hmem : w ∈ W := by
    change ∀ t : U, f06LinearForm t.val * f06LayerRepresentative cap u w ∈ f06CapIdeal cap
    intro t
    exact (f06FixedWLinearMatrix_mem_ker cap u w t.val).mp t.property
  have hpos : 0 < A := by
    by_contra! h
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hw hmem
  have hsu : s ≤ u := by
    by_contra! h
    exact (Nat.ne_of_gt hpos) (f06LinearAnnihilator_zero_above_dimension cap u U hcap h)
  by_cases hs : s = 0
  · have hAH : A ≤ H := by
      have hh := Submodule.finrank_le W
      rwa [Module.finrank_fintype_fun_eq_card, f06BaselineLayer_card] at hh
    rw [hs, zero_mul, zero_add, Nat.sub_zero]
    omega
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    have hm : n * (s*(n-s)+(A-1)) < H*(n-s) := hMargin U hspos hsu
    have hz : H * (n-s) ≤ n * (m*(n-s)+p) := calc
      _ ≤ (m*n+p)*(n-s) := Nat.mul_le_mul_right _ hD
      _ = n*(m*(n-s)) + p*(n-s) := by ring
      _ ≤ n*(m*(n-s)) + p*n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left p (Nat.sub_le _ _)) _
      _ = _ := by ring
    by_contra! hbad
    exact (Nat.not_le_of_lt (hm.trans_le hz)) (Nat.mul_le_mul_left n hbad)

/-- A surjective specialization for the degree-three mixed layer with
enough columns, for arbitrary positive caps and at least seven variables. -/
public theorem f06TopLinearSurjective_B4_degreeThree {K : Type*} [Field K] [Infinite K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (hn : 7 ≤ cs.length) (m p : Nat)
    (hD : f06PowerCount cs 3 ≤ m * cs.length + p) :
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ (hb : 3 + (N-3) = N),
    ∃ (g : Fin m → F06LayerIndex cap (N-4) → K) (a : Fin p → F06LayerIndex cap (N-3) → K),
      Function.Surjective (f06TopLinearRelationMatrix cap 3 (N-3) (N-4) m p hb g a).mulVec := by
  have hnN : cs.length ≤ cs.sum := by
    rw [← f06Weight_capsList cs]
    change cs.length ≤ ∑ i : Fin cs.length, exponentOfList cs.length cs i
    calc
      cs.length = ∑ _i : Fin cs.length, (1 : Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => f06PositiveCapOfList cs hcs i
  exact f06TopLinearSurjective_of_annihilatorMargin cs hcs 3 (by omega) m p hD
    (f06LinearStrictMargin_B4_degreeThree cs hcs hn)

/-- Passage from surjective specializations above the width to exact
maximal rank at arbitrary width. Padding uses only direct blocks. -/
public theorem f06TopLinearMaxRank_of_surjectiveFamily {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (u b d m p : Nat) (hb : u+b = f06Weight cap)
    (hSurj : ∀ q : Nat, Fintype.card (F06LayerIndex cap u) ≤ m*n+q →
      ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin q → F06LayerIndex cap b → K),
        Function.Surjective (f06TopLinearRelationMatrix cap u b d m q hb g a).mulVec) :
    ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
      (f06TopLinearRelationMatrix cap u b d m p hb g a).rank =
        min (m*n+p) (Fintype.card (F06LayerIndex cap u)) := by
  let H := Fintype.card (F06LayerIndex cap u)
  let D := m*n+p
  change ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
    (f06TopLinearRelationMatrix cap u b d m p hb g a).rank = min D H
  by_cases hD : H ≤ D
  · obtain ⟨g,a,h⟩ := hSurj p hD
    exact ⟨g,a,(Matrix.mulVec_surjective_iff_rank_eq_card.mp h).trans (min_eq_right hD).symm⟩
  · have hDH : D ≤ H := Nat.le_of_lt (Nat.lt_of_not_ge hD)
    let q := H-D
    have hsum : m*n+(p+q) = H := by
      rw [← Nat.add_assoc]
      exact Nat.add_sub_of_le hDH
    obtain ⟨g,a,h⟩ := hSurj (p+q) hsum.ge
    let M := f06TopLinearRelationMatrix cap u b d m (p+q) hb g a
    have hdim : Module.finrank K (((Fin m × Fin n) ⊕ Fin (p+q)) → K) =
        Module.finrank K (F06LayerIndex cap u → K) := by
      simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      exact hsum
    have hi : Function.Injective M.mulVec := by
      change Function.Injective M.mulVecLin
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr h
    let j : ((Fin m × Fin n) ⊕ Fin p) → ((Fin m × Fin n) ⊕ Fin (p+q)) :=
      Sum.map id (Fin.castAdd q)
    have hj : Function.Injective j :=
      Sum.map_injective.mpr ⟨fun _ _ h => h, Fin.castAdd_injective p q⟩
    let a' : Fin p → F06LayerIndex cap b → K := a ∘ Fin.castAdd q
    let M' := f06TopLinearRelationMatrix cap u b d m p hb g a'
    have hcol : M'.col = M.col ∘ j := by
      funext i t
      cases i <;> rfl
    have hI : Function.Injective M'.mulVecLin := by
      apply Matrix.mulVec_injective_iff.mpr
      rw [hcol]
      exact (Matrix.mulVec_injective_iff.mp hi).comp j hj
    refine ⟨g,a',?_⟩
    change M'.rank = min D H
    rw [min_eq_left hDH, Matrix.rank, LinearMap.finrank_range_of_inj hI]
    simp only [D, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

/-- Actual degree-three mixed-layer rank for arbitrary positive caps and
at least seven variables, with no restriction on block multiplicities. -/
public theorem f06TopLinearMaxRank_B4_degreeThree {K : Type*} [Field K] [Infinite K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (hn : 7 ≤ cs.length) (m p : Nat) :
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
  exact f06TopLinearSurjective_B4_degreeThree cs hcs hn m q
    ((f06BaselineLayer_card cs 3).ge.trans hq) hb

end PublicationFormalization.H1053
