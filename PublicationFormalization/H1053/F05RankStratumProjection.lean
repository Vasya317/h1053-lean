module

public import PublicationFormalization.H1053.F05ChainMatching
public import PublicationFormalization.H1053.ProjectionCounting

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : ℕ} {K : Type*} [Field K]

/-- A retained layer embeds into the layer of the unshortened box, with
the same exponent in every coordinate. -/
@[expose] public def f05LayerEmbedOfLE (small large : F06Exponent n)
    (hle : small ≤ large) (d : ℕ) :
    F06LayerIndex small d ↪ F06LayerIndex large d where
  toFun := fun e => ⟨e.val, (f06MemSupport _ _ _).mpr
    ⟨((f06MemSupport _ _ _).mp e.property).1.trans hle,
      ((f06MemSupport _ _ _).mp e.property).2⟩⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun e : F06LayerIndex large d => e.val) h)

/-- The coordinate projection on multipliers actually deletes the
coordinates from excluded monomials. -/
@[expose] public noncomputable def f05LayerRestrictOfLE (small large : F06Exponent n)
    (hle : small ≤ large) (d : ℕ) :
    (F06LayerIndex large d → K) →ₗ[K] (F06LayerIndex small d → K) :=
  LinearMap.pi fun e => LinearMap.proj (f05LayerEmbedOfLE small large hle d e)

/-- Multiplication in the shortened box by the projected coefficients
is exactly multiplication there by the original representative. This
is an equality of actual matrix entries, not a choice of a witness. -/
public theorem f05LayerProductMatrix_restrictOfLE (small large : F06Exponent n)
    (hle : small ≤ large) (d u : ℕ) (w : F06LayerIndex large u → K) :
    f06LayerProductMatrix small d (d+u)
        (f06LayerRepresentative small u (f05LayerRestrictOfLE small large hle u w)) =
      f06LayerProductMatrix small d (d+u) (f06LayerRepresentative large u w) := by
  classical
  ext t e
  unfold f06LayerProductMatrix
  rw [mul_comm _ (MvPolynomial.monomial _ _), mul_comm _ (MvPolynomial.monomial _ _),
    MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  by_cases h : e.val ≤ t.val
  · have ht := (f06MemSupport _ _ _).mp t.property
    have he := (f06MemSupport _ _ _).mp e.property
    have hdeg : f06Weight (t.val-e.val) = u := by
      rw [f06WeightSub _ _ h, ht.2, he.2]
      omega
    let j : F06LayerIndex small u := ⟨t.val-e.val, (f06MemSupport _ _ _).mpr
      ⟨tsub_le_self.trans ht.1, hdeg⟩⟩
    let j' := f05LayerEmbedOfLE small large hle u j
    simp only [ite_eq_left h, one_mul]
    change (f06LayerRepresentative small u (f05LayerRestrictOfLE small large hle u w)).coeff j.val =
      (f06LayerRepresentative large u w).coeff j'.val
    rw [f06LayerRepresentative_coeff, f06LayerRepresentative_coeff]
    rfl
  · simp [h]

/-- Delete the old capacity in coordinate j and insert the new one. -/
@[expose] public noncomputable def f05ShortenExponent (cap : F06Exponent n) (j : Fin n) (c : ℕ) :
    F06Exponent n :=
  cap.erase j + Finsupp.single j c

public theorem f05ShortenExponent_apply (cap : F06Exponent n) (j i : Fin n) (c : ℕ) :
    f05ShortenExponent cap j c i = if i = j then c else cap i := by
  by_cases h : i = j
  · subst i
    simp [f05ShortenExponent]
  · simp [f05ShortenExponent, h, Finsupp.erase_ne h, Finsupp.single_eq_of_ne h]

public theorem f05ShortenExponent_le (cap : F06Exponent n) (j : Fin n) (c : ℕ)
    (hc : c ≤ cap j) : f05ShortenExponent cap j c ≤ cap := by
  intro i
  rw [f05ShortenExponent_apply]
  split
  · next h => simpa only [h] using hc
  · exact le_rfl

public theorem f05ShortenExponent_self (cap : F06Exponent n) (j : Fin n) :
    f05ShortenExponent cap j (cap j) = cap := by
  ext i
  rw [f05ShortenExponent_apply]
  split
  · next h => rw [h]
  · rfl

/-- A normalized rank sublevel, expressed by exact integer inequality.
Unlike a quotient of two numerical dimensions, this is also defined on
the empty source layer, without a convention about division by zero. -/
@[expose] public noncomputable def F05NormalizedRankSublevel (K : Type*) [Field K]
    (cap : F06Exponent n) (d u numerator denominator : ℕ) :
    Set (F06LayerIndex cap u → K) :=
  {w | (f06LayerProductMatrix cap d (d+u) (f06LayerRepresentative cap u w)).rank *
    denominator ≤ numerator * Fintype.card (F06LayerIndex cap d)}

/-- The rank bound (184) gives containment of the image of the actual
coefficient projection in the corresponding shorter rank stratum. -/
public theorem f05RankSublevel_mapsToShortening (cap : F06Exponent n) (j : Fin n)
    (c d u numerator denominator : ℕ) (hc : c ≤ cap j) :
    let small := f05ShortenExponent cap j c
    let hle := f05ShortenExponent_le cap j c hc
    Set.MapsTo (f05LayerRestrictOfLE (K := K) small cap hle u)
      (F05NormalizedRankSublevel K cap d u numerator denominator)
      (F05NormalizedRankSublevel K small d u numerator denominator) := by
  classical
  dsimp only
  intro w hw
  let small := f05ShortenExponent cap j c
  let A := Fintype.card (F06LayerIndex cap d)
  let C := Fintype.card (F06LayerIndex small d)
  let wA := f06LayerRepresentative cap u w
  let rA := (f06LayerProductMatrix cap d (d+u) wA).rank
  let rC := (f06LayerProductMatrix small d (d+u) wA).rank
  have hw' : rA * denominator ≤ numerator * A := hw
  change (f06LayerProductMatrix small d (d+u)
      (f06LayerRepresentative small u (f05LayerRestrictOfLE small cap _ u w))).rank *
    denominator ≤ numerator * C
  rw [f05LayerProductMatrix_restrictOfLE]
  change rC * denominator ≤ numerator * C
  have hRank : rC * A ≤ rA * C := by
    have hh := f05CoordinateRank_normalized_of_le (cap.erase j) j Finsupp.erase_same
      wA c (cap j) d u hc (f06LayerRepresentative_homogeneous cap u w)
    dsimp only at hh
    change (f06LayerProductMatrix small d (d+u) wA).rank *
        Fintype.card (F06LayerIndex (f05ShortenExponent cap j (cap j)) d) ≤
      (f06LayerProductMatrix (f05ShortenExponent cap j (cap j)) d (d+u) wA).rank * C at hh
    rw [f05ShortenExponent_self] at hh
    exact hh
  by_cases hA : 0 < A
  · apply Nat.le_of_mul_le_mul_right (c := A) _ hA
    calc
      _ = (rC * A) * denominator := by ac_rfl
      _ ≤ (rA * C) * denominator := Nat.mul_le_mul_right _ hRank
      _ = (rA * denominator) * C := by ac_rfl
      _ ≤ (numerator * A) * C := Nat.mul_le_mul_right _ hw'
      _ = _ := by ac_rfl
  · have hC : C ≤ A := Fintype.card_le_of_injective _
      (f05LayerEmbedOfLE small cap (f05ShortenExponent_le cap j c hc) d).injective
    have hr : rC ≤ C := Matrix.rank_le_card_width _
    have hz : rC = 0 := by omega
    simp [hz]

/-- The cap used for each actual coefficient restriction is exactly the
capacity of the matching index in the counting identity (173). -/
public theorem f05ShortenExponent_to_counting (cap : F06Exponent n)
    (q : Σ _ : Fin n, ℕ) :
    (fun i => f05ShortenExponent cap q.1 q.2 i) = shortenedCapacity (fun i => cap i) q := by
  funext i
  rw [shortenedCapacity_apply, f05ShortenExponent_apply]

/-- Identify the retained matrix indices with the exponent functions
in (173), preserving each exponent rather than only the cardinality. -/
@[expose] public noncomputable def f05LayerIndexEquivBounded (cap : F06Exponent n) (d : ℕ) :
    F06LayerIndex cap d ≃ ↥(boundedMonomialLayer (fun i => cap i) d) := by
  let e : F06Exponent n ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  exact e.subtypeEquiv (fun m => by
    rw [f06MemSupport, memBoundedMonomialLayer]
    rfl)

public theorem f05LayerIndex_card_eq_boundedMonomialLayer (cap : F06Exponent n) (d : ℕ) :
    Fintype.card (F06LayerIndex cap d) = (boundedMonomialLayer (fun i => cap i) d).card :=
  (Fintype.card_congr (f05LayerIndexEquivBounded cap d)).trans (Fintype.card_coe _)

/-- Equation (173) for the actual spaces occurring in the matrix-rank
sublevels, with exactly the same coordinate and shortening parameters. -/
public theorem f05LayerIndex_card_sum_shortened (cap : F06Exponent n) (d : ℕ) :
    (∑ q ∈ properChainProjections (fun i => cap i),
      Fintype.card (F06LayerIndex (f05ShortenExponent cap q.1 q.2) d)) =
      (f06Weight cap-d) * Fintype.card (F06LayerIndex cap d) := by
  calc
    _ = ∑ q ∈ properChainProjections (fun i => cap i),
        (boundedMonomialLayer (shortenedCapacity (fun i => cap i) q) d).card := by
      apply Finset.sum_congr rfl
      intro q _
      rw [f05LayerIndex_card_eq_boundedMonomialLayer, f05ShortenExponent_to_counting]
    _ = _ := by
      rw [shortenedLayerCardSum, f05LayerIndex_card_eq_boundedMonomialLayer]
      rfl

#print axioms f05LayerProductMatrix_restrictOfLE
#print axioms f05RankSublevel_mapsToShortening
#print axioms f05LayerIndex_card_sum_shortened

end PublicationFormalization.H1053
