module

public import PublicationFormalization.H1053.FourVariableAvoidance

namespace PublicationFormalization.H1053

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {m : Nat}
local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

/-- For a finite homogeneous quotient, choose polynomial representatives
of a basis. Their degrees bound every nonzero quotient layer. -/
public theorem h1053QuotientLayers_eventually_zero (J : Ideal Poly)
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] :
    ∃ D : Nat, ∀ t > D, layer (Ideal.Quotient.mkₐ K J) t = ⊥ := by
  classical
  let A := Poly ⧸ J
  let Q := Ideal.Quotient.mkₐ K J
  let b := Module.finBasis K A
  let p (i : Fin (Module.finrank K A)) : Poly := (Ideal.Quotient.mk_surjective (b i)).choose
  have hp (i : Fin (Module.finrank K A)) : Q (p i) = b i :=
    (Ideal.Quotient.mk_surjective (b i)).choose_spec
  let D := Finset.univ.sup (fun i => (p i).totalDegree)
  refine ⟨D,fun t ht => ?_⟩
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hz
  let w : Poly := ∑ i, (b.repr (Q q) i) • p i
  have hw : Q w = Q q := by
    calc
      Q w = ∑ i, (b.repr (Q q) i) • b i := by
        dsimp only [w]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,hp]
      _ = Q q := b.sum_repr _
  have hdiff : q-w ∈ J := Ideal.Quotient.eq.mp hw.symm
  have hc := MvPolynomial.homogeneousComponent_mem_of_mem hJ hdiff t
  have hzero : MvPolynomial.homogeneousComponent t w = 0 := by
    dsimp only [w]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hdeg : (p i).totalDegree ≤ D :=
      Finset.le_sup (f := fun k => (p k).totalDegree) hi
    rw [map_smul,MvPolynomial.homogeneousComponent_eq_zero t (p i) (hdeg.trans_lt ht),smul_zero]
  rw [map_sub,MvPolynomial.homogeneousComponent_eq_self hq,hzero,sub_zero] at hc
  change (Ideal.Quotient.mk J q) ∈ (⊥ : Submodule K A)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hc]
  exact zero_mem _

/-- The maximal nonzero degree contributes to the coordinate socle.
If that socle lies in degree N, no component above N can survive. -/
public theorem h1053QuotientLayers_zero_above_socle (J : Ideal Poly)
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N : Nat)
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (t : Nat) (ht : N<t) : layer (Ideal.Quotient.mkₐ K J) t = ⊥ := by
  classical
  let Q := Ideal.Quotient.mkₐ K J
  let L := layer Q
  change L t = ⊥
  by_contra hn
  obtain ⟨D,hD⟩ := h1053QuotientLayers_eventually_zero J hJ
  let S := (Finset.range (D+1)).filter (fun s => L s ≠ ⊥)
  have htD : t≤D := by
    by_contra! h
    exact hn (hD t h)
  have htm : t∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
  have hS : S.Nonempty := ⟨t,htm⟩
  let T := S.max' hS
  have hmax : ∀ s∈S, s≤T := fun s hs => Finset.le_max' S s hs
  have hm : T∈S := Finset.max'_mem S hS
  have hnext : L (T+1) = ⊥ := by
    by_cases h : D < T+1
    · exact hD _ h
    · by_contra hh
      have hmem : T+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩
      have hbad := hmax _ hmem
      omega
  obtain ⟨x,hx,hx0⟩ := ((L T).ne_bot_iff).mp (Finset.mem_filter.mp hm).2
  have hxN := hann x (fun j => by
    have hj : Q (MvPolynomial.X j) ∈ L 1 :=
      Submodule.mem_map.mpr ⟨_,MvPolynomial.isHomogeneous_X K j,rfl⟩
    have hprod := h1053ImageLayer_mul_mem Q hx hj
    change x * Q (MvPolynomial.X j) ∈ L (T+1) at hprod
    rw [hnext,Submodule.mem_bot] at hprod
    exact hprod)
  have hTN : T≠N := by
    have h := hmax t htm
    omega
  exact hx0 ((Submodule.disjoint_def.mp (h1053ImageLayers_disjoint J hJ hTN)) x hx hxN)

/-- Adjoining forms above the socle makes no change to the ideal:
every such homogeneous form already belongs to the base ideal. -/
public theorem h1053AdjoinAboveSocle_eq {ι : Type*} (J : Ideal Poly)
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N : Nat)
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (g : ι → Poly) (d : ι → Nat) (hd : ∀ i, N<d i) (hg : ∀ i, (g i).IsHomogeneous (d i)) :
    J ⊔ Ideal.span (Set.range g) = J := by
  apply sup_eq_left.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let Q := Ideal.Quotient.mkₐ K J
  have hz : Q (g i) ∈ layer Q (d i) := Submodule.mem_map.mpr ⟨_,hg i,rfl⟩
  rw [h1053QuotientLayers_zero_above_socle J hJ N hann _ (hd i),Submodule.mem_bot] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

/-- A nonzero degree N forces all earlier coefficients to be positive.
This is the no-gap property of a standard graded quotient. -/
public theorem h1053BaseHilbert_pos_through (J : Ideal Poly) (H : Polynomial ℤ)
    (hH : ∀ t, H.coeff t = (Module.finrank K (F06IdealLayerQuotient J t) : ℤ))
    (N : Nat) (hN : Module.finrank K (F06IdealLayerQuotient J N) ≠ 0)
    (t : Nat) (ht : t≤N) : 0 < H.coeff t := by
  rw [hH]
  have hpos : 0 < Module.finrank K (F06IdealLayerQuotient J t) := by
    apply Nat.pos_of_ne_zero
    intro hzero
    exact hN (f06PolynomialQuotientZeroAbove J ht hzero)
  exact_mod_cast hpos

/-- Empty-list case for a bounded, standard graded quotient. No new
positivity assumption is required below the nonzero top component. -/
public theorem h1053BaseHilbert_emptyTruncation (J : Ideal Poly) (H : Polynomial ℤ)
    (hH : ∀ t, H.coeff t = (Module.finrank K (F06IdealLayerQuotient J t) : ℤ))
    (N : Nat) (hN : Module.finrank K (F06IdealLayerQuotient J N) ≠ 0)
    (above : ∀ t > N, layer (Ideal.Quotient.mkₐ K J) t = ⊥) (T : Nat) :
    Module.finrank K (F06IdealLayerQuotient J T) =
      if ∀ j : Fin (T+1), 0<H.coeff j then (H.coeff T).toNat else 0 := by
  split
  · rw [hH,Int.toNat_natCast]
  · rename_i hbad
    have hgt : N<T := by
      by_contra! hle
      exact hbad (fun j => h1053BaseHilbert_pos_through J H hH N hN _
        ((Nat.lt_succ_iff.mp j.isLt).trans hle))
    rw [(h1053IdealLayerEquiv J T).finrank_eq,above T hgt,finrank_bot]

#print axioms h1053QuotientLayers_eventually_zero
#print axioms h1053QuotientLayers_zero_above_socle
#print axioms h1053AdjoinAboveSocle_eq
#print axioms h1053BaseHilbert_emptyTruncation

end PublicationFormalization.H1053
