module

public import PublicationFormalization.H1053.F06MonomialShadow
public import PublicationFormalization.H1053.F05LeadingLayerRank
public import PublicationFormalization.H1053.F06HilbertUnimodality
public import PublicationFormalization.H1053.F06LinearAnnihilatorPivot
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

@[expose] public noncomputable def f05AvoidCoordinates (cap : F06Exponent n) (d : Nat)
    (S : Finset (Fin n)) : Finset (F06LayerIndex cap d) := by
  classical
  exact Finset.univ.filter fun e => ∀ i ∈ S, e.val i = 0

private noncomputable def divisibleAt (cap : F06Exponent n) (d : Nat) (i : Fin n) :
    Finset (F06LayerIndex cap d) := by
  classical
  exact Finset.univ.filter fun e => 0 < e.val i

private theorem divisibleAt_card_le (cap : F06Exponent n) (d : Nat) (i : Fin n) :
    (divisibleAt cap (d+1) i).card ≤ Fintype.card (F06LayerIndex cap d) := by
  classical
  let one : F06Exponent n := Finsupp.single i 1
  have single_le (x : ↑(divisibleAt cap (d+1) i)) : one ≤ x.val.val := by
    intro j
    by_cases hj : j = i
    · subst j
      have ht := (Finset.mem_filter.mp x.property).2
      change 0 < x.val.val i at ht
      simpa only [one,Finsupp.single_eq_same] using Nat.succ_le_of_lt ht
    · simp [one,Finsupp.single_eq_of_ne hj]
  have addBack (x : ↑(divisibleAt cap (d+1) i)) : (x.val.val-one)+one = x.val.val :=
    tsub_add_cancel_of_le (single_le x)
  let E (x : ↑(divisibleAt cap (d+1) i)) : F06LayerIndex cap d := by
    have hx := (f06MemSupport cap _ (d+1)).mp x.val.property
    have hw : f06Weight (x.val.val-one) + 1 = d+1 := by
      have hh := congrArg f06Weight (addBack x)
      rw [f06Weight_add,show f06Weight one = 1 from f06Weight_single i 1,hx.2] at hh
      exact hh
    exact ⟨x.val.val-one,(f06MemSupport cap _ d).mpr ⟨tsub_le_self.trans hx.1,by omega⟩⟩
  have hinj : Function.Injective E := by
    intro x y h
    have he := congrArg Subtype.val h
    change x.val.val-one = y.val.val-one at he
    exact Subtype.ext (Subtype.ext ((addBack x).symm.trans
      ((congrArg (fun e => e+one) he).trans (addBack y))))
  exact (Fintype.card_coe _).symm.trans_le (Fintype.card_le_of_injective E hinj)

/-- At most one lower-layer monomial is lost per chosen coordinate and
divisible monomial. Simultaneous hits in several coordinates are counted
by an upper bound, never treated as a disjoint union. -/
public theorem f05CoordinateAvoidance_complement_le (cap : F06Exponent n) (d : Nat)
    (S : Finset (Fin n)) :
    Fintype.card (F06LayerIndex cap (d+1)) ≤ (f05AvoidCoordinates cap (d+1) S).card +
      S.card*Fintype.card (F06LayerIndex cap d) := by
  classical
  let T := f05AvoidCoordinates cap (d+1) S
  let B := (Finset.univ : Finset (F06LayerIndex cap (d+1))) \ T
  have hsub : B ⊆ S.biUnion (divisibleAt cap (d+1)) := by
    intro x hx
    have hn := (Finset.mem_sdiff.mp hx).2
    by_contra hno
    apply hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun j hj => ?_⟩
    by_contra h
    exact hno (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Nat.pos_of_ne_zero h⟩⟩)
  have hcount : B.card ≤ S.card*Fintype.card (F06LayerIndex cap d) := by
    calc
      B.card ≤ (S.biUnion (divisibleAt cap (d+1))).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ S, (divisibleAt cap (d+1) i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, Fintype.card (F06LayerIndex cap d) :=
        Finset.sum_le_sum (fun i _ => divisibleAt_card_le cap d i)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  have hp : B.card + T.card = Fintype.card (F06LayerIndex cap (d+1)) := by
    rw [show B.card+T.card = (Finset.univ : Finset (F06LayerIndex cap (d+1))).card from
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T), Finset.card_univ]
  change _ ≤ T.card+_
  exact (Nat.le_of_eq (by omega : Fintype.card (F06LayerIndex cap (d+1)) = T.card+B.card)).trans
    (Nat.add_le_add_left hcount _)

/-- Cleared-denominator form of the improved theorem's estimate (2), at
degree `d+1`. The shadow-growth input is the existing exact edge count. -/
public theorem f05CoordinateAvoidance_shadowRatio (cap : F06Exponent n) (d : Nat)
    (S : Finset (Fin n)) (hcap : ∀ i, 1 ≤ cap i) :
    Fintype.card (F06LayerIndex cap (d+1))*(n-d-S.card*(d+1)) ≤
      (f05AvoidCoordinates cap (d+1) S).card*(n-d) := by
  let H := Fintype.card (F06LayerIndex cap (d+1))
  let L := Fintype.card (F06LayerIndex cap d)
  let A := (f05AvoidCoordinates cap (d+1) S).card
  have hbare : H ≤ A+S.card*L := f05CoordinateAvoidance_complement_le cap d S
  have hshadow : L*(n-d) ≤ H*(d+1) := f06MonomialShadowGrowth cap d hcap
  have h : H*(n-d) ≤ A*(n-d)+S.card*(H*(d+1)) := by
    calc
      _ ≤ (A+S.card*L)*(n-d) := Nat.mul_le_mul_right _ hbare
      _ = A*(n-d)+S.card*(L*(n-d)) := by rw [Nat.add_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left S.card hshadow) _
  have he : S.card*(H*(d+1)) = H*(S.card*(d+1)) := by ac_rfl
  rw [he] at h
  change H*(n-d-S.card*(d+1)) ≤ A*(n-d)
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem support_card_le_weight (m : F06Exponent n) : m.support.card ≤ f06Weight m := by
  classical
  calc
    _ = ∑ _i ∈ m.support, (1 : Nat) := by simp
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum (fun i hi =>
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)))
    _ = f06Weight m := Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      by_contra hn
      exact hi (Finsupp.mem_support_iff.mpr hn))

/-- Multiply by the actual homogeneous polynomial, using the independent
leading columns that avoid its leading support. This version works for
arbitrary positive monomial caps, not only quadratic and cubic relations. -/
public theorem f05LeadingMonomial_coordinateAvoidanceRank {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (d u : Nat)
    (z : MvPolynomial (Fin n) K) (hz : z ≠ 0) (hom : z.IsHomogeneous u)
    (lead : o.degree z ≤ cap) (hcap : ∀ i, 1 ≤ cap i) :
    Fintype.card (F06LayerIndex cap (d+1))*(n-d-u*(d+1)) ≤
      (f06LayerProductMatrix cap (d+1) (d+1+u) z).rank*(n-d) := by
  classical
  let e := o.degree z
  let S := e.support
  let A := f05AvoidCoordinates cap (d+1) S
  have hu : f06Weight e = u := by
    rw [f06Weight, ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hom (o.leadingCoeff_ne_zero_iff.mpr hz)
  have hc : S.card ≤ u := (support_card_le_weight e).trans (Nat.le_of_eq hu)
  let E (r : ↑A) : {m : F06LayerIndex cap (d+1) // e+m.val ≤ cap} := by
    refine ⟨r.val, fun i => ?_⟩
    have hh := (f06MemSupport cap _ (d+1)).mp r.val.property
    change e i + r.val.val i ≤ cap i
    by_cases hi : i ∈ S
    · have zero : r.val.val i = 0 := (Finset.mem_filter.mp r.property).2 i hi
      exact (by simpa only [zero,Nat.add_zero] using lead i)
    · have zero : e i = 0 := by
        by_contra hn
        exact hi (Finsupp.mem_support_iff.mpr hn)
      exact (by simpa only [zero,Nat.zero_add] using hh.1 i)
  have hinj : Function.Injective E := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun m : {m : F06LayerIndex cap (d+1) // e+m.val ≤ cap} => m.val) h
  have hr := f05LeadingMonomial_rankLower cap o (d+1) u z hz hom
  rw [Nat.card_eq_fintype_card] at hr
  have hAr : A.card ≤ (f06LayerProductMatrix cap (d+1) (d+1+u) z).rank :=
    ((Fintype.card_coe _).symm.trans_le (Fintype.card_le_of_injective E hinj)).trans hr
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hc) _)).trans
    ((f05CoordinateAvoidance_shadowRatio cap d S hcap).trans (Nat.mul_le_mul_right _ hAr))

/-- Rational form of the multiplication rank estimate, including the case
where the proposed lower bound is negative and hence vacuous. -/
public theorem f05LeadingMonomial_coordinateAvoidanceRankRat {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (d u : Nat) (hd : d < n)
    (z : MvPolynomial (Fin n) K) (hz : z ≠ 0) (hom : z.IsHomogeneous u)
    (lead : o.degree z ≤ cap) (hcap : ∀ i, 1 ≤ cap i) :
    (1-(u : ℚ)*(d+1)/((n : ℚ)-d)) * (Fintype.card (F06LayerIndex cap (d+1)) : ℚ) ≤
      ((f06LayerProductMatrix cap (d+1) (d+1+u) z).rank : ℚ) := by
  let H := Fintype.card (F06LayerIndex cap (d+1))
  let R := (f06LayerProductMatrix cap (d+1) (d+1+u) z).rank
  have h : H*(n-d-u*(d+1)) ≤ R*(n-d) :=
    f05LeadingMonomial_coordinateAvoidanceRank cap o d u z hz hom lead hcap
  rw [Nat.mul_sub_left_distrib] at h
  have hn : (d : ℚ) < n := by exact_mod_cast hd
  have hx : (0 : ℚ) < n-d := sub_pos.mpr hn
  have hsum : H*(n-d) ≤ R*(n-d)+H*(u*(d+1)) := by omega
  have hc : ((H*(n-d) : Nat) : ℚ) ≤ ((R*(n-d)+H*(u*(d+1)) : Nat) : ℚ) := by
    exact_mod_cast hsum
  push_cast [Nat.cast_sub (Nat.le_of_lt hd)] at hc
  change (1-(u : ℚ)*(d+1)/((n : ℚ)-d))*(H : ℚ) ≤ (R : ℚ)
  apply le_of_mul_le_mul_right _ hx
  calc
    _ = (1-(u : ℚ)*(d+1)/((n : ℚ)-d))*((n : ℚ)-d)*(H : ℚ) := by ring
    _ = (H : ℚ)*((n : ℚ)-d)-(H : ℚ)*((u : ℚ)*(d+1)) := by
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hx.ne']
      ring
    _ ≤ _ := by linarith

/-- The manuscript's comparison (5), proved in integers before division. -/
public theorem f05SmallLayer_relativeToTarget (caps : List Nat) (a u : Nat)
    (hcap : ∀ d ∈ caps, 1 ≤ d) (ha : a < u) (hm : 2*u ≤ caps.sum) :
    f06PowerCount caps a * (caps.length-a) ≤ f06PowerCount caps u * (a+1) := by
  apply (f06PowerCount_shadowGrowth caps a hcap).trans
  exact Nat.mul_le_mul_right _ (f06PowerCount_monotoneToMirror caps (Nat.succ_le_of_lt ha) (by omega))

/-- The leading exponent of a nonzero coordinate representative is in
its defining cap, without a separate premise on the term order. -/
public theorem f05LayerRepresentative_leading {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (u : Nat)
    (w : F06LayerIndex cap u → K) (hw : w ≠ 0) :
    f06LayerRepresentative cap u w ≠ 0 ∧ o.degree (f06LayerRepresentative cap u w) ≤ cap := by
  classical
  have hrep : f06LayerRepresentative cap u w ≠ 0 := by
    intro h
    apply hw
    funext e
    rw [← f06LayerRepresentative_coeff cap u w e,h]
    rfl
  refine ⟨hrep,?_⟩
  by_contra hcap
  have hcoeff := o.leadingCoeff_ne_zero_iff.mpr hrep
  change (f06LayerRepresentative cap u w).coeff (o.degree (f06LayerRepresentative cap u w)) ≠ 0 at hcoeff
  apply hcoeff
  change (∑ e : F06LayerIndex cap u, MvPolynomial.monomial e.val (w e)).coeff _ = 0
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  have he : e.val ≠ o.degree (f06LayerRepresentative cap u w) := by
    intro h
    apply hcap
    rw [← h]
    exact ((f06MemSupport cap e.val u).mp e.property).1
  simp [MvPolynomial.coeff_monomial,he]

/-- Rank bound on a positive source layer, directly in the coordinates
used by the incidence proof. -/
public theorem f05LayerRepresentative_coordinateRank {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (d u : Nat)
    (hd : 0 < d) (hn : d ≤ n) (w : F06LayerIndex cap u → K) (hw : w ≠ 0)
    (hcap : ∀ i, 1 ≤ cap i) :
    (1-(u : ℚ)*d/((n : ℚ)-d+1))*(Fintype.card (F06LayerIndex cap d) : ℚ) ≤
      ((f06LayerProductMatrix cap d (d+u) (f06LayerRepresentative cap u w)).rank : ℚ) := by
  have ⟨hrep,hlead⟩ := f05LayerRepresentative_leading cap o u w hw
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h := f05LeadingMonomial_coordinateAvoidanceRankRat cap o j u (by omega)
    (f06LayerRepresentative cap u w) hrep (f06LayerRepresentative_homogeneous cap u w) hlead hcap
  have hcast : (n : ℚ)-((j+1 : Nat) : ℚ)+1 = n-(j : ℚ) := by push_cast; ring
  rw [hcast]
  simpa only [Nat.cast_succ] using h

end PublicationFormalization.H1053
