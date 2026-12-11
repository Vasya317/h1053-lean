module

public import PublicationFormalization.H1053.F05LeadingLayerRank
public import PublicationFormalization.H1053.F06CapGradedTransfer
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Order.Prod.Lex.Basic

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- A retained monomial is excluded exactly when it occurs as the leading
monomial of a homogeneous polynomial annihilating `w` modulo the cap. -/
public def F05LeadingAnnihilator (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (w : MvPolynomial (Fin n) K) (a : Nat) (e : F06LayerIndex cap a) : Prop :=
  ∃ q : MvPolynomial (Fin n) K, q ≠ 0 ∧ q.IsHomogeneous a ∧
    w * q ∈ f06CapIdeal cap ∧ o.degree q = e.val

@[expose] public noncomputable def f05StandardMonomials (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (w : MvPolynomial (Fin n) K) (a : Nat) : Finset (F06LayerIndex cap a) := by
  classical
  exact Finset.univ.filter fun e => ¬ F05LeadingAnnihilator cap o w a e

public theorem f05StandardMonomials_mem (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (w : MvPolynomial (Fin n) K) (a : Nat) (e : F06LayerIndex cap a) :
    e ∈ f05StandardMonomials cap o w a ↔ ¬ F05LeadingAnnihilator cap o w a e := by
  classical
  simp [f05StandardMonomials]

/-- Standard retained monomials are closed under taking divisors. The
truncated quotient is essential: the target must still fit inside the cap. -/
public theorem f05StandardMonomials_divisor (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (w : MvPolynomial (Fin n) K) {a b : Nat} (e : F06LayerIndex cap a) (t : F06LayerIndex cap b)
    (het : e.val ≤ t.val) (ht : t ∈ f05StandardMonomials cap o w b) :
    e ∈ f05StandardMonomials cap o w a := by
  classical
  rw [f05StandardMonomials_mem] at ht ⊢
  rintro ⟨q, hq, hhom, hann, hlead⟩
  let J := MvPolynomial.monomial (t.val - e.val) (1 : K)
  have hJ : J ≠ 0 := by simp [J]
  have hew := ((f06MemSupport cap e.val a).mp e.property).2
  have htw := ((f06MemSupport cap t.val b).mp t.property).2
  have hwt : f06Weight (t.val - e.val) = b - a := by
    rw [f06WeightSub _ _ het, htw, hew]
  have hab : a ≤ b := by
    rw [← hew, ← htw, f06Weight, f06Weight]
    exact Finset.sum_le_sum fun i _ => het i
  have hjh : J.IsHomogeneous (b - a) := by
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]
    exact hwt
  apply ht
  refine ⟨q * J, mul_ne_zero hq hJ, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hab] using hhom.mul hjh
  · have hm := (f06CapIdeal cap).mul_mem_left J hann
    simpa only [mul_comm J (w * q), mul_assoc] using hm
  · have hjd : o.degree J = t.val - e.val := by
      simp [J, o.degree_monomial]
    rw [o.degree_mul hq hJ, hlead, hjd, add_comm, tsub_add_cancel_of_le het]

private theorem f05RetainedKernel_iff (cap : F06Exponent n) (a u : Nat)
    (w : MvPolynomial (Fin n) K) (hw : w.IsHomogeneous u) (q : MvPolynomial (Fin n) K)
    (hq : q.IsHomogeneous a) :
    (f06LayerProductMatrix cap a (a + u) w).mulVec (f06LayerProjection cap a q) = 0 ↔
      w * q ∈ f06CapIdeal cap := by
  let I : Ideal (MvPolynomial (Fin n) K) := f06CapIdeal cap
  let Q := f06LayerRepresentative cap a (f06LayerProjection cap a q)
  have hrep : Ideal.Quotient.mk I Q = Ideal.Quotient.mk I q := f06CapLayer_representative cap a q hq
  have heq : w * Q ∈ I ↔ w * q ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, hrep]
  rw [← heq]
  have hhom : (w * Q).IsHomogeneous (a + u) := by
    simpa only [Nat.add_comm] using hw.mul (f06LayerRepresentative_homogeneous cap a _)
  constructor
  · intro hz
    apply (f06MemCapIdealIff cap _).mpr
    intro e he
    by_cases hb : f06Weight e = a + u
    · let j : F06LayerIndex cap (a + u) := ⟨e, (f06MemSupport cap e _).mpr ⟨he, hb⟩⟩
      have h := congrFun hz j
      rw [f06LayerProductMatrix_mulVec] at h
      exact h
    · exact hhom.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum])
  · intro h
    funext j
    rw [f06LayerProductMatrix_mulVec]
    exact (f06MemCapIdealIff cap _).mp h j.val ((f06MemSupport cap j.val _).mp j.property).1

/-- The representative has no support outside the admissible layer. -/
public theorem f05RepSupport_mem (cap : F06Exponent n) (a : Nat)
    (v : F06LayerIndex cap a → K) (p : F06Exponent n)
    (hp : p ∈ (f06LayerRepresentative cap a v).support) : p ∈ f06Support cap a := by
  classical
  by_contra hn
  apply (MvPolynomial.mem_support_iff.mp hp)
  change (∑ e : F06LayerIndex cap a, MvPolynomial.monomial e.val (v e)).coeff p = 0
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  have hne : e.val ≠ p := fun h => hn (h ▸ e.property)
  simp [MvPolynomial.coeff_monomial, hne]

public theorem f05Rep_ne_zero (cap : F06Exponent n) (a : Nat) (v : F06LayerIndex cap a → K) (hv : v ≠ 0) :
    f06LayerRepresentative cap a v ≠ 0 := by
  intro h
  apply hv
  funext e
  have he := congrArg (fun P : MvPolynomial (Fin n) K => P.coeff e.val) h
  change (f06LayerRepresentative cap a v).coeff e.val = _ at he
  rw [f06LayerRepresentative_coeff] at he
  simpa using he

/-- The leading exponent in supported polynomial coordinates agrees
with the largest nonzero coordinate in the retained monomial layer. -/
public theorem f05LayerRepresentative_degree_of_pivot (cap : F06Exponent n)
    (o : MonomialOrder (Fin n)) (a : Nat) (v : F06LayerIndex cap a → K)
    (e : F06LayerIndex cap a) (hv : v e ≠ 0)
    (hmax : ∀ t : F06LayerIndex cap a, o.toSyn e.val < o.toSyn t.val → v t = 0) :
    o.degree (f06LayerRepresentative cap a v) = e.val := by
  let q := f06LayerRepresentative cap a v
  have he : e.val ∈ q.support := by
    apply MvPolynomial.mem_support_iff.mpr
    change (f06LayerRepresentative cap a v).coeff e.val ≠ 0
    rwa [f06LayerRepresentative_coeff]
  have hq : q ≠ 0 := MvPolynomial.support_nonempty.mp ⟨e.val, he⟩
  have hd := (o.degree_mem_support_iff q).mpr hq
  let j : F06LayerIndex cap a := ⟨o.degree q, f05RepSupport_mem cap a v _ hd⟩
  have htop : o.toSyn j.val ≤ o.toSyn e.val := by
    apply le_of_not_gt
    intro hlt
    have hz := hmax j hlt
    have hnon := MvPolynomial.mem_support_iff.mp hd
    change (f06LayerRepresentative cap a v).coeff j.val ≠ 0 at hnon
    rw [f06LayerRepresentative_coeff] at hnon
    exact hnon hz
  exact o.toSyn.injective (le_antisymm htop (o.le_degree he))

/-- Excluding a monomial via the homogeneous annihilator is equivalent to
its being a leading pivot of the literal multiplication kernel. -/
private theorem f05LeadingAnnihilator_vector_iff (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (a u : Nat) (w : MvPolynomial (Fin n) K) (hw : w.IsHomogeneous u) (e : F06LayerIndex cap a) :
    F05LeadingAnnihilator cap o w a e ↔
      ∃ v : LinearMap.ker (f06LayerProductMatrix cap a (a + u) w).mulVecLin,
        v.val e ≠ 0 ∧ ∀ t : F06LayerIndex cap a, o.toSyn e.val < o.toSyn t.val → v.val t = 0 := by
  classical
  let M := f06LayerProductMatrix cap a (a + u) w
  constructor
  · rintro ⟨q, hq, hqa, hann, hlead⟩
    let v := f06LayerProjection cap a q
    have hm : v ∈ LinearMap.ker M.mulVecLin :=
      LinearMap.mem_ker.mpr ((f05RetainedKernel_iff cap a u w hw q hqa).mpr hann)
    refine ⟨⟨v, hm⟩, ?_, fun t ht => ?_⟩
    · change v e ≠ 0
      rw [show v e = q.coeff e.val from f06LayerProjection_apply cap a q e, ← hlead]
      exact o.leadingCoeff_ne_zero_iff.mpr hq
    · change v t = 0
      rw [show v t = q.coeff t.val from f06LayerProjection_apply cap a q t]
      apply o.coeff_eq_zero_of_lt
      rwa [hlead]
  · rintro ⟨v, hv, hmax⟩
    let q := f06LayerRepresentative cap a v.val
    have hq : q ≠ 0 := f05Rep_ne_zero cap a v.val (fun h => hv (congrFun h e))
    have hlead : o.degree q = e.val := f05LayerRepresentative_degree_of_pivot cap o a v.val e hv hmax
    have hqa : q.IsHomogeneous a := f06LayerRepresentative_homogeneous cap a v.val
    have hproj : f06LayerProjection cap a q = v.val := by
      funext t
      rw [f06LayerProjection_apply]
      exact f06LayerRepresentative_coeff cap a v.val t
    refine ⟨q, hq, hqa, (f05RetainedKernel_iff cap a u w hw q hqa).mp ?_, hlead⟩
    rw [hproj]
    exact LinearMap.mem_ker.mp v.property

/-- The number of standard monomials in each layer is exactly the rank,
including specializations where the multiplication is not of maximal rank. -/
public theorem f05StandardMonomials_card_rank (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (a u : Nat) (w : MvPolynomial (Fin n) K) (hw : w.IsHomogeneous u) :
    (f05StandardMonomials cap o w a).card = (f06LayerProductMatrix cap a (a + u) w).rank := by
  classical
  let M := f06LayerProductMatrix cap a (a + u) w
  let U := LinearMap.ker M.mulVecLin
  let _ : LinearOrder (F06LayerIndex cap a) :=
    LinearOrder.lift' (fun t => o.toSyn t.val) (o.toSyn.injective.comp Subtype.val_injective)
  have heq : (f05StandardMonomials cap o w a)ᶜ = f06LinearPivotSet U := by
    ext e
    rw [Finset.mem_compl, f05StandardMonomials_mem, not_not, f06MemLinearPivotSet]
    exact f05LeadingAnnihilator_vector_iff cap o a u w hw e
  have hz := Finset.card_compl (f05StandardMonomials cap o w a)
  rw [heq, f06LinearPivotSet_card] at hz
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hr
  change (f05StandardMonomials cap o w a).card = M.rank
  change Module.finrank K U = Fintype.card (F06LayerIndex cap a) - _ at hz
  change M.rank + Module.finrank K U = Fintype.card (F06LayerIndex cap a) at hr
  have hs := Finset.card_le_univ (f05StandardMonomials cap o w a)
  omega

/-- Socle duality identifies the size of the late standard layer with the
rank of multiplication by `w` on degree one. -/
public theorem f05StandardMonomials_late_card (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (u : Nat) (w : MvPolynomial (Fin n) K) (hw : w.IsHomogeneous u)
    (hN : 1 + u ≤ f06Weight cap) :
    (f05StandardMonomials cap o w (f06Weight cap - (1 + u))).card =
      (f06LayerProductMatrix cap 1 (1 + u) w).rank := by
  let N := f06Weight cap
  let b := N - (1 + u)
  have hb : b + u = N - 1 := by dsimp [b]; omega
  have he := f06LayerProductMatrix_dual cap 1 (1 + u) (N - 1) b (by omega) (by dsimp [b]; omega) w
  have hr := congrArg Matrix.rank he
  rw [Matrix.rank_submatrix, Matrix.rank_transpose] at hr
  change (f05StandardMonomials cap o w b).card = (f06LayerProductMatrix cap 1 (1 + u) w).rank
  rw [f05StandardMonomials_card_rank cap o b u w hw, hb]
  exact hr

/-- All admissible degree-`a` divisors of a chosen family of monomials. -/
@[expose] public noncomputable def f05DivisorShadow (cap : F06Exponent n) (a : Nat) {b : Nat}
    (T : Finset (F06LayerIndex cap b)) : Finset (F06LayerIndex cap a) := by
  classical
  exact Finset.univ.filter fun e => ∃ t ∈ T, e.val ≤ t.val

/-- The structural part of the shadow bound. To obtain a numerical
lower bound it remains to minimize the shadow over all late families of
the indicated size, not just one chosen lex segment. -/
public theorem f05Rank_ge_lateDivisorShadow (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (a u : Nat) (w : MvPolynomial (Fin n) K) (hw : w.IsHomogeneous u) :
    (f05DivisorShadow cap a (f05StandardMonomials cap o w (f06Weight cap - (1 + u)))).card ≤
      (f06LayerProductMatrix cap a (a + u) w).rank := by
  classical
  rw [← f05StandardMonomials_card_rank cap o a u w hw]
  apply Finset.card_le_card
  intro e he
  obtain ⟨t, ht, het⟩ := (Finset.mem_filter.mp he).2
  exact f05StandardMonomials_divisor cap o w e t het ht

/-- A uniform extremal shadow estimate for arbitrary late families feeds
through to the actual multiplication rank. This is the abstract inequality
used by the finite B5 check, with the combinatorial premise exposed. -/
public theorem f05Rank_ge_extremalLateShadow (cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (a u r : Nat) (w : MvPolynomial (Fin n) K) (hw : w.IsHomogeneous u)
    (hN : 1 + u ≤ f06Weight cap)
    (hshadow : ∀ T : Finset (F06LayerIndex cap (f06Weight cap - (1 + u))),
      T.card = (f06LayerProductMatrix cap 1 (1 + u) w).rank → r ≤ (f05DivisorShadow cap a T).card) :
    r ≤ (f06LayerProductMatrix cap a (a + u) w).rank :=
  (hshadow _ (f05StandardMonomials_late_card cap o u w hw hN)).trans
    (f05Rank_ge_lateDivisorShadow cap o a u w hw)

private theorem f05Cap_addCoordinate (baseCap : F06Exponent n) (j : Fin n) (c : Nat) :
    baseCap + Finsupp.single j (c+1) = (baseCap + Finsupp.single j c) + Finsupp.single j 1 := by
  rw [Finsupp.single_add, add_assoc]

/-- A polynomial vanishes in the shortened box exactly when its
x-multiple vanishes in the original box. No rank premise is used. -/
public theorem f05CapIdeal_mulCoordinate_iff {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (c : Nat) (p : MvPolynomial (Fin n) K) :
    p * MvPolynomial.X j ∈ f06CapIdeal (baseCap + Finsupp.single j (c+1)) ↔
      p ∈ f06CapIdeal (baseCap + Finsupp.single j c) := by
  rw [f05Cap_addCoordinate, f06MemCapIdealIff, f06MemCapIdealIff]
  constructor
  · intro h e he
    have hx := h (e + Finsupp.single j 1) (add_le_add_left he _)
    rwa [MvPolynomial.coeff_mul_X] at hx
  · intro h e he
    rw [MvPolynomial.coeff_mul_X']
    by_cases hs : j ∈ e.support
    · rw [ite_eq_left hs]
      apply h
      have hOne : Finsupp.single j 1 ≤ e :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))
      have h' : (e - Finsupp.single j 1) + Finsupp.single j 1 ≤
          (baseCap + Finsupp.single j c) + Finsupp.single j 1 := by
        rwa [tsub_add_cancel_of_le hOne]
      exact le_of_add_le_add_right h'
    · rw [ite_eq_right hs]

/-- Inserting one x shifts every monomial of the shortened layer into
the original layer of degree one higher. -/
@[expose] public noncomputable def f05ShortenedCoordinateShift (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) (e : F06LayerIndex (baseCap + Finsupp.single j c) d) :
    F06LayerIndex (baseCap + Finsupp.single j (c+1)) (d+1) := by
  refine ⟨e.val + Finsupp.single j 1, (f06MemSupport _ _ _).mpr ⟨?_,?_⟩⟩
  · rw [Finsupp.single_add, ← add_assoc]
    exact add_le_add_left ((f06MemSupport _ _ _).mp e.property).1 _
  · rw [f06Weight_add, f06Weight_single, ((f06MemSupport _ _ _).mp e.property).2]

/-- The order property used in (177): on each homogeneous layer the
leading monomial has least exponent in the distinguished coordinate. -/
@[expose] public def F05LeastCoordinateOnLayer (o : MonomialOrder (Fin n)) (j : Fin n) : Prop :=
  ∀ e f : F06Exponent n, f06Weight e = f06Weight f → o.toSyn e ≤ o.toSyn f → f j ≤ e j

private def F05CoordinateSyn (_j : Fin n) := F06Exponent n

private noncomputable instance (j : Fin n) : AddCommMonoid (F05CoordinateSyn j) :=
  inferInstanceAs (AddCommMonoid (F06Exponent n))

private def f05OtherWeight (j : Fin n) (a : F06Exponent n) : Nat :=
  ∑ i ∈ Finset.univ.erase j, a i

private theorem f05OtherWeight_add (j : Fin n) (a b : F06Exponent n) :
    f05OtherWeight j (a+b) = f05OtherWeight j a + f05OtherWeight j b := by
  simp only [f05OtherWeight, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem f05OtherWeight_add_coordinate (j : Fin n) (a : F06Exponent n) :
    f05OtherWeight j a + a j = f06Weight a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ j)

private noncomputable def f05CoordinateKey (j : Fin n) (a : F05CoordinateSyn j) :
    Nat ×ₗ (MonomialOrder.lex (σ := Fin n)).syn :=
  toLex (f05OtherWeight j a, MonomialOrder.lex.toSyn a)

private theorem f05CoordinateKey_inj (j : Fin n) : Function.Injective (f05CoordinateKey j) := by
  intro a b h
  apply (MonomialOrder.lex (σ := Fin n)).toSyn.injective
  exact congrArg (fun k => (ofLex k).2) h

private noncomputable instance (j : Fin n) : LinearOrder (F05CoordinateSyn j) :=
  LinearOrder.lift' (f05CoordinateKey j) (f05CoordinateKey_inj j)

private theorem f05CoordinateSyn_le (j : Fin n) (a b : F05CoordinateSyn j) :
    a ≤ b ↔ f05OtherWeight j a < f05OtherWeight j b ∨
      f05OtherWeight j a = f05OtherWeight j b ∧
        (MonomialOrder.lex (σ := Fin n)).toSyn a ≤ MonomialOrder.lex.toSyn b :=
  Prod.Lex.toLex_le_toLex

private instance (j : Fin n) : IsOrderedAddMonoid (F05CoordinateSyn j) where
  add_le_add_left a b h c := by
    rw [f05CoordinateSyn_le] at h ⊢
    have ha : f05OtherWeight j (a+c) = f05OtherWeight j a + f05OtherWeight j c := f05OtherWeight_add j a c
    have hb : f05OtherWeight j (b+c) = f05OtherWeight j b + f05OtherWeight j c := f05OtherWeight_add j b c
    let lex := MonomialOrder.lex (σ := Fin n)
    have hla : lex.toSyn (a+c) = lex.toSyn a + lex.toSyn c := map_add lex.toSyn a c
    have hlb : lex.toSyn (b+c) = lex.toSyn b + lex.toSyn c := map_add lex.toSyn b c
    change _ ∨ _ ∧ lex.toSyn (a+c) ≤ lex.toSyn (b+c)
    rw [ha,hb,hla,hlb]
    rcases h with hl | ⟨he,hl⟩
    · exact Or.inl (Nat.add_lt_add_right hl _)
    · exact Or.inr ⟨congrArg (· + f05OtherWeight j c) he, add_le_add_left hl _⟩

private instance (j : Fin n) : WellFoundedLT (F05CoordinateSyn j) :=
  InvImage.wf (f05CoordinateKey j) wellFounded_lt

/-- A concrete well-founded monomial order that gives the least x-exponent
on a homogeneous layer. Compare total degree away from x first and use
the usual lexicographic order to break ties. -/
public noncomputable def f05CoordinateMonomialOrder (j : Fin n) : MonomialOrder (Fin n) where
  syn := F05CoordinateSyn j
  toSyn := { toEquiv := Equiv.refl _, map_add' := fun _ _ => rfl }
  toSyn_monotone a b hab := by
    apply (f05CoordinateSyn_le j a b).mpr
    have h : f05OtherWeight j a ≤ f05OtherWeight j b := Finset.sum_le_sum (fun i _ => hab i)
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, MonomialOrder.lex.toSyn_monotone hab⟩

public theorem f05CoordinateMonomialOrder_least (j : Fin n) :
    F05LeastCoordinateOnLayer (f05CoordinateMonomialOrder j) j := by
  intro a b hdeg h
  have hk := (f05CoordinateSyn_le j a b).mp h
  have hw : f05OtherWeight j a ≤ f05OtherWeight j b :=
    hk.elim le_of_lt (fun hv => le_of_eq hv.1)
  have ha := f05OtherWeight_add_coordinate j a
  have hb := f05OtherWeight_add_coordinate j b
  omega

private theorem f05HomogeneousWeight (t : F06Exponent n) :
    (Finsupp.weight (1 : Fin n → Nat)) t = f06Weight t := by
  have h := congrArg (fun v : F06Exponent n →+ Nat => v t)
    (Finsupp.degree_eq_weight_one (R := Nat) (σ := Fin n))
  change t.degree = (Finsupp.weight (1 : Fin n → Nat)) t at h
  rw [← h, Finsupp.degree_eq_sum]
  rfl

public theorem f05Coordinate_dvd_of_homogeneousLeading {K : Type*} [Field K]
    (o : MonomialOrder (Fin n)) (j : Fin n) (hOrder : F05LeastCoordinateOnLayer o j)
    (q : MvPolynomial (Fin n) K) (d : Nat) (hq : q ≠ 0) (hHom : q.IsHomogeneous d)
    (hLead : 0 < o.degree q j) : MvPolynomial.X j ∣ q := by
  have hm (e : F06Exponent n) (he : e ∈ q.support) : Finsupp.single j 1 ≤ e := by
    apply Finsupp.single_le_iff.mpr
    have hLeadMem := (o.degree_mem_support_iff q).mpr hq
    have hdeg (t : F06Exponent n) (ht : t ∈ q.support) : f06Weight t = d := by
      have := hHom (MvPolynomial.mem_support_iff.mp ht)
      simpa only [f05HomogeneousWeight] using this
    exact hLead.trans_le (hOrder e (o.degree q) ((hdeg e he).trans (hdeg _ hLeadMem).symm)
      (o.le_degree he))
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero, MvPolynomial.eq_zero_iff]
  intro e
  by_cases he : Finsupp.single j 1 ≤ e
  · exact MvPolynomial.coeff_modMonomial_of_le q he
  · rw [MvPolynomial.coeff_modMonomial_of_not_le q he]
    exact MvPolynomial.notMem_support_iff.mp (fun h => he (hm e h))

/-- The two-way homogeneous leading-ideal step of (177), specialized to
the annihilator of any multiplier w in adjacent coordinate caps. -/
public theorem f05LeadingAnnihilator_coordinateShift_iff {K : Type*} [Field K]
    (baseCap : F06Exponent n) (o : MonomialOrder (Fin n)) (j : Fin n)
    (hOrder : F05LeastCoordinateOnLayer o j) (w : MvPolynomial (Fin n) K)
    (c d : Nat) (e : F06LayerIndex (baseCap + Finsupp.single j c) d) :
    F05LeadingAnnihilator (baseCap + Finsupp.single j (c+1)) o w (d+1)
      (f05ShortenedCoordinateShift baseCap j c d e) ↔
    F05LeadingAnnihilator (baseCap + Finsupp.single j c) o w d e := by
  classical
  let Xj : MvPolynomial (Fin n) K := MvPolynomial.X j
  have hx : Xj ≠ 0 := MvPolynomial.X_ne_zero j
  have hXdeg : o.degree Xj = Finsupp.single j 1 := o.degree_X
  constructor
  · rintro ⟨q,hq,hG,hAnn,hDeg⟩
    change o.degree q = e.val + Finsupp.single j 1 at hDeg
    have hLead : 0 < o.degree q j := by rw [hDeg]; simp
    obtain ⟨p,hqp⟩ := f05Coordinate_dvd_of_homogeneousLeading o j hOrder q (d+1) hq hG hLead
    change q = Xj * p at hqp
    have hp : p ≠ 0 := by intro h; exact hq (by simp [hqp,h])
    have hpdeg : p.IsHomogeneous d := by
      intro a ha
      have hm : q.coeff (Finsupp.single j 1 + a) ≠ 0 := by
        rw [hqp]
        change (MvPolynomial.X j * p).coeff _ ≠ 0
        rwa [MvPolynomial.coeff_X_mul]
      have h := hG hm
      rw [f05HomogeneousWeight] at h ⊢
      change f06Weight (Finsupp.single j 1 + a) = d+1 at h
      change f06Weight a = d
      rw [f06Weight_add, f06Weight_single] at h
      omega
    refine ⟨p,hp,hpdeg,?_,?_⟩
    · apply (f05CapIdeal_mulCoordinate_iff baseCap j c (w*p)).mp
      simpa only [hqp, mul_assoc, mul_comm Xj p] using hAnn
    · rw [hqp, o.degree_mul hx hp, hXdeg, add_comm] at hDeg
      exact add_right_cancel hDeg
  · rintro ⟨p,hp,hG,hAnn,hDeg⟩
    refine ⟨p*Xj,mul_ne_zero hp hx,hG.mul (MvPolynomial.isHomogeneous_X K j),?_,?_⟩
    · simpa only [mul_assoc] using (f05CapIdeal_mulCoordinate_iff baseCap j c (w*p)).mpr hAnn
    · change o.degree (p*Xj) = e.val + Finsupp.single j 1
      rw [o.degree_mul hp hx, hDeg, hXdeg]

public theorem f05ShortenedCoordinateShift_injective (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) :
    Function.Injective (f05ShortenedCoordinateShift baseCap j c d) := by
  intro a b hab
  apply Subtype.ext
  have h := congrArg Subtype.val hab
  change a.val + Finsupp.single j 1 = b.val + Finsupp.single j 1 at h
  exact add_right_cancel h

public theorem f05ShortenedCoordinateShift_range (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat)
    (b : F06LayerIndex (baseCap + Finsupp.single j (c+1)) (d+1)) :
    (∃ a, f05ShortenedCoordinateShift baseCap j c d a = b) ↔ 0 < b.val j := by
  constructor
  · rintro ⟨a,rfl⟩
    change 0 < ((a.val + Finsupp.single j 1 : F06Exponent n) j)
    simp
  · intro hb
    let s : F06Exponent n := Finsupp.single j 1
    let a : F06Exponent n := b.val - s
    have hs : s ≤ b.val := Finsupp.single_le_iff.mpr hb
    have hab : a + s = b.val := tsub_add_cancel_of_le hs
    obtain ⟨hcap, hweight⟩ := (f06MemSupport _ _ _).mp b.property
    have hac : a ≤ baseCap + Finsupp.single j c := by
      have hadd : a+s ≤ (baseCap + Finsupp.single j c)+s :=
        (le_of_eq hab).trans (hcap.trans (le_of_eq (f05Cap_addCoordinate baseCap j c)))
      exact le_of_add_le_add_right hadd
    have haw : f06Weight a = d := by
      rw [← hab, f06Weight_add, f06Weight_single] at hweight
      omega
    refine ⟨⟨a,(f06MemSupport _ _ _).mpr ⟨hac,haw⟩⟩, Subtype.ext ?_⟩
    exact hab

/-- In adjacent coordinate caps, the shortened multiplication rank is
exactly the number of standard monomials in the original next degree
which are divisible by x. This is a rank statement about the actual
capped matrices, not the mere cardinality of an arbitrary slice. -/
public theorem f05ShortenedRank_eq_positiveCoordinate_card {K : Type*} [Field K]
    (baseCap : F06Exponent n) (o : MonomialOrder (Fin n)) (j : Fin n)
    (hOrder : F05LeastCoordinateOnLayer o j) (w : MvPolynomial (Fin n) K)
    (c d u : Nat) (hw : w.IsHomogeneous u) :
    (f06LayerProductMatrix (baseCap + Finsupp.single j c) d (d+u) w).rank =
      ((f05StandardMonomials (baseCap + Finsupp.single j (c+1)) o w (d+1)).filter
        fun b => 0 < b.val j).card := by
  classical
  let shift := f05ShortenedCoordinateShift baseCap j c d
  let emb : _ ↪ _ := ⟨shift, f05ShortenedCoordinateShift_injective baseCap j c d⟩
  let lower := f05StandardMonomials (baseCap + Finsupp.single j c) o w d
  let upper := f05StandardMonomials (baseCap + Finsupp.single j (c+1)) o w (d+1)
  rw [← f05StandardMonomials_card_rank _ _ _ _ _ hw]
  have hmap : lower.map emb = upper.filter (fun b => 0 < b.val j) := by
    ext b
    rw [Finset.mem_map, Finset.mem_filter]
    have hstd (a : _) : shift a ∈ upper ↔ a ∈ lower := by
      simp only [lower,upper,f05StandardMonomials_mem,shift]
      exact not_congr (f05LeadingAnnihilator_coordinateShift_iff baseCap o j hOrder w c d a)
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(hstd a).mpr ha, (f05ShortenedCoordinateShift_range baseCap j c d _).mp ⟨a,rfl⟩⟩
    · rintro ⟨hb, hpos⟩
      obtain ⟨a,rfl⟩ := (f05ShortenedCoordinateShift_range baseCap j c d b).mpr hpos
      exact ⟨a,(hstd a).mp hb,rfl⟩
  change lower.card = _
  rw [← hmap, Finset.card_map]

/-- Regard an exponent in the shortened box as an exponent of the same
degree in the original box. This does not multiply it by x. -/
@[expose] public noncomputable def f05IncludeShortenedLayer (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) :
    F06LayerIndex (baseCap + Finsupp.single j c) d ↪
      F06LayerIndex (baseCap + Finsupp.single j (c+1)) d := by
  refine ⟨fun a => ⟨a.val, (f06MemSupport _ _ _).mpr ?_⟩, ?_⟩
  · obtain ⟨hc, hw⟩ := (f06MemSupport _ _ _).mp a.property
    refine ⟨hc.trans ?_, hw⟩
    rw [Finsupp.single_add, ← add_assoc]
    exact le_self_add
  · intro a b h
    exact Subtype.ext (congrArg
      (fun e : F06LayerIndex (baseCap + Finsupp.single j (c+1)) d => e.val) h)

/-- Exact (not generic) rank-loss decomposition for adjacent caps.
Use the constructed order, count surviving standard monomials via their
x-shift and count the remaining monomials by set difference. -/
public theorem f05CoordinateRank_add_lostStandard_card {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (w : MvPolynomial (Fin n) K)
    (c d u : Nat) (hw : w.IsHomogeneous u) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    let o := f05CoordinateMonomialOrder j
    let survive := (f05StandardMonomials short o w d).map (f05IncludeShortenedLayer baseCap j c d)
    let lost := f05StandardMonomials original o w d \ survive
    (f06LayerProductMatrix short d (d+u) w).rank + lost.card =
      (f06LayerProductMatrix original d (d+u) w).rank := by
  classical
  let short := baseCap + Finsupp.single j c
  let original := baseCap + Finsupp.single j (c+1)
  let o := f05CoordinateMonomialOrder j
  let e := f05IncludeShortenedLayer baseCap j c d
  let S := f05StandardMonomials short o w d
  let T := f05StandardMonomials original o w d
  have hsub : S.map e ⊆ T := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    let b' := f05ShortenedCoordinateShift baseCap j c d b
    have hn : ¬ F05LeadingAnnihilator short o w d b :=
      (f05StandardMonomials_mem _ _ _ _ _).mp hb
    have hb' : b' ∈ f05StandardMonomials original o w (d+1) := by
      apply (f05StandardMonomials_mem _ _ _ _ _).mpr
      exact hn ∘ (f05LeadingAnnihilator_coordinateShift_iff baseCap o j
        (f05CoordinateMonomialOrder_least j) w c d b).mp
    apply f05StandardMonomials_divisor original o w (e b) b' _ hb'
    change b.val ≤ b.val + Finsupp.single j 1
    exact le_self_add
  have hcount := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_map] at hcount
  change (f06LayerProductMatrix short d (d+u) w).rank + (T \ S.map e).card =
    (f06LayerProductMatrix original d (d+u) w).rank
  rw [← f05StandardMonomials_card_rank short o d u w hw,
    ← f05StandardMonomials_card_rank original o d u w hw]
  change S.card + (T \ S.map e).card = T.card
  exact (add_comm _ _).trans hcount

private theorem f05Layer_coordinate_le {n : Nat} (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) (hbase : baseCap j = 0)
    (a : F06LayerIndex (baseCap + Finsupp.single j c) d) : a.val j ≤ c := by
  have ha := ((f06MemSupport _ _ _).mp a.property).1 j
  simpa only [Finsupp.add_apply, hbase, Finsupp.single_eq_same, zero_add] using ha

private theorem f05IncludeShortenedLayer_range (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) (hbase : baseCap j = 0)
    (a : F06LayerIndex (baseCap + Finsupp.single j (c+1)) d) :
    (∃ b, f05IncludeShortenedLayer baseCap j c d b = a) ↔ a.val j ≤ c := by
  constructor
  · rintro ⟨b,rfl⟩
    change b.val j ≤ c
    exact f05Layer_coordinate_le baseCap j c d hbase b
  · intro hc
    obtain ⟨hcap, hw⟩ := (f06MemSupport _ _ _).mp a.property
    refine ⟨⟨a.val, (f06MemSupport _ _ _).mpr ⟨?_, hw⟩⟩, Subtype.ext rfl⟩
    intro k
    by_cases hk : k = j
    · subst k
      simpa [Finsupp.add_apply, hbase] using hc
    · simpa [Finsupp.add_apply, hk] using hcap k

/-- Exactly one coordinate slice is removed from the original ambient
layer when the cap is lowered by one. -/
public theorem f05CoordinateAmbient_add_topSlice_card (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) (hbase : baseCap j = 0) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    Fintype.card (F06LayerIndex short d) +
      ((Finset.univ : Finset (F06LayerIndex original d)).filter (fun a => a.val j = c+1)).card =
      Fintype.card (F06LayerIndex original d) := by
  classical
  let short := baseCap + Finsupp.single j c
  let original := baseCap + Finsupp.single j (c+1)
  let E := f05IncludeShortenedLayer baseCap j c d
  let A : Finset (F06LayerIndex original d) := Finset.univ
  let S := (Finset.univ : Finset (F06LayerIndex short d)).map E
  have top : A \ S = A.filter (fun a => a.val j = c+1) := by
    ext a
    simp only [A,S,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_map,Finset.mem_filter,true_and]
    change (¬ ∃ b, f05IncludeShortenedLayer baseCap j c d b = a) ↔ _
    rw [f05IncludeShortenedLayer_range _ _ _ _ hbase]
    have h := f05Layer_coordinate_le baseCap j (c+1) d hbase a
    omega
  have Ssub : S ⊆ A := Finset.subset_univ _
  have hc := Finset.card_sdiff_add_card_eq_card Ssub
  rw [top,show S.card = Fintype.card (F06LayerIndex short d) by simp [S]] at hc
  change Fintype.card (F06LayerIndex short d) + (A.filter fun a => a.val j = c+1).card = A.card
  exact (add_comm _ _).trans hc

/-- Slice the literal standard monomial set by exponent in x. The
ambient size, the full rank, and the rank loss all use the same original
layer; no projection, count, or leading-term multiplicity is assumed. -/
public theorem f05CoordinateRank_lossSlices {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c d u : Nat) (hw : w.IsHomogeneous u) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    let o := f05CoordinateMonomialOrder j
    let standard := f05StandardMonomials original o w d
    let kept := (f05StandardMonomials short o w d).map (f05IncludeShortenedLayer baseCap j c d)
    let L := fun i => standard.filter (fun a => a.val j = i)
    let width := fun i => (Finset.univ : Finset (F06LayerIndex original d)).filter (fun a => a.val j = i)
    let G := (f06LayerProductMatrix original d (d+u) w).rank
    let G' := (f06LayerProductMatrix short d (d+u) w).rank
    (∑ i ∈ Finset.range (c+2), (width i).card) = Fintype.card (F06LayerIndex original d) ∧
    (∑ i ∈ Finset.range (c+2), (L i).card) = G ∧
    G' + ((∑ i ∈ Finset.range (c+1), (L i \ kept).card) + (L (c+1)).card) = G := by
  classical
  let short := baseCap + Finsupp.single j c
  let original := baseCap + Finsupp.single j (c+1)
  let Ω := F06LayerIndex original d
  let coord (a : Ω) := a.val j
  let o := f05CoordinateMonomialOrder j
  let T := f05StandardMonomials original o w d
  let V := (f05StandardMonomials short o w d).map (f05IncludeShortenedLayer baseCap j c d)
  let L (i : Nat) := T.filter (fun a => coord a = i)
  have bound (a : Ω) : coord a ≤ c+1 := f05Layer_coordinate_le baseCap j (c+1) d hbase a
  have partition (A : Finset Ω) : A.card =
      ∑ i ∈ Finset.range (c+2), (A.filter fun a => coord a = i).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro a _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bound a))
  have keptBound (a : Ω) (ha : a ∈ V) : coord a ≤ c := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    change b.val j ≤ c
    exact f05Layer_coordinate_le baseCap j c d hbase b
  have slice (i : Nat) : (T \ V).filter (fun a => coord a = i) = L i \ V := by
    ext a
    simp only [L, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have htop : L (c+1) \ V = L (c+1) := by
    ext a
    simp only [L, Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    intro hv
    have hc := keptBound a hv
    omega
  have exactLoss : (T \ V).card = ((∑ i ∈ Finset.range (c+1), (L i \ V).card) + (L (c+1)).card) := by
    rw [partition (T \ V)]
    simp_rw [slice]
    rw [Finset.sum_range_succ, htop]
  refine ⟨?_,?_,?_⟩
  · simpa only [Finset.card_univ] using (partition (Finset.univ : Finset Ω)).symm
  · exact (partition T).symm.trans (f05StandardMonomials_card_rank original o d u w hw)
  · have h := f05CoordinateRank_add_lostStandard_card baseCap j w c d u hw
    change (f06LayerProductMatrix short d (d+u) w).rank + (T \ V).card =
      (f06LayerProductMatrix original d (d+u) w).rank at h
    rwa [exactLoss] at h

#print axioms f05CapIdeal_mulCoordinate_iff
#print axioms f05LeadingAnnihilator_coordinateShift_iff
#print axioms f05ShortenedRank_eq_positiveCoordinate_card
#print axioms f05CoordinateMonomialOrder_least
#print axioms f05CoordinateRank_add_lostStandard_card
#print axioms f05CoordinateRank_lossSlices
#print axioms f05CoordinateAmbient_add_topSlice_card

end PublicationFormalization.H1053
