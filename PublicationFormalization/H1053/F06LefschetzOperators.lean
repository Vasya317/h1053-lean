module

public import PublicationFormalization.H1053.F06UpperLayerAssembly

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- All standard monomials, without restriction to one layer. -/
public abbrev F06BoxIndex (cap : F06Exponent n) := ∀ i : Fin n, Fin (cap i + 1)

@[expose] public def f06BoxDegree {cap : F06Exponent n} (e : F06BoxIndex cap) : Nat :=
  ∑ i, (e i).val

public def f06BoxPrev {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n) : F06BoxIndex cap :=
  Function.update e i ⟨(e i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (e i).isLt⟩

public def f06BoxNext {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n)
    (h : (e i).val < cap i) : F06BoxIndex cap := Function.update e i ⟨(e i).val + 1, by omega⟩

private theorem prev_self {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n) :
    (f06BoxPrev e i i).val = (e i).val - 1 := by
  simp [f06BoxPrev]

private theorem next_self {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n)
    (h : (e i).val < cap i) : (f06BoxNext e i h i).val = (e i).val + 1 := by
  simp [f06BoxNext]

private theorem prev_off {cap : F06Exponent n} (e : F06BoxIndex cap) {i j : Fin n} (h : j ≠ i) :
    f06BoxPrev e i j = e j := Function.update_of_ne h _ _

private theorem next_off {cap : F06Exponent n} (e : F06BoxIndex cap) {i j : Fin n}
    (h : j ≠ i) (hb : (e i).val < cap i) : f06BoxNext e i hb j = e j := Function.update_of_ne h _ _

private theorem prev_next {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n)
    (h : (e i).val < cap i) : f06BoxPrev (f06BoxNext e i h) i = e := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    rw [prev_self, next_self]
    omega
  · rw [prev_off _ hj, next_off _ hj]

private theorem next_prev {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n)
    (he : 0 < (e i).val) (h : (f06BoxPrev e i i).val < cap i) :
    f06BoxNext (f06BoxPrev e i) i h = e := by
  funext j
  by_cases hj : j = i
  · subst j
    apply Fin.ext
    rw [next_self, prev_self]
    omega
  · rw [next_off _ hj, prev_off _ hj]

/-- Multiplication by x_i in the truncated coefficient space. The
formula reads the predecessor coefficient, or zero on the bottom face. -/
@[expose] public def f06RaiseAxis (cap : F06Exponent n) (i : Fin n) :
    (F06BoxIndex cap → K) →ₗ[K] (F06BoxIndex cap → K) :=
  LinearMap.pi fun e => if 0 < (e i).val then LinearMap.proj (f06BoxPrev e i) else 0

/-- The standard opposite sl2 operator: its e-coordinate reads the
successor coefficient with multiplier (e_i+1)(cap_i-e_i). -/
@[expose] public def f06LowerAxis (cap : F06Exponent n) (i : Fin n) :
    (F06BoxIndex cap → K) →ₗ[K] (F06BoxIndex cap → K) :=
  LinearMap.pi fun e => if h : (e i).val < cap i then
    ((((e i).val : K) + 1) * ((cap i : K) - (e i).val)) •
      (LinearMap.proj (f06BoxNext e i h) : (F06BoxIndex cap → K) →ₗ[K] K)
    else 0

public theorem f06RaiseAxis_apply (cap : F06Exponent n) (i : Fin n)
    (v : F06BoxIndex cap → K) (e : F06BoxIndex cap) :
    f06RaiseAxis cap i v e = if 0 < (e i).val then v (f06BoxPrev e i) else 0 := by
  change ((if 0 < (e i).val then LinearMap.proj (f06BoxPrev e i) else 0 :
    (F06BoxIndex cap → K) →ₗ[K] K) v) = _
  by_cases h : 0 < (e i).val
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

public theorem f06LowerAxis_apply (cap : F06Exponent n) (i : Fin n)
    (v : F06BoxIndex cap → K) (e : F06BoxIndex cap) :
    f06LowerAxis cap i v e = if h : (e i).val < cap i then
      (((e i).val : K) + 1) * ((cap i : K) - (e i).val) * v (f06BoxNext e i h) else 0 := by
  change ((if h : (e i).val < cap i then
    ((((e i).val : K) + 1) * ((cap i : K) - (e i).val)) • LinearMap.proj (f06BoxNext e i h)
    else 0 : (F06BoxIndex cap → K) →ₗ[K] K) v) = _
  by_cases h : (e i).val < cap i
  · rw [dite_eq_left h, dite_eq_left h, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  · rw [dite_eq_right h, dite_eq_right h]; rfl

/-- The same-axis commutator includes the two endpoint cases: at the
top the first composition vanishes, at the bottom the second vanishes. -/
public theorem f06AxisCommutator (cap : F06Exponent n) (i : Fin n)
    (v : F06BoxIndex cap → K) (e : F06BoxIndex cap) :
    f06LowerAxis cap i (f06RaiseAxis cap i v) e - f06RaiseAxis cap i (f06LowerAxis cap i v) e =
      ((cap i : K) - 2 * (e i).val) * v e := by
  have hlt := (e i).isLt
  have h₁ : f06LowerAxis cap i (f06RaiseAxis cap i v) e =
      (((e i).val : K) + 1) * ((cap i : K) - (e i).val) * v e := by
    rw [f06LowerAxis_apply]
    by_cases he : (e i).val < cap i
    · rw [dite_eq_left he, f06RaiseAxis_apply, next_self, ite_eq_left (by omega), prev_next]
    · have h : (e i).val = cap i := by omega
      rw [dite_eq_right he, h]
      ring
  have h₂ : f06RaiseAxis cap i (f06LowerAxis cap i v) e =
      ((e i).val : K) * ((cap i : K) - (e i).val + 1) * v e := by
    rw [f06RaiseAxis_apply]
    by_cases he : 0 < (e i).val
    · have hl : (f06BoxPrev e i i).val < cap i := by rw [prev_self]; omega
      rw [ite_eq_left he, f06LowerAxis_apply, dite_eq_left hl, next_prev e i he,
        prev_self, Nat.cast_sub (by omega)]
      ring
    · have h : (e i).val = 0 := by omega
      rw [ite_eq_right he, h]
      ring
  rw [h₁, h₂]
  ring

private theorem prev_next_cross {cap : F06Exponent n} (e : F06BoxIndex cap)
    (i j : Fin n) (hij : i ≠ j) (hi : (e i).val < cap i)
    (h' : (f06BoxPrev e j i).val < cap i) :
    f06BoxPrev (f06BoxNext e i hi) j = f06BoxNext (f06BoxPrev e j) i h' := by
  funext a
  by_cases ha : a = i
  · subst a
    apply Fin.ext
    rw [prev_off _ hij, next_self, next_self, prev_off _ hij]
  · by_cases hb : a = j
    · subst a
      apply Fin.ext
      rw [next_off _ hij.symm, prev_self, prev_self, next_off _ hij.symm]
    · rw [prev_off _ hb, next_off _ ha, next_off _ ha, prev_off _ hb]

/-- Off-diagonal commutators are zero, including if either direction
hits a truncation face. -/
public theorem f06CrossAxisCommute (cap : F06Exponent n) (i j : Fin n) (hij : i ≠ j)
    (v : F06BoxIndex cap → K) (e : F06BoxIndex cap) :
    f06LowerAxis cap i (f06RaiseAxis cap j v) e = f06RaiseAxis cap j (f06LowerAxis cap i v) e := by
  rw [f06LowerAxis_apply, f06RaiseAxis_apply]
  by_cases hi : (e i).val < cap i
  · rw [dite_eq_left hi, f06RaiseAxis_apply]
    by_cases hj : 0 < (e j).val
    · have h' : (f06BoxPrev e j i).val < cap i := by rwa [prev_off _ hij]
      have hj' : 0 < (f06BoxNext e i hi j).val := by rwa [next_off _ hij.symm]
      rw [ite_eq_left hj, ite_eq_left hj', f06LowerAxis_apply, dite_eq_left h', prev_next_cross e i j hij,
        prev_off _ hij]
    · have hj' : ¬ 0 < (f06BoxNext e i hi j).val := by rwa [next_off _ hij.symm]
      rw [ite_eq_right hj, ite_eq_right hj', mul_zero]
  · rw [dite_eq_right hi]
    by_cases hj : 0 < (e j).val
    · have h' : ¬ (f06BoxPrev e j i).val < cap i := by rwa [prev_off _ hij]
      rw [ite_eq_left hj, f06LowerAxis_apply, dite_eq_right h']
    · rw [ite_eq_right hj]

@[expose] public def f06Raise (cap : F06Exponent n) :
    (F06BoxIndex cap → K) →ₗ[K] (F06BoxIndex cap → K) := ∑ i, f06RaiseAxis cap i

@[expose] public def f06Lower (cap : F06Exponent n) :
    (F06BoxIndex cap → K) →ₗ[K] (F06BoxIndex cap → K) := ∑ i, f06LowerAxis cap i

/-- The complete commutator for the product of all chains. The scalar
on the degree-d layer is the integer N-2d (cast into the field). -/
public theorem f06LefschetzCommutator (cap : F06Exponent n)
    (v : F06BoxIndex cap → K) (e : F06BoxIndex cap) :
    f06Lower cap (f06Raise cap v) e - f06Raise cap (f06Lower cap v) e =
      ((f06Weight cap : K) - 2 * (f06BoxDegree e : K)) * v e := by
  classical
  have hl : f06Lower cap (f06Raise cap v) e =
      ∑ i, ∑ j, f06LowerAxis cap i (f06RaiseAxis cap j v) e := by
    simp only [f06Raise, f06Lower, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    rw [Finset.sum_comm]
  have hr : f06Raise cap (f06Lower cap v) e =
      ∑ i, ∑ j, f06RaiseAxis cap j (f06LowerAxis cap i v) e := by
    simp only [f06Raise, f06Lower, LinearMap.sum_apply, Finset.sum_apply, map_sum]
  rw [hl, hr, ← Finset.sum_sub_distrib]
  have h (i : Fin n) : (∑ j, f06LowerAxis cap i (f06RaiseAxis cap j v) e) -
      (∑ j, f06RaiseAxis cap j (f06LowerAxis cap i v) e) =
      ((cap i : K) - 2 * (e i).val) * v e := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · exact f06AxisCommutator cap i v e
    · intro j _ hj
      rw [f06CrossAxisCommute cap i j hj.symm, sub_self]
    · simp
  simp_rw [h]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [f06Weight, f06BoxDegree, Nat.cast_sum]

/-- The box has precisely the exponent vectors used in the manuscript's
cap quotient. -/
public noncomputable def f06BoxExponent {cap : F06Exponent n} (e : F06BoxIndex cap) : F06Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

public theorem f06BoxExponent_apply {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n) :
    f06BoxExponent e i = (e i).val := by simp [f06BoxExponent]

public theorem f06BoxExponent_injective (cap : F06Exponent n) :
    Function.Injective (f06BoxExponent (cap := cap)) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [f06BoxExponent_apply] using congrArg (fun p : F06Exponent n => p i) h

public theorem f06BoxExponent_le {cap : F06Exponent n} (e : F06BoxIndex cap) :
    f06BoxExponent e ≤ cap := by
  intro i
  rw [f06BoxExponent_apply]
  exact Nat.le_of_lt_succ (e i).isLt

public theorem f06BoxExponent_weight {cap : F06Exponent n} (e : F06BoxIndex cap) :
    f06Weight (f06BoxExponent e) = f06BoxDegree e := by
  simp only [f06Weight, f06BoxDegree, f06BoxExponent_apply]

/-- Polynomial representative of all cap coordinates. -/
@[expose] public noncomputable def f06BoxRepresentative (cap : F06Exponent n) (v : F06BoxIndex cap → K) :
    MvPolynomial (Fin n) K := ∑ e, MvPolynomial.monomial (f06BoxExponent e) (v e)

public theorem f06BoxRepresentative_coeff (cap : F06Exponent n) (v : F06BoxIndex cap → K)
    (e : F06BoxIndex cap) : (f06BoxRepresentative cap v).coeff (f06BoxExponent e) = v e := by
  classical
  rw [f06BoxRepresentative, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hbe
    simp only [MvPolynomial.coeff_monomial]
    rw [ite_eq_right (fun h => hbe (f06BoxExponent_injective cap h))]
  · simp

private theorem exponent_prev {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n) :
    f06BoxExponent (f06BoxPrev e i) = f06BoxExponent e - Finsupp.single i 1 := by
  apply Finsupp.ext
  intro j
  rw [Finsupp.tsub_apply, f06BoxExponent_apply, f06BoxExponent_apply]
  by_cases h : j = i
  · subst j
    rw [prev_self, Finsupp.single_eq_same]
  · rw [prev_off _ h, Finsupp.single_eq_of_ne h, Nat.sub_zero]

public theorem f06RaiseAxis_coefficient (cap : F06Exponent n) (i : Fin n)
    (v : F06BoxIndex cap → K) (e : F06BoxIndex cap) :
    f06RaiseAxis cap i v e = (MvPolynomial.X i * f06BoxRepresentative cap v).coeff (f06BoxExponent e) := by
  classical
  rw [f06RaiseAxis_apply, MvPolynomial.coeff_X_mul']
  by_cases h : 0 < (e i).val
  · have hi : i ∈ (f06BoxExponent e).support := Finsupp.mem_support_iff.mpr (by
      rw [f06BoxExponent_apply]; exact Nat.ne_of_gt h)
    rw [ite_eq_left h, ite_eq_left hi, ← exponent_prev, f06BoxRepresentative_coeff]
  · have hi : i ∉ (f06BoxExponent e).support := fun hm => h (by
      have hne := Finsupp.mem_support_iff.mp hm
      rw [f06BoxExponent_apply] at hne
      exact Nat.pos_of_ne_zero hne)
    rw [ite_eq_right h, ite_eq_right hi]

/-- The sum of the coordinate raising operators is exactly multiplication
by the linear form ∑ x_i followed by reduction in the power quotient. -/
public theorem f06Raise_normalForm (cap : F06Exponent n) (v : F06BoxIndex cap → K) :
    f06BoxRepresentative cap (f06Raise cap v) =
      f06NormalForm cap ((∑ i : Fin n, MvPolynomial.X i) * f06BoxRepresentative cap v) := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [f06NormalFormCoeff]
  by_cases h : a ≤ cap
  · let e : F06BoxIndex cap := fun i => ⟨a i, Nat.lt_succ_of_le (h i)⟩
    have he : f06BoxExponent e = a := Finsupp.ext (fun i => f06BoxExponent_apply e i)
    rw [ite_eq_left h, ← he, f06BoxRepresentative_coeff, Finset.sum_mul, MvPolynomial.coeff_sum]
    simp only [f06Raise, LinearMap.sum_apply, Finset.sum_apply, f06RaiseAxis_coefficient]
  · rw [ite_eq_right h, f06BoxRepresentative, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro e _
    simp only [MvPolynomial.coeff_monomial]
    rw [ite_eq_right (fun he : f06BoxExponent e = a => h (he ▸ f06BoxExponent_le e))]

@[expose] public def F06BoxHomogeneous {cap : F06Exponent n} (d : Nat) (v : F06BoxIndex cap → K) : Prop :=
  ∀ e, f06BoxDegree e ≠ d → v e = 0

private theorem prev_degree {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n)
    (hi : 0 < (e i).val) : f06BoxDegree (f06BoxPrev e i) + 1 = f06BoxDegree e := by
  have he : Finsupp.single i 1 ≤ f06BoxExponent e := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [Finsupp.single_eq_same, f06BoxExponent_apply]
      exact hi
    · rw [Finsupp.single_eq_of_ne hj]
      exact Nat.zero_le _
  rw [← f06BoxExponent_weight, ← f06BoxExponent_weight, exponent_prev, f06WeightSub _ _ he,
    f06Weight_single]
  have h := Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).val)) (Finset.mem_univ i)
  change (e i).val ≤ f06BoxDegree e at h
  rw [f06BoxExponent_weight]
  omega

public theorem f06Raise_homogeneous (cap : F06Exponent n) (d : Nat)
    {v : F06BoxIndex cap → K} (hv : F06BoxHomogeneous d v) : F06BoxHomogeneous (d + 1) (f06Raise cap v) := by
  intro e he
  simp only [f06Raise, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [f06RaiseAxis_apply]
  by_cases hi : 0 < (e i).val
  · rw [ite_eq_left hi]
    exact hv _ (fun h => he ((prev_degree e i hi).symm.trans (congrArg (· + 1) h)))
  · rw [ite_eq_right hi]

public theorem f06Raise_pow_homogeneous (cap : F06Exponent n) (d k : Nat)
    {v : F06BoxIndex cap → K} (hv : F06BoxHomogeneous d v) :
    F06BoxHomogeneous (d + k) (((f06Raise cap)^k : Module.End K _) v) := by
  induction k with
  | zero => simpa only [pow_zero, one_apply_eq_self, Nat.add_zero] using hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact f06Raise_homogeneous cap (d + k) ih

private theorem commutator_homogeneous (cap : F06Exponent n) (d : Nat)
    {v : F06BoxIndex cap → K} (hv : F06BoxHomogeneous d v) :
    f06Lower cap (f06Raise cap v) = f06Raise cap (f06Lower cap v) +
      ((f06Weight cap : K) - 2 * d) • v := by
  funext e
  have he := f06LefschetzCommutator cap v e
  change _ = _ + ((f06Weight cap : K) - 2 * d) * v e
  apply sub_eq_iff_eq_add'.mp
  by_cases hd : f06BoxDegree e = d
  · rwa [hd] at he
  · simpa only [hv e hd, mul_zero] using he

/-- The commutator iterates with the exact arithmetic multiplier
`(k+1)(N-2d-k)`. This is the identity needed for primitive strings. -/
public theorem f06LefschetzPowerCommutator (cap : F06Exponent n) (d k : Nat)
    {v : F06BoxIndex cap → K} (hv : F06BoxHomogeneous d v) :
    let U : Module.End K (F06BoxIndex cap → K) := f06Raise cap
    let D : Module.End K (F06BoxIndex cap → K) := f06Lower cap
    D ((U ^ (k + 1)) v) = (U ^ (k + 1)) (D v) +
      (((k : K) + 1) * ((f06Weight cap : K) - 2 * d - k)) • ((U ^ k) v) := by
  dsimp only
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, one_apply_eq_self, Nat.cast_zero, zero_add, sub_zero, one_mul]
      using commutator_homogeneous cap d hv
  | succ k ih =>
    have hs := f06Raise_pow_homogeneous cap d (k + 1) hv
    rw [show (f06Raise cap : Module.End K _) ^ (k.succ + 1) =
      f06Raise cap * f06Raise cap ^ (k + 1) from pow_succ' _ _, mul_apply_eq_comp,
      commutator_homogeneous cap (d + (k + 1)) hs, ih, map_add, map_smul]
    have happ (j : Nat) (z : F06BoxIndex cap → K) :
        f06Raise cap ((f06Raise cap ^ j : Module.End K _) z) = (f06Raise cap ^ (j + 1) : Module.End K _) z := by
      rw [pow_succ', mul_apply_eq_comp]
    simp_rw [mul_apply_eq_comp, happ]
    rw [add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- Every nonzero primitive vector of degree d survives raising through
the complementary degree N-d, in any characteristic-zero field. The
remaining Lefschetz step is to cover the homogeneous layer by strings. -/
public theorem f06PrimitiveRaise_ne_zero [CharZero K] (cap : F06Exponent n) (d k : Nat)
    {v : F06BoxIndex cap → K} (hV : F06BoxHomogeneous d v) (hv : v ≠ 0)
    (hD : f06Lower cap v = 0) (hk : 2 * d + k ≤ f06Weight cap) :
    ((f06Raise cap)^k : Module.End K _) v ≠ 0 := by
  induction k with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hv
  | succ k ih =>
    have hk' : 2 * d + k ≤ f06Weight cap := by omega
    intro hzero
    have h := f06LefschetzPowerCommutator cap d k hV
    dsimp only at h
    rw [show k + 1 = k.succ from rfl, hzero, map_zero, hD, map_zero, zero_add] at h
    have hcoef : (((k : K) + 1) * ((f06Weight cap : K) - 2 * d - k)) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (Nat.succ_ne_zero k)
      · have hsub : 0 < f06Weight cap - (2 * d + k) := by omega
        have h' : ((f06Weight cap - (2 * d + k) : Nat) : K) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hsub)
        rw [Nat.cast_sub hk', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sub_add_eq_sub_sub] at h'
        exact h'
    exact ih hk' (smul_eq_zero.mp h.symm |>.resolve_left hcoef)

/-- The actual quotient class after k steps equals the class obtained
by multiplying by the kth power of the linear Lefschetz element. -/
public theorem f06Raise_pow_quotient (cap : F06Exponent n) (k : Nat) (v : F06BoxIndex cap → K) :
    let π := Ideal.Quotient.mk (f06CapIdeal (R := K) cap)
    π (f06BoxRepresentative cap (((f06Raise cap)^k : Module.End K _) v)) =
      (π (∑ i : Fin n, MvPolynomial.X i)) ^ k * π (f06BoxRepresentative cap v) := by
  dsimp only
  induction k with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, f06Raise_normalForm, f06NormalForm_sameClass, map_mul,
      ih, pow_succ', mul_assoc]

private theorem next_degree {cap : F06Exponent n} (e : F06BoxIndex cap) (i : Fin n)
    (hi : (e i).val < cap i) : f06BoxDegree (f06BoxNext e i hi) = f06BoxDegree e + 1 := by
  have he : f06BoxExponent (f06BoxNext e i hi) = f06BoxExponent e + Finsupp.single i 1 := by
    apply Finsupp.ext
    intro j
    rw [Finsupp.add_apply, f06BoxExponent_apply, f06BoxExponent_apply]
    by_cases hj : j = i
    · subst j
      rw [next_self, Finsupp.single_eq_same]
    · rw [next_off _ hj, Finsupp.single_eq_of_ne hj]
      exact (Nat.add_zero ((e j).val)).symm
  rw [← f06BoxExponent_weight, he, f06Weight_add, f06BoxExponent_weight, f06Weight_single]

public theorem f06Lower_homogeneous (cap : F06Exponent n) (d : Nat)
    {v : F06BoxIndex cap → K} (hv : F06BoxHomogeneous (d + 1) v) : F06BoxHomogeneous d (f06Lower cap v) := by
  intro e he
  simp only [f06Lower, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [f06LowerAxis_apply]
  by_cases hi : (e i).val < cap i
  · rw [dite_eq_left hi, hv _ (by rw [next_degree]; omega), mul_zero]
  · rw [dite_eq_right hi]

public theorem f06Lower_bottom (cap : F06Exponent n) {v : F06BoxIndex cap → K}
    (hv : F06BoxHomogeneous 0 v) : f06Lower cap v = 0 := by
  funext e
  change f06Lower cap v e = 0
  simp only [f06Lower, LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [f06LowerAxis_apply]
  by_cases hi : (e i).val < cap i
  · rw [dite_eq_left hi, hv _ (by rw [next_degree]; omega), mul_zero]
  · rw [dite_eq_right hi]

/-- Low-side strong Lefschetz for the whole homogenous coefficient layer.
If U^k v vanishes, then U^(k+1) D v vanishes by the commutator, so induction
on the source degree makes v primitive. The primitive result forces v=0.
This avoids any use of a semisimplicity or characteristic-zero ordering
assumption on the coefficient field. -/
public theorem f06Raise_pow_eq_zero_lowSide [CharZero K] (cap : F06Exponent n) (d k : Nat)
    {v : F06BoxIndex cap → K} (hv : F06BoxHomogeneous d v)
    (hk : 2 * d + k ≤ f06Weight cap) (hz : ((f06Raise cap)^k : Module.End K _) v = 0) : v = 0 := by
  induction d generalizing k v with
  | zero =>
    by_contra hne
    exact f06PrimitiveRaise_ne_zero cap 0 k hv hne (f06Lower_bottom cap hv) hk hz
  | succ d ih =>
    have hnext : ((f06Raise cap)^(k + 1) : Module.End K _) v = 0 := by
      rw [pow_succ', mul_apply_eq_comp, hz, map_zero]
    have h := f06LefschetzPowerCommutator cap (d + 1) k hv
    dsimp only at h
    rw [hnext, map_zero, hz, smul_zero, add_zero] at h
    have hD : f06Lower cap v = 0 :=
      ih (k + 1) (f06Lower_homogeneous cap d hv) (by omega) h.symm
    by_contra hne
    exact f06PrimitiveRaise_ne_zero cap (d + 1) k hv hne hD hk hz

/-- The corresponding zero implication in the actual polynomial quotient,
not only in a representation of the raising operator. -/
public theorem f06Lefschetz_pow_eq_zero_lowSide [CharZero K] (cap : F06Exponent n) (d k : Nat)
    {v : F06BoxIndex cap → K} (hv : F06BoxHomogeneous d v) (hk : 2 * d + k ≤ f06Weight cap)
    (hz : (Ideal.Quotient.mk (f06CapIdeal (R := K) cap) (∑ i : Fin n, MvPolynomial.X i)) ^ k *
      Ideal.Quotient.mk (f06CapIdeal cap) (f06BoxRepresentative cap v) = 0) : v = 0 := by
  apply f06Raise_pow_eq_zero_lowSide cap d k hv hk
  rw [← f06Raise_pow_quotient cap k v, Ideal.Quotient.eq_zero_iff_mem] at hz
  funext e
  have he := (f06MemCapIdealIff cap _).mp hz (f06BoxExponent e) (f06BoxExponent_le e)
  rwa [f06BoxRepresentative_coeff] at he

end PublicationFormalization.H1053
