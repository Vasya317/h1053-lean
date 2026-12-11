module

public import PublicationFormalization.H1053.F03FinitePathCoupling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- Positions in one row of a word contingency table. -/
@[expose] public def f03RowPositions {α ℓ : Type*} [Fintype α] [DecidableEq ℓ]
    (x : α → ℓ) (r : ℓ) : Finset α := Finset.univ.filter (fun i => x i = r)

/-- The entry of the contingency table of two words. -/
@[expose] public def f03ContingencyEntry {α ℓ m : Type*} [Fintype α]
    [DecidableEq ℓ] [DecidableEq m] (x : α → ℓ) (y : α → m) (r : ℓ) (v : m) : Nat :=
  ((f03RowPositions x r).filter (fun i => y i = v)).card

public theorem f03ContingencyEntry_perm {α ℓ m : Type*} [Fintype α]
    [DecidableEq ℓ] [DecidableEq m] (x : α → ℓ) (y : α → m) (p : Equiv.Perm α) (r : ℓ) (v : m) :
    f03ContingencyEntry (x ∘ p) (y ∘ p) r v = f03ContingencyEntry x y r v := by
  unfold f03ContingencyEntry f03RowPositions
  apply Finset.card_bij (fun i _ => p i)
  · intro i hi
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] using hi
  · intro i _ j _ eq
    exact p.injective eq
  · intro j hj
    refine ⟨p.symm j,?_,p.apply_symm_apply j⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Equiv.apply_symm_apply] using hj

public theorem f03RowPositions_card_perm {α ℓ : Type*} [Fintype α] [DecidableEq ℓ]
    (x : α → ℓ) (p : Equiv.Perm α) (r : ℓ) :
    (f03RowPositions (x ∘ p) r).card = (f03RowPositions x r).card := by
  unfold f03RowPositions
  apply Finset.card_bij (fun i _ => p i)
  · intro i hi
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] using hi
  · intro i _ j _ h
    exact p.injective h
  · intro j hj
    refine ⟨p.symm j,?_,p.apply_symm_apply j⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Equiv.apply_symm_apply] using hj

private theorem swap_preserves {α ℓ : Type*} [DecidableEq α] (x : α → ℓ)
    {i j : α} (h : x i = x j) (k : α) : x (Equiv.swap i j k) = x k := by
  by_cases hi : k=i
  · subst k
    simpa only [Equiv.swap_apply_left] using h.symm
  by_cases hj : k=j
  · subst k
    simpa only [Equiv.swap_apply_right] using h
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

section Contingency

variable {α ℓ m : Type*} [Fintype α] [DecidableEq α] [Fintype ℓ] [DecidableEq ℓ]
  [Fintype m] [DecidableEq m]
variable (y₀ : α → m) [Fintype (F03WordOrbit y₀)]

/-- All intermediate words in the given orbit with the prescribed
table relative to the fixed first word. -/
@[expose] public def f03ContingencyFiber (x : α → ℓ) (T : ℓ → m → Nat) :
    Finset (F03WordOrbit y₀) :=
  Finset.univ.filter (fun y => ∀ r v, f03ContingencyEntry x y.val r v = T r v)

omit [DecidableEq α] in
private theorem fiber_perm_same_row (x : α → ℓ) (T : ℓ → m → Nat)
    (p : Equiv.Perm α) (h : x ∘ p = x) (y : F03WordOrbit y₀) :
    f03OrbitPermute y₀ p y ∈ f03ContingencyFiber y₀ x T ↔
      y ∈ f03ContingencyFiber y₀ x T := by
  simp only [f03ContingencyFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  have hy : (f03OrbitPermute y₀ p y).val = y.val ∘ p := rfl
  simp only [hy]
  have hh (r : ℓ) (v : m) :
      f03ContingencyEntry x (y.val ∘ p) r v = f03ContingencyEntry x y.val r v := by
    calc
      _ = f03ContingencyEntry (x ∘ p) (y.val ∘ p) r v := by rw [h]
      _ = _ := f03ContingencyEntry_perm x y.val p r v
  simp only [hh]

private def pairCount (C : Finset (F03WordOrbit y₀)) (i j : α) (v : m) : Nat :=
  (C.filter (fun y => y.val i = v ∧ y.val j = v)).card

private theorem pairCount_same_rows (x : α → ℓ) (T : ℓ → m → Nat)
    (i j i' j' : α) (hij : x i ≠ x j) (hi : x i = x i') (hj : x j = x j') (v : m) :
    pairCount y₀ (f03ContingencyFiber y₀ x T) i' j' v =
      pairCount y₀ (f03ContingencyFiber y₀ x T) i j v := by
  let p : Equiv.Perm α := Equiv.swap i i' * Equiv.swap j j'
  have hpres : x ∘ p = x := by
    funext k
    change x (Equiv.swap i i' (Equiv.swap j j' k)) = x k
    rw [swap_preserves x hi,swap_preserves x hj]
  have hnone1 : i ≠ j := fun h => hij (congrArg x h)
  have hnone2 : i ≠ j' := fun h => hij ((congrArg x h).trans hj.symm)
  have hnone3 : j' ≠ i := hnone2.symm
  have hnone4 : j' ≠ i' := fun h => hij (hi.trans ((congrArg x h).symm.trans hj.symm))
  have hp : p i = i' := by
    change Equiv.swap i i' (Equiv.swap j j' i) = _
    rw [Equiv.swap_apply_of_ne_of_ne hnone1 hnone2,Equiv.swap_apply_left]
  have hq : p j = j' := by
    change Equiv.swap i i' (Equiv.swap j j' j) = _
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hnone3 hnone4]
  let e := f03OrbitPermute y₀ p
  have hmem (y : F03WordOrbit y₀) :
      e y ∈ (f03ContingencyFiber y₀ x T).filter (fun z => z.val i = v ∧ z.val j = v) ↔
      y ∈ (f03ContingencyFiber y₀ x T).filter (fun z => z.val i' = v ∧ z.val j' = v) := by
    simp only [Finset.mem_filter,e,fiber_perm_same_row y₀ x T p hpres,f03OrbitPermute_apply,hp,hq]
  unfold pairCount
  apply Finset.card_bij (fun y _ => e y)
  · intro y hy
    exact (hmem y).mpr hy
  · intro u _ w _ h
    exact e.injective h
  · intro y hy
    have hh := e.apply_symm_apply y
    have hy' : e (e.symm y) ∈ (f03ContingencyFiber y₀ x T).filter
        (fun z => z.val i = v ∧ z.val j = v) := by
      rw [hh]
      exact hy
    exact ⟨e.symm y,(hmem (e.symm y)).mp hy',hh⟩

/-- Exact number of compatible intermediate words which take value (v)
at two specified positions in different rows, after clearing the row
sizes. The proof double-counts triples of one word and two positions. -/
public theorem f03Contingency_pairCard (x : α → ℓ) (T : ℓ → m → Nat)
    (i j : α) (hij : x i ≠ x j) (v : m) :
    let C := f03ContingencyFiber y₀ x T
    ((f03RowPositions x (x i)).card*(f03RowPositions x (x j)).card) *
      (C.filter (fun y => y.val i = v ∧ y.val j = v)).card =
      C.card * (T (x i) v * T (x j) v) := by
  intro C
  let R := f03RowPositions x (x i)
  let S := f03RowPositions x (x j)
  have hcount (k l : α) (hk : k ∈ R) (hl : l ∈ S) :
      pairCount y₀ C k l v = pairCount y₀ C i j v := by
    have h1 : x k = x i := (Finset.mem_filter.mp hk).2
    have h2 : x l = x j := (Finset.mem_filter.mp hl).2
    exact pairCount_same_rows y₀ x T i j k l hij h1.symm h2.symm v
  have hsum (k l : α) : pairCount y₀ C k l v =
      ∑ y ∈ C, if y.val k = v ∧ y.val l = v then (1 : Nat) else 0 := by
    simp only [pairCount,Finset.sum_boole,Nat.cast_id]
  change (R.card*S.card)*pairCount y₀ C i j v = _
  calc
    _ = ∑ k ∈ R, ∑ l ∈ S, pairCount y₀ C k l v := by
      have hinner (k : α) (hk : k ∈ R) :
          (∑ l ∈ S, pairCount y₀ C k l v) = S.card * pairCount y₀ C i j v := by
        calc
          _ = ∑ _l ∈ S, pairCount y₀ C i j v :=
            Finset.sum_congr rfl (fun l hl => hcount k l hk hl)
          _ = _ := by simp
      rw [show (∑ k ∈ R, ∑ l ∈ S, pairCount y₀ C k l v) =
          ∑ _k ∈ R, S.card * pairCount y₀ C i j v from Finset.sum_congr rfl hinner]
      simp [Nat.mul_assoc]
    _ = ∑ y ∈ C, ∑ k ∈ R, ∑ l ∈ S, if y.val k=v ∧ y.val l=v then (1 : Nat) else 0 := by
      simp only [hsum]
      calc
        _ = ∑ k ∈ R, ∑ y ∈ C, ∑ l ∈ S, if y.val k=v ∧ y.val l=v then (1 : Nat) else 0 :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      have htable (y : F03WordOrbit y₀) (hy : y ∈ C) (r : ℓ) :
          f03ContingencyEntry x y.val r v = T r v :=
        (Finset.mem_filter.mp hy).2 r v
      have hrow (y : F03WordOrbit y₀) (hy : y ∈ C) :
          (∑ k ∈ R, ∑ l ∈ S, if y.val k=v ∧ y.val l=v then (1 : Nat) else 0) =
            T (x i) v * T (x j) v := by
        calc
          _ = (∑ k ∈ R, if y.val k=v then (1 : Nat) else 0) *
              (∑ l ∈ S, if y.val l=v then (1 : Nat) else 0) := by
            rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro l _
            by_cases h1 : y.val k=v <;> by_cases h2 : y.val l=v <;> simp [h1,h2]
          _ = _ := by
            simp only [Finset.sum_boole,Nat.cast_id]
            exact congrArg₂ Nat.mul (htable y hy (x i)) (htable y hy (x j))
      rw [show (∑ y ∈ C, ∑ k ∈ R, ∑ l ∈ S, if y.val k=v ∧ y.val l=v then (1 : Nat) else 0) =
          ∑ _y ∈ C, T (x i) v * T (x j) v from Finset.sum_congr rfl hrow]
      simp

/-- Sum the disjoint cases in which the two intermediate values equal
the same symbol. -/
public theorem f03Contingency_equalCard (x : α → ℓ) (T : ℓ → m → Nat)
    (i j : α) (hij : x i ≠ x j) :
    let C := f03ContingencyFiber y₀ x T
    ((f03RowPositions x (x i)).card*(f03RowPositions x (x j)).card) *
      (C.filter (fun y => y.val i = y.val j)).card =
      C.card * ∑ v, T (x i) v * T (x j) v := by
  intro C
  have hsingle (q : F03WordOrbit y₀) :
      (if q.val i=q.val j then (1 : Nat) else 0) =
      ∑ v, if q.val i=v ∧ q.val j=v then (1 : Nat) else 0 := by
    rw [Finset.sum_eq_single (q.val i)]
    · simp [eq_comm]
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  have hcount : (C.filter (fun y => y.val i = y.val j)).card = ∑ v, pairCount y₀ C i j v := by
    calc
      _ = ∑ y ∈ C, if y.val i=y.val j then (1 : Nat) else 0 := by
        simp only [Finset.sum_boole,Nat.cast_id]
      _ = ∑ y ∈ C, ∑ v, if y.val i=v ∧ y.val j=v then (1 : Nat) else 0 :=
        Finset.sum_congr rfl (fun y _ => hsingle y)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_boole,Nat.cast_id,pairCount]
  rw [hcount,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => f03Contingency_pairCard y₀ x T i j hij v)

omit [Fintype α] [Fintype m] [DecidableEq m] [Fintype (F03WordOrbit y₀)] in
/-- A swap fixes the intermediate word precisely when the two
intermediate letters coincide. -/
public theorem f03OrbitSwap_fixed_iff (i j : α) (y : F03WordOrbit y₀) :
    f03OrbitPermute y₀ (Equiv.swap i j) y = y ↔ y.val i = y.val j := by
  constructor
  · intro h
    have hh := congrArg (fun z : F03WordOrbit y₀ => z.val i) h
    simpa only [f03OrbitPermute_apply,Equiv.swap_apply_left] using hh.symm
  · intro h
    apply Subtype.ext
    funext k
    exact swap_preserves y.val h k

/-- The exact fixed-word probability equals the dot product of the two
normalized rows, as used by the manuscript's contraction certificate. -/
public theorem f03Contingency_fixedRate (x : α → ℓ) (T : ℓ → m → Nat)
    (i j : α) (hij : x i ≠ x j) (hC : (f03ContingencyFiber y₀ x T).Nonempty) :
    let C := f03ContingencyFiber y₀ x T
    (((C.filter (fun y => y.val i=y.val j)).card : ℝ) / (C.card : ℝ)) =
      ∑ v, ((T (x i) v : ℝ)/((f03RowPositions x (x i)).card : ℝ)) *
        ((T (x j) v : ℝ)/((f03RowPositions x (x j)).card : ℝ)) := by
  intro C
  let r : ℝ := (f03RowPositions x (x i)).card
  let s : ℝ := (f03RowPositions x (x j)).card
  have hr : r ≠ 0 := Nat.cast_ne_zero.mpr
    (show (f03RowPositions x (x i)).Nonempty from ⟨i,by simp [f03RowPositions]⟩).card_ne_zero
  have hs : s ≠ 0 := Nat.cast_ne_zero.mpr
    (show (f03RowPositions x (x j)).Nonempty from ⟨j,by simp [f03RowPositions]⟩).card_ne_zero
  have hn : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
  have he : r*s*((C.filter (fun y => y.val i=y.val j)).card : ℝ) =
      (C.card : ℝ) * ∑ v, (T (x i) v : ℝ) * (T (x j) v : ℝ) := by
    dsimp only [r,s]
    exact_mod_cast f03Contingency_equalCard y₀ x T i j hij
  have hsum : (∑ v, ((T (x i) v : ℝ)/r)*((T (x j) v : ℝ)/s)) =
      (∑ v, (T (x i) v : ℝ)*(T (x j) v : ℝ))/(r*s) := by
    simp only [div_eq_mul_inv,Finset.sum_mul,mul_inv_rev]
    apply Finset.sum_congr rfl
    intro v _
    ring
  change _ = (∑ v, ((T (x i) v : ℝ)/r)*((T (x j) v : ℝ)/s))
  rw [hsum]
  field_simp [hr,hs,hn]
  linear_combination he

/-- The moved probability in the exact uniform conditional incidence
equals one minus the normalized-row overlap. Zero entries outside the
fiber count as zero mass. -/
public theorem f03Contingency_moveRate (x : α → ℓ) (T : ℓ → m → Nat)
    (i j : α) (hij : x i ≠ x j) (hC : (f03ContingencyFiber y₀ x T).Nonempty) :
    let C := f03ContingencyFiber y₀ x T
    (∑ y, if f03OrbitPermute y₀ (Equiv.swap i j) y = y then 0
        else (if y ∈ C then (1 : ℝ) else 0)/(C.card : ℝ)) =
      1 - ∑ v, ((T (x i) v : ℝ)/((f03RowPositions x (x i)).card : ℝ)) *
        ((T (x j) v : ℝ)/((f03RowPositions x (x j)).card : ℝ)) := by
  intro C
  have hn : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
  have he (y : F03WordOrbit y₀) :
      (if f03OrbitPermute y₀ (Equiv.swap i j) y = y then 0
        else (if y ∈ C then (1 : ℝ) else 0)/(C.card : ℝ)) =
      (if y ∈ C ∧ y.val i ≠ y.val j then (1 : ℝ) else 0)/(C.card : ℝ) := by
    simp only [f03OrbitSwap_fixed_iff]
    by_cases hy : y ∈ C <;> by_cases h : y.val i=y.val j <;> simp [hy,h]
  have hfilter : Finset.univ.filter (fun y => y ∈ C ∧ y.val i ≠ y.val j) =
      C.filter (fun y => y.val i ≠ y.val j) := by
    ext y
    simp
  have hf :
      (∑ y, if f03OrbitPermute y₀ (Equiv.swap i j) y = y then 0
        else (if y ∈ C then (1 : ℝ) else 0)/(C.card : ℝ)) =
      ((C.filter (fun y => y.val i ≠ y.val j)).card : ℝ)/(C.card : ℝ) := by
    simp_rw [he]
    simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_boole,hfilter]
  have hc := Finset.card_filter_add_card_filter_not (s := C) (fun y => y.val i=y.val j)
  have hc' : ((C.filter (fun y => y.val i=y.val j)).card : ℝ) +
      ((C.filter (fun y => y.val i≠y.val j)).card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast hc
  rw [hf,← f03Contingency_fixedRate y₀ x T i j hij hC]
  change ((C.filter (fun y => y.val i≠y.val j)).card : ℝ)/(C.card : ℝ) =
    1 - ((C.filter (fun y => y.val i=y.val j)).card : ℝ)/(C.card : ℝ)
  field_simp [hn]
  linear_combination hc'

end Contingency

section OrbitIncidence

variable {α ℓ m : Type*} [Fintype α] [DecidableEq α] [Fintype ℓ] [DecidableEq ℓ]
  [Fintype m] [DecidableEq m]
variable (x₀ : α → ℓ) (y₀ : α → m) [Fintype (F03WordOrbit x₀)] [Fintype (F03WordOrbit y₀)]

@[expose] public def f03ContingencyIncidence (T : ℓ → m → Nat) :
    Matrix (F03WordOrbit x₀) (F03WordOrbit y₀) ℝ :=
  fun x y => if y ∈ f03ContingencyFiber y₀ x.val T then 1 else 0

omit [DecidableEq α] [Fintype (F03WordOrbit x₀)] in
public theorem f03ContingencyIncidence_perm (T : ℓ → m → Nat) (p : Equiv.Perm α)
    (x : F03WordOrbit x₀) (y : F03WordOrbit y₀) :
    f03ContingencyIncidence x₀ y₀ T (f03OrbitPermute x₀ p x) (f03OrbitPermute y₀ p y) =
      f03ContingencyIncidence x₀ y₀ T x y := by
  have hx : (f03OrbitPermute x₀ p x).val = x.val ∘ p := rfl
  have hy : (f03OrbitPermute y₀ p y).val = y.val ∘ p := rfl
  simp only [f03ContingencyIncidence,f03ContingencyFiber,Finset.mem_filter,Finset.mem_univ,true_and,
    hx,hy,f03ContingencyEntry_perm]

/-- An inhabited contingency table has constant positive incidence
degrees on both of its full word orbits. Its row-overlap bound already
implies the squared-energy estimate of the actual channel. -/
public theorem f03ContingencyOrbitEnergy (T : ℓ → m → Nat)
    (x : F03WordOrbit x₀) (y : F03WordOrbit y₀)
    (hxy : y ∈ f03ContingencyFiber y₀ x.val T) (γ : ℝ)
    (hoverlap : ∀ r s : ℓ, r≠s → 0 < (f03RowPositions x₀ r).card →
      0 < (f03RowPositions x₀ s).card →
      γ ≤ ∑ v, ((T r v : ℝ)/((f03RowPositions x₀ r).card : ℝ)) *
        ((T s v : ℝ)/((f03RowPositions x₀ s).card : ℝ)))
    (f : F03WordOrbit x₀ → ℝ) (hf : (∑ u, f u) = 0) :
    let R := f03ContingencyIncidence x₀ y₀ T
    let a := ∑ v, R x v
    let b := ∑ u, R u y
    (0 < a ∧ 0 < b) ∧
    (∀ u, (∑ v, R u v) = a) ∧ (∀ v, (∑ u, R u v) = b) ∧
    (∑ v, (∑ u, R u v*f u)^2) ≤ (1-γ)*(a*b)*(∑ u, (f u)^2) := by
  intro R a b
  have hn (u : F03WordOrbit x₀) (v : F03WordOrbit y₀) : 0 ≤ R u v := by
    dsimp [R,f03ContingencyIncidence]
    split <;> positivity
  have he (p : Equiv.Perm α) (u) (v) :
      R (f03OrbitPermute x₀ p u) (f03OrbitPermute y₀ p v) = R u v :=
    f03ContingencyIncidence_perm x₀ y₀ T p u v
  have hRone : R x y = 1 := by simp [R,f03ContingencyIncidence,hxy]
  have ha : 0 < a := by
    show 0 < ∑ v, R x v
    apply lt_of_lt_of_le (show 0 < R x y by rw [hRone]; exact zero_lt_one)
    exact Finset.single_le_sum (fun v _ => hn x v) (Finset.mem_univ y)
  have hb : 0 < b := by
    show 0 < ∑ u, R u y
    apply lt_of_lt_of_le (show 0 < R x y by rw [hRone]; exact zero_lt_one)
    exact Finset.single_le_sum (fun u _ => hn u y) (Finset.mem_univ x)
  have hrow (u : F03WordOrbit x₀) : (∑ v, R u v) = a := by
    obtain ⟨p,rfl⟩ := f03OrbitPermute_transitive x₀ x u
    calc
      _ = ∑ v, R (f03OrbitPermute x₀ p x) (f03OrbitPermute y₀ p v) :=
        ((f03OrbitPermute y₀ p).sum_comp (fun v => R (f03OrbitPermute x₀ p x) v)).symm
      _ = _ := by simp only [he,a]
  have hcol (v : F03WordOrbit y₀) : (∑ u, R u v) = b := by
    obtain ⟨p,rfl⟩ := f03OrbitPermute_transitive y₀ y v
    calc
      _ = ∑ u, R (f03OrbitPermute x₀ p u) (f03OrbitPermute y₀ p y) :=
        ((f03OrbitPermute x₀ p).sum_comp (fun u => R u (f03OrbitPermute y₀ p y))).symm
      _ = _ := by simp only [he,b]
  refine ⟨⟨ha,hb⟩,hrow,hcol,?_⟩
  apply f03OrbitBiregularEnergy x₀ y₀ R a b (1-γ) ha hb hn hcol he _ f hf
  intro u i j hswap
  have hdiff : u.val i ≠ u.val j := fun h =>
    hswap ((f03OrbitSwap_fixed_iff x₀ i j u).mpr h).symm
  have hcc : ((f03ContingencyFiber y₀ u.val T).card : ℝ) = a := by
    have h := hrow u
    have hf : Finset.univ.filter (fun v => v ∈ f03ContingencyFiber y₀ u.val T) =
        f03ContingencyFiber y₀ u.val T := by ext v; simp
    simpa only [R,f03ContingencyIncidence,Finset.sum_boole,hf] using h
  have hC : (f03ContingencyFiber y₀ u.val T).Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < ((f03ContingencyFiber y₀ u.val T).card : ℝ) := by rw [hcc]; exact ha
    exact Nat.cast_pos.mp hpos
  have h := f03Contingency_moveRate y₀ u.val T i j hdiff hC
  dsimp only at h
  rw [hcc] at h
  change (∑ v, if f03OrbitPermute y₀ (Equiv.swap i j) v = v then 0
    else (if v ∈ f03ContingencyFiber y₀ u.val T then (1 : ℝ) else 0)/a) ≤ 1-γ
  rw [h]
  have hcounts (r : ℓ) : (f03RowPositions u.val r).card = (f03RowPositions x₀ r).card := by
    obtain ⟨p,hp⟩ := u.property
    rw [hp,f03RowPositions_card_perm]
  have hp (k : α) : 0 < (f03RowPositions x₀ (u.val k)).card := by
    rw [← hcounts]
    exact Finset.card_pos.mpr ⟨k,by simp [f03RowPositions]⟩
  simp only [hcounts]
  exact sub_le_sub_left (hoverlap _ _ hdiff (hp i) (hp j)) 1

end OrbitIncidence

#print axioms f03ContingencyEntry_perm
#print axioms pairCount_same_rows
#print axioms f03Contingency_pairCard
#print axioms f03Contingency_equalCard
#print axioms f03Contingency_fixedRate
#print axioms f03Contingency_moveRate
#print axioms f03ContingencyOrbitEnergy

end PublicationFormalization.H1053
