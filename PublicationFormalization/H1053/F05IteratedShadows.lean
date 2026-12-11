module

public import PublicationFormalization.H1053.F05StandardMonomials
import Mathlib.Data.Finsupp.Weight

namespace PublicationFormalization.H1053

variable {n : Nat}

/-- Each divisor factors through an admissible intermediate monomial in
every intermediate degree. No compression or lex hypothesis is used. -/
public theorem f05IntermediateDivisor (cap : F06Exponent n) {a b d : Nat}
    (e : F06LayerIndex cap a) (t : F06LayerIndex cap d)
    (he : e.val ≤ t.val) (hab : a ≤ b) (hbd : b ≤ d) :
    ∃ z : F06LayerIndex cap b, e.val ≤ z.val ∧ z.val ≤ t.val := by
  have hea := ((f06MemSupport cap e.val a).mp e.property).2
  obtain ⟨htc, htd⟩ := (f06MemSupport cap t.val d).mp t.property
  have hcap : b - a ≤ (t.val - e.val).degree := by
    rw [Finsupp.degree_eq_sum, ← f06Weight, f06WeightSub _ _ he, hea, htd]
    omega
  obtain ⟨v, hv, hvw⟩ := Finsupp.exists_le_degree_eq (t.val - e.val) (b - a) hcap
  have hvw' : f06Weight v = b - a := by
    rw [Finsupp.degree_eq_sum] at hvw
    exact hvw
  have hle : e.val + v ≤ t.val :=
    (add_le_add le_rfl hv).trans_eq (add_tsub_cancel_of_le he)
  have hweight : f06Weight (e.val + v) = b := by
    rw [f06Weight_add, hea, hvw']
    omega
  refine ⟨⟨e.val + v, (f06MemSupport cap _ b).mpr ⟨hle.trans htc, hweight⟩⟩, ?_, hle⟩
  exact le_self_add

public theorem f05MemDivisorShadow (cap : F06Exponent n) {a b : Nat}
    (e : F06LayerIndex cap a) (T : Finset (F06LayerIndex cap b)) :
    e ∈ f05DivisorShadow cap a T ↔ ∃ t ∈ T, e.val ≤ t.val := by
  unfold f05DivisorShadow
  simp

public theorem f05DivisorShadow_mono (cap : F06Exponent n) {a b : Nat}
    {S T : Finset (F06LayerIndex cap b)} (h : S ⊆ T) :
    f05DivisorShadow cap a S ⊆ f05DivisorShadow cap a T := by
  intro e he
  obtain ⟨t, ht, hle⟩ := (f05MemDivisorShadow cap e S).mp he
  exact (f05MemDivisorShadow cap e T).mpr ⟨t, h ht, hle⟩

public theorem f05DivisorShadow_same (cap : F06Exponent n) {a : Nat}
    (T : Finset (F06LayerIndex cap a)) : f05DivisorShadow cap a T = T := by
  ext e
  rw [f05MemDivisorShadow]
  constructor
  · rintro ⟨t, ht, he⟩
    have ha := ((f06MemSupport cap e.val a).mp e.property).2
    have hb := ((f06MemSupport cap t.val a).mp t.property).2
    have hdeg (v : F06Exponent n) : v.degree = f06Weight v := Finsupp.degree_eq_sum v
    have eq : e = t := Subtype.ext (by
      by_contra hn
      have h := (Finsupp.degree_strictMono (R := Nat)) (lt_of_le_of_ne he hn)
      rw [hdeg, hdeg, ha, hb] at h
      exact (lt_irrefl a) h)
    exact eq ▸ ht
  · exact fun he => ⟨e, he, le_rfl⟩

/-- The direct lower shadow is exactly the composite through an
intermediate degree, including both endpoint cases. -/
public theorem f05DivisorShadow_comp (cap : F06Exponent n) {a b d : Nat}
    (T : Finset (F06LayerIndex cap d)) (hab : a ≤ b) (hbd : b ≤ d) :
    f05DivisorShadow cap a (f05DivisorShadow cap b T) = f05DivisorShadow cap a T := by
  ext e
  rw [f05MemDivisorShadow, f05MemDivisorShadow]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨t, ht, hzt⟩ := (f05MemDivisorShadow cap z T).mp hz
    exact ⟨t, ht, he.trans hzt⟩
  · rintro ⟨t, ht, he⟩
    obtain ⟨z, hez, hzt⟩ := f05IntermediateDivisor cap e t he hab hbd
    exact ⟨z, (f05MemDivisorShadow cap z T).mpr ⟨t, ht, hzt⟩, hez⟩

/-- The upper shadow in another retained monomial degree. -/
@[expose] public noncomputable def f05UpperShadow (cap : F06Exponent n) (a : Nat) {b : Nat}
    (T : Finset (F06LayerIndex cap b)) : Finset (F06LayerIndex cap a) := by
  classical
  exact Finset.univ.filter fun e => ∃ t ∈ T, t.val ≤ e.val

private theorem complement_le_iff (cap x y : F06Exponent n) (hx : x ≤ cap) (hy : y ≤ cap) :
    cap - y ≤ cap - x ↔ x ≤ y := by
  constructor <;> intro hh i
  · have h := hh i
    simp only [Finsupp.tsub_apply] at h
    have h₁ := hx i
    have h₂ := hy i
    omega
  · simp only [Finsupp.tsub_apply]
    exact Nat.sub_le_sub_left (hh i) _

/-- Complementation exchanges lower shadows with upper shadows as exact
finite sets. In particular their cardinalities agree. -/
public theorem f05DivisorShadow_complement (cap : F06Exponent n) {a b a' b' : Nat}
    (ha : a + a' = f06Weight cap) (hb : b + b' = f06Weight cap)
    (T : Finset (F06LayerIndex cap b)) :
    (f05DivisorShadow cap a T).map (f06SocleComplement cap a a' ha).toEmbedding =
      f05UpperShadow cap a' (T.map (f06SocleComplement cap b b' hb).toEmbedding) := by
  classical
  let E := f06SocleComplement cap a a' ha
  let F := f06SocleComplement cap b b' hb
  ext z
  obtain ⟨e, rfl⟩ := E.surjective z
  change E e ∈ (f05DivisorShadow cap a T).map E.toEmbedding ↔
    E e ∈ f05UpperShadow cap a' (T.map F.toEmbedding)
  have he (t : F06LayerIndex cap b) : (F t).val ≤ (E e).val ↔ e.val ≤ t.val := by
    dsimp only [E, F]
    rw [f06SocleComplement_val, f06SocleComplement_val]
    exact complement_le_iff cap _ _ ((f06MemSupport cap _ a).mp e.property).1
      ((f06MemSupport cap _ b).mp t.property).1
  constructor
  · intro h
    obtain ⟨e', he', heq⟩ := Finset.mem_map.mp h
    have hEq : e' = e := E.injective heq
    obtain ⟨t, ht, ht'⟩ := (f05MemDivisorShadow cap e T).mp (hEq ▸ he')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F t,
      Finset.mem_map.mpr ⟨t, ht, rfl⟩, (he t).mpr ht'⟩
  · intro h
    obtain ⟨q, hq, hq'⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_map.mpr ⟨e, (f05MemDivisorShadow cap e T).mpr ⟨t, ht, (he t).mp hq'⟩, rfl⟩

/-- One-step minimality and closure of the chosen segments imply the
direct lower-shadow bound over any number of degrees. The one-step
extremal theorem is a hypothesis, not assumed from a computed segment. -/
public theorem f05DivisorShadow_minimal_of_oneStep (cap : F06Exponent n)
    (I : (d : Nat) → Nat → Finset (F06LayerIndex cap d))
    (hnested : ∀ d, Monotone (I d))
    (hcard : ∀ d (T : Finset (F06LayerIndex cap d)), (I d T.card).card = T.card)
    (hclosed : ∀ d k, f05DivisorShadow cap d (I (d + 1) k) =
      I d (f05DivisorShadow cap d (I (d + 1) k)).card)
    (hmin : ∀ d (T : Finset (F06LayerIndex cap (d + 1))),
      (f05DivisorShadow cap d (I (d + 1) T.card)).card ≤ (f05DivisorShadow cap d T).card)
    (a gap : Nat) (T : Finset (F06LayerIndex cap (a + gap))) :
    (f05DivisorShadow cap a (I (a + gap) T.card)).card ≤ (f05DivisorShadow cap a T).card := by
  induction gap with
  | zero =>
    rw [f05DivisorShadow_same, f05DivisorShadow_same, hcard]
  | succ k ih =>
    let d := a + k
    change (f05DivisorShadow cap a (I (d + 1) T.card)).card ≤ (f05DivisorShadow cap a T).card
    let U := f05DivisorShadow cap d T
    let V := f05DivisorShadow cap d (I (d + 1) T.card)
    have hv : V = I d V.card := hclosed d T.card
    have hs : I d V.card ⊆ I d U.card := hnested d (hmin d T)
    have had : a ≤ d := Nat.le_add_right _ _
    calc
      _ = (f05DivisorShadow cap a V).card :=
        congrArg Finset.card (f05DivisorShadow_comp cap _ had (Nat.le_succ d)).symm
      _ ≤ (f05DivisorShadow cap a (I d U.card)).card := by
        rw [hv]
        exact Finset.card_le_card (f05DivisorShadow_mono cap hs)
      _ ≤ (f05DivisorShadow cap a U).card := ih U
      _ = _ := congrArg Finset.card (f05DivisorShadow_comp cap T had (Nat.le_succ d))

end PublicationFormalization.H1053
