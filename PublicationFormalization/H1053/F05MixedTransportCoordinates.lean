module

public import PublicationFormalization.H1053.F05SquarefreeRankPointEnvelope
public import PublicationFormalization.H1053.F03ContingencyMass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- Put all capped-at-two coordinates first, then all Boolean coordinates. -/
@[expose] public noncomputable def f05MixedJoin {p s : Nat} (c : Fin p → Nat)
    (b : F06Exponent s) : F06Exponent (p+s) :=
  Finsupp.equivFunOnFinite.symm (Fin.addCases c b)

@[simp] public theorem f05MixedJoin_left {p s : Nat} (c : Fin p → Nat) (b : F06Exponent s)
    (i : Fin p) : f05MixedJoin c b (i.castAdd s) = c i := by
  simp [f05MixedJoin]

@[simp] public theorem f05MixedJoin_right {p s : Nat} (c : Fin p → Nat) (b : F06Exponent s)
    (i : Fin s) : f05MixedJoin c b (i.natAdd p) = b i := by
  simp [f05MixedJoin]

@[expose] public noncomputable def f05MixedCap (p s : Nat) : F06Exponent (p+s) :=
  f05MixedJoin (fun _ => 2) (f05SquarefreeCap s)

@[simp] public theorem f05MixedCap_left {p s : Nat} (i : Fin p) :
    f05MixedCap p s (i.castAdd s) = 2 := by simp [f05MixedCap]

@[simp] public theorem f05MixedCap_right {p s : Nat} (i : Fin s) :
    f05MixedCap p s (i.natAdd p) = 1 := by simp [f05MixedCap]

@[simp] public theorem f05MixedCap_weight (p s : Nat) : f06Weight (f05MixedCap p s) = 2*p+s := by
  simp [f06Weight,Fin.sum_univ_add,Nat.mul_comm]

private noncomputable def mixedTail {p s : Nat} (e : F06Exponent (p+s)) : F06Exponent s :=
  Finsupp.equivFunOnFinite.symm (fun i => e (i.natAdd p))

@[simp] private theorem mixedTail_apply {p s : Nat} (e : F06Exponent (p+s)) (i : Fin s) :
    mixedTail e i = e (i.natAdd p) := rfl

private theorem mixedJoin_weight {p s : Nat} (c : Fin p → Nat) (b : F06Exponent s) :
    f06Weight (f05MixedJoin c b) = (∑ i, c i)+f06Weight b := by
  simp only [f06Weight,Fin.sum_univ_add,f05MixedJoin_left,f05MixedJoin_right]

private theorem mixedJoin_le {p s : Nat} (c e : Fin p → Nat) (b f : F06Exponent s) :
    f05MixedJoin c b ≤ f05MixedJoin e f ↔ (∀ i, c i ≤ e i) ∧ b ≤ f := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (i.castAdd s), fun i => by simpa using h (i.natAdd p)⟩
  · rintro ⟨hc,hb⟩ j
    exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hb i) j

@[expose] public def f05CubeWordWeight {p : Nat} (c : Fin p → Fin 3) : Nat :=
  ∑ i, (c i).val

public abbrev F05MixedWord (p d : Nat) := {c : Fin p → Fin 3 // f05CubeWordWeight c ≤ d}

public abbrev F05MixedCoordinates (p s d : Nat) :=
  Σ c : F05MixedWord p d, ↥(f05SquarefreeLayer s (d-f05CubeWordWeight c.val))

private noncomputable def mixedLift (p s d : Nat) (x : F05MixedCoordinates p s d) :
    F06LayerIndex (f05MixedCap p s) d := by
  let b := (f05SquarefreeLayerEquiv s (d-f05CubeWordWeight x.1.val)).symm x.2
  have hb := (f06MemSupport _ _ _).mp b.property
  refine ⟨f05MixedJoin (fun i => (x.1.val i).val) b.val, (f06MemSupport _ _ _).mpr ⟨?_,?_⟩⟩
  · exact (mixedJoin_le ..).mpr ⟨fun i => Nat.le_of_lt_succ (x.1.val i).isLt,hb.1⟩
  · rw [mixedJoin_weight,hb.2]
    change f05CubeWordWeight x.1.val + (d-f05CubeWordWeight x.1.val) = d
    have h := x.1.property
    omega

private theorem mixedLift_injective (p s d : Nat) :
    Function.Injective (mixedLift p s d) := by
  rintro ⟨u,S⟩ ⟨v,T⟩ h
  have hcube : u=v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hc := congrArg (fun t : F06LayerIndex (f05MixedCap p s) d => t.val (i.castAdd s)) h
    exact (f05MixedJoin_left _ _ i).symm.trans (hc.trans (f05MixedJoin_left _ _ i))
  subst v
  have htail : (f05SquarefreeLayerEquiv s (d-f05CubeWordWeight u.val)).symm S =
      (f05SquarefreeLayerEquiv s (d-f05CubeWordWeight u.val)).symm T := by
    apply Subtype.ext
    ext i
    have hci := congrArg (fun t : F06LayerIndex (f05MixedCap p s) d => t.val (i.natAdd p)) h
    exact (f05MixedJoin_right _ _ i).symm.trans (hci.trans (f05MixedJoin_right _ _ i))
  exact congrArg (Sigma.mk u) ((f05SquarefreeLayerEquiv s (d-f05CubeWordWeight u.val)).symm.injective htail)

private theorem mixedLift_surjective (p s d : Nat) :
    Function.Surjective (mixedLift p s d) := by
  intro e
  have hle := ((f06MemSupport _ _ _).mp e.property).1
  have hew := ((f06MemSupport _ _ _).mp e.property).2
  let u (i : Fin p) : Fin 3 :=
    ⟨e.val (i.castAdd s),by have hh := hle (i.castAdd s); simp at hh; omega⟩
  let b := mixedTail (p := p) (s := s) e.val
  have hsum : f05CubeWordWeight u+f06Weight b = d := by
    rw [f06Weight,Fin.sum_univ_add] at hew
    simpa only [f05CubeWordWeight,u,b,f06Weight,mixedTail_apply] using hew
  have hleD : f05CubeWordWeight u ≤ d := by omega
  let z : F06LayerIndex (f05SquarefreeCap s) (d-f05CubeWordWeight u) :=
    ⟨b,(f06MemSupport _ _ _).mpr ⟨fun i => by simpa [b] using hle (i.natAdd p),by omega⟩⟩
  refine ⟨⟨⟨u,hleD⟩,(f05SquarefreeLayerEquiv s (d-f05CubeWordWeight u)) z⟩,?_⟩
  apply Subtype.ext
  change f05MixedJoin (fun i => (u i).val)
    ((f05SquarefreeLayerEquiv s (d-f05CubeWordWeight u)).symm
      ((f05SquarefreeLayerEquiv s (d-f05CubeWordWeight u)) z)).val = e.val
  rw [Equiv.symm_apply_apply]
  ext i
  exact Fin.addCases (fun k => by simp [u]) (fun k => by simp [z,b]) i

/-- These coordinates exhaust the actual degree layer without duplicates.
No assumption about the cardinality of an orbit is used. -/
public noncomputable def f05MixedCoordinateLift (p s d : Nat) :
    F05MixedCoordinates p s d ≃ F06LayerIndex (f05MixedCap p s) d :=
  Equiv.ofBijective (mixedLift p s d) ⟨mixedLift_injective p s d,mixedLift_surjective p s d⟩

public theorem f05MixedCoordinateLift_val (p s d : Nat) (x : F05MixedCoordinates p s d) :
    (f05MixedCoordinateLift p s d x).val = f05MixedJoin (fun i => (x.1.val i).val)
      ((f05SquarefreeLayerEquiv s (d-f05CubeWordWeight x.1.val)).symm x.2).val := by
  unfold f05MixedCoordinateLift
  rfl

/-- Exactly the two support restrictions of a mixed transport: the
cube exponents do not exceed the cap when added, and the Boolean subsets
are disjoint. -/
public theorem f05MixedCompatible_iff {p s d a : Nat}
    (x : F05MixedCoordinates p s d) (y : F05MixedCoordinates p s a) :
    (f05MixedCoordinateLift p s d x).val+(f05MixedCoordinateLift p s a y).val ≤
      f05MixedCap p s ↔
      (∀ i, (x.1.val i).val+(y.1.val i).val ≤ 2) ∧ Disjoint x.2.val y.2.val := by
  rw [f05MixedCoordinateLift_val,f05MixedCoordinateLift_val]
  let b := ((f05SquarefreeLayerEquiv s (d-f05CubeWordWeight x.1.val)).symm x.2).val
  let c := ((f05SquarefreeLayerEquiv s (a-f05CubeWordWeight y.1.val)).symm y.2).val
  have hh : f05MixedJoin (fun i => (x.1.val i).val) b +
      f05MixedJoin (fun i => (y.1.val i).val) c =
      f05MixedJoin (fun i => (x.1.val i).val+(y.1.val i).val) (b+c) := by
    ext i
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  change f05MixedJoin (fun i => (x.1.val i).val) b+
      f05MixedJoin (fun i => (y.1.val i).val) c ≤ _ ↔ _
  rw [hh,f05MixedCap,mixedJoin_le,Finset.disjoint_left]
  constructor
  · rintro ⟨hc,hb⟩
    refine ⟨hc,?_⟩
    intro i hi hj
    have h := hb i
    simp [b,c,f05SquarefreeLayerEquiv_symm_apply,hi,hj] at h
  · rintro ⟨hc,hb⟩
    refine ⟨hc,?_⟩
    intro i
    by_cases hi : i ∈ x.2.val <;> by_cases hj : i ∈ y.2.val
    · exact (hb hi hj).elim
    all_goals simp [b,c,f05SquarefreeLayerEquiv_symm_apply,hi,hj]

/-- Coordinates of the third monomial in the mixed coupling. -/
public theorem f05MixedComplement_apply {p s d a : Nat}
    (x : F05MixedCoordinates p s d) (y : F05MixedCoordinates p s a)
    (h : Disjoint x.2.val y.2.val) :
    let z := f05MixedCap p s -
      ((f05MixedCoordinateLift p s d x).val+(f05MixedCoordinateLift p s a y).val)
    (∀ i : Fin p, z (i.castAdd s) = 2-((x.1.val i).val+(y.1.val i).val)) ∧
      (∀ i : Fin s, z (i.natAdd p) = if i ∈ x.2.val ∪ y.2.val then 0 else 1) := by
  dsimp only
  rw [f05MixedCoordinateLift_val,f05MixedCoordinateLift_val]
  constructor
  · intro i
    simp
  · intro i
    simp only [Finsupp.tsub_apply,Finsupp.add_apply,f05MixedCap_right,f05MixedJoin_right,
      f05SquarefreeLayerEquiv_symm_apply,Finset.mem_union]
    by_cases hx : i ∈ x.2.val <;> by_cases hy : i ∈ y.2.val
    · exact ((Finset.disjoint_left.mp h hx) hy).elim
    all_goals simp [hx,hy]

/-- A word orbit is classified exactly by the number of occurrences
of each symbol, including symbols that do not occur. -/
public theorem f03WordOrbit_iff_card_rows {α ℓ : Type*} [Fintype α] [DecidableEq ℓ]
    (x y : α → ℓ) :
    (∃ p : Equiv.Perm α, y = x ∘ p) ↔
      ∀ r, (f03RowPositions y r).card = (f03RowPositions x r).card := by
  constructor
  · rintro ⟨p,rfl⟩ r
    exact f03RowPositions_card_perm x p r
  · intro h
    let e (r : ℓ) : {i // y i=r} ≃ {i // x i=r} :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,f03RowPositions] using h r)
    let p : Equiv.Perm α := ((Equiv.sigmaFiberEquiv y).symm.trans (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaFiberEquiv x)
    refine ⟨p,?_⟩
    funext i
    exact ((e (y i)) ⟨i,rfl⟩).property.symm

private theorem cube_rows_total {p : Nat} (x : Fin p → Fin 3) :
    (f03RowPositions x 0).card+(f03RowPositions x 1).card+(f03RowPositions x 2).card = p := by
  have h := Finset.sum_fiberwise' (Finset.univ : Finset (Fin p)) x (fun _ => (1:Nat))
  simpa only [f03RowPositions,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin,
    Fin.sum_univ_three,← Nat.add_assoc,Nat.cast_id] using h

private theorem cube_weight_rows {p : Nat} (x : Fin p → Fin 3) :
    f05CubeWordWeight x = (f03RowPositions x 1).card+2*(f03RowPositions x 2).card := by
  have h := Finset.sum_fiberwise' (Finset.univ : Finset (Fin p)) x (fun v => v.val)
  simpa [f03RowPositions,f05CubeWordWeight,Finset.sum_const,nsmul_eq_mul,Fin.sum_univ_three,
    Nat.mul_comm] using h.symm

@[expose] public def f05CubeWordType {p : Nat} (x : Fin p → Fin 3) : Nat × Nat :=
  (f05CubeWordWeight x,(f03RowPositions x 2).card)

/-- The two fields stored for the cubic part of a transport type are
enough to recover its entire permutation orbit. -/
public theorem f05CubeWordOrbit_iff_type {p : Nat} (x y : Fin p → Fin 3) :
    (∃ q : Equiv.Perm (Fin p), y=x ∘ q) ↔ f05CubeWordType y=f05CubeWordType x := by
  rw [f03WordOrbit_iff_card_rows]
  constructor
  · intro h
    unfold f05CubeWordType
    rw [cube_weight_rows,cube_weight_rows,h 1,h 2]
  · intro h r
    have hw := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change f05CubeWordWeight y=f05CubeWordWeight x at hw
    change (f03RowPositions y 2).card=(f03RowPositions x 2).card at h₂
    rw [cube_weight_rows,cube_weight_rows] at hw
    have hx := cube_rows_total x
    have hy := cube_rows_total y
    have h₁ : (f03RowPositions y 1).card=(f03RowPositions x 1).card := by omega
    have h₀ : (f03RowPositions y 0).card=(f03RowPositions x 0).card := by omega
    fin_cases r
    · exact h₀
    · exact h₁
    · exact h₂

/-- Reindex an orbit by the recorded cubic degree and number of twos. -/
public def f05CubeOrbitEquivType {p : Nat} (x : Fin p → Fin 3) :
    F03WordOrbit x ≃ {y : Fin p → Fin 3 // f05CubeWordType y=f05CubeWordType x} where
  toFun y := ⟨y.val,(f05CubeWordOrbit_iff_type x y.val).mp y.property⟩
  invFun y := ⟨y.val,(f05CubeWordOrbit_iff_type x y.val).mpr y.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Labels of actual degree-d monomials with one specified recorded type. -/
public abbrev F05MixedOrbitFiber (p s d : Nat) (x₀ : Fin p → Fin 3) :=
  {x : F05MixedCoordinates p s d // f05CubeWordType x.1.val = f05CubeWordType x₀}

private theorem orbit_weight_eq {p : Nat} (x₀ : Fin p → Fin 3) (q : F03WordOrbit x₀) :
    f05CubeWordWeight q.val = f05CubeWordWeight x₀ :=
  congrArg Prod.fst ((f05CubeWordOrbit_iff_type _ _).mp q.property)

/-- Exactly the product over which a fixed cubic/Boolean transport
block averages. The Boolean degree is determined by the cubic orbit. -/
public def f05MixedOrbitFiberEquiv {p s d : Nat} (x₀ : Fin p → Fin 3)
    (h₀ : f05CubeWordWeight x₀ ≤ d) :
    (F03WordOrbit x₀ × ↥(f05SquarefreeLayer s (d-f05CubeWordWeight x₀))) ≃
      F05MixedOrbitFiber p s d x₀ where
  toFun x := by
    have he := (f05CubeWordOrbit_iff_type _ _).mp x.1.property
    let w : F05MixedWord p d := ⟨x.1.val,by rw [orbit_weight_eq x₀ x.1]; exact h₀⟩
    refine ⟨⟨w,⟨x.2.val,?_⟩⟩,he⟩
    change x.2.val ∈ f05SquarefreeLayer s (d-f05CubeWordWeight x.1.val)
    rw [orbit_weight_eq x₀ x.1]
    exact x.2.property
  invFun x := by
    refine ⟨⟨x.val.1.val,(f05CubeWordOrbit_iff_type _ _).mpr x.property⟩,⟨x.val.2.val,?_⟩⟩
    have hw : f05CubeWordWeight x.val.1.val = f05CubeWordWeight x₀ := congrArg Prod.fst x.property
    rw [← hw]
    exact x.val.2.property
  left_inv := by
    rintro ⟨q,S⟩
    congr 1
  right_inv := by
    rintro ⟨⟨q,S⟩,h⟩
    apply Subtype.ext
    apply Sigma.ext
    · exact Subtype.ext rfl
    · exact heq_of_eq (Subtype.ext rfl)

public theorem f05MixedOrbitFiberEquiv_values {p s d : Nat} (x₀ : Fin p → Fin 3)
    (h₀ : f05CubeWordWeight x₀ ≤ d)
    (x : F03WordOrbit x₀ × ↥(f05SquarefreeLayer s (d-f05CubeWordWeight x₀))) :
    ((f05MixedOrbitFiberEquiv x₀ h₀ x).val.1.val = x.1.val) ∧
    ((f05MixedOrbitFiberEquiv x₀ h₀ x).val.2.val = x.2.val) :=
  ⟨rfl,rfl⟩

/-- Cardinality of the actual mixed layer as a sum over cube words.
This formula enumerates only the short cubic words, not the entire
space of monomials. -/
public theorem f05MixedLayer_card (p s d : Nat) :
    Fintype.card (F06LayerIndex (f05MixedCap p s) d) =
      ∑ c : F05MixedWord p d, s.choose (d-f05CubeWordWeight c.val) := by
  rw [← Fintype.card_congr (f05MixedCoordinateLift p s d)]
  simp [Fintype.card_sigma,f05SquarefreeLayer]

/-- The two next profiles have exactly the archived dimensions, as
cardinalities of the actual monomial layers and not of synthetic labels. -/
public theorem f05TwoCubeBoundary_layerCards (s : Nat) (hs : s=15 ∨ s=16) :
    Fintype.card (F06LayerIndex (f05MixedCap 2 s) 7) =
      (if s=15 then 28639 else 44760) ∧
    Fintype.card (F06LayerIndex (f05MixedCap 2 s) 2) =
      (if s=15 then 138 else 155) := by
  rw [f05MixedLayer_card,f05MixedLayer_card]
  rcases hs with rfl | rfl <;> decide +kernel

/-- The support rule on a table forces compatibility at each cubic
coordinate of every pair of words with that table. -/
public theorem f05CubeContingency_compatible {p : Nat} (x y : Fin p → Fin 3)
    (T : Fin 3 → Fin 3 → Nat)
    (hT : ∀ r v, f03ContingencyEntry x y r v = T r v)
    (hzero : ∀ r v : Fin 3, 2 < r.val+v.val → T r v=0) :
    ∀ i, (x i).val+(y i).val ≤ 2 := by
  intro i
  by_contra! h
  have hpos : 0 < f03ContingencyEntry x y (x i) (y i) := by
    apply Finset.card_pos.mpr
    exact ⟨i,by simp [f03RowPositions]⟩
  rw [hT,hzero _ _ h] at hpos
  exact (lt_irrefl _) hpos

@[expose] public def f05CubeComplementWord {p : Nat} (x y : Fin p → Fin 3) : Fin p → Fin 3 :=
  fun i => ⟨2-((x i).val+(y i).val),by omega⟩

private theorem cubeComplement_twos {p : Nat} (x y : Fin p → Fin 3) :
    (f03RowPositions (f05CubeComplementWord x y) 2).card = f03ContingencyEntry x y 0 0 := by
  unfold f03ContingencyEntry f03RowPositions
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change 2-((x i).val+(y i).val)=2 at hv
    constructor <;> apply Fin.ext <;> change _ = 0 <;> omega
  · rintro ⟨hx,hy⟩
    apply Fin.ext
    simp [f05CubeComplementWord,hx,hy]

/-- In the third word, twos occur precisely in cell (0,0); the rest
of its orbit is determined by the remaining total degree. -/
public theorem f05CubeContingency_complementType {p : Nat} (x y : Fin p → Fin 3)
    (T : Fin 3 → Fin 3 → Nat)
    (hT : ∀ r v, f03ContingencyEntry x y r v = T r v)
    (hzero : ∀ r v : Fin 3, 2 < r.val+v.val → T r v=0) :
    f05CubeWordType (f05CubeComplementWord x y) =
      (2*p-(f05CubeWordWeight x+f05CubeWordWeight y),T 0 0) := by
  unfold f05CubeWordType
  rw [cubeComplement_twos,hT]
  congr 1
  have h (i : Fin p) :
      ((f05CubeComplementWord x y) i).val+((x i).val+(y i).val)=2 :=
    Nat.sub_add_cancel (f05CubeContingency_compatible x y T hT hzero i)
  have he : f05CubeWordWeight (f05CubeComplementWord x y)+(f05CubeWordWeight x+f05CubeWordWeight y) =
      2*p := by
    unfold f05CubeWordWeight
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_comm,Nat.cast_id]
  omega

private def sigmaIndexFiber {X : Type*} (f : X → Type*) (a : X) :
    {q : Sigma f // q.1=a} ≃ f a where
  toFun q := cast (congrArg f q.property) q.val.2
  invFun x := ⟨⟨a,x⟩,rfl⟩
  left_inv := by rintro ⟨⟨_,_⟩,h⟩; cases h; rfl
  right_inv _ := rfl

/-- A nonnegative integral table of the correct total really is
realized by a pair of cube words. This supplies the nonempty-channel
premise without relying on a search or on a list of sampled pairs. -/
public theorem f05CubeContingency_exists (p : Nat) (T : Fin 3 → Fin 3 → Nat)
    (ht : (∑ r, ∑ v, T r v) = p) :
    ∃ x y : Fin p → Fin 3, ∀ r v, f03ContingencyEntry x y r v=T r v := by
  let J := Σ rv : Fin 3 × Fin 3, Fin (T rv.1 rv.2)
  have hj : Fintype.card (Fin p) = Fintype.card J := by
    simp [J,Fintype.card_sigma,Fintype.sum_prod_type,ht]
  let e : Fin p ≃ J := Fintype.equivOfCardEq hj
  let x (i : Fin p) := (e i).1.1
  let y (i : Fin p) := (e i).1.2
  refine ⟨x,y,?_⟩
  intro r v
  let e' : {i : Fin p // (e i).1=(r,v)} ≃ {q : J // q.1=(r,v)} :=
    { toFun := fun i => ⟨e i.val,i.property⟩
      invFun := fun q => ⟨e.symm q.val,by rw [Equiv.apply_symm_apply]; exact q.property⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q.val) }
  have he : Fintype.card {i : Fin p // (e i).1=(r,v)} = T r v := by
    rw [Fintype.card_congr (e'.trans (sigmaIndexFiber (fun rv : Fin 3 × Fin 3 => Fin (T rv.1 rv.2)) (r,v))),
      Fintype.card_fin]
  have hfilter : (f03RowPositions x r).filter (fun i => y i=v) =
      Finset.univ.filter (fun i : Fin p => (e i).1=(r,v)) := by
    ext i
    simp only [f03RowPositions,Finset.mem_filter,Finset.mem_univ,true_and,Prod.ext_iff,x,y]
  rw [f03ContingencyEntry,hfilter,← Fintype.card_subtype]
  exact he

#print axioms f05MixedCoordinateLift
#print axioms f05MixedCompatible_iff
#print axioms f05MixedComplement_apply
#print axioms f05CubeWordOrbit_iff_type
#print axioms f05MixedOrbitFiberEquiv
#print axioms f05MixedLayer_card
#print axioms f05TwoCubeBoundary_layerCards
#print axioms f05CubeContingency_complementType
#print axioms f05CubeContingency_exists

end PublicationFormalization.H1053
