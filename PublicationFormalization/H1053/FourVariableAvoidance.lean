module

public import PublicationFormalization.H1053.FreeWindowCommon
public import PublicationFormalization.H1053.F06GenericRegularBase
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K]

/-- An image with fewer polynomial parameters than coordinates satisfies
a nonzero equation over the coefficient field. The same equation holds
over every field extension, not just at coefficient-field points. -/
public theorem h1053PolynomialChartEquation
    {σ ι : Type*} [Fintype σ] [Fintype ι]
    (hsize : Fintype.card σ < Fintype.card ι) (chart : ι → MvPolynomial σ K) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (x : σ → L),
        MvPolynomial.aeval (fun i => MvPolynomial.aeval x (chart i)) P = 0 := by
  have hind : ¬ AlgebraicIndependent K chart := by
    intro h
    have hc := h.lift_cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain] at hc
    have h' : Fintype.card ι ≤ Fintype.card σ := by simpa [Cardinal.mk_fintype] using hc
    exact (not_le_of_gt hsize) h'
  have hex : ∃ P : MvPolynomial ι K, MvPolynomial.aeval chart P = 0 ∧ P ≠ 0 := by
    by_contra h
    apply hind
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hne
    exact h ⟨P,hP,hne⟩
  obtain ⟨P,hP0,hP⟩ := hex
  refine ⟨P,hP,?_⟩
  intro L _ _ x
  have h := congrArg (MvPolynomial.aeval x) hP0
  rw [map_zero,MvPolynomial.comp_aeval_apply] at h
  exact h

private abbrev Others (j : Fin 4) := {i : Fin 4 // i ≠ j}
private abbrev Vars (a b c : Nat) (j : Fin 4) :=
  Fin a ⊕ Fin b ⊕ Others j ⊕ (Others j × Fin c)

private theorem vars_card (a b c : Nat) (j : Fin 4) :
    Fintype.card (Vars a b c j) = a+b+3+3*c := by
  have ho : Fintype.card (Others j) = 3 := by
    change Fintype.card {i : Fin 4 // ¬ i = j} = 3
    rw [Fintype.card_subtype_compl (fun i : Fin 4 => i = j)]
    simp
  simp only [Vars,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ho]
  omega

private noncomputable def chart {a b c : Nat} (A : Fin c → Fin a → Fin b → K)
    (j : Fin 4) (out : Fin 4 × Fin c) : MvPolynomial (Vars a b c j) K :=
  if h : out.1 ≠ j then
    .X (.inr (.inr (.inr (⟨out.1,h⟩,out.2))))
  else
    (∑ p : Fin a, ∑ q : Fin b,
      MvPolynomial.C (A out.2 p q) * .X (.inl p) * .X (.inr (.inl q))) -
      ∑ i : Others j, MvPolynomial.X (.inr (.inr (.inl i))) *
        MvPolynomial.X (.inr (.inr (.inr (i,out.2))))

/-- Coordinate avoidance for four ordered rows and one product map.
One nonzero polynomial excludes every nontrivial linear combination
which equals a product, even after extending the field of coefficients.
Independence of the rows is included (use a zero input product). -/
public theorem h1053FourRowsAvoidProduct {a b c : Nat}
    (A : Fin c → Fin a → Fin b → K) (hsize : a+b+3 < c) :
    ∃ P : MvPolynomial (Fin 4 × Fin c) K, P ≠ 0 ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (w : Fin 4 × Fin c → L),
        MvPolynomial.aeval w P ≠ 0 →
        ∀ (weights : Fin 4 → L) (u : Fin a → L) (v : Fin b → L), weights ≠ 0 →
          ¬ (∀ k : Fin c,
            (∑ i : Fin 4, weights i * w (i,k)) =
              ∑ p : Fin a, ∑ q : Fin b, algebraMap K L (A k p q) * u p * v q) := by
  classical
  have size (j : Fin 4) : Fintype.card (Vars a b c j) < Fintype.card (Fin 4 × Fin c) := by
    rw [vars_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  have allCharts (j : Fin 4) := h1053PolynomialChartEquation (size j) (chart A j)
  choose P hP vanishes using allCharts
  refine ⟨∏ j : Fin 4, P j, Finset.prod_ne_zero_iff.mpr (fun j _ => hP j), ?_⟩
  intro L _ _ w hw weights u v hweights he
  obtain ⟨j,hj⟩ : ∃ j, weights j ≠ 0 := by
    by_contra! h
    exact hweights (funext h)
  let x : Vars a b c j → L :=
    Sum.elim (fun i => (weights j)⁻¹ * u i)
      (Sum.elim v (Sum.elim (fun i => (weights j)⁻¹ * weights i.val) (fun ik => w (ik.1.val,ik.2))))
  have hx : (fun i => MvPolynomial.aeval x (chart A j i)) = w := by
    funext ik
    obtain ⟨i,k⟩ := ik
    by_cases hi : i ≠ j
    · simp [chart,hi,x]
    · have hj' : i = j := of_not_not hi
      subst i
      have hs (i : Fin 4) (f : Fin 4 → L) :
          ∑ r, f r = f i + ∑ r : Others i, f r.val := by
        let _ : Fintype {r : Fin 4 // r = i} := Subtype.fintype _
        have h1 : (∑ r : {r : Fin 4 // r = i}, f r.val) = f i := by
          rw [Finset.sum_eq_single ⟨i,rfl⟩]
          · intro j _ h
            exact (h (Subtype.ext j.property)).elim
          · intro hj
            exact (hj (Finset.mem_univ _)).elim
        calc
          _ = (∑ r : {r : Fin 4 // r = i}, f r.val) + ∑ r : Others i, f r.val :=
            (Fintype.sum_subtype_add_sum_subtype (fun r : Fin 4 => r = i) f).symm
          _ = _ := congrArg (· + ∑ r : Others i, f r.val) h1
      have h := congrArg ((weights j)⁻¹ * ·) (he k)
      rw [hs j] at h
      simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hj, one_mul, Finset.mul_sum] at h
      have hadd :
          (∑ i : Others j, (weights j)⁻¹ * (weights i.val * w (i.val,k))) =
            ∑ i : Others j, (weights j)⁻¹ * weights i.val * w (i.val,k) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hmul :
          (∑ p : Fin a, ∑ q : Fin b, (weights j)⁻¹ * (algebraMap K L (A k p q) * u p * v q)) =
            ∑ p : Fin a, ∑ q : Fin b, algebraMap K L (A k p q) * ((weights j)⁻¹ * u p) * v q := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        ring
      simp only [chart, ne_eq, not_true_eq_false, ↓reduceDIte, map_sub, map_sum, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, x, Sum.elim_inl, Sum.elim_inr]
      apply sub_eq_iff_eq_add.mpr
      rw [← hadd, ← hmul]
      simpa only [mul_assoc] using h.symm
  have hz := vanishes j x
  rw [hx] at hz
  apply hw
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hz

/-- All splits can be avoided on one principal open, intersected with
another condition given by a nonzero polynomial. The intersection has a
point over the infinite base field; avoidance remains valid after scalar
extension. The additional condition can be used for regularity after its
independent verification. -/
public theorem h1053FourRowsAvoidFiniteProducts [Infinite K]
    {D : Type*} [Fintype D] {c : Nat} (a b : D → Nat)
    (A : (i : D) → Fin c → Fin (a i) → Fin (b i) → K)
    (hsize : ∀ i, a i+b i+3 < c)
    (R : MvPolynomial (Fin 4 × Fin c) K) (hR : R ≠ 0) :
    ∃ P : MvPolynomial (Fin 4 × Fin c) K, P ≠ 0 ∧ (∃ w, MvPolynomial.eval w P ≠ 0) ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (w : Fin 4 × Fin c → L),
        MvPolynomial.aeval w P ≠ 0 →
        MvPolynomial.aeval w R ≠ 0 ∧
        ∀ i (weights : Fin 4 → L) (u : Fin (a i) → L) (v : Fin (b i) → L), weights ≠ 0 →
          ¬ (∀ k : Fin c,
            (∑ j : Fin 4, weights j * w (j,k)) =
              ∑ p : Fin (a i), ∑ q : Fin (b i), algebraMap K L (A i k p q) * u p * v q) := by
  classical
  have hc (i : D) := h1053FourRowsAvoidProduct (A i) (hsize i)
  choose Q hQ hav using hc
  let P := R * ∏ i : D, Q i
  have hP : P ≠ 0 :=
    mul_ne_zero hR (Finset.prod_ne_zero_iff.mpr (fun i _ => hQ i))
  refine ⟨P,hP,?_,?_⟩
  · by_contra! hz
    exact hP (MvPolynomial.funext fun w => (hz w).trans ((MvPolynomial.eval w).map_zero).symm)
  · intro L _ _ w hw
    have hall : MvPolynomial.aeval w R * ∏ i : D, MvPolynomial.aeval w (Q i) ≠ 0 := by
      simpa only [P,map_mul,map_prod] using hw
    refine ⟨left_ne_zero_of_mul hall,fun i weights u v hn => ?_⟩
    have hq : MvPolynomial.aeval w (Q i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hall)) i (Finset.mem_univ _)
    exact hav i w hq weights u v hn

#print axioms h1053FourRowsAvoidProduct
#print axioms h1053FourRowsAvoidFiniteProducts

/-- Explicit homogeneous exponent coordinates, with the four-variable
stars-and-bars dimension used by the incidence bound. -/
public noncomputable def h1053FourExponents (d : Nat) :
    Fin ((d+3).choose 3) ≃ {e : Fin 4 →₀ Nat // e.degree = d} := by
  let E : Sym (Fin 4) d ≃ {e : Fin 4 →₀ Nat // e.degree = d} :=
    (Sym.equivNatSum (Fin 4) d).trans (Equiv.subtypeEquivRight (by
    intro e
    rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
    rfl))
  have hc := Sym.card_sym_eq_choose (α := Fin 4) d
  rw [Fintype.card_fin, show 4+d-1 = d+3 by omega, ← Nat.choose_symm (show d ≤ d+3 by omega),
    show d+3-d = 3 by omega] at hc
  exact ((Fintype.equivFin _).trans (finCongr hc)).symm.trans E

local notation "M[" d "]" => Fin (Nat.choose (d + 3) 3)
local notation "E[" d "," i "]" => Subtype.val (h1053FourExponents d i)

/-- The coordinate vector produces the actual homogeneous polynomial. -/
@[expose] public noncomputable def h1053FourForm (d : Nat) (x : M[d] → K) : MvPolynomial (Fin 4) K :=
  ∑ i, MvPolynomial.monomial (E[d,i]) (x i)

public theorem h1053FourForm_homogeneous (d : Nat) (x : M[d] → K) :
    (h1053FourForm d x).IsHomogeneous d := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact MvPolynomial.isHomogeneous_monomial _ (h1053FourExponents d i).property

public theorem h1053FourForm_coeff (d : Nat) (x : M[d] → K) (i : M[d]) :
    (h1053FourForm d x).coeff (E[d,i]) = x i := by
  classical
  rw [h1053FourForm,MvPolynomial.coeff_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro he
    exact (h ((h1053FourExponents d).injective (Subtype.ext he))).elim
  · simp

public theorem h1053FourForm_of_coeff (d : Nat) (p : MvPolynomial (Fin 4) K)
    (hp : p.IsHomogeneous d) : h1053FourForm d (fun i => p.coeff (E[d,i])) = p := by
  classical
  ext e
  by_cases h : e.degree = d
  · let i := (h1053FourExponents d).symm ⟨e,h⟩
    have he : E[d,i] = e := congrArg Subtype.val ((h1053FourExponents d).apply_symm_apply ⟨e,h⟩)
    rw [← he, h1053FourForm_coeff]
  · exact ((h1053FourForm_homogeneous d _).coeff_eq_zero h).trans (hp.coeff_eq_zero h).symm

private noncomputable def productTable (K : Type*) [Field K] (a b d : Nat)
    (k : M[d]) (p : M[a]) (q : M[b]) : K :=
  if E[a,p] + E[b,q] = E[d,k] then 1 else 0

private theorem productTable_coeff {a b d : Nat} (x : M[a] → K) (y : M[b] → K) (k : M[d]) :
    (h1053FourForm a x * h1053FourForm b y).coeff (E[d,k]) =
      ∑ p : M[a], ∑ q : M[b], productTable K a b d k p q * x p * y q := by
  classical
  simp only [h1053FourForm,Finset.sum_mul,Finset.mul_sum,MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [MvPolynomial.monomial_mul_monomial,MvPolynomial.coeff_monomial]
  by_cases h : E[a,p] + E[b,q] = E[d,k] <;> simp [productTable,h]

private theorem productTable_baseChange {L : Type*} [Field L] [Algebra K L]
    (a b d : Nat) (k : M[d]) (p : M[a]) (q : M[b]) :
    algebraMap K L (productTable K a b d k p q) = productTable L a b d k p q := by
  unfold productTable
  split <;> simp

private theorem degreeSpan {d : Nat} (g : Fin 4 → MvPolynomial (Fin 4) K)
    (hg : ∀ i, (g i).IsHomogeneous d) {x : MvPolynomial (Fin 4) K}
    (hx : x.IsHomogeneous d) (hm : x ∈ Ideal.span (Set.range g)) :
    ∃ c : Fin 4 → K, ∑ i, c i • g i = x := by
  obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 4) K)).mp hm
  have step (i : Fin 4) :
      MvPolynomial.homogeneousComponent d (s i • g i) = (s i).coeff 0 • g i := by
    change MvPolynomial.homogeneousComponent d (s i * g i) = _
    have hw : (g i).IsWeightedHomogeneous (1 : Fin 4 → Nat) d := hg i
    have h := MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (f := s i) hw (le_rfl : d ≤ d)
    change MvPolynomial.homogeneousComponent d (s i * g i) =
      MvPolynomial.homogeneousComponent (d-d) (s i) * g i at h
    simpa only [Nat.sub_self,MvPolynomial.homogeneousComponent_zero,← MvPolynomial.smul_eq_C_mul]
      using h
  refine ⟨fun i => (s i).coeff 0, ?_⟩
  have h := congrArg (MvPolynomial.homogeneousComponent d) hs
  simpa only [map_sum,step,MvPolynomial.homogeneousComponent_eq_self hx] using h

/-- On one nonempty coefficient open, the degree-`d` ideal contains no product
of nonzero forms of positive degrees summing to `d`, even after field extension.
An additional nonzero coefficient equation `R` may be kept nonvanishing. -/
public theorem h1053FourFormIdealAvoidsProducts [Infinite K] (d : Nat) (hd : 3 ≤ d)
    (R : MvPolynomial (Fin 4 × M[d]) K) (hR : R ≠ 0) :
    ∃ P : MvPolynomial (Fin 4 × M[d]) K, P ≠ 0 ∧
      (∃ w : Fin 4 × M[d] → K, MvPolynomial.eval w P ≠ 0) ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (w : Fin 4 × M[d] → L),
        MvPolynomial.aeval w P ≠ 0 → MvPolynomial.aeval w R ≠ 0 ∧
        ∀ a b : Nat, 0 < a → 0 < b → a+b=d →
          ∀ p q : MvPolynomial (Fin 4) L, p.IsHomogeneous a → q.IsHomogeneous b →
            p*q ∈ Ideal.span (Set.range (fun i : Fin 4 => h1053FourForm d (fun k => w (i,k)))) →
            p=0 ∨ q=0 := by
  classical
  let D := {t : Fin (d+1) × Fin (d+1) // 0 < t.1.val ∧ 0 < t.2.val ∧ t.1.val+t.2.val=d}
  let a (i : D) : Nat := i.val.1.val
  let b (i : D) : Nat := i.val.2.val
  have size (i : D) : (a i+3).choose 3 + (b i+3).choose 3 + 3 < (d+3).choose 3 := by
    have sum : a i+b i=d := i.property.2.2
    have hm := h1053FourVariableProduct_dimensionMargin (a i) (b i)
      i.property.1 i.property.2.1 (sum.symm ▸ hd)
    rw [sum] at hm
    omega
  obtain ⟨P,hP,hpoint,havoid⟩ := h1053FourRowsAvoidFiniteProducts
    (fun i => (a i+3).choose 3) (fun i => (b i+3).choose 3)
    (fun i => productTable K (a i) (b i) d) size R hR
  refine ⟨P,hP,hpoint,?_⟩
  intro L _ _ w hw
  obtain ⟨hr,hab⟩ := havoid w hw
  refine ⟨hr, ?_⟩
  intro a' b' ha hb hs p q hp hq hin
  by_contra! hn
  let g (i : Fin 4) : MvPolynomial (Fin 4) L := h1053FourForm d (fun k => w (i,k))
  have hpq : (p*q).IsHomogeneous d := hs ▸ hp.mul hq
  obtain ⟨c,hc⟩ := degreeSpan g (fun i => h1053FourForm_homogeneous d _) hpq hin
  have hcn : c ≠ 0 := by
    intro h
    rw [h] at hc
    exact mul_ne_zero hn.1 hn.2 (by simpa only [Pi.zero_apply,zero_smul,Finset.sum_const_zero] using hc.symm)
  let i : D := ⟨(⟨a',by omega⟩,⟨b',by omega⟩),ha,hb,hs⟩
  let u (j : M[a i]) := p.coeff (E[a i,j])
  let v (j : M[b i]) := q.coeff (E[b i,j])
  have hu : h1053FourForm (a i) u = p := h1053FourForm_of_coeff a' p hp
  have hv : h1053FourForm (b i) v = q := h1053FourForm_of_coeff b' q hq
  apply hab i c u v hcn
  intro k
  have h := congrArg (fun t : MvPolynomial (Fin 4) L => t.coeff (E[d,k])) hc
  rw [← hu,← hv,productTable_coeff] at h
  simpa only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,g,h1053FourForm_coeff,
    smul_eq_mul,productTable_baseChange] using h

#print axioms h1053FourForm_of_coeff
#print axioms h1053FourFormIdealAvoidsProducts

private theorem fourFormTransferEquation (d : Nat) (hd : 3 ≤ d)
    (S : (Fin 4 → MvPolynomial (Fin 4) K) → Prop)
    (witness : let cs := List.replicate 4 (d-1)
      let ds (i : Fin cs.length) := cs[i.val]+1
      let cap := f06WideCap 4 (cs.sum+1)
      ∃ p : MvPolynomial (F06CoefficientIndex cap ds) K,
        MvPolynomial.eval (f06PowerPoint (K := K) (cs.sum+1) ds) p ≠ 0 ∧
        ∀ y, MvPolynomial.eval y p ≠ 0 → S (f06FamilyFromCoefficients cap ds y)) :
    ∃ R : MvPolynomial (Fin 4 × M[d]) K, R ≠ 0 ∧
      ∀ w : Fin 4 × M[d] → K, MvPolynomial.eval w R ≠ 0 →
        S (fun i : Fin 4 => h1053FourForm d (fun k => w (i,k))) := by
  let cs := List.replicate 4 (d-1)
  let bound := cs.sum+1
  let cap := f06WideCap 4 bound
  let degree (_ : Fin 4) := d
  have bound_ge : d ≤ bound := by
    simp only [bound,cs,List.sum_replicate,nsmul_eq_mul]
    omega
  have hd' : d-1+1=d := Nat.sub_add_cancel (by omega)
  let good (ds : Fin 4 → Nat) := ∃ p : MvPolynomial (F06CoefficientIndex cap ds) K,
      MvPolynomial.eval (f06PowerPoint (K := K) bound ds) p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 → S (f06FamilyFromCoefficients cap ds y)
  have hspec : good (fun i : Fin 4 => cs[i.val]+1) := witness
  have hdegree : (fun i : Fin 4 => cs[i.val]+1) = degree := by
    funext i
    rw [show cs[i.val] = d-1 from List.getElem_replicate _, hd']
  have hbase : good degree := hdegree ▸ hspec
  let localExponents : M[d] ≃ F06LayerIndex cap d := (h1053FourExponents d).trans
    (Equiv.subtypeEquivRight (fun e => by
      rw [f06MemSupport, f06Weight, ← Finsupp.degree_eq_sum]
      exact ⟨fun h => ⟨f06LeWideCap_of_degree e (h.symm ▸ bound_ge),h⟩, And.right⟩))
  let e : Fin 4 × M[d] ≃ F06CoefficientIndex cap degree :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) localExponents).trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨p,hp,hr⟩ := hbase
  let x := f06PowerPoint (K := K) bound degree
  let R := MvPolynomial.rename e.symm p
  have hx : MvPolynomial.eval (x ∘ e) R ≠ 0 := by
    simpa only [R,MvPolynomial.eval_rename,Function.comp_assoc,e.self_comp_symm,
      Function.comp_id] using hp
  refine ⟨R,fun h => hx (by rw [h,map_zero]),fun w hw => ?_⟩
  let y := w ∘ e.symm
  have hy : MvPolynomial.eval y p ≠ 0 := by
    simpa only [R, MvPolynomial.eval_rename] using hw
  have hG : f06FamilyFromCoefficients cap degree y =
      (fun i : Fin 4 => h1053FourForm d (fun k => w (i,k))) := by
    funext i
    rw [← h1053FourForm_of_coeff d (f06FamilyFromCoefficients cap degree y i)
      (f06FamilyFromCoefficients_homogeneous cap degree y i)]
    congr 1
    funext k
    change (f06FamilyFromCoefficients cap degree y i).coeff (localExponents k).val = w (i,k)
    rw [f06FamilyFromCoefficients_coeff]
    change w (e.symm (e (i,k))) = w (i,k)
    rw [e.symm_apply_apply]
  rw [← hG]
  exact hr y hy

private theorem fourFormRegularEquation (d : Nat) (hd : 3 ≤ d) :
    ∃ R : MvPolynomial (Fin 4 × M[d]) K, R ≠ 0 ∧
      ∀ w : Fin 4 × M[d] → K, MvPolynomial.eval w R ≠ 0 →
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K)
          (List.ofFn fun i : Fin 4 => h1053FourForm d (fun k => w (i,k))) ∧
        ∀ T, Module.finrank K (F06IdealLayerQuotient
          (Ideal.span (Set.range fun i : Fin 4 => h1053FourForm d (fun k => w (i,k)))) T) =
            f06PowerCount (List.replicate 4 (d-1)) T :=
  fourFormTransferEquation (K := K) d hd (fun G =>
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K) (List.ofFn G) ∧
    ∀ T, Module.finrank K (F06IdealLayerQuotient (Ideal.span (Set.range G)) T) =
      f06PowerCount (List.replicate 4 (d-1)) T)
    (f06GenericBaseRegular (K := K) (List.replicate 4 (d-1)))

universe u

private theorem fourForm_map {K L : Type u} [Field K] [Field L] (f : K →+* L)
    (d : Nat) (v : M[d] → K) :
    MvPolynomial.map f (h1053FourForm d v) = h1053FourForm d (fun k => f (v k)) := by
  simp only [h1053FourForm,map_sum,MvPolynomial.map_monomial]

/-- A single nonempty open on ordered quadruples gives actual Mathlib regular
sequences and degree-`d` product avoidance in the extended ideal. The
extension clause in particular applies to an algebraic closure. -/
public theorem h1053RegularFourFormAvoidanceOpen {K : Type u} [Field K] [Infinite K]
    (d : Nat) (hd : 3 ≤ d) :
    ∃ P : MvPolynomial (Fin 4 × M[d]) K, P ≠ 0 ∧
      (∃ w : Fin 4 × M[d] → K, MvPolynomial.eval w P ≠ 0) ∧
      (∀ w : Fin 4 × M[d] → K, MvPolynomial.eval w P ≠ 0 →
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K)
          (List.ofFn fun i : Fin 4 => h1053FourForm d (fun k => w (i,k))) ∧
        ∀ T, Module.finrank K (F06IdealLayerQuotient
          (Ideal.span (Set.range fun i : Fin 4 => h1053FourForm d (fun k => w (i,k)))) T) =
            f06PowerCount (List.replicate 4 (d-1)) T) ∧
      ∀ (w : Fin 4 × M[d] → K), MvPolynomial.eval w P ≠ 0 →
        ∀ {L : Type u} [Field L] [Algebra K L],
        ∀ a b : Nat, 0 < a → 0 < b → a+b=d →
          ∀ p q : MvPolynomial (Fin 4) L, p.IsHomogeneous a → q.IsHomogeneous b →
            p*q ∈ (Ideal.span (Set.range (fun i : Fin 4 => h1053FourForm d (fun k => w (i,k))))).map
              (MvPolynomial.map (algebraMap K L)) →
            p=0 ∨ q=0 := by
  obtain ⟨R,hR,hr⟩ := fourFormRegularEquation (K := K) d hd
  obtain ⟨P,hP,hw,h⟩ := h1053FourFormIdealAvoidsProducts d hd R hR
  refine ⟨P,hP,hw,?_,?_⟩
  · intro w hwp
    have hw' : MvPolynomial.aeval w P ≠ 0 := by simpa [MvPolynomial.aeval_eq_eval] using hwp
    apply hr w
    simpa [MvPolynomial.aeval_eq_eval] using (h w hw').1
  · intro w hwp L _ _ a b ha hb hab p q hp hq hmem
    let f := algebraMap K L
    let wL := f ∘ w
    have hwp' : MvPolynomial.aeval w P ≠ 0 := by simpa [MvPolynomial.aeval_eq_eval] using hwp
    have hx : MvPolynomial.aeval wL P ≠ 0 := by
      have he := MvPolynomial.comp_aeval_apply (f := w) (Algebra.ofId K L) P
      change f (MvPolynomial.aeval w P) = MvPolynomial.aeval wL P at he
      rw [← he]
      exact (map_ne_zero f).2 hwp'
    apply (h wL hx).2 a b ha hb hab p q hp hq
    have he : (MvPolynomial.map f ∘ (fun i : Fin 4 => h1053FourForm d (fun k => w (i,k)))) =
        (fun i : Fin 4 => h1053FourForm d (fun k => wL (i,k))) := by
      funext i
      exact fourForm_map f d _
    rw [Ideal.map_span, ← Set.range_comp,he] at hmem
    exact hmem

#print axioms h1053RegularFourFormAvoidanceOpen

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An ideal generated in degrees at least `d` cannot contain a nonzero
homogeneous element of lower degree. -/
public theorem h1053IdealNoEarlyRelations {m : Nat} {ι : Type*} [Fintype ι]
    (d : Nat) (g : ι → MvPolynomial (Fin m) K) (ds : ι → Nat)
    (hg : ∀ i, (g i).IsHomogeneous (ds i)) (hd : ∀ i, d ≤ ds i)
    {t : Nat} (ht : t < d) {p : MvPolynomial (Fin m) K} (hp : p.IsHomogeneous t)
    (hm : p ∈ Ideal.span (Set.range g)) : p = 0 := by
  classical
  obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin m) K)).mp hm
  have hz (i : ι) : MvPolynomial.homogeneousComponent t (s i • g i) = 0 := by
    ext e
    rw [show (0 : MvPolynomial (Fin m) K).coeff e = 0 by simp,
      MvPolynomial.coeff_homogeneousComponent]
    split
    · rename_i h
      change (s i * g i).coeff e = 0
      have ht' : e.degree = t := by simpa [Finsupp.degree_apply] using h
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro b hb
      have hdeg : b.1.degree+b.2.degree=e.degree := by
        have h := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hb)
        simpa only [map_add] using h
      rw [(hg i).coeff_eq_zero (show b.2.degree ≠ ds i by have := hd i; omega),mul_zero]
    · rfl
  have h := congrArg (MvPolynomial.homogeneousComponent t) hs
  simpa only [map_sum,hz,Finset.sum_const_zero,MvPolynomial.homogeneousComponent_eq_self hp] using h.symm

public theorem h1053ImageLayers_disjoint {m : Nat} (J : Ideal (MvPolynomial (Fin m) K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    {s t : Nat} (hne : s ≠ t) :
    Disjoint (h1053ImageLayer (Ideal.Quotient.mkₐ K J) s)
      (h1053ImageLayer (Ideal.Quotient.mkₐ K J) t) := by
  refine Submodule.disjoint_def.mpr ?_
  intro z hzs hzt
  obtain ⟨p,hp,hpz⟩ := Submodule.mem_map.mp hzs
  obtain ⟨q,hq,hqz⟩ := Submodule.mem_map.mp hzt
  have hpq : p-q ∈ J := Ideal.Quotient.eq.mp ((show Ideal.Quotient.mk J p = z from hpz).trans
    (show Ideal.Quotient.mk J q = z from hqz).symm)
  have hc := MvPolynomial.homogeneousComponent_mem_of_mem hJ hpq s
  rw [map_sub,MvPolynomial.homogeneousComponent_eq_self hp,
    MvPolynomial.homogeneousComponent_of_mem hq,ite_eq_right hne,sub_zero] at hc
  exact hpz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hc)

private theorem imageLayerFinite {m : Nat} (J : Ideal (MvPolynomial (Fin m) K)) (t : Nat) :
    FiniteDimensional K (h1053ImageLayer (Ideal.Quotient.mkₐ K J) t) := by
  let : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin m) K t) :=
    (Submodule.fg_iff_finiteDimensional _).mp (MvPolynomial.homogeneousSubmodule_fg (Fin m) K t)
  exact (h1053IdealLayerEquiv J t).finiteDimensional

/-- A bounded set of nonzero homogeneous layers spans a finite quotient,
independently of how the upper bound was proved. -/
public theorem h1053QuotientFiniteOfLayersBound {m : Nat}
    (J : Ideal (MvPolynomial (Fin m) K)) (N : Nat)
    (above : ∀ t > N, h1053ImageLayer (Ideal.Quotient.mkₐ K J) t = ⊥) :
    FiniteDimensional K (MvPolynomial (Fin m) K ⧸ J) := by
  classical
  let A := MvPolynomial (Fin m) K ⧸ J
  let Q := Ideal.Quotient.mkₐ K J
  let L := h1053ImageLayer Q
  let (t : Nat) : FiniteDimensional K (L t) := imageLayerFinite J t
  have whole : (⨆ i : Fin (N+1), L i.val) = (⊤ : Submodule K A) := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Q p ∈ _
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    apply Submodule.sum_mem
    intro t _
    have hterm : Q (MvPolynomial.homogeneousComponent t p) ∈ L t :=
      Submodule.mem_map.mpr ⟨_, MvPolynomial.homogeneousComponent_mem t p, rfl⟩
    by_cases ht : t ≤ N
    · exact (le_iSup (fun i : Fin (N+1) => L i.val) ⟨t,by omega⟩) hterm
    · change Q (MvPolynomial.homogeneousComponent t p) ∈
        h1053ImageLayer (Ideal.Quotient.mkₐ K J) t at hterm
      rw [above t (by omega),Submodule.mem_bot] at hterm
      rw [hterm]
      exact Submodule.zero_mem _
  let : FiniteDimensional K (↑(⨆ i : Fin (N+1), L i.val) : Type _) := inferInstance
  exact ((LinearEquiv.ofEq _ _ whole).trans Submodule.topEquiv).finiteDimensional

/-- The coefficient profile identifies the top layer and gives a nonzero
linear functional there. These consequences do not assume that the socle
has no lower components. -/
public theorem h1053QuotientTopOfProfile {m : Nat} (J : Ideal (MvPolynomial (Fin m) K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K)) (cs : List Nat)
    (hr : ∀ t, Module.finrank K (F06IdealLayerQuotient J t) = f06PowerCount cs t) :
    let N := cs.sum
    let A := MvPolynomial (Fin m) K ⧸ J
    let L := h1053ImageLayer (Ideal.Quotient.mkₐ K J)
    FiniteDimensional K A ∧ (∀ t < N, Disjoint (L t) (L N)) ∧
      Module.finrank K (L N) = 1 ∧ (∀ t > N, L t = ⊥) ∧
      ∃ trace : A →ₗ[K] K, ∃ x ∈ L N, trace x ≠ 0 := by
  classical
  let N := cs.sum
  let A := MvPolynomial (Fin m) K ⧸ J
  let L := h1053ImageLayer (Ideal.Quotient.mkₐ K J)
  let (t : Nat) : FiniteDimensional K (L t) := imageLayerFinite J t
  have dims (t : Nat) : Module.finrank K (L t) = f06PowerCount cs t :=
    (h1053IdealLayerEquiv J t).finrank_eq.symm.trans (hr t)
  have topdim : Module.finrank K (L N) = 1 := (dims N).trans (f06BaselineCount_socle cs)
  have above (t : Nat) (ht : N < t) : L t = ⊥ :=
    Submodule.finrank_eq_zero.mp ((dims t).trans (f06BaselineCount_zero_above cs t ht))
  let : FiniteDimensional K A := h1053QuotientFiniteOfLayersBound J N above
  have ht : 0 < Module.finrank K (L N) := by rw [topdim]; decide
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp ht
  have hne : (x : A) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨trace,htrace⟩ := Module.Projective.exists_dual_ne_zero K hne
  exact ⟨inferInstance,fun t ht => h1053ImageLayers_disjoint J hJ (ne_of_lt ht),topdim,above,
    trace,x,x.property,htrace⟩

#print axioms h1053IdealNoEarlyRelations
#print axioms h1053QuotientFiniteOfLayersBound
#print axioms h1053QuotientTopOfProfile

/-- To put the entire socle in degree `N`, it is enough to rule out
homogeneous annihilators below `N`; degrees above `N` are already zero. -/
public theorem h1053SocleTopOfLayers {m : Nat} (J : Ideal (MvPolynomial (Fin m) K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K)) (N : Nat)
    (above : ∀ t > N, h1053ImageLayer (Ideal.Quotient.mkₐ K J) t = ⊥)
    (low : ∀ t < N, ∀ p : MvPolynomial (Fin m) K, p.IsHomogeneous t →
      (∀ j, p * MvPolynomial.X j ∈ J) → p ∈ J)
    (z : MvPolynomial (Fin m) K ⧸ J)
    (hz : ∀ j, z * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) :
    z ∈ h1053ImageLayer (Ideal.Quotient.mkₐ K J) N := by
  classical
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  let Q := Ideal.Quotient.mkₐ K J
  let L := h1053ImageLayer Q
  have hc (t : Nat) : Q (MvPolynomial.homogeneousComponent t p) ∈ L t :=
    Submodule.mem_map.mpr ⟨_, MvPolynomial.homogeneousComponent_mem t p, rfl⟩
  have hx (t : Nat) (j : Fin m) :
      MvPolynomial.homogeneousComponent t p * MvPolynomial.X j ∈ J := by
    have hm : p * MvPolynomial.X j ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hz j)
    have hm' := MvPolynomial.homogeneousComponent_mem_of_mem hJ hm (t+1)
    have hx : (MvPolynomial.X j : MvPolynomial (Fin m) K).IsWeightedHomogeneous
        (1 : Fin m → Nat) 1 := MvPolynomial.isHomogeneous_X K j
    have he := MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (f := p) hx (show 1 ≤ t+1 by omega)
    change MvPolynomial.homogeneousComponent (t+1) (p * MvPolynomial.X j) =
      MvPolynomial.homogeneousComponent (t+1-1) p * MvPolynomial.X j at he
    rwa [he,Nat.add_sub_cancel] at hm'
  change Q p ∈ L N
  rw [← MvPolynomial.sum_homogeneousComponent p,map_sum]
  apply Submodule.sum_mem
  intro t _
  rcases lt_trichotomy t N with ht | rfl | ht
  · have hi := low t ht _ (MvPolynomial.homogeneousComponent_mem t p) (hx t)
    have he : Q (MvPolynomial.homogeneousComponent t p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hi
    rw [he]
    exact Submodule.zero_mem _
  · exact hc t
  · have hi := hc t
    change Q (MvPolynomial.homogeneousComponent t p) ∈ h1053ImageLayer Q t at hi
    rw [above t ht,Submodule.mem_bot] at hi
    rw [hi]
    exact Submodule.zero_mem _

#print axioms h1053SocleTopOfLayers

/-- The first-relation product exclusion also rules out socle elements of
positive degree below `d`: multiply a representative by any variable. -/
public theorem h1053NoEarlyAnnihilator {m : Nat} (j : Fin m) {ι : Type*} [Fintype ι]
    (d : Nat) (hd : 2 ≤ d) (g : ι → MvPolynomial (Fin m) K) (ds : ι → Nat)
    (hg : ∀ i, (g i).IsHomogeneous (ds i)) (hds : ∀ i, d ≤ ds i)
    (avoid : ∀ a b, 0 < a → 0 < b → a+b=d →
      ∀ p q : MvPolynomial (Fin m) K, p.IsHomogeneous a → q.IsHomogeneous b →
        p*q ∈ Ideal.span (Set.range g) → p=0 ∨ q=0)
    {t : Nat} (ht : t < d) {p : MvPolynomial (Fin m) K} (hp : p.IsHomogeneous t)
    (hm : p * MvPolynomial.X j ∈ Ideal.span (Set.range g)) : p=0 := by
  have hX : (MvPolynomial.X j : MvPolynomial (Fin m) K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K j
  have hX' : (MvPolynomial.X j : MvPolynomial (Fin m) K) ≠ 0 := MvPolynomial.X_ne_zero j
  by_cases h : t+1 < d
  · have hz := h1053IdealNoEarlyRelations d g ds hg hds h (hp.mul hX) hm
    exact (mul_eq_zero.mp hz).resolve_right hX'
  · exact (avoid t 1 (by omega) (by decide) (by omega) _ _ hp hX hm).resolve_right hX'

#print axioms h1053NoEarlyAnnihilator

section JointSocleRank

variable {r s c : Type*} [Fintype r] [Fintype s] [Fintype c]

omit [Fintype r] in
private theorem columnRangeSup (A : Matrix r s K) (B : Matrix r c K) :
    (Matrix.fromCols A B).mulVecLin.range = A.mulVecLin.range ⊔ B.mulVecLin.range := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    rw [Matrix.mulVecLin_apply,Matrix.fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨z ∘ Sum.inl,rfl⟩ ⟨z ∘ Sum.inr,rfl⟩
  · intro hv
    obtain ⟨_,⟨u,rfl⟩,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨Sum.elim u w,?_⟩
    exact Matrix.fromCols_mulVec_sumElim A B u w

omit [Fintype r] in
private theorem jointQuotientRank (A : Matrix r s K) (B : Matrix r c K) :
    Module.finrank K ((B.mulVecLin.range).mkQ.comp A.mulVecLin).range + B.rank =
      (Matrix.fromCols A B).rank := by
  let f := A.mulVecLin
  let g := B.mulVecLin
  let V := g.range
  let S := f.range ⊔ V
  let F := V.mkQ.comp S.subtype
  have hf : F.range = (V.mkQ.comp f).range := by
    change (V.mkQ.comp S.subtype).range = _
    rw [LinearMap.range_comp,Submodule.range_subtype]
    dsimp only [S]
    rw [Submodule.map_sup,Submodule.mkQ_map_self,sup_bot_eq,← LinearMap.range_comp]
  have hk : F.ker = V.comap S.subtype := by
    rw [show F = V.mkQ.comp S.subtype from rfl,LinearMap.ker_comp,Submodule.ker_mkQ]
  have hd := F.finrank_range_add_finrank_ker
  rw [hf,hk,(Submodule.comapSubtypeEquivOfLe (show V ≤ S from le_sup_right)).finrank_eq] at hd
  change Module.finrank K (V.mkQ.comp f).range + Module.finrank K V =
    Module.finrank K (Matrix.fromCols A B).mulVecLin.range
  rw [columnRangeSup]
  exact hd

omit [Fintype r] in
/-- A lower bound on the rank of the two blocks together controls the
entire common kernel modulo target relations. Exact source and target
relation ranks are required independently; no inference from a single
nonvanishing minor of the raw multiplication matrix is used. -/
public theorem h1053JointKernelOfBlockRank {b : Type*} [Fintype b]
    (A₀ A₁ : Matrix r s K) (B₀ B₁ : Matrix r c K) (C₀ C₁ : Matrix s b K)
    (hB : B₀.rank = B₁.rank) (hC : C₀.rank = C₁.rank)
    (hR : (Matrix.fromCols A₀ B₀).rank ≤ (Matrix.fromCols A₁ B₁).rank)
    (hbase : ((B₀.mulVecLin.range).mkQ.comp A₀.mulVecLin).ker = C₀.mulVecLin.range)
    (hinc : C₁.mulVecLin.range ≤ ((B₁.mulVecLin.range).mkQ.comp A₁.mulVecLin).ker) :
    ((B₁.mulVecLin.range).mkQ.comp A₁.mulVecLin).ker = C₁.mulVecLin.range := by
  have h0 := jointQuotientRank A₀ B₀
  have h1 := jointQuotientRank A₁ B₁
  have k0 := ((B₀.mulVecLin.range).mkQ.comp A₀.mulVecLin).finrank_range_add_finrank_ker
  have k1 := ((B₁.mulVecLin.range).mkQ.comp A₁.mulVecLin).finrank_range_add_finrank_ker
  rw [hbase] at k0
  apply (Submodule.eq_of_le_of_finrank_le hinc ?_).symm
  change _ ≤ C₁.rank
  change _ + C₀.rank = _ at k0
  omega

variable {σ : Type*}

/-- Preserve the joint-block rank at an exact witness and transfer the
kernel equality on any point satisfying the two exact auxiliary ranks. -/
public theorem h1053JointKernelPolynomial {b : Type*} [Fintype b]
    (A : Matrix r s (MvPolynomial σ K)) (B : Matrix r c (MvPolynomial σ K))
    (C : Matrix s b (MvPolynomial σ K)) (x : σ → K)
    (hbase : (((B.map (MvPolynomial.eval x)).mulVecLin.range).mkQ.comp
      (A.map (MvPolynomial.eval x)).mulVecLin).ker = (C.map (MvPolynomial.eval x)).mulVecLin.range) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y : σ → K, MvPolynomial.eval y p ≠ 0 →
        (B.map (MvPolynomial.eval x)).rank = (B.map (MvPolynomial.eval y)).rank →
        (C.map (MvPolynomial.eval x)).rank = (C.map (MvPolynomial.eval y)).rank →
        (C.map (MvPolynomial.eval y)).mulVecLin.range ≤
          (((B.map (MvPolynomial.eval y)).mulVecLin.range).mkQ.comp
            (A.map (MvPolynomial.eval y)).mulVecLin).ker →
        (((B.map (MvPolynomial.eval y)).mulVecLin.range).mkQ.comp
          (A.map (MvPolynomial.eval y)).mulVecLin).ker =
            (C.map (MvPolynomial.eval y)).mulVecLin.range := by
  obtain ⟨p,hp,h⟩ := rankLowerPolynomial (Matrix.fromCols A B) x
  refine ⟨p,hp,fun y hy hB hC hinc => ?_⟩
  have he (z : σ → K) : (Matrix.fromCols A B).map (MvPolynomial.eval z) =
      Matrix.fromCols (A.map (MvPolynomial.eval z)) (B.map (MvPolynomial.eval z)) := by
    ext i j
    cases j <;> rfl
  exact h1053JointKernelOfBlockRank _ _ _ _ _ _ hB hC (by simpa only [he] using h y hy) hbase hinc

#print axioms h1053JointKernelOfBlockRank
#print axioms h1053JointKernelPolynomial

end JointSocleRank

section VariableRelationBlocks

variable {r c j : Type*} [Fintype c] [Fintype j] [DecidableEq j]

private theorem blockDiagonal_mulVecLin_constant (B : Matrix r c K) (v : c × j → K)
    (k : j) (a : r) :
    (Matrix.blockDiagonal (fun _ : j => B)).mulVecLin v (a,k) =
      B.mulVecLin (fun b => v (b,k)) a := by
  classical
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right,
    Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- The independent relation block for each target is precisely the set of
families whose individual components lie in the target relation range. -/
public theorem h1053BlockDiagonalRange (B : Matrix r c K) (v : r × j → K) :
    v ∈ (Matrix.blockDiagonal (fun _ : j => B)).mulVecLin.range ↔
      ∀ k : j, (fun a => v (a,k)) ∈ B.mulVecLin.range := by
  constructor
  · rintro ⟨u,rfl⟩ k
    exact ⟨fun b => u (b,k),funext (fun a => (blockDiagonal_mulVecLin_constant B u k a).symm)⟩
  · intro hv
    choose coords hc using hv
    refine ⟨fun it => coords it.2 it.1,?_⟩
    funext it
    obtain ⟨a,k⟩ := it
    rw [blockDiagonal_mulVecLin_constant]
    exact congrFun (hc k) a

/-- Exact rank cost of adjoining one copy of the relations for each target. -/
public theorem h1053BlockDiagonalRank [Fintype r] (B : Matrix r c K) :
    (Matrix.blockDiagonal (fun _ : j => B)).rank = Fintype.card j * B.rank := by
  let V := (Matrix.blockDiagonal (fun _ : j => B)).mulVecLin.range
  let W := B.mulVecLin.range
  let E : V ≃ₗ[K] (j → W) :=
    { toFun := fun v k => ⟨fun a => v.val (a,k),(h1053BlockDiagonalRange B v.val).mp v.property k⟩
      invFun := fun w => ⟨fun it => (w it.2).val it.1,
        (h1053BlockDiagonalRange B _).mpr (fun k => (w k).property)⟩
      left_inv := fun v => Subtype.ext (funext fun it => by cases it; rfl)
      right_inv := fun w => funext (fun k => Subtype.ext rfl)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change Module.finrank K V = Fintype.card j * Module.finrank K W
  rw [E.finrank_eq,Module.finrank_pi_fintype]
  simp

end VariableRelationBlocks

section VariableMultiplication

variable {n : Nat}

private theorem wideLayerExpansion (bound t : Nat) (ht : t ≤ bound)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous t) :
    (∑ i : F06LayerIndex (f06WideCap n bound) t, MvPolynomial.monomial i.val (p.coeff i.val)) = p := by
  classical
  let cap := f06WideCap n bound
  have degree (i : F06LayerIndex cap t) : i.val.degree = t := by
    rw [Finsupp.degree_eq_sum]
    exact ((f06MemSupport cap i.val t).mp i.property).2
  ext e
  rw [MvPolynomial.coeff_sum]
  by_cases he : e.degree = t
  · let i : F06LayerIndex cap t := ⟨e,(f06MemSupport cap e t).mpr
        ⟨f06LeWideCap_of_degree e (he ▸ ht), by rw [f06Weight,← Finsupp.degree_eq_sum,he]⟩⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ hj
      have hn : j.val ≠ e := fun eq => hj (Subtype.ext eq)
      simp [hn]
    · simp
  · rw [hp.coeff_eq_zero he]
    apply Finset.sum_eq_zero
    intro i _
    have hn : i.val ≠ e := fun h => he (h ▸ degree i)
    simp [hn]

variable {R : Type*} [Semiring R]

/-- Joint coordinate matrix of all variable multiplications, retaining all
target degrees below an ambient wide cap. Entries are constants zero or one. -/
@[expose] public noncomputable def h1053VariableMultiplicationMatrix (cap : F06Exponent n) (t : Nat) :
    Matrix (F06LayerIndex cap (t+1) × Fin n) (F06LayerIndex cap t) R := by
  classical
  exact fun row c => if c.val + Finsupp.single row.2 1 = row.1.val then 1 else 0

public theorem h1053VariableMultiplicationMatrix_apply (bound t : Nat) (ht : t ≤ bound)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous t) :
    let cap := f06WideCap n bound
    ∀ (a : F06LayerIndex cap (t+1)) (k : Fin n),
      (h1053VariableMultiplicationMatrix (R := K) cap t).mulVecLin
          (f06LayerProjection cap t p) (a,k) =
        f06LayerProjection cap (t+1) (p * MvPolynomial.X k) a := by
  classical
  intro cap a k
  have he := wideLayerExpansion bound t ht p hp
  conv_rhs => rw [← he]
  simp only [h1053VariableMultiplicationMatrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    f06LayerProjection_apply,Finset.sum_mul,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (MvPolynomial.monomial i.val (p.coeff i.val) *
      MvPolynomial.monomial (Finsupp.single k 1) 1).coeff a.val
  rw [MvPolynomial.monomial_mul_monomial,MvPolynomial.coeff_monomial]
  split <;> simp_all

#print axioms h1053BlockDiagonalRank
#print axioms h1053VariableMultiplicationMatrix_apply

end VariableMultiplication

section SocleLayerMembership

variable {n : Nat} {ι : Type*} [Fintype ι]

private theorem wideRelationMatrix_mem_iff (bound t : Nat) (ht : t ≤ bound)
    (d : ι → Nat) (y : F06CoefficientIndex (f06WideCap n bound) d → K)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous t) :
    let cap := f06WideCap n bound
    f06LayerProjection cap t p ∈
      ((f06SharedCoefficientMatrix cap d t).map (MvPolynomial.eval y)).mulVecLin.range ↔
      p ∈ Ideal.span (Set.range (f06FamilyFromCoefficients cap d y)) := by
  classical
  dsimp only
  let cap := f06WideCap n bound
  let g := f06FamilyFromCoefficients cap d y
  let J := Ideal.span (Set.range g)
  have hg (i : ι) : (g i).IsHomogeneous (d i) := f06FamilyFromCoefficients_homogeneous cap d y i
  have hy : (f06SharedCoefficientMatrix cap d t).map (MvPolynomial.eval (f06PointOfFamily cap d g)) =
      (f06SharedCoefficientMatrix cap d t).map (MvPolynomial.eval y) := by
    ext e j
    exact (f06SharedCoefficientMatrix_eval_witness cap d t g e j).trans
      (f06SharedCoefficientMatrix_eval cap d t y e j).symm
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d i,hg i⟩
  change f06LayerProjection cap t p ∈
    ((f06SharedCoefficientMatrix cap d t).map (MvPolynomial.eval y)).mulVecLin.range ↔ p ∈ J
  rw [← hy,Matrix.range_mulVecLin,f06EvaluatedColumnSpan_eq_relations _ _ _ _ hg,
    ← f06MapIdeal_eq_layerRelations cap t g d hg]
  constructor
  · rintro ⟨q,hq,he⟩
    have hq' := MvPolynomial.homogeneousComponent_mem_of_mem hJ hq t
    have hcmp : MvPolynomial.homogeneousComponent t q = p := by
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hd : e.degree = t
      · rw [ite_eq_left hd]
        let j : F06LayerIndex cap t := ⟨e, (f06MemSupport cap e t).mpr
          ⟨f06LeWideCap_of_degree e (hd ▸ ht), by rw [f06Weight,← Finsupp.degree_eq_sum,hd]⟩⟩
        simpa only [f06LayerProjection_apply,j] using congrFun he j
      · rw [ite_eq_right hd,hp.coeff_eq_zero hd]
    exact hcmp ▸ hq'
  · intro hm
    exact ⟨p,hm,rfl⟩

/-- The joint matrix kernel modulo the independent relation blocks is
exactly annihilation by every coordinate variable in the ordinary quotient. -/
public theorem h1053SocleLayerMatrixKernel_iff (bound t : Nat) (ht : t+1 ≤ bound)
    (d : ι → Nat) (y : F06CoefficientIndex (f06WideCap n bound) d → K)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous t) :
    let cap := f06WideCap n bound
    let B := Matrix.blockDiagonal (fun _ : Fin n =>
      (f06SharedCoefficientMatrix cap d (t+1)).map (MvPolynomial.eval y))
    let A := h1053VariableMultiplicationMatrix (R := K) cap t
    f06LayerProjection cap t p ∈ ((B.mulVecLin.range).mkQ.comp A.mulVecLin).ker ↔
      ∀ j, p*MvPolynomial.X j ∈ Ideal.span (Set.range (f06FamilyFromCoefficients cap d y)) := by
  intro cap B A
  rw [LinearMap.mem_ker, LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change A.mulVecLin (f06LayerProjection cap t p) ∈ B.mulVecLin.range ↔ _
  rw [show B = Matrix.blockDiagonal (fun _ : Fin n =>
    (f06SharedCoefficientMatrix cap d (t+1)).map (MvPolynomial.eval y)) from rfl,
    h1053BlockDiagonalRange]
  have hact (j : Fin n) : (fun a => A.mulVecLin (f06LayerProjection cap t p) (a,j)) =
      f06LayerProjection cap (t+1) (p*MvPolynomial.X j) :=
    funext (fun a => h1053VariableMultiplicationMatrix_apply bound t (by omega) p hp a j)
  simp only [hact]
  constructor
  · intro h j
    exact (wideRelationMatrix_mem_iff bound (t+1) ht d y _ (hp.mul (MvPolynomial.isHomogeneous_X K j))).mp (h j)
  · intro h j
    exact (wideRelationMatrix_mem_iff bound (t+1) ht d y _ (hp.mul (MvPolynomial.isHomogeneous_X K j))).mpr (h j)

#print axioms h1053SocleLayerMatrixKernel_iff

end SocleLayerMembership

/-- In the quotient by pure powers every surviving exponent below the top
leaves at least one variable available. The shifted coefficient cannot
cancel, so a class killed by all variables must be zero in that layer. -/
public theorem h1053PowerIdeal_noLowerAnnihilator {n : Nat} (cap : F06Exponent n)
    (t : Nat) (ht : t < f06Weight cap) (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous t)
    (hann : ∀ j, p * MvPolynomial.X j ∈ f06CapIdeal cap) : p ∈ f06CapIdeal cap := by
  classical
  apply (f06MemCapIdealIff cap p).mpr
  intro e he
  by_cases hdegree : e.degree = t
  · have hlt : ∃ j, e j < cap j := by
      by_contra! h
      have hsame : e = cap := le_antisymm he h
      rw [hsame] at hdegree
      rw [f06Weight, ← Finsupp.degree_eq_sum, hdegree] at ht
      omega
    obtain ⟨j,hj⟩ := hlt
    let s : F06Exponent n := Finsupp.single j 1
    have hs : e+s ≤ cap := by
      intro i
      by_cases hi : i=j
      · subst i
        simpa [s] using hj
      · simpa [s,Finsupp.single_eq_of_ne hi] using he i
    have hz := f06CoeffZeroOfCapIdeal cap (e+s) (p*MvPolynomial.X j) (hann j) hs
    have hsupp : j ∈ (e+s).support := by simp [s]
    rw [MvPolynomial.coeff_mul_X',ite_eq_left hsupp,show Finsupp.single j 1 = s from rfl,
      add_tsub_cancel_right] at hz
    exact hz
  · exact hp.coeff_eq_zero hdegree

#print axioms h1053PowerIdeal_noLowerAnnihilator

section PersistentSocleLayers

variable {n : Nat} {ι : Type*} [Fintype ι]

private theorem evaluatedSocleKernel_eq_iff (bound t : Nat) (ht : t+1 ≤ bound)
    (d : ι → Nat) (y : F06CoefficientIndex (f06WideCap n bound) d → K) :
    let cap := f06WideCap n bound
    let J := Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))
    let B := Matrix.blockDiagonal (fun _ : Fin n =>
      (f06SharedCoefficientMatrix cap d (t+1)).map (MvPolynomial.eval y))
    let A := h1053VariableMultiplicationMatrix (R := K) cap t
    let C := (f06SharedCoefficientMatrix cap d t).map (MvPolynomial.eval y)
    ((B.mulVecLin.range).mkQ.comp A.mulVecLin).ker = C.mulVecLin.range ↔
      ∀ p : MvPolynomial (Fin n) K, p.IsHomogeneous t → (∀ j, p*MvPolynomial.X j ∈ J) → p ∈ J := by
  intro cap J B A C
  have surj := f06LayerProjection_surjectiveOnLayer (K := K) cap t
  have bridge {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous t) :
      f06LayerProjection cap t p ∈ ((B.mulVecLin.range).mkQ.comp A.mulVecLin).ker ↔
        ∀ j, p*MvPolynomial.X j ∈ J := h1053SocleLayerMatrixKernel_iff bound t ht d y p hp
  have rel {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous t) :
      f06LayerProjection cap t p ∈ C.mulVecLin.range ↔ p ∈ J :=
    wideRelationMatrix_mem_iff bound t (by omega) d y p hp
  constructor
  · intro h p hp ha
    exact (rel hp).mp (h ▸ (bridge hp).mpr ha)
  · intro h
    ext v
    obtain ⟨p,hp⟩ := surj v
    have hv : f06LayerProjection cap t p.val = v := hp
    rw [← hv,bridge p.property,rel p.property]
    exact ⟨h p.val p.property, fun hm j => J.mul_mem_right _ hm⟩

private theorem socleRelations_le_kernel (bound t : Nat) (ht : t+1 ≤ bound)
    (d : ι → Nat) (y : F06CoefficientIndex (f06WideCap n bound) d → K) :
    let cap := f06WideCap n bound
    let B := Matrix.blockDiagonal (fun _ : Fin n =>
      (f06SharedCoefficientMatrix cap d (t+1)).map (MvPolynomial.eval y))
    let A := h1053VariableMultiplicationMatrix (R := K) cap t
    let C := (f06SharedCoefficientMatrix cap d t).map (MvPolynomial.eval y)
    C.mulVecLin.range ≤ ((B.mulVecLin.range).mkQ.comp A.mulVecLin).ker := by
  intro cap B A C v hv
  obtain ⟨p,hp⟩ := f06LayerProjection_surjectiveOnLayer (K := K) cap t v
  have he : f06LayerProjection cap t p.val = v := hp
  rw [← he] at hv ⊢
  have hm := (wideRelationMatrix_mem_iff bound t (by omega) d y p.val p.property).mp hv
  exact (h1053SocleLayerMatrixKernel_iff bound t ht d y p.val p.property).mpr (fun j =>
    (Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))).mul_mem_right _ hm)

/-- Transfer absence of a homogeneous socle layer from a witness to a
principal open on which the two actual adjacent Hilbert dimensions match. -/
public theorem h1053SocleLayerOpen (bound t : Nat) (ht : t+1 ≤ bound) (d : ι → Nat)
    (x : F06CoefficientIndex (f06WideCap n bound) d → K)
    (hx : let J := Ideal.span (Set.range (f06FamilyFromCoefficients (f06WideCap n bound) d x))
      ∀ p : MvPolynomial (Fin n) K, p.IsHomogeneous t → (∀ j, p*MvPolynomial.X j ∈ J) → p ∈ J) :
    ∃ P : MvPolynomial (F06CoefficientIndex (f06WideCap n bound) d) K,
      MvPolynomial.eval x P ≠ 0 ∧
      ∀ y, MvPolynomial.eval y P ≠ 0 →
      let J (w : F06CoefficientIndex (f06WideCap n bound) d → K) :=
        Ideal.span (Set.range (f06FamilyFromCoefficients (f06WideCap n bound) d w))
      (∀ T, T = t ∨ T = t+1 → Module.finrank K (F06IdealLayerQuotient (J x) T) =
        Module.finrank K (F06IdealLayerQuotient (J y) T)) →
      ∀ p : MvPolynomial (Fin n) K, p.IsHomogeneous t → (∀ j, p*MvPolynomial.X j ∈ J y) → p ∈ J y := by
  classical
  let cap := f06WideCap n bound
  let σ := F06CoefficientIndex cap d
  let A := h1053VariableMultiplicationMatrix (R := MvPolynomial σ K) cap t
  let C (T : Nat) := f06SharedCoefficientMatrix (K := K) cap d T
  let B := Matrix.blockDiagonal (fun _ : Fin n => C (t+1))
  have hA (z : σ → K) : A.map (MvPolynomial.eval z) =
      h1053VariableMultiplicationMatrix (R := K) cap t := by
    ext a b
    simp only [A,h1053VariableMultiplicationMatrix,Matrix.map_apply]
    split <;> simp
  have hB (z : σ → K) : B.map (MvPolynomial.eval z) =
      Matrix.blockDiagonal (fun _ : Fin n => (C (t+1)).map (MvPolynomial.eval z)) :=
    Matrix.blockDiagonal_map _ _ (map_zero _)
  have hker := (evaluatedSocleKernel_eq_iff bound t ht d x).mpr hx
  obtain ⟨P,hP,h⟩ := h1053JointKernelPolynomial A B (C t) x (by rwa [hA,hB])
  refine ⟨P,hP,fun y hy hdim => ?_⟩
  have hr (T : Nat) (hT : T=t ∨ T=t+1) :
      ((C T).map (MvPolynomial.eval x)).rank = ((C T).map (MvPolynomial.eval y)).rank := by
    have ht' : T ≤ bound := by rcases hT with hT | hT <;> omega
    have hd := hdim T hT
    change Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸
        f06UncappedDegreeRelations T (f06FamilyFromCoefficients cap d x)) =
      Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸
        f06UncappedDegreeRelations T (f06FamilyFromCoefficients cap d y)) at hd
    rw [f06UncappedDimension_of_point bound T ht' d x,f06UncappedDimension_of_point bound T ht' d y] at hd
    have h1 := ((C T).map (MvPolynomial.eval x)).rank_le_card_height
    have h2 := ((C T).map (MvPolynomial.eval y)).rank_le_card_height
    change Fintype.card (F06LayerIndex cap T) - ((C T).map (MvPolynomial.eval x)).rank =
      Fintype.card (F06LayerIndex cap T) - ((C T).map (MvPolynomial.eval y)).rank at hd
    omega
  have hb : (B.map (MvPolynomial.eval x)).rank = (B.map (MvPolynomial.eval y)).rank := by
    rw [hB,hB,h1053BlockDiagonalRank,h1053BlockDiagonalRank,hr (t+1) (Or.inr rfl)]
  have hinc := socleRelations_le_kernel bound t ht d y
  have hfinal := h y hy hb (hr t (Or.inl rfl)) (by rwa [hA,hB])
  exact (evaluatedSocleKernel_eq_iff bound t ht d y).mp (by rwa [hA,hB] at hfinal)

#print axioms h1053SocleLayerOpen

end PersistentSocleLayers

/-- The standard coefficient chart of homogeneous complete intersections
contains an open through the pure powers with the predicted Hilbert
function and no socle below the predicted top. -/
public theorem h1053GenericCompleteIntersectionSocle (cs : List Nat) :
    let d (i : Fin cs.length) := cs[i.val]+1
    let cap := f06WideCap cs.length (cs.sum+1)
    let x := f06PowerPoint (K := K) (cs.sum+1) d
    ∃ P : MvPolynomial (F06CoefficientIndex cap d) K, MvPolynomial.eval x P ≠ 0 ∧
      ∀ y, MvPolynomial.eval y P ≠ 0 →
        let G := f06FamilyFromCoefficients cap d y
        let J := Ideal.span (Set.range G)
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin cs.length) K) (List.ofFn G) ∧
        (∀ T, Module.finrank K (F06IdealLayerQuotient J T) = f06PowerCount cs T) ∧
        ∀ z : MvPolynomial (Fin cs.length) K ⧸ J,
          (∀ j, z * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
            z ∈ h1053ImageLayer (Ideal.Quotient.mkₐ K J) cs.sum := by
  classical
  let N := cs.sum
  let n := cs.length
  let d (i : Fin n) := cs[i.val]+1
  let cap := f06WideCap n (N+1)
  let x := f06PowerPoint (K := K) (N+1) d
  let base := exponentOfList n cs
  have baseDegree : f06Weight base = N := f06Weight_capsList cs
  have hD (i : Fin n) : d i ≤ N+1 := f06BaseDegree_le_socleSucc cs (List.getElem_mem i.isLt)
  have powers : f06FamilyFromCoefficients cap d x = f06PurePower d :=
    funext (f06PowerPoint_specializes (N+1) d hD)
  have hbase : Ideal.span (Set.range (f06FamilyFromCoefficients cap d x)) = (f06CapIdeal base :
      Ideal (MvPolynomial (Fin n) K)) := by
    rw [powers,f06CapIdeal_eq,← Set.range_comp]
    congr 2
    funext i
    have he : base i + 1 = d i := by simp [base,exponentOfList,List.getElem?_eq_getElem i.isLt,d]
    simp only [f06PurePower,Function.comp_apply,he]
  obtain ⟨R,hR,regular⟩ := f06GenericBaseRegular (K := K) cs
  let profile := (regular x hR).2
  have pins (t : Fin N) := h1053SocleLayerOpen (N+1) t.val (by omega) d x (by
    dsimp only
    intro p hp ha
    rw [hbase] at ha ⊢
    exact h1053PowerIdeal_noLowerAnnihilator base t.val (by rw [baseDegree]; exact t.isLt) p hp ha)
  choose P hP hlower using pins
  let Q := R * ∏ t : Fin N, P t
  have hx : MvPolynomial.eval x Q ≠ 0 := by
    rw [show Q = R * ∏ t : Fin N, P t from rfl,map_mul,map_prod]
    exact mul_ne_zero hR (Finset.prod_ne_zero_iff.mpr (fun t _ => hP t))
  refine ⟨Q,hx,fun y hy => ?_⟩
  have hy' : MvPolynomial.eval y R * ∏ t : Fin N, MvPolynomial.eval y (P t) ≠ 0 := by
    simpa only [Q,map_mul,map_prod] using hy
  obtain ⟨hreg,hprof⟩ := regular y (left_ne_zero_of_mul hy')
  let G := f06FamilyFromCoefficients cap d y
  let J := Ideal.span (Set.range G)
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d i,f06FamilyFromCoefficients_homogeneous cap d y i⟩
  have high := (h1053QuotientTopOfProfile J hJ cs hprof).2.2.2.1
  refine ⟨hreg,hprof,h1053SocleTopOfLayers J hJ N high ?_⟩
  intro t ht p hp hmul
  let i : Fin N := ⟨t,ht⟩
  have nz : MvPolynomial.eval y (P i) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy')) i (Finset.mem_univ i)
  apply hlower i y nz (fun T _ => (profile T).trans (hprof T).symm) p hp hmul

#print axioms h1053GenericCompleteIntersectionSocle

/-- One open of ordered degree-`d` quadruples supplies geometric product
avoidance and the full positively truncated Hilbert series after a general
finite mixed list of late additions. The base open is independent of the
choice of the finite list; each list has its own nonempty late open. -/
public theorem h1053FourFormMixedHilbertOpen {K : Type u} [Field K] [Infinite K]
    (d : Nat) (hd : 3 ≤ d) :
    let cs := List.replicate 4 (d-1)
    let N := cs.sum
    ∃ P : MvPolynomial (Fin 4 × M[d]) K, P ≠ 0 ∧
      (∃ w : Fin 4 × M[d] → K, MvPolynomial.eval w P ≠ 0) ∧
      ∀ w, MvPolynomial.eval w P ≠ 0 →
        let G := fun i : Fin 4 => h1053FourForm d (fun j => w (i,j))
        let J := Ideal.span (Set.range G)
        let L := h1053ImageLayer (Ideal.Quotient.mkₐ K J)
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K) (List.ofFn G) ∧
        (∀ {E : Type u} [Field E] [Algebra K E],
          ∀ a b : Nat, 0 < a → 0 < b → a+b=d →
            ∀ p q : MvPolynomial (Fin 4) E, p.IsHomogeneous a → q.IsHomogeneous b →
              p*q ∈ J.map (MvPolynomial.map (algebraMap K E)) → p=0 ∨ q=0) ∧
        ∀ {I : Type u} [Fintype I] [Nonempty I] (b : I → Nat), (∀ i, b i ≤ d) →
          let e := fun i => N-b i
          let Q := f06BaselinePolynomial cs * ∏ i : I, (1 - Polynomial.X ^ e i)
          let D := fun i => Fin (f06PowerCount cs (e i))
          ∃ bas : (i : I) → Module.Basis (D i) K (L (e i)),
            ∃ S : MvPolynomial (Σ i, D i) K, S ≠ 0 ∧
              (∃ z, MvPolynomial.eval z S ≠ 0) ∧
              ∀ z, MvPolynomial.eval z S ≠ 0 → ∀ T,
                Module.finrank K (F06IdealLayerQuotient
                  (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J e bas z))) T) =
                  if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  let cs := List.replicate 4 (d-1)
  let N := cs.sum
  let Gold := fun (G : Fin 4 → MvPolynomial (Fin 4) K) =>
    let J := Ideal.span (Set.range G)
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K) (List.ofFn G) ∧
    (∀ T, Module.finrank K (F06IdealLayerQuotient J T) = f06PowerCount cs T) ∧
    ∀ z : MvPolynomial (Fin 4) K ⧸ J,
      (∀ j, z*Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
        z ∈ h1053ImageLayer (Ideal.Quotient.mkₐ K J) N
  obtain ⟨R,hR,hsocle⟩ := fourFormTransferEquation (K := K) d hd Gold
    (h1053GenericCompleteIntersectionSocle (K := K) cs)
  obtain ⟨A,hA,_,_,havoid⟩ := h1053RegularFourFormAvoidanceOpen (K := K) d hd
  let P := R*A
  have hP : P ≠ 0 := mul_ne_zero hR hA
  have hpoint : ∃ w : Fin 4 × M[d] → K, MvPolynomial.eval w P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun w => (h w).trans ((MvPolynomial.eval w).map_zero).symm)
  refine ⟨P,hP,hpoint,fun w hw => ?_⟩
  have hn : MvPolynomial.eval w R * MvPolynomial.eval w A ≠ 0 := by
    simpa only [P,map_mul] using hw
  let G := fun i : Fin 4 => h1053FourForm d (fun j => w (i,j))
  let J := Ideal.span (Set.range G)
  let L := h1053ImageLayer (Ideal.Quotient.mkₐ K J)
  have hG (i : Fin 4) : (G i).IsHomogeneous d := h1053FourForm_homogeneous d _
  obtain ⟨hreg,hprof,hann⟩ := hsocle w (left_ne_zero_of_mul hn)
  have geom {E : Type u} [Field E] [Algebra K E] :=
    havoid w (right_ne_zero_of_mul hn) (L := E)
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 4) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d,hG i⟩
  have hN : 2*d < N := by
    simp only [N,cs,List.sum_replicate,nsmul_eq_mul]
    omega
  obtain ⟨fd,hdis,hdim,_,trace,htrace⟩ := h1053QuotientTopOfProfile J hJ cs hprof
  let : FiniteDimensional K (MvPolynomial (Fin 4) K ⧸ J) := fd
  have hfree : ∀ t < d, ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) K t,
      p ∈ J → p = 0 := by
    intro t ht p hp hmem
    exact h1053IdealNoEarlyRelations d G (fun _ => d) hG (fun _ => le_rfl) ht hp hmem
  have localAvoid := h1053FirstRelationAvoidance_descends (algebraMap K K) J d
    (fun a b ha hb hab p hp q hq hm => geom (E := K) a b ha hb hab p q hp hq hm)
  refine ⟨hreg,fun {E} _ _ => geom (E := E),?_⟩
  intro I _ _ b hb e Q D
  let (t : Nat) : FiniteDimensional K (L t) := imageLayerFinite J t
  have dims (t : Nat) : Module.finrank K (L t) = f06PowerCount cs t :=
    (h1053IdealLayerEquiv J t).finrank_eq.symm.trans (hprof t)
  let bas (i : I) : Module.Basis (D i) K (L (e i)) :=
    Module.finBasisOfFinrankEq K _ (dims (e i))
  have hc (t : Nat) : (f06BaselinePolynomial cs).coeff t =
      Module.finrank K (F06IdealLayerQuotient J t) := by
    rw [f06BaselinePolynomial_coeff,hprof t]
  exact ⟨bas,h1053FirstRelation_truncatedHilbertSeries J hJ N d hN b hb trace
    hdis hann hdim htrace hfree localAvoid bas (f06BaselinePolynomial cs) hc⟩

#print axioms h1053FourFormMixedHilbertOpen

section AmbientLateOpen

variable {m : Nat} {I : Type*} {D G : I → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (G i)]
local notation "Poly" => MvPolynomial (Fin m) K

private theorem lateIdeals_eq_of_images (J : Ideal Poly) (p q : I → Poly)
    (h : ∀ i, Ideal.Quotient.mk J (p i) = Ideal.Quotient.mk J (q i)) :
    J ⊔ Ideal.span (Set.range p) = J ⊔ Ideal.span (Set.range q) := by
  have le (a b : I → Poly)
      (hab : ∀ i, Ideal.Quotient.mk J (a i) = Ideal.Quotient.mk J (b i)) :
      J ⊔ Ideal.span (Set.range a) ≤ J ⊔ Ideal.span (Set.range b) := by
    apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have diff := Ideal.Quotient.eq.mp (hab i)
    have bmem : b i ∈ Ideal.span (Set.range b) := Ideal.subset_span ⟨i,rfl⟩
    rw [← sub_add_cancel (a i) (b i)]
    exact Submodule.add_mem_sup diff bmem
  exact le_antisymm (le p q h) (le q p (fun i => (h i).symm))

set_option maxHeartbeats 650000 in
/-- Pull back a nonempty coefficient open from the actual quotient layers
to the whole spaces of ambient homogeneous polynomials. This does not
restrict the representatives to the chosen quotient lifts. -/
public theorem h1053LateOpenAmbientLift (J : Ideal Poly) (e : I → Nat)
    (bas : (i : I) → Module.Basis (G i) K (h1053ImageLayer (Ideal.Quotient.mkₐ K J) (e i)))
    (amb : (i : I) → Module.Basis (D i) K (MvPolynomial.homogeneousSubmodule (Fin m) K (e i)))
    (S : MvPolynomial (Σ i, G i) K) (hS : ∃ z, MvPolynomial.eval z S ≠ 0) :
    ∃ P : MvPolynomial (Σ i, D i) K, P ≠ 0 ∧ (∃ x, MvPolynomial.eval x P ≠ 0) ∧
      ∀ x, MvPolynomial.eval x P ≠ 0 → ∃ z, MvPolynomial.eval z S ≠ 0 ∧
        J ⊔ Ideal.span (Set.range fun i : I =>
          ((∑ k, x ⟨i,k⟩ • amb i k : MvPolynomial.homogeneousSubmodule (Fin m) K (e i)) : Poly)) =
          J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J e bas z)) := by
  classical
  let H (i : I) := MvPolynomial.homogeneousSubmodule (Fin m) K (e i)
  let A (i : I) := h1053ImageLayer (Ideal.Quotient.mkₐ K J) (e i)
  let Q (i : I) : H i →ₗ[K] A i :=
    (h1053IdealLayerEquiv J (e i)).toLinearMap.comp (F06IdealLayer J (e i)).mkQ
  let read (j : Σ i, G i) : H j.1 →ₗ[K] K := ((bas j.1).coord j.2).comp (Q j.1)
  let family (x : (Σ i, D i) → K) (i : I) : H i := ∑ k, x ⟨i,k⟩ • amb i k
  let coord (x : (Σ i, D i) → K) (j : Σ i, G i) := read j (family x j.1)
  let X (j : Σ i, G i) : MvPolynomial (Σ i, D i) K :=
    ∑ k, MvPolynomial.C (read j (amb j.1 k)) * MvPolynomial.X ⟨j.1,k⟩
  let P := MvPolynomial.aeval X S
  have hX (x : (Σ i, D i) → K) (j : Σ i, G i) : MvPolynomial.eval x (X j) = coord x j := by
    simp only [X,coord,family,map_sum,map_mul,map_smul,MvPolynomial.eval_C,MvPolynomial.eval_X,
      smul_eq_mul,mul_comm]
  have evalP (x : (Σ i, D i) → K) : MvPolynomial.eval x P = MvPolynomial.eval (coord x) S := by
    have h := MvPolynomial.comp_aeval_apply (f := X) (MvPolynomial.aeval x) S
    simpa only [P,MvPolynomial.aeval_eq_eval,hX] using h
  have surj (z : (Σ i, G i) → K) : ∃ x, coord x = z := by
    have hs (i : I) : Function.Surjective (Q i) :=
      (h1053IdealLayerEquiv J (e i)).surjective.comp (F06IdealLayer J (e i)).mkQ_surjective
    choose p hp using fun i => hs i (∑ k, z ⟨i,k⟩ • bas i k)
    let x : (Σ i, D i) → K := fun j => (amb j.1).repr (p j.1) j.2
    have he (i : I) : family x i = p i := (amb i).sum_repr (p i)
    refine ⟨x,?_⟩
    funext j
    change ((bas j.1).repr (Q j.1 (family x j.1))) j.2 = z j
    rw [he,hp,Module.Basis.repr_sum_self]
  obtain ⟨z,hz⟩ := hS
  obtain ⟨x,hxz⟩ := surj z
  have hx : MvPolynomial.eval x P ≠ 0 := by rw [evalP,hxz]; exact hz
  refine ⟨P,fun h => hx (by rw [h,map_zero]),⟨x,hx⟩,fun v hv => ⟨coord v,?_⟩⟩
  refine ⟨evalP v ▸ hv,?_⟩
  apply lateIdeals_eq_of_images
  intro i
  change Ideal.Quotient.mk J (family v i).val =
    Ideal.Quotient.mk J (h1053LateFamilyFromCoordinates J e bas (coord v) i)
  rw [h1053LateFamilyFromCoordinates_mk,← h1053IdealLayerEquiv_mk J (e i) (family v i)]
  exact (congrArg Subtype.val ((bas i).sum_repr (Q i (family v i)))).symm.trans (by simp only [Submodule.coe_sum,Submodule.coe_smul]; rfl)

#print axioms h1053LateOpenAmbientLift

end AmbientLateOpen

/-- Full four-variable mixed Hilbert series in the ambient coefficient
spaces, with no restriction to representatives chosen by a quotient lift. -/
public theorem h1053FourFormMixedAmbientOpen {K : Type u} [Field K] [Infinite K]
    (d : Nat) (hd : 3 ≤ d) :
    let cs := List.replicate 4 (d-1)
    let N := cs.sum
    ∃ P : MvPolynomial (Fin 4 × M[d]) K, P ≠ 0 ∧
      (∃ w : Fin 4 × M[d] → K, MvPolynomial.eval w P ≠ 0) ∧
      ∀ w, MvPolynomial.eval w P ≠ 0 →
        let G := fun i : Fin 4 => h1053FourForm d (fun j => w (i,j))
        let J := Ideal.span (Set.range G)
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K) (List.ofFn G) ∧
        (∀ {E : Type u} [Field E] [Algebra K E],
          ∀ a b : Nat, 0 < a → 0 < b → a+b=d →
            ∀ p q : MvPolynomial (Fin 4) E, p.IsHomogeneous a → q.IsHomogeneous b →
              p*q ∈ J.map (MvPolynomial.map (algebraMap K E)) → p=0 ∨ q=0) ∧
        ∀ {I : Type u} [Fintype I] [Nonempty I] (b : I → Nat), (∀ i, b i ≤ d) →
          let e := fun i => N-b i
          let Q := f06BaselinePolynomial cs * ∏ i : I, (1 - Polynomial.X ^ e i)
          ∀ {D : I → Type u} [∀ i, Fintype (D i)]
            (amb : (i : I) → Module.Basis (D i) K (MvPolynomial.homogeneousSubmodule (Fin 4) K (e i))),
            ∃ S : MvPolynomial (Σ i, D i) K, S ≠ 0 ∧ (∃ x, MvPolynomial.eval x S ≠ 0) ∧
              ∀ x, MvPolynomial.eval x S ≠ 0 → ∀ T,
                Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range fun i : I =>
                  ((∑ k, x ⟨i,k⟩ • amb i k : MvPolynomial.homogeneousSubmodule (Fin 4) K (e i)) :
                    MvPolynomial (Fin 4) K))) T) =
                  if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  obtain ⟨P,hP,hpoint,h⟩ := h1053FourFormMixedHilbertOpen (K := K) d hd
  refine ⟨P,hP,hpoint,fun w hw => ?_⟩
  obtain ⟨hreg,hgeom,hform⟩ := h w hw
  refine ⟨hreg,fun {E} _ _ => hgeom (E := E),?_⟩
  intro I _ _ b hb e Q D _ amb
  obtain ⟨bas,S,_,hS,hyp⟩ := hform b hb
  obtain ⟨P',hP',hw',lift⟩ := h1053LateOpenAmbientLift _ e bas amb S hS
  refine ⟨P',hP',hw',fun x hx T => ?_⟩
  obtain ⟨z,hz,he⟩ := lift x hx
  rw [he]
  exact hyp z hz T

#print axioms h1053FourFormMixedAmbientOpen

end PublicationFormalization.H1053
