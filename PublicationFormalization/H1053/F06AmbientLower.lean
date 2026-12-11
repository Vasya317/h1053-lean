module

public import PublicationFormalization.H1053.F06WideCap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators

namespace PublicationFormalization.H1053

noncomputable section

variable {K ι : Type*} [Field K] {n : Nat}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A homogeneous degree component of an ordinary polynomial ideal. -/
public abbrev F06IdealLayer (I : Ideal (MvPolynomial (Fin n) K)) (T : Nat) :=
  (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin n) K T).subtype

/-- Degree component modulo an arbitrary ideal; for homogeneous ideals
these are the graded pieces of the quotient algebra. -/
public abbrev F06IdealLayerQuotient (I : Ideal (MvPolynomial (Fin n) K)) (T : Nat) :=
  (MvPolynomial.homogeneousSubmodule (Fin n) K T : Submodule K _) ⧸ F06IdealLayer I T

@[expose] public noncomputable def f06LayerMul {T d : Nat} (h : d ≤ T)
    (g : MvPolynomial (Fin n) K) (hg : g.IsHomogeneous d) :
    MvPolynomial.homogeneousSubmodule (Fin n) K (T-d) →ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin n) K T where
  toFun x := ⟨x.val*g, by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [Nat.sub_add_cancel h] using x.property.mul hg⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val g)
  map_smul' r x := Subtype.ext (smul_mul_assoc r x.val g)

/-- Multiplication descends to the actual base quotient, not merely to
the unconstrained polynomial multiplier space. -/
@[expose] public noncomputable def f06QuotientLayerMul (I : Ideal (MvPolynomial (Fin n) K))
    {T d : Nat} (h : d ≤ T) (g : MvPolynomial (Fin n) K) (hg : g.IsHomogeneous d) :
    F06IdealLayerQuotient I (T-d) →ₗ[K] F06IdealLayerQuotient I T :=
  (F06IdealLayer I _).mapQ (F06IdealLayer I T) (f06LayerMul h g hg) (by
    intro x hx
    change x.val*g ∈ I
    rw [mul_comm]
    exact I.mul_mem_left _ hx)

/-- The joint map from the active degree components of the base quotient. -/
@[expose] public noncomputable def f06AdjunctionMap [Fintype ι]
    (I : Ideal (MvPolynomial (Fin n) K))
    (g : ι → MvPolynomial (Fin n) K) (d : ι → Nat) (hg : ∀ j, (g j).IsHomogeneous (d j)) (T : Nat) :
    ((i : {i // d i ≤ T}) → F06IdealLayerQuotient I (T-d i.val)) →ₗ[K] F06IdealLayerQuotient I T := by
  classical
  exact LinearMap.lsum K _ K (fun i => f06QuotientLayerMul I i.property (g i.val) (hg i.val))

/-- The relations removed by adjoining a homogeneous list are exactly
the image of the graded multiplication map on the base quotient. -/
public theorem f06AmbientAdjunction_exactDimension [Fintype ι]
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (g : ι → MvPolynomial (Fin n) K) (d : ι → Nat) (hg : ∀ j, (g j).IsHomogeneous (d j))
    (T : Nat) :
    Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span (Set.range g)) T) +
        Module.finrank K (f06AdjunctionMap I g d hg T).range =
      Module.finrank K (F06IdealLayerQuotient I T) := by
  classical
  let H (t : Nat) := MvPolynomial.homogeneousSubmodule (Fin n) K t
  let J := Ideal.span (Set.range g)
  let R := F06IdealLayer I T
  let S := F06IdealLayer (I ⊔ J) T
  let A := {i // d i ≤ T}
  let V (i : A) := F06IdealLayerQuotient I (T-d i.val)
  let mult (i : A) : V i →ₗ[K] F06IdealLayerQuotient I T :=
    f06QuotientLayerMul I i.property (g i.val) (hg i.val)
  let F := f06AdjunctionMap I g d hg T
  let G : F06IdealLayerQuotient I T →ₗ[K] F06IdealLayerQuotient (I⊔J) T :=
    R.mapQ S LinearMap.id (by
      intro x hx
      exact (show I ≤ I ⊔ J from le_sup_left) hx)
  let slice : MvPolynomial (Fin n) K →ₗ[K] H T :=
    (MvPolynomial.homogeneousComponent T).codRestrict (H T) (MvPolynomial.homogeneousComponent_mem T)
  let ψ := R.mkQ.comp slice
  have hs (i : A) (p : MvPolynomial (Fin n) K) : ψ (p*g i.val) ∈ F.range := by
    let q : H (T-d i.val) := ⟨MvPolynomial.homogeneousComponent (T-d i.val) p,
      MvPolynomial.homogeneousComponent_mem _ _⟩
    refine ⟨Pi.single i ((F06IdealLayer I _).mkQ q),?_⟩
    change LinearMap.lsum K V K mult _ = _
    rw [LinearMap.lsum_piSingle]
    change (F06IdealLayer I _).mapQ R (f06LayerMul i.property (g i.val) (hg i.val)) _
      (Submodule.Quotient.mk q) = ψ (p*g i.val)
    rw [Submodule.mapQ_apply]
    apply congrArg R.mkQ
    apply Subtype.ext
    exact (MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (w := (1 : Fin n → Nat)) (hg i.val) i.property).symm
  have hsInactive (i : ι) (hi : ¬ d i ≤ T) (p : MvPolynomial (Fin n) K) : ψ (p*g i) = 0 := by
    have hz : MvPolynomial.homogeneousComponent T (p*g i) = 0 := by
      rw [← MvPolynomial.decomposition.decompose'_apply]
      exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le
        (MvPolynomial.homogeneousSubmodule (Fin n) K) (b_mem := hg i) (a := p) hi
    have hslice : slice (p*g i) = 0 := Subtype.ext hz
    change R.mkQ (slice (p*g i)) = 0
    rw [hslice,map_zero]
  have hJ (b : MvPolynomial (Fin n) K) (hb : b ∈ J) : ∀ p, ψ (p*b) ∈ F.range := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i,rfl⟩ := hb
      intro p
      by_cases hi : d i ≤ T
      · exact hs ⟨i,hi⟩ p
      · rw [hsInactive i hi p]
        exact Submodule.zero_mem _
    | zero => simp
    | add b c hb hc ihb ihc =>
      intro p
      rw [mul_add,map_add]
      exact Submodule.add_mem _ (ihb p) (ihc p)
    | smul s b hb ih =>
      intro p
      change ψ (p*(s*b)) ∈ F.range
      rw [← mul_assoc]
      exact ih (p*s)
  have hG : Function.Surjective G := by
    intro x
    obtain ⟨p,rfl⟩ := S.mkQ_surjective x
    exact ⟨R.mkQ p,rfl⟩
  have hker : G.ker ≤ F.range := by
    intro x hx
    obtain ⟨p,rfl⟩ := R.mkQ_surjective x
    change S.mkQ p = 0 at hx
    have hp : p ∈ S := by
      simpa only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hx
    change p.val ∈ I ⊔ J at hp
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hp
    have ha' : ψ a = 0 := by
      change R.mkQ (slice a) = 0
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact MvPolynomial.homogeneousComponent_mem_of_mem hI ha T
    have hproj : ψ p.val = R.mkQ p := by
      apply congrArg R.mkQ
      exact Subtype.ext (MvPolynomial.homogeneousComponent_eq_self p.property)
    rw [← hproj,← hab,map_add,ha',zero_add]
    simpa only [one_mul] using hJ b hb 1
  have hreverse : F.range ≤ G.ker := by
    have hvanish (i : A) : G.comp (mult i) = 0 := by
      apply LinearMap.ext
      intro v
      obtain ⟨q,rfl⟩ := (F06IdealLayer I (T-d i.val)).mkQ_surjective v
      change S.mkQ (f06LayerMul i.property (g i.val) (hg i.val) q) = 0
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      change q.val*g i.val ∈ I⊔J
      exact (show J ≤ I⊔J from le_sup_right)
        (J.mul_mem_left q.val (Ideal.mem_span_range_self (f := g) (x := i.val)))
    have hcomp : G.comp F = 0 := by
      apply LinearMap.ext
      intro v
      change G (LinearMap.lsum K V K mult v) = 0
      rw [LinearMap.lsum_apply,LinearMap.sum_apply,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      exact DFunLike.congr_fun (hvanish i) (v i)
    rintro x ⟨q,rfl⟩
    change (G.comp F) q = 0
    rw [hcomp,LinearMap.zero_apply]
  let (t : Nat) : Module.Finite K (H t) :=
    (Submodule.fg_iff_finiteDimensional _).mp (MvPolynomial.homogeneousSubmodule_fg (Fin n) K t)
  let : Module.Finite K (F06IdealLayerQuotient I T) := inferInstance
  have dim := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hG,finrank_top, le_antisymm hker hreverse] at dim
  exact dim

/-- Adding homogeneous forms removes at most the total sizes of their
active multiplier layers in the base quotient, counting repeated degrees. -/
public theorem f06AmbientAdjunction_lower [Fintype ι]
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (g : ι → MvPolynomial (Fin n) K) (d : ι → Nat) (hg : ∀ j, (g j).IsHomogeneous (d j))
    (T : Nat) :
    Module.finrank K (F06IdealLayerQuotient I T) -
        ∑ i : {i // d i ≤ T}, Module.finrank K (F06IdealLayerQuotient I (T-d i.val)) ≤
      Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span (Set.range g)) T) := by
  classical
  let A := {i // d i ≤ T}
  let V (i : A) := F06IdealLayerQuotient I (T-d i.val)
  let F := f06AdjunctionMap I g d hg T
  let (t : Nat) : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K t) :=
    (Submodule.fg_iff_finiteDimensional _).mp (MvPolynomial.homogeneousSubmodule_fg (Fin n) K t)
  let (i : A) : Module.Finite K (V i) := inferInstanceAs
    (Module.Finite K (F06IdealLayerQuotient I (T-d i.val)))
  let (i : A) : Module.Free K (V i) := inferInstanceAs
    (Module.Free K (F06IdealLayerQuotient I (T-d i.val)))
  have width := F.finrank_range_le
  rw [Module.finrank_pi_fintype] at width
  change Module.finrank K F.range ≤ (∑ i : A, Module.finrank K (V i)) at width
  have dim := f06AmbientAdjunction_exactDimension I hI g d hg T
  change _ + Module.finrank K F.range = _ at dim
  change Module.finrank K (F06IdealLayerQuotient I T) - ∑ i : A, Module.finrank K (V i) ≤
    Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span (Set.range g)) T)
  omega

/-- One-step degree recurrence used by the induction over the base
sequence. The inactive case leaves the entire base layer intact. -/
public theorem f06AppendOne_lower (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (g : MvPolynomial (Fin n) K) (d T : Nat) (hg : g.IsHomogeneous d) :
    Module.finrank K (F06IdealLayerQuotient I T) -
        (if d ≤ T then Module.finrank K (F06IdealLayerQuotient I (T-d)) else 0) ≤
      Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span {g}) T) := by
  classical
  have h := f06AmbientAdjunction_lower I hI (fun _ : Unit => g) (fun _ => d) (fun _ => hg) T
  have hi : Set.range (fun _ : Unit => g) = {g} := by ext x; simp [eq_comm]
  rw [hi] at h
  rw [← Finset.sum_subtype (Finset.univ.filter (fun _ : Unit => d ≤ T))
    (fun i => by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
    (fun _ => Module.finrank K (F06IdealLayerQuotient I (T-d))),Finset.sum_filter] at h
  simpa using h

/-- Finite prefix induction for matching a known base profile. One
simultaneous open upper bound for all prefixes suffices. The lower
bound at each successor uses only the already matched predecessor. -/
public theorem f06AmbientPrefix_exactThrough (length bound : Nat)
    (I : Nat → Ideal (MvPolynomial (Fin n) K)) (g : Nat → MvPolynomial (Fin n) K)
    (d : Nat → Nat) (profile : Nat → Nat → Nat)
    (hI : ∀ k ≤ length, (I k).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (hg : ∀ k < length, (g k).IsHomogeneous (d k))
    (hStep : ∀ k < length, I (k+1) = I k ⊔ Ideal.span {g k})
    (hFirst : ∀ T ≤ bound, Module.finrank K (F06IdealLayerQuotient (I 0) T) = profile 0 T)
    (hRec : ∀ k < length, ∀ T ≤ bound,
      profile (k+1) T = profile k T - (if d k ≤ T then profile k (T-d k) else 0))
    (hUpper : ∀ k ≤ length, ∀ T ≤ bound,
      Module.finrank K (F06IdealLayerQuotient (I k) T) ≤ profile k T) :
    ∀ k ≤ length, ∀ T ≤ bound, Module.finrank K (F06IdealLayerQuotient (I k) T) = profile k T := by
  intro k
  induction k with
  | zero => exact fun _ => hFirst
  | succ k ih =>
    intro hk T hT
    have hkl : k < length := Nat.lt_of_succ_le hk
    have hp := ih hkl.le
    have hlo := f06AppendOne_lower (I k) (hI k hkl.le) (g k) (d k) T (hg k hkl)
    rw [← hStep k hkl,hp T hT] at hlo
    have hshift := hp (T-d k) ((Nat.sub_le _ _).trans hT)
    simp only [hshift] at hlo
    rw [hRec k hkl T hT]
    exact le_antisymm (by simpa only [← hRec k hkl T hT] using hUpper _ hk T hT) hlo

/-- The lower bound with the exact multiplicities and coefficient profile
used in the manuscript's late-generator theorem. The profile is needed
only in degrees at most the current target degree. -/
public theorem f06AmbientAdjunction_baselineLower [Fintype ι]
    (cs : List Nat) (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (b : ι → Nat) (g : ι → MvPolynomial (Fin n) K)
    (hg : ∀ i, (g i).IsHomogeneous (cs.sum-b i)) (T : Nat)
    (hbase : ∀ j ≤ T, Module.finrank K (F06IdealLayerQuotient I j) = f06PowerCount cs j) :
    f06PowerCount cs T - lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T ≤
      Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span (Set.range g)) T) := by
  classical
  let d (i : ι) := cs.sum-b i
  let act := {i // d i ≤ T}
  have h := f06AmbientAdjunction_lower I hI g d hg T
  rw [hbase T le_rfl] at h
  have hload : (∑ i : act, Module.finrank K (F06IdealLayerQuotient I (T-d i.val))) =
      lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T := by
    calc
      _ = ∑ i : act, f06PowerCount cs (T-d i.val) := by
        exact Finset.sum_congr rfl (fun i _ => hbase _ (Nat.sub_le _ _))
      _ = _ := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun i : ι => d i ≤ T))
          (fun i => by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
          (fun i => f06PowerCount cs (T-d i)),Finset.sum_filter]
        rfl
  change f06PowerCount cs T - (∑ i : act, Module.finrank K (F06IdealLayerQuotient I (T-d i.val))) ≤ _ at h
  rwa [hload] at h

/-- For the late degrees in question, a varying CI with the expected
baseline profile cannot have a quotient below the manuscript's claimed
positive truncation. This is the reverse direction to the open upper bound. -/
public theorem f06AmbientAdjunction_truncatedLower [Fintype ι]
    (cs : List Nat) (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (b : ι → Nat) (g : ι → MvPolynomial (Fin n) K)
    (hg : ∀ i, (g i).IsHomogeneous (cs.sum-b i)) (T : Nat)
    {B : Nat} (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B) (hT : T ≤ cs.sum)
    (hbase : ∀ j ≤ T, Module.finrank K (F06IdealLayerQuotient I j) = f06PowerCount cs j) :
    let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
    (if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) ≤
      Module.finrank K (F06IdealLayerQuotient (I ⊔ Ideal.span (Set.range g)) T) := by
  classical
  let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
  change (if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) ≤ _
  have hraw : Q.coeff T = (f06PowerCount cs T : Int) -
      (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T : Int) := by
    dsimp only [Q]
    rw [lateProductCoefficient Finset.univ b _ hN (fun i _ => hb i) hT, f06BaselinePolynomial_coeff,
      lateRankLoad, Nat.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [f06BaselinePolynomial_coeff, *]
  by_cases hpos : ∀ j : Fin (T+1), 0 < Q.coeff j
  · rw [ite_eq_left hpos,hraw]
    have hsub : ((f06PowerCount cs T : Int) -
        (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T : Int)).toNat =
        f06PowerCount cs T - lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T := by omega
    rw [hsub]
    exact f06AmbientAdjunction_baselineLower cs I hI b g hg T hbase
  · rw [ite_eq_right hpos]
    exact Nat.zero_le _

end

end PublicationFormalization.H1053
