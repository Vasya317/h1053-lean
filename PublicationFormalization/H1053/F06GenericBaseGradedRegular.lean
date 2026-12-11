module

public import PublicationFormalization.H1053.F06RegularSequenceDimensions
public import PublicationFormalization.H1053.F06JointLateTransfer

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- One base-coefficient open controls every degree and every prefix.
In particular, each successive multiplication on each graded piece
of the preceding quotient is injective. -/
public theorem f06GenericBaseGradedRegular (cs : List Nat) :
    let n := cs.length
    let bound := cs.sum+1
    let d (i : Fin n) := cs[i.val]+1
    let cap := f06WideCap n bound
    let x := f06PowerPoint (K := K) bound d
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 →
        let G := f06FamilyFromCoefficients cap d y
        (∀ T, Module.finrank K (F06IdealLayerQuotient (Ideal.span (Set.range G)) T) = f06PowerCount cs T) ∧
        (∀ (i : Fin n) (T : Nat) (ht : d i ≤ T), Function.Injective
          (f06QuotientLayerMul (f06FamilyPrefixIdeal G i.val) ht (G i)
            (f06FamilyFromCoefficients_homogeneous cap d y i))) := by
  classical
  let n := cs.length
  let bound := cs.sum+1
  let d (i : Fin n) := cs[i.val]+1
  let cap := f06WideCap n bound
  have dpos : ∀ i, 0 < d i := fun _ => Nat.zero_lt_succ _
  obtain ⟨p,hp,hProfile⟩ := f06GenericBaseProfile (K := K) cs bound (fun _ => f06BaseDegree_le_socleSucc cs)
  refine ⟨p,hp,fun y hy => ?_⟩
  let G := f06FamilyFromCoefficients cap d y
  let J := Ideal.span (Set.range G)
  let I := f06FamilyPrefixIdeal G
  let I₀ (k : Nat) := f06PowerSubideal (K := K) d (f06PrefixSublist n k)
  let prof (k T : Nat) := Module.finrank K (F06IdealLayerQuotient (I₀ k) T)
  let g (k : Nat) : MvPolynomial (Fin n) K := if hk : k < n then G ⟨k,hk⟩ else 0
  let dg (k : Nat) := if hk : k < n then d ⟨k,hk⟩ else 0
  have hZero : Module.finrank K (F06IdealLayerQuotient J bound) = 0 :=
    (hProfile y hy bound le_rfl).trans (f06BaselineCount_zero_above cs _ (Nat.lt_succ_self _))
  have full (T : Nat) : Module.finrank K (F06IdealLayerQuotient J T) = f06PowerCount cs T := by
    by_cases hT : T ≤ bound
    · exact hProfile y hy T hT
    · have hbT : bound ≤ T := by omega
      calc
        _ = 0 := f06AmbientZeroAbove G d (f06FamilyFromCoefficients_homogeneous cap d y) hbT hZero
        _ = _ := (f06BaselineCount_zero_above cs T (by dsimp only [bound] at hbT; omega)).symm
  have hI (k : Nat) : (I k).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
    change (Ideal.span (Set.range fun i : f06PrefixSublist n k => G i.val)).IsHomogeneous _
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d i.val,f06FamilyFromCoefficients_homogeneous cap d y i.val⟩
  have hg (k : Nat) (hk : k < n) : (g k).IsHomogeneous (dg k) := by
    simpa only [g,dg,dite_eq_left hk] using f06FamilyFromCoefficients_homogeneous cap d y ⟨k,hk⟩
  have hpos (k : Nat) (hk : k < n) : 0 < dg k := by
    simpa only [dg,dite_eq_left hk] using dpos ⟨k,hk⟩
  have hStep (k : Nat) (hk : k < n) : I (k+1) = I k ⊔ Ideal.span {g k} := by
    simpa only [g,dite_eq_left hk] using f06FamilyPrefixIdeal_succ G hk
  have hStart (T : Nat) : Module.finrank K (F06IdealLayerQuotient (I 0) T) = prof 0 T := by
    have h0 : I 0 = I₀ 0 := (f06FamilyPrefixIdeal_empty G).trans
      (f06FamilyPrefixIdeal_empty (f06PurePower d)).symm
    change _ = Module.finrank K (F06IdealLayerQuotient (I₀ 0) T)
    rw [h0]
  have hEnd (T : Nat) : Module.finrank K (F06IdealLayerQuotient (I n) T) = prof n T := by
    have h0 : prof n T = f06PowerCount cs T := by
      change Module.finrank K (F06IdealLayerQuotient (f06PowerSubideal d (f06PrefixSublist n n)) T) = _
      rw [f06PowerSubideal_finrank T T le_rfl d dpos,f06PrefixSublist_full,f06PowerSubcap_full_list]
    change Module.finrank K (F06IdealLayerQuotient (f06FamilyPrefixIdeal G n) T) = _
    rw [f06FamilyPrefixIdeal_full,h0]
    exact full T
  have hRec (k : Nat) (hk : k < n) (T : Nat) :
      prof (k+1) T + (if dg k ≤ T then prof k (T-dg k) else 0) = prof k T := by
    let i : Fin n := ⟨k,hk⟩
    have he (j t : Nat) (ht : t ≤ T) : prof j t =
        f06PowerCount (List.ofFn fun i => f06PowerSubcap T d (f06PrefixSublist n j) i) t :=
      f06PowerSubideal_finrank T t ht d dpos _
    have he' : (if dg k ≤ T then prof k (T-dg k) else 0) =
        (if d i ≤ T then f06PowerCount (List.ofFn fun j => f06PowerSubcap T d (f06PrefixSublist n k) j) (T-d i) else 0) := by
      simp only [dg,dite_eq_left hk]
      by_cases h : d i ≤ T
      · rw [ite_eq_left h,ite_eq_left h]
        exact he k _ (Nat.sub_le _ _)
      · rw [ite_eq_right h,ite_eq_right h]
    rw [he (k+1) T le_rfl,he k T le_rfl,he',f06PrefixSublist_succ hk]
    have hin : i ∉ f06PrefixSublist n k := by simp [i,f06PrefixSublist]
    exact f06PowerSubcap_add_recurrence T T le_rfl d _ i hin (dpos i)
  have hAll := f06PrefixProfile_exact_from_last n I g dg prof (fun k _ => hI k)
    hg hpos hStep hStart hEnd hRec
  refine ⟨full,fun i T ht => ?_⟩
  apply f06AppendOne_injective_of_profile _ (hI i.val) _ _ T _ ht
  have hh := hRec i.val i.isLt T
  have him : dg i.val = d i := by
    dsimp only [dg]
    rw [dite_eq_left (show i.val < n from i.isLt)]
  rw [him,ite_eq_left ht] at hh
  rw [← f06FamilyPrefixIdeal_succ G i.isLt]
  rw [hAll T (i.val+1) (Nat.succ_le_of_lt i.isLt),hAll (T-d i) i.val i.isLt.le,
    hAll T i.val i.isLt.le]
  exact hh

end PublicationFormalization.H1053
