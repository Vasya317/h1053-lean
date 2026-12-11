module

public import PublicationFormalization.H1053.F06PowerPrefixRecurrence
public import PublicationFormalization.H1053.F06AmbientSubfamilies

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

noncomputable section

@[expose] public def f06PrefixSublist (n k : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < k)

public theorem f06PrefixSublist_zero (n : Nat) : f06PrefixSublist n 0 = ∅ := by
  ext i
  simp [f06PrefixSublist]

public theorem f06PrefixSublist_full (n : Nat) : f06PrefixSublist n n = Finset.univ := by
  ext i
  simp [f06PrefixSublist]

public theorem f06PrefixSublist_succ {k : Nat} (hk : k < n) :
    f06PrefixSublist n (k+1) = insert ⟨k,hk⟩ (f06PrefixSublist n k) := by
  ext i
  simp only [f06PrefixSublist,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

@[expose] public def f06FamilyPrefixIdeal (g : Fin n → MvPolynomial (Fin n) K) (k : Nat) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun i : f06PrefixSublist n k => g i.val)

public theorem f06FamilyPrefixIdeal_empty (g : Fin n → MvPolynomial (Fin n) K) : f06FamilyPrefixIdeal g 0 = ⊥ := by
  rw [f06FamilyPrefixIdeal]
  have hn : Set.range (fun i : f06PrefixSublist n 0 => g i.val) = ∅ := by
    ext p
    constructor
    · rintro ⟨i,_⟩
      have hi : i.val.val < 0 := (Finset.mem_filter.mp i.property).2
      exact (Nat.not_lt_zero _ hi).elim
    · exact False.elim
  rw [hn,Ideal.span_empty]

public theorem f06FamilyPrefixIdeal_succ (g : Fin n → MvPolynomial (Fin n) K) {k : Nat} (hk : k < n) :
    f06FamilyPrefixIdeal g (k+1) = f06FamilyPrefixIdeal g k ⊔ Ideal.span {g ⟨k,hk⟩} := by
  rw [f06FamilyPrefixIdeal,f06FamilyPrefixIdeal,← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨j,rfl⟩
    have hj : j.val.val < k+1 := (Finset.mem_filter.mp j.property).2
    by_cases he : j.val.val = k
    · exact Or.inr (congrArg g (Fin.ext he))
    · have hm : j.val ∈ f06PrefixSublist n k := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by omega⟩
      exact Or.inl ⟨⟨j.val,hm⟩,rfl⟩
  · rintro (⟨j,rfl⟩ | hp)
    · exact ⟨⟨j.val,by rw [f06PrefixSublist_succ hk]; exact Finset.mem_insert_of_mem j.property⟩,rfl⟩
    · rw [Set.mem_singleton_iff] at hp
      subst p
      exact ⟨⟨⟨k,hk⟩,by rw [f06PrefixSublist_succ hk]; exact Finset.mem_insert_self _ _⟩,rfl⟩

public theorem f06FamilyPrefixIdeal_full (g : Fin n → MvPolynomial (Fin n) K) :
    f06FamilyPrefixIdeal g n = Ideal.span (Set.range g) := by
  rw [f06FamilyPrefixIdeal,f06PrefixSublist_full]
  congr 1
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,Finset.mem_univ _⟩,rfl⟩

public theorem f06PowerSubcap_full_list (cs : List Nat) (bound : Nat) :
    (List.ofFn fun i : Fin cs.length => f06PowerSubcap bound (fun j => cs[j.val]+1) Finset.univ i) = cs := by
  have he : (fun i : Fin cs.length => f06PowerSubcap bound (fun j => cs[j.val]+1) Finset.univ i) =
      (fun i : Fin cs.length => cs[i.val]) := by
    funext i
    rw [f06PowerSubcap_apply,ite_eq_left (Finset.mem_univ i)]
    exact Nat.add_sub_cancel _ _
  rw [he,List.ofFn_getElem]

public theorem f06BaseDegree_le_socleSucc (cs : List Nat) {a : Nat} (ha : a ∈ cs) :
    a+1 ≤ cs.sum+1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  have hh : cs[i] ≤ ∑ j : Fin cs.length, cs[j.val] :=
    Finset.single_le_sum (fun j _ => Nat.zero_le cs[j.val]) (Finset.mem_univ (⟨i,hi⟩ : Fin cs.length))
  rw [← List.sum_ofFn,List.ofFn_getElem] at hh
  exact Nat.succ_le_succ hh

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For the initial sequence the exact prefix Hilbert profiles hold on
one nonempty coefficient open containing all the prescribed pure powers.
In the degrees of interest this supplies the hypothesis needed by the
lower bound for the added late forms, without assuming generic regularity. -/
public theorem f06GenericBasePrefixProfile (bound : Nat) (d : Fin n → Nat)
    (hp : ∀ i, 0 < d i) (hd : ∀ i, d i ≤ bound) :
    let cap := f06WideCap n bound
    let x := f06PowerPoint (K := K) bound d
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 → ∀ k ≤ n, ∀ T ≤ bound,
        Module.finrank K (F06IdealLayerQuotient
          (f06FamilyPrefixIdeal (f06FamilyFromCoefficients cap d y) k) T) =
        f06PowerCount (List.ofFn fun i => f06PowerSubcap bound d (f06PrefixSublist n k) i) T := by
  classical
  let cap := f06WideCap n bound
  let x := f06PowerPoint (K := K) bound d
  let S := (Finset.range (n+1)).image (f06PrefixSublist n)
  obtain ⟨p,hpPoint,hupper⟩ := f06AmbientSubfamilies_upper_open bound d hd x S
  refine ⟨p,hpPoint,fun y hy => ?_⟩
  let G := f06FamilyFromCoefficients cap d y
  let Gx := f06FamilyFromCoefficients cap d x
  let I := f06FamilyPrefixIdeal G
  let pr (k T : Nat) := f06PowerCount (List.ofFn fun i => f06PowerSubcap bound d (f06PrefixSublist n k) i) T
  let g (k : Nat) : MvPolynomial (Fin n) K := if hk : k < n then G ⟨k,hk⟩ else 0
  let deg (k : Nat) := if hk : k < n then d ⟨k,hk⟩ else 0
  have special (k : Nat) : f06FamilyPrefixIdeal Gx k = f06PowerSubideal d (f06PrefixSublist n k) := by
    have hGx : Gx = f06PurePower d := funext (f06PowerPoint_specializes bound d hd)
    rw [hGx]
    rfl
  apply f06AmbientPrefix_exactThrough n bound I g deg pr
  · intro k _
    change (Ideal.span (Set.range (fun i : f06PrefixSublist n k => G i.val))).IsHomogeneous _
    apply Ideal.homogeneous_span
    rintro _ ⟨j,rfl⟩
    exact ⟨d j.val,f06FamilyFromCoefficients_homogeneous cap d y j.val⟩
  · intro k hk
    simpa only [g,deg,dite_eq_left hk] using f06FamilyFromCoefficients_homogeneous cap d y ⟨k,hk⟩
  · intro k hk
    simpa only [g,dite_eq_left hk] using f06FamilyPrefixIdeal_succ G hk
  · intro T hT
    have he : I 0 = f06PowerSubideal d (f06PrefixSublist n 0) :=
      (f06FamilyPrefixIdeal_empty G).trans ((f06FamilyPrefixIdeal_empty Gx).symm.trans (special 0))
    rw [he]
    exact f06PowerSubideal_finrank bound T hT d hp _
  · intro k hk T hT
    simp only [pr,deg,dite_eq_left hk,f06PrefixSublist_succ hk]
    have hmem : (⟨k,hk⟩ : Fin n) ∉ f06PrefixSublist n k := by simp [f06PrefixSublist]
    exact f06PowerSubcap_recurrence bound T hT d _ _ hmem (hp _)
  · intro k hk T hT
    have hmem : f06PrefixSublist n k ∈ S := Finset.mem_image.mpr
      ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩
    have hu := hupper y hy _ hmem T hT
    change Module.finrank K (F06IdealLayerQuotient (I k) T) ≤
      Module.finrank K (F06IdealLayerQuotient (f06FamilyPrefixIdeal Gx k) T) at hu
    rw [special k, f06PowerSubideal_finrank bound T hT d hp] at hu
    exact hu

/-- Match the actual baseline list of cap exponents. In the full prefix
no artificial cutoff survives, and the ordinary ideal is the span of
the prescribed shared-coefficient family. -/
public theorem f06GenericBaseProfile (cs : List Nat) (bound : Nat)
    (hbound : ∀ c ∈ cs, c+1 ≤ bound) :
    let d (i : Fin cs.length) := cs[i.val]+1
    let cap := f06WideCap cs.length bound
    let x := f06PowerPoint (K := K) bound d
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y, MvPolynomial.eval y p ≠ 0 → ∀ T ≤ bound,
        Module.finrank K (F06IdealLayerQuotient
          (Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))) T) = f06PowerCount cs T := by
  let d (i : Fin cs.length) := cs[i.val]+1
  let cap := f06WideCap cs.length bound
  let x := f06PowerPoint (K := K) bound d
  have hp : ∀ i, 0 < d i := fun _ => Nat.zero_lt_succ _
  have hd : ∀ i, d i ≤ bound := fun i => hbound _ (List.getElem_mem i.isLt)
  obtain ⟨p,hpOpen,hres⟩ := f06GenericBasePrefixProfile (K := K) bound d hp hd
  refine ⟨p,hpOpen,fun y hy T hT => ?_⟩
  let G := f06FamilyFromCoefficients cap d y
  have h := hres y hy cs.length le_rfl T hT
  rw [f06PrefixSublist_full] at h
  change Module.finrank K (F06IdealLayerQuotient (f06FamilyPrefixIdeal G cs.length) T) =
    f06PowerCount (List.ofFn fun i => f06PowerSubcap bound d Finset.univ i) T at h
  rw [f06FamilyPrefixIdeal_full G, f06PowerSubcap_full_list] at h
  exact h

end

end PublicationFormalization.H1053
