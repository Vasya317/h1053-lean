module

public import PublicationFormalization.H1053.F05B5SquarefreeElevenIncidence
public import PublicationFormalization.H1053.F05B5SquarefreeElevenReplay

open scoped BigOperators

namespace PublicationFormalization.H1053

@[expose] public noncomputable def f05ThreeDegreeFiberSplit {A : Type*} (b : A → Nat)
    (hlo : ∀ i, 3 ≤ b i) (hhi : ∀ i, b i ≤ 5) :
    ({i // b i = 5} ⊕ ({i // b i = 4} ⊕ {i // b i = 3})) ≃ A where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun i := if h : b i = 5 then .inl ⟨i, h⟩ else
    if h' : b i = 4 then .inr (.inl ⟨i, h'⟩) else .inr (.inr ⟨i, by
      have h₀ := hlo i
      have h₁ := hhi i
      omega⟩)
  left_inv := by
    rintro (⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩)) <;> simp [hi]
  right_inv := by
    intro i
    dsimp only
    split
    · rfl
    · split <;> rfl

local notation "cs" => (List.replicate 11 1)

/-- Degree-eight witness for all finite block lists on the squarefree
eleven-variable profile. Small multiplicities use the incidence argument;
large ones contain a certified full-rank three-block minor. -/
public theorem f05B5SquarefreeEleven_lateRankWitness {K ι : Type*} [Field K] [Infinite K]
    [CharZero K] [Fintype ι] (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    F06LateRankWitness K cs b 8 := by
  classical
  let A := {i // 3 ≤ b i}
  let v (i : A) := b i.val
  let C (s : Nat) := Nat.card {i : A // v i = s}
  let m := C 5
  let l := C 4
  let p := C 3
  by_cases hm : m ≤ 2
  · let E (s : Nat) : Fin (C s) ≃ {i : A // v i = s} := (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card])).symm
    let F : Fin m ⊕ (Fin l ⊕ Fin p) ≃ A :=
      (Equiv.sumCongr (E 5) (Equiv.sumCongr (E 4) (E 3))).trans
        (f05ThreeDegreeFiberSplit v (fun i => i.property) (fun i => hb i.val))
    let a (i : Fin m ⊕ (Fin l ⊕ Fin p)) := 3 + f05QuadraticMixedDegrees m l p i
    have hF (i : Fin m ⊕ (Fin l ⊕ Fin p)) : v (F i) = a i := by
      rcases i with i | (i | i)
      · exact (E 5 i).property
      · exact (E 4 i).property
      · exact (E 3 i).property
    have hv (i : A) : a (F.symm i) = v i := by simpa using (hF (F.symm i)).symm
    exact f06LateRankWitness_add_inactive cs b 3 (by decide +kernel)
      (f06LateRankWitness_reindex cs 8 v a F.symm hv
        (f05B5SquarefreeEleven_smallActiveWitness m l p hm))
  · have hcount (s : Nat) : C s =
        Nat.card {j : F02Blocks [p,l,m] // f06BlockExcess [p,l,m] 3 j = s} := by
      by_cases h : 3 ≤ s ∧ s ≤ 5
      · obtain ⟨hs3, hs5⟩ := h
        interval_cases s
        · exact (f06BlockExcess_multiplicity [p,l,m] 3 ⟨0, by change 0 < 3; decide⟩).symm
        · exact (f06BlockExcess_multiplicity [p,l,m] 3 ⟨1, by change 1 < 3; decide⟩).symm
        · exact (f06BlockExcess_multiplicity [p,l,m] 3 ⟨2, by change 2 < 3; decide⟩).symm
      · have he₁ : IsEmpty {i : A // v i = s} :=
          ⟨fun i => h ⟨i.property ▸ i.val.property, i.property ▸ hb i.val.val⟩⟩
        have he₂ : IsEmpty {j : F02Blocks [p,l,m] // f06BlockExcess [p,l,m] 3 j = s} :=
          ⟨fun j => by
            have hj := f02SourceDegree_lt [p,l,m] j.val
            change f02SourceDegree [p,l,m] j.val < 3 at hj
            have he := j.property
            rw [f06BlockExcess] at he
            exact h (by omega)⟩
        exact (@Nat.card_of_isEmpty _ he₁).trans (@Nat.card_of_isEmpty _ he₂).symm
    have hd (i : F02Blocks [p,l,m]) : f02SourceDegree [p,l,m] i ≤ List.sum cs - 3 := by
      have h := f02SourceDegree_lt [p,l,m] i
      change f02SourceDegree [p,l,m] i < 3 at h
      change f02SourceDegree [p,l,m] i ≤ 8
      omega
    obtain ⟨seed, hr⟩ := f05B5SquarefreeEleven_largeQuadraticRank (K := K) m l p (by omega)
    have hwidth := f05Archive_width_three cs p l m 11 55
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hH : Fintype.card (F06ArchiveRowIndex cs 3) = 165 := by decide +kernel
    apply f06ArchiveRank_lateWitness_of_active_counts cs [p,l,m] 3 seed
      (by decide +kernel) hd b hcount
    have hC := (Fintype.card_fin (f06Columns cs [p,l,m]).length).trans hwidth
    exact hr.trans ((min_eq_left (by omega : 165 ≤ 55 * m + 11 * l + p)).symm.trans
      (congrArg₂ min hH.symm hC.symm))

/-- One nonempty coefficient open realizes the predicted Hilbert series
in every degree for any finite generator list with `b ≤ 5`. -/
public theorem f05B5SquarefreeEleven_genericHilbertSeries {K ι : Type*} [Field K]
    [Infinite K] [CharZero K] [Fintype ι] (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let caps := cs
    let cap := exponentOfList caps.length caps
    let degree (i : ι) := caps.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial caps * ∏ i : ι, (1 - Polynomial.X ^ (caps.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin caps.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  by_cases hmax : ∃ i, b i = 5
  · apply f06MixedHilbertSeries_of_nonlinearWitnesses (K := K) 11 0 b 5
      (by decide) hb hmax (by decide)
    intro u hu hu' _
    have h : u = 3 := by omega
    subst u
    exact f05B5SquarefreeEleven_lateRankWitness b hb
  · have h4 (i : ι) : b i ≤ 4 := by
      have hn : b i ≠ 5 := fun hi => hmax ⟨i, hi⟩
      have h := hb i
      omega
    exact f06MixedHilbertSeries_boundedByFour (K := K) 11 0 b 4 (by decide) h4 (by decide)

end PublicationFormalization.H1053
