module

public import PublicationFormalization.H1053.QuadBooleanVariance
public import PublicationFormalization.H1053.QuadLinearSecondMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace PublicationFormalization.H1053.QuadBoolean

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

@[expose] public def slice (a : Nat) (L : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  (S.powersetCard a).filter (fun T => T∈L)

@[expose] public noncomputable def fraction (a : Nat) (L : Finset (Finset α)) (S : Finset α) : ℝ :=
  ((slice a L S).card : ℝ)/(S.card.choose a : ℝ)

omit [Fintype α] in
/-- Complementing in `S` injects the bad splits into the standard sets of
complementary degree. A strict excess gives an actual nonstandard pair. -/
public theorem split_of_fraction_lt {a s : Nat} {S : Finset α} (hS : S.card=s)
    {L R : Finset (Finset α)} (h : fraction (s-a) R S < fraction a L S) :
    ∃ T ∈ slice a L S, S\T∉R := by
  classical
  have ha : a≤s := by
    by_contra! hf
    have hh : s.choose a=0 := Nat.choose_eq_zero_of_lt hf
    have hnonneg : 0≤fraction (s-a) R S := by unfold fraction; positivity
    simp only [fraction,hS] at hnonneg
    simp only [fraction,hS,hh,Nat.cast_zero,div_zero] at h
    exact (not_lt_of_ge hnonneg) h
  have hd : 0<(s.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  have hc : (slice (s-a) R S).card<(slice a L S).card := by
    simp only [fraction,hS,Nat.choose_symm ha] at h
    exact_mod_cast (div_lt_div_iff_of_pos_right hd).mp h
  by_contra! hf
  apply (not_le_of_gt hc)
  apply Finset.card_le_card_of_injOn (fun T : Finset α => S\T)
  · intro T hT
    change T∈slice a L S at hT
    change S\T∈slice (s-a) R S
    have ht := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset ht.1,hS,ht.2]⟩,hf T hT⟩
  · intro T hT U hU he
    change T∈slice a L S at hT
    change U∈slice a L S at hU
    have ht := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
    have hu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1
    change S\T=S\U at he
    rw [← Finset.sdiff_sdiff_eq_self ht,← Finset.sdiff_sdiff_eq_self hu,he]

/-- The number of supports with a split into two nonstandard monomials
is at least the deficiency fraction times the number of supports.
`L` lists the nonstandard first factors and `R` the standard second factors. -/
public theorem supports_with_nonstandard_split {a s : Nat}
    (ha₀ : 0<a) (ha : a<Fintype.card α) (has : a≤s) (hs : s≤Fintype.card α)
    (L R : Finset (Finset α)) (hL : L⊆layerSet α a) (hR : R⊆layerSet α (s-a))
    (hcount : L.card+R.card=(Fintype.card α).choose a) :
    let n := Fintype.card α
    let p : ℝ := (L.card : ℝ)/(n.choose a : ℝ)
    let q : ℝ := (n.choose a : ℝ)/(n.choose (s-a) : ℝ)
    let ell : ℝ := ((a : ℝ)/s)*(((n : ℝ)-s)/((n : ℝ)-a))
    0<p → ell<1 → 2*q/(1-ell)≤p →
    (letI := Classical.decPred (fun S : Finset α => ∃ T∈slice a L S,S\T∉R)
     p≤(((layerSet α s).filter (fun S => ∃ T∈slice a L S,S\T∉R)).card : ℝ)/(n.choose s : ℝ)) := by
  classical
  dsimp only
  intro hp hell₁ hlarge
  let n := Fintype.card α
  let p : ℝ := (L.card : ℝ)/(n.choose a : ℝ)
  let q : ℝ := (n.choose a : ℝ)/(n.choose (s-a) : ℝ)
  let ell : ℝ := ((a : ℝ)/s)*(((n : ℝ)-s)/((n : ℝ)-a))
  have hk : a+(s-a)=s := Nat.add_sub_of_le has
  have hl : (s-a)+a=s := Nat.sub_add_cancel has
  have hm := subset_family_moments (a:=a) (k:=s-a) ha₀ ha (by omega) L hL
  change (𝔼 S∈layerSet α (a+(s-a)), fraction a L S)=p ∧ _ at hm
  rw [hk] at hm
  have hey := subset_family_mean (a:=s-a) (k:=a) (by omega) R hR
  change (𝔼 S∈layerSet α ((s-a)+a),fraction (s-a) R S)=_ at hey
  rw [hl] at hey
  have hey' : (𝔼 S∈layerSet α s,fraction (s-a) R S) = (1-p)*q := by
    rw [hey]
    change (R.card : ℝ)/(n.choose (s-a) : ℝ) = (1-p)*q
    have hA : (n.choose a : ℝ)≠0 := by exact_mod_cast (Nat.choose_pos ha.le).ne'
    have hB : (n.choose (s-a) : ℝ)≠0 := by
      exact_mod_cast (Nat.choose_pos (show s-a≤n by omega)).ne'
    have hh : (L.card : ℝ)+(R.card : ℝ)=(n.choose a : ℝ) := by exact_mod_cast hcount
    dsimp [p,q]
    field_simp [hA,hB]
    linarith
  have hp₁ : p≤1 := by
    have hc := Finset.card_le_card hL
    rw [Finset.card_powersetCard,Finset.card_univ] at hc
    apply div_le_one_of_le₀
    · exact_mod_cast hc
    · positivity
  have hq : 0≤q := by dsimp [q]; positivity
  have hell : 0≤ell := by
    have hns : (s : ℝ)≤n := by exact_mod_cast hs
    have hna : (a : ℝ)≤n := by exact_mod_cast ha.le
    unfold ell
    positivity
  have hy (S : Finset α) (_ : S∈layerSet α s) : 0≤fraction (s-a) R S := by
    unfold fraction
    positivity
  have he := quadLinear_secondMoment_event (layerSet α s) (fraction a L) (fraction (s-a) R)
    hp hp₁ hq hell hell₁ hlarge hy hm.1 hey' hm.2
  rw [Finset.card_powersetCard,Finset.card_univ] at he
  apply he.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := Finset.card_le_card (show (layerSet α s).filter (fun S=>fraction (s-a) R S<fraction a L S)⊆
      (layerSet α s).filter (fun S=>∃ T∈slice a L S,S\T∉R) from by
    intro S hS
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,split_of_fraction_lt
      ((mem_layerSet _ _).mp (Finset.mem_filter.mp hS).1) (Finset.mem_filter.mp hS).2⟩)
  have hcf := Nat.cast_le (α:=ℝ).mpr hc
  convert hcf using 2
  congr

#print axioms split_of_fraction_lt
#print axioms supports_with_nonstandard_split

end PublicationFormalization.H1053.QuadBoolean
