module

public import PublicationFormalization.H1053.QuadBooleanProducts
public import PublicationFormalization.H1053.F05SquarefreeNonzeroRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators
open QuadBoolean

private theorem layer_equiv (n d : Nat) : layerSet (Fin n) d = f05SquarefreeLayer n d := rfl

private theorem complement_card {n : Nat} (Q : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n))\Q).card=n-Q.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private theorem complement_split {n : Nat} (Q T : Finset (Fin n)) :
    (Finset.univ\Q)\T=Finset.univ\(T∪Q) := by
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union]
  tauto

/-- Complement takes the successful supports bijectively to the exact
conormal labels used for the multiplication rank point. -/
public theorem quadLinear_split_card {n a b : Nat} (hb : b≤n)
    (U W : Finset (Finset (Fin n))) (hUL : U⊆layerSet (Fin n) a) :
    ((layerSet (Fin n) (n-b)).filter (fun S => ∃ T∈slice a U S,S\T∉W)).card =
      (f05SquarefreeBoundaryHit b U W).card := by
  classical
  let C (Q : Finset (Fin n)) := Finset.univ\Q
  have hCC (Q : Finset (Fin n)) : C (C Q)=Q := Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
  have heq (Q : Finset (Fin n)) : (∃ T∈slice a U (C Q),C Q\T∉W) ↔
      (U.filter (fun T => Disjoint T Q ∧ Finset.univ\(T∪Q)∉W)).Nonempty := by
    unfold Finset.Nonempty
    simp only [slice,Finset.mem_filter,Finset.mem_powersetCard, C,complement_split]
    constructor
    · rintro ⟨T,⟨⟨hsub,_⟩,hU⟩,hW⟩
      exact ⟨T,hU,Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp (hsub hi)).2 hj),hW⟩
    · rintro ⟨T,hU,hd,hW⟩
      refine ⟨T,⟨⟨?_,(mem_layerSet a T).mp (hUL hU)⟩,hU⟩,hW⟩
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,fun hj => Finset.disjoint_left.mp hd hi hj⟩
  apply Finset.card_bij (fun S _ => C S)
  · intro S hS
    obtain ⟨hS,h⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨(mem_layerSet b (C S)).mpr ?_,(heq (C S)).mp ?_⟩
    · dsimp only [C]
      rw [complement_card,(mem_layerSet _ S).mp hS]
      omega
    · simpa only [hCC] using h
  · intro S _ T _ h
    simpa only [hCC] using congrArg C h
  · intro Q hQ
    obtain ⟨hQ,h⟩ := Finset.mem_filter.mp hQ
    refine ⟨C Q, Finset.mem_filter.mpr ⟨(mem_layerSet _ (C Q)).mpr ?_,(heq Q).mpr h⟩,hCC Q⟩
    change (Finset.univ\Q).card = n-b
    rw [complement_card,(mem_layerSet b Q).mp hQ]

/-- Without the spectral estimate, the difference of the two exact
first moments still bounds the fraction of successful supports. -/
public theorem quadLinear_coarseHit {n a b : Nat} (hab : a+b≤n)
    (U W : Finset (Finset (Fin n))) (hU : U⊆f05SquarefreeLayer n a)
    (hW : W⊆f05SquarefreeLayer n (n-(a+b))) :
    (U.card : ℝ)/(n.choose a : ℝ)-(W.card : ℝ)/(n.choose (a+b) : ℝ)≤
      ((f05SquarefreeBoundaryHit b U W).card : ℝ)/(n.choose b : ℝ) := by
  classical
  let s := n-b
  let Ω := layerSet (Fin n) s
  let G (S : Finset (Fin n)) := ∃ T∈slice a U S,S\T∉W
  let I (S : Finset (Fin n)) : ℝ := if G S then 1 else 0
  have hs : s≤Fintype.card (Fin n) := by simp [s]
  have has : a≤s := by dsimp [s]; omega
  have hc : s-a=n-(a+b) := by dsimp [s]; omega
  have hU' : U⊆layerSet (Fin n) a := by rwa [layer_equiv]
  have hW' : W⊆layerSet (Fin n) (s-a) := by rwa [hc,layer_equiv]
  have hX := subset_family_mean (a:=a) (k:=s-a) (by omega) U hU'
  change (𝔼 S∈layerSet (Fin n) (a+(s-a)),fraction a U S)=_ at hX
  rw [Nat.add_sub_of_le has,Fintype.card_fin] at hX
  have hY := subset_family_mean (a:=s-a) (k:=a) (by omega) W hW'
  change (𝔼 S∈layerSet (Fin n) (s-a+a),fraction (s-a) W S)=_ at hY
  rw [Nat.sub_add_cancel has,Fintype.card_fin] at hY
  have hcy : n.choose (s-a)=n.choose (a+b) := by rw [hc,Nat.choose_symm hab]
  rw [hcy] at hY
  have hm : (𝔼 S∈Ω,(fraction a U S-fraction (s-a) W S))≤(𝔼 S∈Ω,I S) := by
    apply Finset.expect_le_expect
    intro S hS
    have hSc := (mem_layerSet s S).mp hS
    by_cases h : G S
    · have hb : fraction a U S≤1 := by
        unfold fraction
        apply div_le_one_of_le₀
        · have hsub := Finset.card_le_card (Finset.filter_subset (fun T => T∈U) (S.powersetCard a))
          rw [Finset.card_powersetCard] at hsub
          exact_mod_cast hsub
        · positivity
      have hB : 0≤fraction (s-a) W S := by unfold fraction; positivity
      simpa only [I,ite_eq_left h] using (sub_le_self _ hB).trans hb
    · have hh : ¬ fraction (s-a) W S<fraction a U S := fun hh => h (split_of_fraction_lt hSc hh)
      simpa only [I,ite_eq_right h] using sub_nonpos.mpr (le_of_not_gt hh)
  rw [Finset.expect_sub_distrib,hX,hY] at hm
  have hI : (𝔼 S∈Ω,I S)=((f05SquarefreeBoundaryHit b U W).card : ℝ)/(n.choose b : ℝ) := by
    rw [Finset.expect_eq_sum_div_card]
    change (∑ S∈layerSet (Fin n) s,if G S then (1:ℝ) else 0)/((layerSet (Fin n) s).card : ℝ)=_
    rw [Finset.sum_boole,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
      show n.choose s=n.choose b from Nat.choose_symm (by omega),
      show ((layerSet (Fin n) s).filter G).card=(f05SquarefreeBoundaryHit b U W).card from
        quadLinear_split_card (by omega) U W hU']
  exact hm.trans_eq hI

/-- Spectral lower bound on the same exact conormal labels when the
deficiency is above the manuscript's large-deficiency threshold. -/
public theorem quadLinear_largeHit {n a b : Nat} (ha : 0<a) (han : a<n) (hab : a+b≤n)
    (U W : Finset (Finset (Fin n))) (hU : U⊆f05SquarefreeLayer n a)
    (hW : W⊆f05SquarefreeLayer n (n-(a+b))) (hcount : U.card+W.card=n.choose a) :
    let p : ℝ := (U.card : ℝ)/(n.choose a : ℝ)
    let q : ℝ := (n.choose a : ℝ)/(n.choose (a+b) : ℝ)
    let ell : ℝ := ((a : ℝ)/(n-b : Nat))*((b : ℝ)/((n : ℝ)-a))
    0<p → ell<1 → 2*q/(1-ell)≤p →
    p≤((f05SquarefreeBoundaryHit b U W).card : ℝ)/(n.choose b : ℝ) := by
  classical
  dsimp only
  intro hp he ht
  let s := n-b
  have hs : s≤Fintype.card (Fin n) := by simp [s]
  have has : a≤s := by dsimp [s]; omega
  have han' : a<Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hc : s-a=n-(a+b) := by dsimp [s]; omega
  have hU' : U⊆layerSet (Fin n) a := by rwa [layer_equiv]
  have hW' : W⊆layerSet (Fin n) (s-a) := by rwa [hc,layer_equiv]
  have hcount' : U.card+W.card=(Fintype.card (Fin n)).choose a := by simpa only [Fintype.card_fin]
  have h := supports_with_nonstandard_split ha han' has hs U W hU' hW' hcount'
  dsimp only at h
  have heq : (n : ℝ)-(s : ℝ)=b := by
    dsimp only [s]
    rw [Nat.cast_sub (by omega : b≤n)]
    ring
  simp only [Fintype.card_fin,heq,show n.choose (s-a)=n.choose (a+b) by rw [hc,Nat.choose_symm hab],
    show n.choose s=n.choose b from Nat.choose_symm (by omega)] at h
  have hh := h hp he ht
  have hcard := quadLinear_split_card (by omega : b≤n) U W hU'
  convert hh using 2
  congr 1
  convert hcard.symm using 2
  congr

section ActualRankPoints

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]

/-- The coarse rank-stratum bound of (1), in affine coefficient-field
form. This is for the actual multiplication matrix over the field of the
point; not for an assumed space of possible kernels. -/
public theorem quadLinear_rankPoint_coarse {n a b : Nat} (hab : a+b≤n)
    (o : MonomialOrder (Fin n)) (w : F06LayerIndex (f05SquarefreeCap n) b → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L] :
    let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
    ((Algebra.trdeg K L).toNat : ℝ) ≤
      (n.choose b : ℝ)*((r : ℝ)/(n.choose a : ℝ)+(r : ℝ)/(n.choose (a+b) : ℝ)) := by
  classical
  dsimp only
  let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
  obtain ⟨U,W,hU,hW,hUr,hWr,hcodim⟩ := f05SquarefreeRankPoint_kernelData (K:=K) hab o w
  change U.card+r=n.choose a at hUr
  change W.card=r at hWr
  have hA : 0<(n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hB : 0<(n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hu : (U.card : ℝ)=(n.choose a : ℝ)-r := by
    have hh : (U.card : ℝ)+(r : ℝ)=(n.choose a : ℝ) := by exact_mod_cast hUr
    linarith
  have hh := quadLinear_coarseHit hab U W hU hW
  rw [hu,hWr,sub_div,div_self hA.ne'] at hh
  have hd := (le_div_iff₀ hB).mp hh
  have hc : ((Algebra.trdeg K L).toNat : ℝ)+((f05SquarefreeBoundaryHit b U W).card : ℝ)≤(n.choose b : ℝ) := by
    exact_mod_cast hcodim
  change ((Algebra.trdeg K L).toNat : ℝ) ≤
    (n.choose b : ℝ)*((r : ℝ)/(n.choose a : ℝ)+(r : ℝ)/(n.choose (a+b) : ℝ))
  linarith only [hd,hc]

/-- Full normalized rank bound for the actual coefficient point on the
large-deficiency branch. -/
public theorem quadLinear_rankPoint_large {n a b : Nat} (ha : 0<a) (han : a<n) (hab : a+b≤n)
    (o : MonomialOrder (Fin n)) (w : F06LayerIndex (f05SquarefreeCap n) b → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L] :
    let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
    let p : ℝ := 1-(r : ℝ)/(n.choose a : ℝ)
    let q : ℝ := (n.choose a : ℝ)/(n.choose (a+b) : ℝ)
    let ell : ℝ := ((a : ℝ)/(n-b : Nat))*((b : ℝ)/((n : ℝ)-a))
    0<p → ell<1 → 2*q/(1-ell)≤p →
    n.choose a * (Algebra.trdeg K L).toNat ≤ n.choose b * r := by
  classical
  dsimp only
  intro hp he ht
  let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
  obtain ⟨U,W,hU,hW,hUr,hWr,hcodim⟩ := f05SquarefreeRankPoint_kernelData (K:=K) hab o w
  change U.card+r=n.choose a at hUr
  change W.card=r at hWr
  have hA : 0<(n.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hB : 0<(n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hu : (U.card : ℝ)/(n.choose a : ℝ)=1-(r : ℝ)/(n.choose a : ℝ) := by
    have hh : (U.card : ℝ)=(n.choose a : ℝ)-r := by
      have hh : (U.card : ℝ)+(r : ℝ)=(n.choose a : ℝ) := by exact_mod_cast hUr
      linarith
    rw [hh,sub_div,div_self hA.ne']
  have hh := quadLinear_largeHit ha han hab U W hU hW (hWr.symm ▸ hUr)
  dsimp only at hh
  rw [hu] at hh
  have hd := (le_div_iff₀ hB).mp (hh hp he ht)
  have hc : ((Algebra.trdeg K L).toNat : ℝ)+((f05SquarefreeBoundaryHit b U W).card : ℝ)≤(n.choose b : ℝ) := by
    exact_mod_cast hcodim
  have htr : ((Algebra.trdeg K L).toNat : ℝ) ≤ (n.choose b : ℝ)*((r : ℝ)/(n.choose a : ℝ)) := by
    linarith only [hd,hc]
  rw [← mul_div_assoc] at htr
  have hh := (le_div_iff₀ hA).mp htr
  rw [mul_comm] at hh
  exact_mod_cast hh

end ActualRankPoints

#print axioms quadLinear_split_card
#print axioms quadLinear_coarseHit
#print axioms quadLinear_largeHit
#print axioms quadLinear_rankPoint_coarse
#print axioms quadLinear_rankPoint_large

end PublicationFormalization.H1053
