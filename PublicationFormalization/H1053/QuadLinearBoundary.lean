module

public import PublicationFormalization.H1053.QuadLinearRankPoint
public import PublicationFormalization.H1053.F05RankEnvelopeIncidence
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PublicationFormalization.H1053

open scoped IntermediateField.algebraAdjoinAdjoin

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]

omit [CharZero K] in
private theorem algebraic_of_generated {F : Type*} [Field F] [Algebra K F]
    {S : Set F} (h : IntermediateField.adjoin K S=⊤) : Algebra.IsAlgebraic (Algebra.adjoin K S) F := by
  constructor
  intro x
  have hm : x∈IntermediateField.adjoin K S := by rw [h]; exact IntermediateField.mem_top
  obtain ⟨a,ha,b,hb,hx⟩ := IntermediateField.mem_adjoin_iff_div.mp hm
  let A := Algebra.adjoin K S
  have ha' : IsAlgebraic A a := isAlgebraic_algebraMap (⟨a,ha⟩ : A)
  have hb' : IsAlgebraic A b := isAlgebraic_algebraMap (⟨b,hb⟩ : A)
  rw [hx,div_eq_mul_inv]
  exact ha'.mul hb'.inv

set_option maxHeartbeats 1000000 in
/-- Small-deficiency estimate for the actual multiplication point. The
opposite point is chosen from the entire kernel by the full-fiber lemma;
the only lower rank bound used is the one from its leading monomial. -/
public theorem quadLinear_rankPoint_small {n a b : Nat} (hab : a+b≤n)
    (o : MonomialOrder (Fin n)) (w : F06LayerIndex (f05SquarefreeCap n) b → E)
    (hw : IntermediateField.adjoin K (Set.range w)=⊤) :
    let r := (f06LayerProductMatrix (f05SquarefreeCap n) a (a+b)
      (f06LayerRepresentative (f05SquarefreeCap n) b w)).rank
    let M := n.choose a
    let H := n.choose b
    let T := n.choose (a+b)
    let l := (n-a).choose b
    let gamma : ℝ := 1-(M:ℝ)/H-(M:ℝ)/T
    let p : ℝ := 1-(r:ℝ)/M
    0<p → p≤((l:ℝ)/H)*gamma → M*(Algebra.trdeg K E).toNat≤H*r := by
  classical
  dsimp only
  intro hp hpSmall
  let cap := f05SquarefreeCap n
  let M := n.choose a
  let H := n.choose b
  let T := n.choose (a+b)
  let l := (n-a).choose b
  let gamma : ℝ := 1-(M:ℝ)/H-(M:ℝ)/T
  let A (v : F06LayerIndex cap (a+b)) (i : F06LayerIndex cap b) (j : F06LayerIndex cap a) : K :=
    if i.val+j.val=v.val then 1 else 0
  let r := (f06LayerProductMatrix cap a (a+b) (f06LayerRepresentative cap b w)).rank
  have hA : (f05EnvelopeMatrix A w).rank=r := by
    simp only [A,f05EnvelopeMatrix_capped,r]
  have hM : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hH : 0<(H:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp' : 0<1-(r:ℝ)/M := hp
  have hlt : (f05EnvelopeMatrix A w).rank < Fintype.card (F06LayerIndex cap a) := by
    rw [hA,f05SquarefreeIndex_card]
    have hh : (r:ℝ)<M := (div_lt_one hM).mp (by linarith only [hp'])
    exact_mod_cast hh
  let _ : LinearOrder (F06LayerIndex cap a) :=
    LinearOrder.lift' (fun t=>o.toSyn t.val) (o.toSyn.injective.comp Subtype.val_injective)
  obtain ⟨z,hz,hgen,_,hjoint⟩ := f05Envelope_fullFiber_incidence (K:=K) A w hw hlt
  let Q := IntermediateField.adjoin K (Set.range z)
  let q := f05AdjoinedPoint K z
  let ρ := (f06LayerProductMatrix cap b (b+a) (f06LayerRepresentative cap a q)).rank
  have hρ : (f05EnvelopeMatrix (fun i j k=>A i k j) q).rank=ρ := by
    simp only [A,add_comm,ρ]
    convert congrArg Matrix.rank (f05EnvelopeMatrix_capped (K:=K) cap a b (a+b) q) using 1
    rw [Nat.add_comm b a]
  rw [hρ] at hjoint
  rw [f05SquarefreeIndex_card n b] at hjoint
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range q)) Q :=
    algebraic_of_generated hgen
  have hQ := quadLinear_rankPoint_coarse (K:=K) (show b+a≤n by omega) o q
  dsimp only at hQ
  rw [show n.choose (b+a)=T by simp [T,Nat.add_comm]] at hQ
  change ((Algebra.trdeg K Q).toNat:ℝ)≤(M:ℝ)*((ρ:ℝ)/H+(ρ:ℝ)/T) at hQ
  have hq : q≠0 := by
    intro h0
    apply hz
    funext i
    exact congrArg Subtype.val (congrFun h0 i)
  have hl : l≤ρ := f05SquarefreeNonzeroRank o q hq
  have hsmall : 1-(r:ℝ)/M≤((l:ℝ)/H)*gamma := hpSmall
  have hγ : 0<gamma := pos_of_mul_pos_right (hp'.trans_le hsmall) (by positivity)
  have hρ' : (l:ℝ)*gamma≤(ρ:ℝ)*gamma := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hγ.le
  have hcost : (H:ℝ)*(1-(r:ℝ)/M)≤(l:ℝ)*gamma := by
    calc
      _ ≤ (H:ℝ)*(((l:ℝ)/H)*gamma) := mul_le_mul_of_nonneg_left hsmall hH.le
      _ = _ := by field_simp
  have hJ : (Algebra.trdeg K E).toNat+ρ≤(Algebra.trdeg K Q).toNat+H := by
    change (Algebra.trdeg K E).toNat+_+ρ≤(Algebra.trdeg K Q).toNat+H at hjoint
    omega
  have hJ' : ((Algebra.trdeg K E).toNat:ℝ)+(ρ:ℝ)≤((Algebra.trdeg K Q).toNat:ℝ)+(H:ℝ) := by exact_mod_cast hJ
  have hbound : ((Algebra.trdeg K E).toNat:ℝ)≤(H:ℝ)-(ρ:ℝ)*gamma := by
    have he : (ρ:ℝ)*gamma=(ρ:ℝ)-(M:ℝ)*((ρ:ℝ)/H+(ρ:ℝ)/T) := by unfold gamma; ring
    rw [he]
    linarith only [hJ',hQ]
  have hf : ((Algebra.trdeg K E).toNat:ℝ)≤(H:ℝ)*((r:ℝ)/M) := by
    linarith only [hbound,hcost,hρ']
  rw [← mul_div_assoc] at hf
  have hm := (le_div_iff₀ hM).mp hf
  rw [mul_comm] at hm
  exact_mod_cast hm

#print axioms quadLinear_rankPoint_small

/-- The full normalized rank estimate at `n=2(a+u)+1`. The finite
exception is handled by the integral overlap theorem, not by extending
either bound beyond its verified threshold. -/
public theorem quadLinear_boundary_normalized {a u : Nat} (ha : 1≤a) (hau : a<u)
    (w : F06LayerIndex (f05SquarefreeCap (quadLinearN a u)) u → E)
    (hw : IntermediateField.adjoin K (Set.range w)=⊤) :
    let n := quadLinearN a u
    let C := f05SquarefreeCap n
    let r := (f06LayerProductMatrix C a (a+u) (f06LayerRepresentative C u w)).rank
    n.choose a*(Algebra.trdeg K E).toNat≤n.choose u*r := by
  classical
  dsimp only
  let n := quadLinearN a u
  let C := f05SquarefreeCap n
  let B := f06LayerProductMatrix C a (a+u) (f06LayerRepresentative C u w)
  let r := B.rank
  let M := n.choose a
  let H := n.choose u
  let T := n.choose (a+u)
  let l := (n-a).choose u
  let p : ℝ := 1-(r:ℝ)/M
  let gamma : ℝ := 1-(M:ℝ)/H-(M:ℝ)/T
  let ell : ℝ := ((a:ℝ)/(n-u:Nat))*((u:ℝ)/((n:ℝ)-a))
  have hn : n=2*(u+a)+1 := rfl
  have hab : a+u≤n := by omega
  have hM : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr : r≤M := by
    have h := Matrix.rank_le_card_width B
    change r ≤ Fintype.card (F06LayerIndex (f05SquarefreeCap n) a) at h
    rw [f05SquarefreeIndex_card] at h
    exact h
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) E := algebraic_of_generated hw
  change M*(Algebra.trdeg K E).toNat≤H*r
  rcases eq_or_lt_of_le hr with he | ht
  · have hcard : (Algebra.trdeg K E).toNat≤H := by
      have hc : Algebra.trdeg K E ≤ (H : Cardinal) := by
        have he := (Cardinal.lift_le.mpr (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range w))).trans
          (Cardinal.mk_range_le_lift (f:=w))
        rw [Cardinal.lift_id',Cardinal.mk_fintype,Cardinal.lift_natCast,f05SquarefreeIndex_card] at he
        exact he
      simpa only [Cardinal.toNat_natCast] using Cardinal.toNat_le_toNat hc Cardinal.natCast_lt_aleph0
    rw [he,mul_comm H M]
    exact Nat.mul_le_mul_left _ hcard
  · have hp : 0<p := sub_pos.mpr ((div_lt_one hM).mpr (Nat.cast_lt.mpr ht))
    have hpDef : (((M-r:Nat):ℝ)/M)=p := by
      rw [Nat.cast_sub hr,sub_div,div_self hM.ne']
    have hEll : (quadLinearLambda a u : ℝ)=ell := by
      simp only [quadLinearLambda,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast]
      unfold ell
      rw [Nat.cast_sub (by omega : u≤n),div_mul_div_comm]
    have hEll₁ : ell<1 := by
      rw [← hEll]
      exact_mod_cast (show quadLinearLambda a u<1 from
        (quadLinearLambda_le a u).trans_lt (by norm_num))
    have hG : (quadLinearGamma a u : ℝ)=gamma := by
      simp only [quadLinearGamma,quadLinearMOverH,quadLinearQ,Rat.cast_sub,Rat.cast_div,
        Rat.cast_natCast,Rat.cast_one,gamma,M,H,T,n,Nat.add_comm u a]
    rcases quadLinearOverlap_cover ha hau (M-r) with hs | hf
    · have hc := (Rat.cast_le (K:=ℝ)).mpr hs
      simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast] at hc
      change (((M-r:Nat):ℝ)/M)≤(quadLinearR a u : ℝ)*(quadLinearGamma a u : ℝ) at hc
      have hR : (quadLinearR a u : ℝ)=(l:ℝ)/H := by
        simp only [quadLinearR,Rat.cast_div,Rat.cast_natCast,l,H,n]
      rw [hpDef,hR,hG] at hc
      exact quadLinear_rankPoint_small hab MonomialOrder.lex w hw hp hc
    · have hc := (Rat.cast_le (K:=ℝ)).mpr hf
      simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one,
        Rat.cast_ofNat] at hc
      rw [hEll] at hc
      change 2*(quadLinearQ a u : ℝ)/(1-ell)≤(((M-r:Nat):ℝ)/M) at hc
      have hQ : (quadLinearQ a u : ℝ)=(M:ℝ)/T := by
        simp only [quadLinearQ,Rat.cast_div,Rat.cast_natCast,M,T,n,Nat.add_comm u a]
      rw [hpDef,hQ] at hc
      exact quadLinear_rankPoint_large (by omega) (by omega) hab MonomialOrder.lex w hp hEll₁ hc

#print axioms quadLinear_boundary_normalized

end PublicationFormalization.H1053
