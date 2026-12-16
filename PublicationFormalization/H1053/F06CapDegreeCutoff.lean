module

public import PublicationFormalization.H1053.F06LinearLayerBounds
public import PublicationFormalization.H1053.F06LinearAnnihilatorPivot

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Trimming a coordinate cap above the requested degree changes no
exact Hilbert coefficient. This is a statement about the actual count. -/
public theorem f06PowerCount_clip (caps : List Nat) (limit t : Nat) (ht : t ≤ limit) :
    f06PowerCount (caps.map (fun c => min c limit)) t = f06PowerCount caps t := by
  induction caps generalizing t with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.map_cons,f06PowerCount,min_assoc,min_eq_right ht]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact ih _ ((Nat.sub_le _ _).trans ht)

private theorem count_pred_add (n c : Nat) (hc : c ≤ n) : c*(n-1)+c = c*n := by
  by_cases h : n = 0
  · have hz : c = 0 := by omega
    simp [h,hz]
  · rw [← Nat.mul_succ,show (n-1).succ = n by omega]

/-- Exact coefficients through degree three for arbitrary positive
caps, including powers larger than cubes. In degree three the last
term is the number of variables which admit their pure cube. -/
public theorem f06PowerCount_degreeThree_arbitrary (cs : List Nat) (hcap : ∀ a ∈ cs, 1 ≤ a) :
    let n := cs.length
    let c := cs.countP (fun a => decide (2 ≤ a))
    let v := cs.countP (fun a => decide (3 ≤ a))
    f06PowerCount cs 0 = 1 ∧ f06PowerCount cs 1 = n ∧
    f06PowerCount cs 2 = n.choose 2 + c ∧
    f06PowerCount cs 3 = n.choose 3 + c*(n-1) + v := by
  induction cs with
  | nil => decide +kernel
  | cons a cs ih =>
    have ha := hcap a List.mem_cons_self
    obtain ⟨h0,h1,h2,h3⟩ := ih (fun c hc => hcap c (List.mem_cons_of_mem _ hc))
    let n := cs.length
    let c := cs.countP (fun a => decide (2 ≤ a))
    let v := cs.countP (fun a => decide (3 ≤ a))
    change f06PowerCount cs 1 = n at h1
    change f06PowerCount cs 2 = n.choose 2+c at h2
    change f06PowerCount cs 3 = n.choose 3+c*(n-1)+v at h3
    have hc : c ≤ n := List.countP_le_length
    have hc' := count_pred_add n c hc
    have hn : (n+1)-1 = n := Nat.add_sub_cancel _ _
    have hbr : a = 1 ∨ a = 2 ∨ 3 ≤ a := by omega
    rcases hbr with h | h | h
    · subst a
      change f06PowerCount (1::cs) 0 = 1 ∧ f06PowerCount (1::cs) 1 = n+1 ∧
        f06PowerCount (1::cs) 2 = (n+1).choose 2+c ∧
        f06PowerCount (1::cs) 3 = (n+1).choose 3+c*((n+1)-1)+v
      rw [Nat.choose_succ_succ' n 1,Nat.choose_succ_succ' n 2,Nat.choose_one_right,hn]
      simp [f06PowerCount,List.range_succ,h0,h1,h2,h3]
      omega
    · subst a
      have hm : (2::cs).countP (fun a => decide (2 ≤ a)) = c+1 := by simp [c,Nat.add_comm]
      have hv : (2::cs).countP (fun a => decide (3 ≤ a)) = v := by simp [v]
      change f06PowerCount (2::cs) 0 = 1 ∧ f06PowerCount (2::cs) 1 = n+1 ∧
        f06PowerCount (2::cs) 2 = (n+1).choose 2 + (2::cs).countP (fun a => decide (2 ≤ a)) ∧
        f06PowerCount (2::cs) 3 = (n+1).choose 3 +
          (2::cs).countP (fun a => decide (2 ≤ a))*((n+1)-1)+(2::cs).countP (fun a => decide (3 ≤ a))
      rw [hm,hv,Nat.choose_succ_succ' n 1,Nat.choose_succ_succ' n 2,Nat.choose_one_right,hn,Nat.add_mul c 1 n]
      simp [f06PowerCount,List.range_succ,h0,h1,h2,h3]
      omega
    · have hm : (a::cs).countP (fun a => decide (2 ≤ a)) = c+1 := by
        simp [c,show 2 ≤ a by omega,Nat.add_comm]
      have hv : (a::cs).countP (fun a => decide (3 ≤ a)) = v+1 := by simp [v,h,Nat.add_comm]
      have h1a : min a 1 = 1 := min_eq_right ha
      have h2a : min a 2 = 2 := min_eq_right (by omega)
      have h3a : min a 3 = 3 := min_eq_right h
      change f06PowerCount (a::cs) 0 = 1 ∧ f06PowerCount (a::cs) 1 = n+1 ∧
        f06PowerCount (a::cs) 2 = (n+1).choose 2 + (a::cs).countP (fun a => decide (2 ≤ a)) ∧
        f06PowerCount (a::cs) 3 = (n+1).choose 3 +
          (a::cs).countP (fun a => decide (2 ≤ a))*((n+1)-1)+(a::cs).countP (fun a => decide (3 ≤ a))
      rw [hm,hv,Nat.choose_succ_succ' n 1,Nat.choose_succ_succ' n 2,Nat.choose_one_right,hn,Nat.add_mul c 1 n]
      simp only [f06PowerCount,h1a,h2a,h3a,min_zero,List.range_succ,List.range_zero,
        List.nil_append,List.map_append,List.map_nil,List.map_cons,List.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero,Nat.sub_zero]
      simp [h0,h1,h2,h3]
      omega

/-- A dimension-only upper bound on the remaining degree at most two. -/
public theorem f06PowerCount_le_quadraticEnvelope (cs : List Nat) (d D : Nat)
    (hd : d ≤ D) (hD : D ≤ 2) (hlen : 2 ≤ cs.length) :
    f06PowerCount cs d ≤ f06PowerCount (List.replicate cs.length 2) D := by
  let clipped := cs.map (fun c => min c 2)
  have hc : List.Forall₂ (· ≤ ·) clipped (List.replicate cs.length 2) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [clipped],?_⟩
    intro i hi hj
    simp [clipped,List.getElem_map,List.getElem_replicate]
  have hm := f06PowerCount_mono_caps hc d
  change f06PowerCount (cs.map (fun c => min c 2)) d ≤ _ at hm
  rw [f06PowerCount_clip cs 2 d (hd.trans hD)] at hm
  apply hm.trans
  apply f06PowerCount_monotoneToMirror _ hd
  simp only [List.sum_replicate,Nat.nsmul_eq_mul]
  omega

/-- Uniform bound for the actual linear annihilator in degree two or
three, with no upper bound on the original caps. The quadratic envelope
uses only the number of coordinates remaining after the pivot restriction. -/
public theorem f06LinearAnnihilator_smallDegreeEnvelope {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (u : Nat) (U : Submodule K (Fin n → K))
    (hcap : ∀ i, 1 ≤ cap i) (hn : 7 ≤ n) (hu : u ≤ 3)
    (hpos : 0 < Module.finrank K U) (hsu : Module.finrank K U ≤ u) :
    let s := Module.finrank K U
    Module.finrank K (f06LinearAnnihilator cap u U) ≤
      f06PowerCount (List.replicate (n-s) 2) (u-s) := by
  classical
  let s := Module.finrank K U
  let S := f06LinearPivotSet U
  let cs := f06RemainingCaps cap S
  have hcard : S.card = s := f06LinearPivotSet_card U
  have hlen : cs.length = n-s := by
    change (f06RemainingCaps cap S).length = n - s
    rw [f06RemainingCaps,List.length_ofFn,Fintype.card_subtype_compl (fun j => j ∈ S),Fintype.card_fin]
    rw [Fintype.card_subtype, Finset.filter_univ_mem, hcard]
  have hsum : s ≤ ∑ i ∈ S, cap i := by
    rw [← hcard]
    calc
      S.card = ∑ _ ∈ S, (1 : Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcap i
  have hl := f06LinearAnnihilator_finrank_le_coordinate cap u U
  change _ ≤ Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) at hl
  rw [f06CoordinateAnnihilatorCount] at hl
  change _ ≤ f06PowerCount (List.replicate (n-s) 2) (u-s)
  by_cases h : ∑ i ∈ S, cap i ≤ u
  · rw [ite_eq_left h] at hl
    have hu' := f06PowerCount_le_quadraticEnvelope cs (u-∑ i ∈ S, cap i) (u-s)
      (by omega) (by omega) (by omega)
    rw [hlen] at hu'
    exact hl.trans hu'
  · rw [ite_eq_right h] at hl
    exact hl.trans (Nat.zero_le _)

end PublicationFormalization.H1053
