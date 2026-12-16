module

public import PublicationFormalization.H1053.CoordinateTorsionPartition
public import PublicationFormalization.H1053.F05LayerLogConcavity
public import PublicationFormalization.H1053.F05ChainMatching

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

private noncomputable def liftAtDegree (baseCap : F06Exponent n) (j : Fin n)
    (c i d T : Nat) (hi : i ≤ c) (hT : d+i = T) (e : F06LayerIndex baseCap d) :
    F06LayerIndex (baseCap + Finsupp.single j c) T := by
  subst T
  exact f05CoordinateSliceLift baseCap j c i d hi e

private theorem liftAtDegree_val (baseCap : F06Exponent n) (j : Fin n)
    (c i d T : Nat) (hi : i ≤ c) (hT : d+i = T) (e : F06LayerIndex baseCap d) :
    (liftAtDegree baseCap j c i d T hi hT e).val = e.val + Finsupp.single j i := by
  subst T
  rfl

private theorem sliceCardAtDegree (baseCap : F06Exponent n) (j : Fin n)
    (c i d T : Nat) (hi : i ≤ c) (hT : d+i = T) (hbase : baseCap j = 0)
    (A : Finset (F06LayerIndex (baseCap + Finsupp.single j c) T)) :
    (A.filter (fun b => b.val j = i)).card =
      ((Finset.univ : Finset (F06LayerIndex baseCap d)).filter
        (fun e => liftAtDegree baseCap j c i d T hi hT e ∈ A)).card := by
  subst T
  exact f05CoordinateSlice_card_of_preimage baseCap j c i d hi hbase A

private theorem sliceMatching (J : Ideal (MvPolynomial (Fin n) K))
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0) (c T : Nat) :
    let cap := baseCap + Finsupp.single j c
    let o := f05CoordinateMonomialOrder j
    let Std := f05CappedIdealStandard J cap o T
    let colon := J.colon {MvPolynomial.X j}
    let kept := f05CappedIdealStandard colon cap o T
    let H := fun i => ((Finset.univ : Finset (F06LayerIndex cap T)).filter
      fun a => a.val j = i).card
    let L := fun i => Std.filter (fun a => a.val j = i)
    ∀ i < c, (L i ∩ kept).card * H (i+1) ≤ H i * (L (i+1)).card := by
  classical
  dsimp only
  intro i hi
  by_cases hT : i+1 ≤ T
  swap
  · rw [f05CoordinateSlice_width_zero _ j T (i+1) (by omega), Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨d,rfl⟩ : ∃ d, T = (d+1)+i := ⟨T-(i+1),by omega⟩
  let T := (d+1)+i
  let cap := baseCap + Finsupp.single j c
  let o := f05CoordinateMonomialOrder j
  let Std := f05CappedIdealStandard J cap o T
  let colon := J.colon {MvPolynomial.X j}
  let kept := f05CappedIdealStandard colon cap o T
  let L (k : Nat) := Std.filter (fun a => a.val j = k)
  let H (k : Nat) := ((Finset.univ : Finset (F06LayerIndex cap T)).filter
    (fun a => a.val j = k)).card
  have hi' : i ≤ c := by omega
  have hiNext : i+1 ≤ c := by omega
  have htotal : d+(i+1) = T := by omega
  let src := f05CoordinateSliceLift baseCap j c i (d+1) hi'
  let high := liftAtDegree baseCap j c (i+1) (d+1) (T+1) hiNext (by omega)
  let low := liftAtDegree baseCap j c (i+1) d T hiNext htotal
  let S := (Finset.univ : Finset (F06LayerIndex baseCap (d+1))).filter (fun a => src a ∈ kept)
  change (L i ∩ kept).card * H (i+1) ≤ H i * (L (i+1)).card
  have hkept : L i ∩ kept = kept.filter (fun a => a.val j = i) := by
    ext a
    simp only [L,Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨f05CappedColonStandard_subset J cap o j T h.1,h.2⟩,h.1⟩⟩
  have hsource : (L i ∩ kept).card = S.card := by
    rw [hkept]
    exact f05CoordinateSlice_card_of_preimage baseCap j c i (d+1) hi' hbase kept
  have highStandard (a : F06LayerIndex baseCap (d+1)) (ha : a ∈ S) :
      high a ∈ f05CappedIdealStandard J cap o (T+1) := by
    apply (f05CappedColonStandard_shift J cap j (src a) (high a) ?_).mp (Finset.mem_filter.mp ha).2
    rw [liftAtDegree_val]
    change a.val + Finsupp.single j (i+1) = (a.val + Finsupp.single j i) + Finsupp.single j 1
    rw [Finsupp.single_add, add_assoc]
  have shadow (e : F06LayerIndex baseCap d) (he : e ∈ f05DivisorShadow baseCap d S) :
      e ∈ Finset.univ.filter (fun a => low a ∈ Std) := by
    obtain ⟨t,ht,hd⟩ := (f05MemDivisorShadow baseCap e S).mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e,?_⟩
    apply f05CappedIdealStandard_divisor J cap o (low e) (high t) ?_ (highStandard t ht)
    rw [liftAtDegree_val,liftAtDegree_val]
    exact add_le_add_left hd _
  have hstep := (f05NormalizedDivisorShadows_all baseCap d S).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card shadow))
  have hL : (L (i+1)).card = (Finset.univ.filter fun a => low a ∈ Std).card :=
    sliceCardAtDegree baseCap j c (i+1) d T hiNext htotal hbase Std
  have hHi : H i = Fintype.card (F06LayerIndex baseCap (d+1)) :=
    f05CoordinateSlice_width baseCap j c i (d+1) hi' hbase
  have hHnext : H (i+1) = Fintype.card (F06LayerIndex baseCap d) := by
    change ((Finset.univ : Finset (F06LayerIndex cap T)).filter (fun a => a.val j = i+1)).card = _
    rw [f05CoordinateSlice_width_sub baseCap j c (i+1) T hiNext hbase,
      ite_eq_left (by omega : i+1 ≤ T), show T-(i+1)=d by omega]
  rw [hsource,hHi,hHnext,hL]
  simpa only [Nat.mul_comm] using hstep

/-- Coordinate torsion for an arbitrary graded quotient of the capped
algebra. The top slice is exactly D_(d-c), interpreted as zero for d<c. -/
public theorem f05IdealCoordinateTorsion_manuscript
    (J : Ideal (MvPolynomial (Fin n) K)) (baseCap : F06Exponent n) (j : Fin n)
    (hbase : baseCap j = 0) (c d : Nat) (hcap : f06CapIdeal (baseCap + Finsupp.single j c) ≤ J) :
    let cap := baseCap + Finsupp.single j c
    let top := if c ≤ d then Fintype.card (F06LayerIndex baseCap (d-c)) else 0
    top * Module.finrank K (h1053IdealGradedLayer J d) ≤
      Fintype.card (F06LayerIndex cap d) * Module.finrank K (f05IdealCoordinateMul J j d).ker := by
  classical
  let cap := baseCap + Finsupp.single j c
  let o := f05CoordinateMonomialOrder j
  let Std := f05CappedIdealStandard J cap o d
  let V := f05CappedIdealStandard (J.colon {MvPolynomial.X j}) cap o d
  let H (i : Nat) := ((Finset.univ : Finset (F06LayerIndex cap d)).filter
    (fun a => a.val j = i)).card
  let L (i : Nat) := Std.filter (fun a => a.val j = i)
  have b (i : Nat) : (L i).card ≤ H i := by
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,(Finset.mem_filter.mp ha).2⟩
  have tor := f05CoordinateTorsion_of_sliceMatching c H L (fun _ => V)
    (fun i _ => b i)
    (f05CoordinateSlice_width_logConcave baseCap j c d hbase (f05Layer_card_logConcave baseCap))
    (f05CoordinateSlice_width_noInternalZeros baseCap j c d hbase)
    (sliceMatching J baseCap j hbase c d)
  have hc : cap j = c := by simp [cap,hbase]
  have h := f05IdealCoordinate_torsionSlices J cap hcap j d
  dsimp only at h
  rw [hc] at h
  change (∑ i ∈ Finset.range (c+1), H i) = Fintype.card (F06LayerIndex cap d) ∧
    (∑ i ∈ Finset.range (c+1), (L i).card) = Module.finrank K (h1053IdealGradedLayer J d) ∧
    ((∑ i ∈ Finset.range c, (L i \ V).card) + (L c).card) =
      Module.finrank K (f05IdealCoordinateMul J j d).ker at h
  rw [h.1,h.2.1,h.2.2] at tor
  have htop : H c = (if c ≤ d then Fintype.card (F06LayerIndex baseCap (d-c)) else 0) :=
    f05CoordinateSlice_width_sub baseCap j c c d le_rfl hbase
  rwa [htop] at tor

#print axioms f05IdealCoordinateTorsion_manuscript

end PublicationFormalization.H1053
