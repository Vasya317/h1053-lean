module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PublicationFormalization.H1053

open scoped BigOperators

variable {ι : Type*}

/-- The weighted Cauchy step, allowing zero-mass atoms. `good` is the
conditional probability of a successful completion for each atom. -/
public theorem f03WeightedSupportBound (sample hit : Finset ι) (w good : ι → ℝ)
    (hhit : hit ⊆ sample) (hw : ∀ i ∈ sample, 0 ≤ w i)
    (hvanish : ∀ i ∈ sample, i ∉ hit → good i = 0) :
    (∑ i ∈ sample, w i * good i) ^ 2 ≤
      (∑ i ∈ hit, w i) * (∑ i ∈ sample, w i * good i ^ 2) := by
  classical
  have hmean : (∑ i ∈ hit, w i * good i) = ∑ i ∈ sample, w i * good i :=
    Finset.sum_subset hhit (fun i hi hn => by rw [hvanish i hi hn, mul_zero])
  have hsq : (∑ i ∈ hit, w i * good i ^ 2) = ∑ i ∈ sample, w i * good i ^ 2 :=
    Finset.sum_subset hhit (fun i hi hn => by rw [hvanish i hi hn]; simp)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul hit
    (r := fun i => w i * good i) (f := w) (g := fun i => w i * good i ^ 2)
    (fun i hi => hw i (hhit hi))
    (fun i hi => mul_nonneg (hw i (hhit hi)) (sq_nonneg _))
    (fun _ _ => by ring_nf; rfl)
  rw [hmean, hsq] at h
  exact h

/-- The spectral variance bound converts to the uncentered second moment
using only normalization and the identified marginal mean. -/
public theorem f03SecondMomentBound (sample : Finset ι) (w f : ι → ℝ)
    (rho delta : ℝ) (hnorm : ∑ i ∈ sample, w i = 1)
    (hmean : ∑ i ∈ sample, w i * f i = rho)
    (hvar : ∑ i ∈ sample, w i * (f i - rho) ^ 2 ≤ (1 - delta) * rho * (1 - rho)) :
    ∑ i ∈ sample, w i * f i ^ 2 ≤ rho ^ 2 + (1 - delta) * rho * (1 - rho) := by
  have expand : (∑ i ∈ sample, w i * (f i - rho) ^ 2) =
      (∑ i ∈ sample, w i * f i ^ 2) - rho ^ 2 := by
    calc
      _ = ∑ i ∈ sample, (w i * f i ^ 2 - (2 * rho) * (w i * f i) + rho ^ 2 * w i) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hmean, hnorm]
        ring
  rw [expand] at hvar
  linarith

/-- If removing a family of bad atoms costs at most beta in mean, the
successful support carries probability at least the squared clipped mean
divided by the stated upper second moment. -/
public theorem f03SupportProbability (sample hit : Finset ι) (w f good : ι → ℝ)
    (rho beta B : ℝ) (hB : 0 < B) (hhit : hit ⊆ sample)
    (hw : ∀ i ∈ sample, 0 ≤ w i)
    (hgood : ∀ i ∈ sample, 0 ≤ good i ∧ good i ≤ f i)
    (hvanish : ∀ i ∈ sample, i ∉ hit → good i = 0)
    (hmean : ∑ i ∈ sample, w i * f i = rho)
    (hremoved : ∑ i ∈ sample, w i * (f i - good i) ≤ beta)
    (hmoment : ∑ i ∈ sample, w i * f i ^ 2 ≤ B) :
    (max 0 (rho - beta)) ^ 2 / B ≤ ∑ i ∈ hit, w i := by
  have hnon : 0 ≤ ∑ i ∈ sample, w i * good i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hgood i hi).1)
  have hclip : max 0 (rho - beta) ≤ ∑ i ∈ sample, w i * good i := by
    simp only [mul_sub, Finset.sum_sub_distrib, hmean] at hremoved
    exact max_le hnon (by linarith)
  have hsq : (max 0 (rho - beta)) ^ 2 ≤ (∑ i ∈ sample, w i * good i) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) hclip _
  have hsubset : (∑ i ∈ sample, w i * good i ^ 2) ≤ B := by
    apply le_trans _ hmoment
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgood i hi).1 (hgood i hi).2 2) (hw i hi)
  rw [div_le_iff₀ hB]
  exact hsq.trans ((f03WeightedSupportBound sample hit w good hhit hw hvanish).trans
    (mul_le_mul_of_nonneg_left hsubset (Finset.sum_nonneg (fun i hi => hw i (hhit hi)))))

/-- Integrality converts the codimension estimate to the floor used in
the exact arithmetic certificate. The geometric assertion that these
atoms give independent conormal directions is an explicit premise. -/
public theorem f03EnvelopeFloor (hit : Finset ι) (D dimension : Nat)
    (hD : 0 < D) (hcodim : dimension + hit.card ≤ D)
    (rho beta delta : ℝ)
    (hprob : (max 0 (rho - beta)) ^ 2 / (rho ^ 2 + (1 - delta) * rho * (1 - rho)) ≤
      (hit.card : ℝ) / (D : ℝ)) :
    dimension ≤ ⌊(D : ℝ) * (1 - (max 0 (rho - beta)) ^ 2 /
      (rho ^ 2 + (1 - delta) * rho * (1 - rho)))⌋₊ := by
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hcodim' : (dimension : ℝ) + hit.card ≤ D := by exact_mod_cast hcodim
  have hp := (le_div_iff₀ hd).mp hprob
  apply Nat.le_floor
  linarith

/-- Full numerical implication in F01 (2) and F03 (transport version).
The geometry and channel contraction are premises, rather than hidden
inside the numerical probability calculation. -/
public theorem f03EnvelopeFromUniformChannel (sample hit : Finset ι) (f good : ι → ℝ)
    (D dimension : Nat) (rho beta delta : ℝ)
    (hD : 0 < D) (hcard : sample.card = D) (hhit : hit ⊆ sample)
    (hcodim : dimension + hit.card ≤ D)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hd1 : delta ≤ 1)
    (hgood : ∀ i ∈ sample, 0 ≤ good i ∧ good i ≤ f i)
    (hvanish : ∀ i ∈ sample, i ∉ hit → good i = 0)
    (hmean : ∑ i ∈ sample, (1 / (D : ℝ)) * f i = rho)
    (hremoved : ∑ i ∈ sample, (1 / (D : ℝ)) * (f i - good i) ≤ beta)
    (hvar : ∑ i ∈ sample, (1 / (D : ℝ)) * (f i - rho) ^ 2 ≤
      (1 - delta) * rho * (1 - rho)) :
    dimension ≤ ⌊(D : ℝ) * (1 - (max 0 (rho - beta)) ^ 2 /
      (rho ^ 2 + (1 - delta) * rho * (1 - rho)))⌋₊ := by
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  let B := rho ^ 2 + (1 - delta) * rho * (1 - rho)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (pow_pos hrho 2)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hd1) hrho.le) (sub_nonneg.mpr hrho1))
  have uniform (s : Finset ι) : (∑ _i ∈ s, (1 / (D : ℝ))) = (s.card : ℝ) / D := by
    simp [div_eq_mul_inv, nsmul_eq_mul]
  have hnorm : (∑ _i ∈ sample, (1 / (D : ℝ))) = 1 := by
    rw [uniform, hcard, div_self hd.ne']
  have hp := f03SupportProbability sample hit (fun _ => 1 / (D : ℝ)) f good rho beta B
    hB hhit (fun _ _ => div_nonneg zero_le_one hd.le) hgood hvanish hmean hremoved
    (f03SecondMomentBound sample _ _ rho delta hnorm hmean hvar)
  rw [uniform] at hp
  exact f03EnvelopeFloor hit D dimension hD hcodim rho beta delta hp

/-- SEC-182: the second-moment estimate covers at least the input density
once it reaches the asserted threshold. No transport or incidence
hypothesis is hidden in this scalar implication. -/
public theorem f03HybridMomentAtThreshold (rho nu C L : ℝ)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hthreshold : 2 * nu * C / (1 - L) ≤ rho) :
    rho ≤ (max 0 (rho - nu * C * (1 - rho))) ^ 2 /
      (rho ^ 2 + L * rho * (1 - rho)) := by
  have hgap : 0 < 1 - L := sub_pos.mpr hL1
  have hrest : 0 ≤ 1 - rho := sub_nonneg.mpr hrho1
  let z := (1 - L) * (1 - rho)
  have hz1 : z ≤ 1 := by
    change (1 - L) * (1 - rho) ≤ 1
    calc
      _ ≤ (1 - L) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hgap.le
      _ ≤ 1 := by linarith
  have hremoved : 2 * nu * C * (1 - rho) ≤ rho * z := by
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hgap).mp hthreshold) hrest).trans
      (by dsimp [z]; ring_nf; exact le_rfl)
  have hlower : 0 ≤ rho * (1 - z / 2) :=
    mul_nonneg hrho.le (by linarith)
  have hclip : rho * (1 - z / 2) ≤ max 0 (rho - nu * C * (1 - rho)) :=
    (show rho * (1 - z / 2) ≤ rho - nu * C * (1 - rho) by linarith).trans
      (le_max_right _ _)
  have hquad : 1 - z ≤ (1 - z / 2) ^ 2 := by nlinarith [sq_nonneg z]
  have hden : 0 < rho ^ 2 + L * rho * (1 - rho) :=
    add_pos_of_pos_of_nonneg (pow_pos hrho _) (mul_nonneg (mul_nonneg hL0 hrho.le) hrest)
  rw [le_div_iff₀ hden]
  calc
    _ = rho ^ 2 * (1 - z) := by dsimp [z]; ring
    _ ≤ rho ^ 2 * (1 - z / 2) ^ 2 := mul_le_mul_of_nonneg_left hquad (sq_nonneg rho)
    _ = (rho * (1 - z / 2)) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ hlower hclip _

/-- SEC-182 rank split. The geometric passage to a stratum carrying a
full fiber, including the two resulting dimension inequalities, is a
premise. The conclusions here are the algebraic rank estimates for
the resulting stratum, not those geometric assertions. -/
public theorem f03HybridExactRankBoundFromFullFiber (H M etaP etaD r Dw : ℝ)
    (hM : 0 < M) (hMH : M < H) (hr0 : 0 ≤ r) (hrM : r ≤ M)
    (hcoverage : etaD + etaP / (1 - M / H) ≤ 1) (hambient : Dw ≤ H - 1)
    (hdirect : etaD ≤ (M - r) / M → Dw ≤ H * r / M - 1)
    (hfull : r < M → (M - r) / M < etaD →
      ∃ s Q : ℝ, Q ≤ M - 1 ∧ (etaP ≤ (H - s) / H → Q ≤ M * s / H - 1) ∧
        M - r - 1 ≤ Q ∧ Dw + (M - r - 1) ≤ Q + (H - s - 1)) :
    Dw ≤ H * r / M - 1 := by
  have hH := hM.trans hMH
  rcases lt_or_eq_of_le hrM with hr | rfl
  · let theta := (M - r) / M
    by_cases hd : etaD ≤ theta
    · exact hdirect hd
    have hsmall : theta < etaD := lt_of_not_ge hd
    have hmtheta : M * theta = M - r := by
      rw [mul_comm, show theta = (M - r) / M by rfl, div_mul_cancel₀ _ hM.ne']
    have htheta1 : 0 ≤ 1 - theta := sub_nonneg.mpr
      ((div_le_iff₀ hM).mpr (by linarith))
    let gap := 1 - M / H
    have hgap : 0 < gap := sub_pos.mpr ((div_lt_iff₀ hH).mpr (by simpa using hMH))
    have hgap1 : gap ≤ 1 := by
      change 1 - M / H ≤ 1
      linarith [div_nonneg hM.le hH.le]
    have hp : etaP ≤ gap * (1 - theta) := by
      have hbase : etaP / gap ≤ 1 - etaD := by
        change etaP / (1 - M / H) ≤ 1 - etaD
        linarith
      have hmul := (div_le_iff₀ hgap).mp hbase
      calc
        etaP ≤ (1 - etaD) * gap := hmul
        _ ≤ (1 - theta) * gap := mul_le_mul_of_nonneg_right (by linarith) hgap.le
        _ = _ := mul_comm _ _
    have hp' : etaP ≤ 1 - theta := hp.trans
      ((mul_le_mul_of_nonneg_right hgap1 htheta1).trans (by rw [one_mul]))
    have hHgap : H * gap = H - M := by
      change H * (1 - M / H) = H - M
      rw [mul_sub, mul_one, mul_comm H (M / H), div_mul_cancel₀ _ hH.ne']
    obtain ⟨s, Q, hQamb, hQdirect, hwitness, hdim⟩ := hfull hr hsmall
    have hs : H * theta ≤ s := by
      by_contra! hshort
      have hshort' : s / H < theta :=
        (div_lt_iff₀ hH).mpr (by rwa [mul_comm])
      have htrans : (H - s) / H = 1 - s / H := by
        rw [sub_div, div_self hH.ne']
      have hq := hQdirect (hp'.trans (by rw [htrans]; linarith))
      have hstrict : M * s / H < M - r := by
        rw [mul_div_assoc, ← hmtheta]
        exact mul_lt_mul_of_pos_left hshort' hM
      linarith
    have hpair : Q + (H - s - 1) ≤ H - (H - M) * theta - 2 := by
      by_cases hpass : etaP ≤ (H - s) / H
      · have hqs := hQdirect hpass
        have hgs : (H - M) * theta ≤ gap * s := by
          calc
            _ = gap * (H * theta) := by rw [← mul_assoc, mul_comm gap H, hHgap]
            _ ≤ _ := mul_le_mul_of_nonneg_left hs hgap.le
        have hform : gap * s = s - M * s / H := by dsimp [gap]; ring
        rw [hform] at hgs
        linarith
      · have hlower : H - s < H * etaP := by
          have h := (div_lt_iff₀ hH).mp (lt_of_not_ge hpass)
          simpa [mul_comm] using h
        have hup : H * etaP ≤ (H - M) * (1 - theta) := by
          have h := mul_le_mul_of_nonneg_left hp hH.le
          rwa [← mul_assoc, hHgap] at h
        linarith
    have hfinish : H * theta + H * r / M = H := by
      change H * ((M - r) / M) + H * r / M = H
      rw [← mul_div_assoc, ← add_div, ← mul_add, sub_add_cancel, mul_comm H M,
        mul_div_cancel_left₀ _ hM.ne']
    linarith
  · rw [mul_div_cancel_right₀ _ hM.ne']
    exact hambient

end PublicationFormalization.H1053
