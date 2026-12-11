module

public import PublicationFormalization.H1053.F03MomentEnvelope
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Max

namespace PublicationFormalization.H1053

open scoped BigOperators

variable {K E I μ : Type*} [Field K] [AddCommGroup E] [Module K E] [LinearOrder μ]

/-- Distinct nonzero leading coordinates imply independence, even if the
coordinate map is not assumed surjective or injective. -/
public theorem f03IndependentLeading (coord : E →ₗ[K] (μ → K)) (pivot : I → μ)
    (w : I → E) (hinj : Function.Injective pivot)
    (hnz : ∀ i, coord (w i) (pivot i) ≠ 0)
    (habove : ∀ i m, pivot i < m → coord (w i) m = 0) : LinearIndependent K w := by
  classical
  rw [linearIndependent_iff']
  intro s a ha j hj
  by_contra hj0
  obtain ⟨i, hi, hiMax⟩ := Finset.exists_max_image (s.filter fun k => a k ≠ 0) pivot
    (show (s.filter fun k => a k ≠ 0).Nonempty from ⟨j, Finset.mem_filter.mpr ⟨hj, hj0⟩⟩)
  obtain ⟨his, hi0⟩ := Finset.mem_filter.mp hi
  let c : E →ₗ[K] K := (LinearMap.proj (pivot i)).comp coord
  have hzero : (∑ k ∈ s, a k * coord (w k) (pivot i)) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply,
      LinearMap.proj_apply, map_zero, c] using congrArg c ha
  have hsingle : (∑ k ∈ s, a k * coord (w k) (pivot i)) = a i * coord (w i) (pivot i) := by
    apply Finset.sum_eq_single i
    · intro k hk hki
      by_cases hk0 : a k = 0
      · simp [hk0]
      · have hklt : pivot k < pivot i :=
          lt_of_le_of_ne (hiMax k (Finset.mem_filter.mpr ⟨hk, hk0⟩)) (fun h => hki (hinj h))
        rw [habove k _ hklt, mul_zero]
    · exact fun hn => (hn his).elim
  exact (mul_ne_zero hi0 (hnz i)) (hsingle.symm.trans hzero)

/-- A good pivot is counted only once. Its selected witness must actually
lie in the annihilator of the tangent subspace. -/
public theorem f03ConormalCard [FiniteDimensional K E] (T : Subspace K E)
    (coord : Module.Dual K E →ₗ[K] (μ → K)) (hit : Finset μ)
    (hw : ∀ m ∈ hit, ∃ z : T.dualAnnihilator,
      coord z m ≠ 0 ∧ ∀ n, m < n → coord z n = 0) :
    Module.finrank K T + hit.card ≤ Module.finrank K E := by
  classical
  choose z h using hw
  let v : hit → T.dualAnnihilator := fun m => z m m.property
  have hv : LinearIndependent K v := f03IndependentLeading (coord.comp T.dualAnnihilator.subtype)
    Subtype.val v Subtype.val_injective (fun m => (h m m.property).1)
    (fun m n hn => (h m m.property).2 n hn)
  have hc : hit.card ≤ Module.finrank K T.dualAnnihilator := by
    simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank
  rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq T]
  exact Nat.add_le_add_left hc _

/-- Transport-to-dimension implication with the codimension inequality
supplied by actual distinct conormal witnesses, not as a cardinal axiom. -/
public theorem f03ConormalTransportEnvelope [FiniteDimensional K E] (T : Subspace K E)
    (coord : Module.Dual K E →ₗ[K] (μ → K)) (sample hit : Finset μ)
    (f good : μ → ℝ) (rho beta delta : ℝ)
    (hD : 0 < Module.finrank K E) (hcard : sample.card = Module.finrank K E)
    (hhit : hit ⊆ sample)
    (hw : ∀ m ∈ hit, ∃ z : T.dualAnnihilator,
      coord z m ≠ 0 ∧ ∀ n, m < n → coord z n = 0)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hd1 : delta ≤ 1)
    (hgood : ∀ i ∈ sample, 0 ≤ good i ∧ good i ≤ f i)
    (hvanish : ∀ i ∈ sample, i ∉ hit → good i = 0)
    (hmean : ∑ i ∈ sample, (1 / (Module.finrank K E : ℝ)) * f i = rho)
    (hremoved : ∑ i ∈ sample, (1 / (Module.finrank K E : ℝ)) * (f i - good i) ≤ beta)
    (hvar : ∑ i ∈ sample, (1 / (Module.finrank K E : ℝ)) * (f i - rho) ^ 2 ≤
      (1 - delta) * rho * (1 - rho)) :
    Module.finrank K T ≤ ⌊(Module.finrank K E : ℝ) * (1 - (max 0 (rho - beta)) ^ 2 /
      (rho ^ 2 + (1 - delta) * rho * (1 - rho)))⌋₊ :=
  f03EnvelopeFromUniformChannel sample hit f good _ _ rho beta delta hD hcard hhit
    (f03ConormalCard T coord hit hw) hrho hrho1 hd1 hgood hvanish hmean hremoved hvar

end PublicationFormalization.H1053
