module

public import PublicationFormalization.H1053.F02GradedTransfer
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- No homogeneous socle below the top degree. This uses the standard
grading convention that the positive-degree ideal is generated in degree one. -/
@[expose] public def H1053NoLowerSocle (A : Nat → Submodule K R) (s : Nat) : Prop :=
  ∀ i, i < s → ∀ x : A i, x.val ≠ 0 → ∃ y : A 1, x.val*y.val ≠ 0

private theorem nonzero_complement (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (one : (1 : R) ∈ A 0) (s : Nat) (step : H1053NoLowerSocle A s)
    (i j : Nat) (hij : i+j = s) (x : A i) (hx : x.val ≠ 0) :
    ∃ y : A j, x.val*y.val ≠ 0 := by
  induction j generalizing i with
  | zero => exact ⟨⟨1,one⟩, by rwa [mul_one]⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := step i (by omega) x hx
    let v : A (i+1) := ⟨x.val*z.val,hA i 1 _ x.property _ z.property⟩
    obtain ⟨t,ht⟩ := ih (i+1) (by omega) v hz
    have hm := hA 1 j _ z.property _ t.property
    rw [Nat.add_comm 1 j] at hm
    refine ⟨⟨z.val*t.val,hm⟩,?_⟩
    change (x.val*z.val)*t.val ≠ 0 at ht
    rwa [mul_assoc] at ht

private def topProduct (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    {s i j : Nat} (hij : i+j = s) (x : A i) (y : A j) : A s :=
  ⟨x.val*y.val,hij ▸ hA i j _ x.property _ y.property⟩

private def soclePair (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    {s i j : Nat} (top : A s ≃ₗ[K] K) (hij : i+j = s) : A i →ₗ[K] A j →ₗ[K] K := by
  apply LinearMap.mk₂ K (fun x y => top (topProduct A hA hij x y))
  · intro x x' y
    rw [← map_add]
    exact congrArg top (Subtype.ext (add_mul _ _ _))
  · intro c x y
    rw [← map_smul]
    exact congrArg top (Subtype.ext (smul_mul_assoc _ _ _))
  · intro x y y'
    rw [← map_add]
    exact congrArg top (Subtype.ext (mul_add _ _ _))
  · intro c x y
    rw [← map_smul]
    exact congrArg top (Subtype.ext (mul_smul_comm _ _ _))

private theorem soclePair_injective (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (one : (1 : R) ∈ A 0) {s i j : Nat} (top : A s ≃ₗ[K] K)
    (step : H1053NoLowerSocle A s) (hij : i+j = s) : Function.Injective (soclePair A hA top hij) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hne
  have hx' : x.val ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨y,hy⟩ := nonzero_complement A hA one s step i j hij x hx'
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  change top (topProduct A hA hij x y) = 0 at h
  have hzero := top.map_eq_zero_iff.mp h
  exact hy (congrArg Subtype.val hzero)

private theorem soclePair_perfect (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (one : (1 : R) ∈ A 0) {s i j : Nat} [FiniteDimensional K (A i)]
    (top : A s ≃ₗ[K] K) (step : H1053NoLowerSocle A s) (hij : i+j = s) :
    (soclePair A hA top hij).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective (soclePair_injective A hA one top step hij)
  have hji : j+i = s := by omega
  have he : (soclePair A hA top hij).flip = soclePair A hA top hji := by
    ext y x
    change top (topProduct A hA hij x y) = top (topProduct A hA hji y x)
    exact congrArg top (Subtype.ext (mul_comm _ _))
  rw [he]
  exact soclePair_injective A hA one top step hji

/-- A complementary late layer is the full dual of the low layer,
via multiplication followed by the chosen socle coordinate. This is
the isomorphism used to parametrize independent late forms. -/
public noncomputable def h1053GradedSocleDualEquiv (A : Nat → Submodule K R)
    (hA : F02GradedMultiplication A) (one : (1 : R) ∈ A 0)
    {s i j : Nat} [FiniteDimensional K (A i)] (top : A s ≃ₗ[K] K)
    (step : H1053NoLowerSocle A s) (hij : i+j = s) : A j ≃ₗ[K] Module.Dual K (A i) := by
  let p := soclePair A hA top hij
  let _ : p.IsPerfPair := soclePair_perfect A hA one top step hij
  exact p.flip.toPerfPair

public theorem h1053GradedSocleDualEquiv_apply (A : Nat → Submodule K R)
    (hA : F02GradedMultiplication A) (one : (1 : R) ∈ A 0)
    {s i j : Nat} [FiniteDimensional K (A i)] (top : A s ≃ₗ[K] K)
    (step : H1053NoLowerSocle A s) (hij : i+j = s) (y : A j) (x : A i) :
    h1053GradedSocleDualEquiv A hA one top step hij y x =
      top ⟨x.val*y.val, hij ▸ hA i j _ x.property _ y.property⟩ := by
  unfold h1053GradedSocleDualEquiv
  rfl

/-- The existing graded multiplication at the natural target degree. -/
@[expose] public def h1053GradedMultiply (A : Nat → Submodule K R) (hA : F02GradedMultiplication A)
    (i u : Nat) (w : A u) : A i →ₗ[K] A (i+u) :=
  f02GradedMul A hA i (i+u) (Nat.le_add_right i u)
    ⟨w.val, by rw [Nat.add_sub_cancel_left]; exact w.property⟩

@[simp] public theorem h1053GradedMultiply_val (A : Nat → Submodule K R)
    (hA : F02GradedMultiplication A) (i u : Nat) (w : A u) (x : A i) :
    (h1053GradedMultiply A hA i u w x).val = w.val*x.val := by
  rw [h1053GradedMultiply,f02GradedMul_val]

/-- Multiplication by the same homogeneous element in complementary
degrees has equal rank. Perfectness is derived from the socle conditions,
not assumed as a rank symmetry. -/
public theorem h1053GradedSocleRankSymmetry (A : Nat → Submodule K R)
    (hA : F02GradedMultiplication A) (one : (1 : R) ∈ A 0)
    (finite : ∀ d, FiniteDimensional K (A d)) (s : Nat)
    (topDim : Module.finrank K (A s) = 1) (step : H1053NoLowerSocle A s)
    (i j u : Nat) (hs : i+u+j = s) (w : A u) :
    Module.finrank K (h1053GradedMultiply A hA i u w).range =
      Module.finrank K (h1053GradedMultiply A hA j u w).range := by
  let _ : FiniteDimensional K (A s) := finite s
  let _ : FiniteDimensional K (A i) := finite i
  let _ : FiniteDimensional K (A (i+u)) := finite (i+u)
  let top : A s ≃ₗ[K] K := LinearEquiv.ofFinrankEq (A s) K (by rw [topDim,Module.finrank_self])
  have hp : i+(j+u) = s := by omega
  let p := soclePair A hA top hp
  let q := soclePair A hA top hs
  let f := h1053GradedMultiply A hA i u w
  let g := h1053GradedMultiply A hA j u w
  let _ : p.IsPerfPair := soclePair_perfect A hA one top step hp
  let _ : q.IsPerfPair := soclePair_perfect A hA one top step hs
  have adj : p.flip.comp g = f.dualMap.comp q.flip := by
    ext y x
    change top (topProduct A hA hp x (g y)) = top (topProduct A hA hs (f x) y)
    apply congrArg top
    apply Subtype.ext
    change x.val*(g y).val = (f x).val*y.val
    have hf : (f x).val = w.val*x.val := h1053GradedMultiply_val A hA i u w x
    have hg : (g y).val = w.val*y.val := h1053GradedMultiply_val A hA j u w y
    rw [hf,hg]
    ac_rfl
  change Module.finrank K f.range = Module.finrank K g.range
  calc
    _ = Module.finrank K f.dualMap.range := (LinearMap.finrank_range_dualMap_eq_finrank_range f).symm
    _ = Module.finrank K (f.dualMap.comp q.flip).range := by
      rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (LinearMap.IsPerfPair.bijective_right q).surjective)]
    _ = Module.finrank K (p.flip.comp g).range := by rw [adj]
    _ = _ := by
      rw [LinearMap.range_comp]
      exact p.flip.toPerfPair.finrank_map_eq g.range

#print axioms h1053GradedSocleRankSymmetry
#print axioms h1053GradedSocleDualEquiv_apply

end PublicationFormalization.H1053
