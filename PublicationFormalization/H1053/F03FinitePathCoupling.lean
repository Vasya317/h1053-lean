module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix
open Matrix

/-- Adjacent starting points admit a joint realization of their two
transition laws. Samples are equal or adjacent, and the mass of unequal
samples is bounded by the squared-contraction target. -/
public def F03LocalCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (edge : ι → ι → Prop) (Q : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ a b, edge a b → ∃ J : ι → ι → ℝ,
    (∀ i j, 0 ≤ J i j) ∧
    (∀ i, (∑ j, J i j) = Q a i) ∧
    (∀ j, (∑ i, J i j) = Q b j) ∧
    (∀ i j, J i j ≠ 0 → i = j ∨ edge i j) ∧
    (∑ i, ∑ j, if i=j then 0 else J i j) ≤ c

/-- Path coupling controls any nonconstant real eigenvector. Connectivity
is used only to ensure that a nonconstant vector changes on an edge.
The estimate does not assume that the coupling is reversible. -/
public theorem f03PathCoupling_eigen_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (edge : ι → ι → Prop) (Q : Matrix ι ι ℝ) (c θ : ℝ) (f : ι → ℝ)
    (hconn : ∀ x y, Relation.ReflTransGen edge x y)
    (hjoint : F03LocalCoupling edge Q c)
    (heig : Q *ᵥ f = θ • f) (hneq : ∃ x y, f x ≠ f y) : |θ| ≤ c := by
  classical
  have ha : ∃ x y, edge x y ∧ f x ≠ f y := by
    by_contra! h
    have hs (a b : ι) (p : Relation.ReflTransGen edge a b) : f a = f b := by
      induction p with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (h _ _ hstep)
    obtain ⟨a,b,hab⟩ := hneq
    exact hab (hs a b (hconn a b))
  let S : Finset (ι × ι) := Finset.univ.filter (fun x => edge x.1 x.2)
  let dist (x : ι × ι) := |f x.1-f x.2|
  let V := S.image dist
  have hV : V.Nonempty := by
    obtain ⟨a,b,he,_⟩ := ha
    exact ⟨dist (a,b),Finset.mem_image.mpr ⟨(a,b),by simp [S,he],rfl⟩⟩
  let D := V.max' hV
  have hmax (a b : ι) (hab : edge a b) : |f a - f b| ≤ D := by
    have hm : dist (a,b) ∈ V := Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩,rfl⟩
    exact Finset.le_max' V (dist (a,b)) hm
  have hD : 0 < D := by
    obtain ⟨a,b,hab,hn⟩ := ha
    exact (abs_pos.mpr (sub_ne_zero.mpr hn)).trans_le (hmax a b hab)
  obtain ⟨⟨a,b⟩,hmem,hEq⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
  have hab : edge a b := (Finset.mem_filter.mp hmem).2
  obtain ⟨J,hJ,hleft,hright,hsupp,hcap⟩ := hjoint a b hab
  have hrow (x : ι) : (∑ i, Q x i * f i) = θ * f x := congrFun heig x
  have hdiff : (∑ i, ∑ j, J i j * (f i - f j)) = θ * (f a-f b) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    have hA : (∑ i, ∑ j, J i j * f i) = θ * f a := by
      simp only [← Finset.sum_mul,hleft,hrow]
    have hB : (∑ i, ∑ j, J i j * f j) = θ * f b := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hright,hrow]
    rw [hA,hB]
  have hterm (i j : ι) : |J i j*(f i-f j)| ≤ (if i=j then 0 else J i j)*D := by
    by_cases h : i=j
    · subst j
      simp
    by_cases hzero : J i j = 0
    · simp [h,hzero]
    rw [ite_eq_right h,abs_mul,abs_of_nonneg (hJ i j)]
    exact mul_le_mul_of_nonneg_left (hmax i j ((hsupp i j hzero).resolve_left h)) (hJ i j)
  have habs : |∑ i, ∑ j, J i j * (f i-f j)| ≤ c*D := by
    calc
      _ ≤ ∑ i, |∑ j, J i j*(f i-f j)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i, ∑ j, |J i j*(f i-f j)| :=
        Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs ..)
      _ ≤ ∑ i, ∑ j, (if i=j then 0 else J i j)*D :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = (∑ i, ∑ j, if i=j then 0 else J i j)*D := by
        simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcap hD.le
  rw [hdiff,abs_mul,show |f a-f b| = D from hEq] at habs
  exact le_of_mul_le_mul_right habs hD

/-- If the two-step averaging matrix is symmetric, the local coupling
bound controls its entire quadratic form on the centered subspace.
The constant eigenvectors make no contribution. -/
public theorem f03PathCoupling_centeredRayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (edge : ι → ι → Prop) (Q : Matrix ι ι ℝ) (c : ℝ)
    (hQ : Q.IsHermitian) (hconn : ∀ x y, Relation.ReflTransGen edge x y)
    (hjoint : F03LocalCoupling edge Q c) (f : ι → ℝ) (hf : ∑ i, f i = 0) :
    f ⬝ᵥ (Q *ᵥ f) ≤ c * (f ⬝ᵥ f) := by
  let U : Matrix ι ι ℝ := hQ.eigenvectorUnitary
  let z := Uᵀ *ᵥ f
  let ev := hQ.eigenvalues
  have hpartial (x : ι → ℝ) : f ⬝ᵥ (U *ᵥ x) = z ⬝ᵥ x := by
    change _ = (Uᵀ *ᵥ f) ⬝ᵥ x
    rw [dotProduct_comm (Uᵀ *ᵥ f) x]
    exact (dotProduct_transpose_mulVec U x f).symm
  have horth : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
    change U * star U = 1 at h
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hnorm : f ⬝ᵥ f = z ⬝ᵥ z := by
    rw [← hpartial]
    change _ = f ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ f))
    rw [mulVec_mulVec,horth,one_mulVec]
  have hdecomp : Q = U * diagonal ev * Uᵀ := by
    have h := hQ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    change Q = U * diagonal ev * star U at h
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hform : f ⬝ᵥ (Q *ᵥ f) = ∑ i, ev i*(z i)^2 := by
    conv_lhs => rw [hdecomp,← mulVec_mulVec,← mulVec_mulVec,hpartial,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal]
    ring
  rw [hform,hnorm,dotProduct,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let v : ι → ℝ := ⇑(hQ.eigenvectorBasis i)
  by_cases he : ∃ a b, v a ≠ v b
  · have heval := f03PathCoupling_eigen_bound edge Q c (ev i) v hconn hjoint
      (hQ.mulVec_eigenvectorBasis i) he
    simpa only [pow_two] using mul_le_mul_of_nonneg_right ((le_abs_self _).trans heval) (sq_nonneg (z i))
  · push Not at he
    have hz : z i = 0 := by
      change (∑ j, U j i*f j) = 0
      have hu (j : ι) : U j i = v i := he j i
      simp only [hu,← Finset.mul_sum,hf,mul_zero]
    simp [hz]

/-- Build the two-step local coupling from a simultaneous permutation of
the first and intermediate layers. When the intermediate sample is
unchanged, the two reverse samples are chosen equal. Otherwise they are
permuted together. This is the coupling used on a transposition edge. -/
public theorem f03TwoStepEquivariantCoupling {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (edge : ι → ι → Prop) (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ)
    (a : ι) (s : ι ≃ ι) (t : κ ≃ κ) (c : ℝ)
    (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ y x, 0 ≤ B y x)
    (hBsum : ∀ y, (∑ x, B y x) = 1)
    (hAe : ∀ x y, A (s x) (t y) = A x y)
    (hBe : ∀ y x, B (t y) (s x) = B y x)
    (hEdge : ∀ x, x = s x ∨ edge x (s x))
    (hMove : (∑ y, if t y = y then 0 else A a y) ≤ c) :
    ∃ J : ι → ι → ℝ,
      (∀ i j, 0 ≤ J i j) ∧
      (∀ i, (∑ j, J i j) = (A*B) a i) ∧
      (∀ j, (∑ i, J i j) = (A*B) (s a) j) ∧
      (∀ i j, J i j ≠ 0 → i = j ∨ edge i j) ∧
      (∑ i, ∑ j, if i=j then 0 else J i j) ≤ c := by
  let e (y : κ) : ι ≃ ι := if t y = y then Equiv.refl ι else s
  let J (i j : ι) := ∑ y, if j=e y i then A a y*B y i else 0
  have hleftSum (y : κ) (i : ι) : (∑ j, if j=e y i then A a y*B y i else 0) = A a y*B y i := by
    simp
  have hrightSum (y : κ) (j : ι) : (∑ i, if j=e y i then A a y*B y i else 0) =
      A a y * B (t y) j := by
    rw [Finset.sum_eq_single ((e y).symm j)]
    · rw [ite_eq_left ((e y).apply_symm_apply j).symm]
      congr 1
      by_cases hy : t y = y
      · simp [e,hy]
      · have h := (hBe y (s.symm j)).symm
        simpa only [e,ite_eq_right hy,Equiv.apply_symm_apply] using h
    · intro i _ hi
      rw [ite_eq_right]
      intro h
      exact hi ((e y).injective (h.symm.trans ((e y).apply_symm_apply j).symm))
    · simp
  refine ⟨J,?_,?_,?_,?_,?_⟩
  · intro i j
    exact Finset.sum_nonneg (fun y _ => by split; exact mul_nonneg (hA a y) (hB y i); exact le_rfl)
  · intro i
    unfold J
    rw [Finset.sum_comm]
    simp only [hleftSum,Matrix.mul_apply]
  · intro j
    unfold J
    rw [Finset.sum_comm]
    simp only [hrightSum,Matrix.mul_apply]
    calc
      _ = ∑ y, A (s a) (t y)*B (t y) j := by simp only [hAe]
      _ = _ := t.sum_comp (fun y => A (s a) y * B y j)
  · intro i j hn
    by_contra! h
    apply hn
    apply Finset.sum_eq_zero
    intro y _
    apply ite_eq_right
    intro hji
    by_cases hy : t y = y
    · exact h.1 (by simpa [e,hy] using hji.symm)
    · have hs : j = s i := by simpa only [e,ite_eq_right hy] using hji
      rcases hEdge i with heq | hd
      · exact h.1 (heq.trans hs.symm)
      · exact h.2 (hs ▸ hd)
  · have hexp (i j : ι) : (if i=j then 0 else J i j) =
        ∑ y, if i≠j ∧ j=e y i then A a y*B y i else 0 := by
      by_cases h : i=j <;> simp [J,h]
    simp only [hexp]
    calc
      _ = ∑ y, ∑ i, ∑ j, if i≠j ∧ j=e y i then A a y*B y i else 0 := by
        calc
          _ = ∑ i, ∑ y, ∑ j, if i≠j ∧ j=e y i then A a y*B y i else 0 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      _ ≤ ∑ y, if t y = y then 0 else A a y := by
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : t y = y
        · have hz (i j : ι) : (if i≠j ∧ j=e y i then A a y*B y i else 0) = 0 := by
            apply ite_eq_right
            rintro ⟨hne,heq⟩
            apply hne
            simpa [e,hy] using heq.symm
          simp only [hz,Finset.sum_const_zero,ite_eq_left hy,le_refl]
        · rw [ite_eq_right hy]
          calc
            _ ≤ ∑ i, ∑ j, if j=e y i then A a y*B y i else 0 := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              by_cases hj : j=e y i
              · rw [ite_eq_left hj]
                by_cases hij : i=j
                · rw [ite_eq_right (fun h => h.1 hij)]
                  exact mul_nonneg (hA a y) (hB y i)
                · rw [ite_eq_left ⟨hij,hj⟩]
              · rw [ite_eq_right hj,ite_eq_right (fun h => hj h.2)]
            _ = _ := by simp only [hleftSum,← Finset.mul_sum,hBsum,mul_one]
      _ ≤ _ := hMove

/-- Words obtained by permuting the coordinates of one fixed word. -/
public abbrev F03WordOrbit {α ℓ : Type*} (seed : α → ℓ) :=
  {w : α → ℓ // ∃ s : Equiv.Perm α, w = seed ∘ s}

/-- Precomposition with a coordinate permutation preserves the orbit. -/
@[expose] public def f03OrbitPermute {α ℓ : Type*} (seed : α → ℓ)
    (s : Equiv.Perm α) : F03WordOrbit seed ≃ F03WordOrbit seed where
  toFun x := ⟨x.val ∘ s, by
    obtain ⟨p,hp⟩ := x.property
    exact ⟨s.trans p,congrArg (fun g => g ∘ s) hp⟩⟩
  invFun x := ⟨x.val ∘ s.symm, by
    obtain ⟨p,hp⟩ := x.property
    exact ⟨s.symm.trans p,congrArg (fun g => g ∘ s.symm) hp⟩⟩
  left_inv x := Subtype.ext (by funext i; simp)
  right_inv x := Subtype.ext (by funext i; simp)

@[simp] public theorem f03OrbitPermute_apply {α ℓ : Type*} (seed : α → ℓ)
    (s : Equiv.Perm α) (x : F03WordOrbit seed) (i : α) :
    (f03OrbitPermute seed s x).val i = x.val (s i) := rfl

public def f03OrbitEdge {α ℓ : Type*} [DecidableEq α] (seed : α → ℓ)
    (x y : F03WordOrbit seed) : Prop :=
  x ≠ y ∧ ∃ i j, y = f03OrbitPermute seed (Equiv.swap i j) x

public theorem f03OrbitPermute_transitive {α ℓ : Type*}
    (seed : α → ℓ) (x y : F03WordOrbit seed) :
    ∃ p : Equiv.Perm α, f03OrbitPermute seed p x = y := by
  obtain ⟨s,hs⟩ := x.property
  obtain ⟨t,ht⟩ := y.property
  refine ⟨t.trans s.symm,Subtype.ext ?_⟩
  funext k
  simp [hs,ht]

/-- Transposition adjacency connects the whole orbit. Trivial swaps
are dropped rather than required to satisfy a nontrivial edge bound. -/
public theorem f03OrbitEdge_connected {α ℓ : Type*} [Finite α] [DecidableEq α]
    (seed : α → ℓ) (x y : F03WordOrbit seed) :
    Relation.ReflTransGen (f03OrbitEdge seed) x y := by
  have hpath (s : Equiv.Perm α) :
      Relation.ReflTransGen (f03OrbitEdge seed) x (f03OrbitPermute seed s x) := by
    induction s using Equiv.Perm.swap_induction_on' with
    | one =>
      have h : f03OrbitPermute seed (1 : Equiv.Perm α) x = x := Subtype.ext (by funext k; simp)
      rw [h]
    | mul_swap p i j _ ih =>
      let z := f03OrbitPermute seed p x
      have heq : f03OrbitPermute seed (p * Equiv.swap i j) x =
          f03OrbitPermute seed (Equiv.swap i j) z := Subtype.ext (by funext k; rfl)
      rw [heq]
      by_cases hg : z = f03OrbitPermute seed (Equiv.swap i j) z
      · rw [← hg]
        exact ih
      · exact ih.tail ⟨hg,i,j,rfl⟩
  obtain ⟨p,rfl⟩ := f03OrbitPermute_transitive seed x y
  exact hpath p

/-- On a pair of word orbits, it suffices to bound the probability that
the intermediate word moves under each nontrivial transposition. -/
public theorem f03OrbitGram_centered {α ℓ m : Type*} [Finite α] [DecidableEq α]
    (x₀ : α → ℓ) (y₀ : α → m)
    [Fintype (F03WordOrbit x₀)] [Fintype (F03WordOrbit y₀)]
    [DecidableEq (F03WordOrbit x₀)] [DecidableEq (F03WordOrbit y₀)]
    (A : Matrix (F03WordOrbit x₀) (F03WordOrbit y₀) ℝ)
    (B : Matrix (F03WordOrbit y₀) (F03WordOrbit x₀) ℝ) (c : ℝ)
    (hQ : (A*B).IsHermitian)
    (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ y x, 0 ≤ B y x)
    (hBsum : ∀ y, (∑ x, B y x) = 1)
    (hAe : ∀ s x y, A (f03OrbitPermute x₀ s x) (f03OrbitPermute y₀ s y) = A x y)
    (hBe : ∀ s y x, B (f03OrbitPermute y₀ s y) (f03OrbitPermute x₀ s x) = B y x)
    (hmove : ∀ a i j, a ≠ f03OrbitPermute x₀ (Equiv.swap i j) a →
      (∑ y, if f03OrbitPermute y₀ (Equiv.swap i j) y = y then 0 else A a y) ≤ c)
    (f : F03WordOrbit x₀ → ℝ) (hf : (∑ i, f i) = 0) :
    f ⬝ᵥ ((A*B) *ᵥ f) ≤ c*(f ⬝ᵥ f) := by
  apply f03PathCoupling_centeredRayleigh (f03OrbitEdge x₀) (A*B) c hQ
    (f03OrbitEdge_connected x₀) _ f hf
  rintro a b ⟨hne,i,j,rfl⟩
  apply f03TwoStepEquivariantCoupling (f03OrbitEdge x₀) A B a
    (f03OrbitPermute x₀ (Equiv.swap i j)) (f03OrbitPermute y₀ (Equiv.swap i j)) c
    hA hB hBsum (hAe _) (hBe _) _ (hmove a i j hne)
  intro x
  by_cases he : x = f03OrbitPermute x₀ (Equiv.swap i j) x
  · exact Or.inl he
  · exact Or.inr ⟨he,i,j,rfl⟩

/-- The orbit coupling controls uniform-incidence energy, with both
degrees made explicit. This is the squared operator norm bound before
dividing by the sizes of the two orbits. -/
public theorem f03OrbitBiregularEnergy {α ℓ m : Type*} [Finite α] [DecidableEq α]
    (x₀ : α → ℓ) (y₀ : α → m)
    [Fintype (F03WordOrbit x₀)] [Fintype (F03WordOrbit y₀)]
    [DecidableEq (F03WordOrbit x₀)] [DecidableEq (F03WordOrbit y₀)]
    (R : Matrix (F03WordOrbit x₀) (F03WordOrbit y₀) ℝ) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hR : ∀ x y, 0 ≤ R x y) (hcol : ∀ y, (∑ x, R x y) = b)
    (hRperm : ∀ s x y, R (f03OrbitPermute x₀ s x) (f03OrbitPermute y₀ s y) = R x y)
    (hmove : ∀ u i j, u ≠ f03OrbitPermute x₀ (Equiv.swap i j) u →
      (∑ y, if f03OrbitPermute y₀ (Equiv.swap i j) y = y then 0 else R u y / a) ≤ c)
    (f : F03WordOrbit x₀ → ℝ) (hf : (∑ i, f i) = 0) :
    (∑ y, (∑ x, R x y * f x)^2) ≤ c * (a*b) * (∑ x, (f x)^2) := by
  let A : Matrix (F03WordOrbit x₀) (F03WordOrbit y₀) ℝ := fun x y => R x y / a
  let B : Matrix (F03WordOrbit y₀) (F03WordOrbit x₀) ℝ := fun y x => R x y / b
  have hEq : A*B = (1/(a*b)) • (R*Rᵀ) := by
    ext i k
    simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul,Finset.mul_sum,A,B]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hHerm : (A*B).IsHermitian := by
    rw [hEq,Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply,Matrix.smul_apply,Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_comm (R _ k) (R _ k)]
  have hBsum (y : F03WordOrbit y₀) : (∑ x, B y x) = 1 := by
    simp only [B,div_eq_mul_inv,← Finset.sum_mul,hcol,mul_inv_cancel₀ hb.ne']
  have h := f03OrbitGram_centered x₀ y₀ A B c hHerm
    (fun x y => div_nonneg (hR x y) ha.le) (fun y x => div_nonneg (hR x y) hb.le) hBsum
    (fun s x y => by simp only [A,hRperm]) (fun s y x => by simp only [B,hRperm])
    hmove f hf
  have hform : f ⬝ᵥ ((A*B) *ᵥ f) = (∑ y, (∑ x, R x y*f x)^2)/(a*b) := by
    rw [hEq,smul_mulVec,dotProduct_smul,← mulVec_mulVec]
    rw [← dotProduct_transpose_mulVec R]
    simp only [dotProduct,mulVec,Matrix.transpose_apply,pow_two]
    ring
  rw [hform] at h
  have h' := (div_le_iff₀ (mul_pos ha hb)).mp h
  simpa only [dotProduct,pow_two,mul_assoc,mul_comm (a*b)] using h'

-- A false strict contraction cannot be certified for the two-point
-- identity chain: its nonconstant mode has eigenvalue one.
example : ¬ F03LocalCoupling (fun i j : Fin 2 => i ≠ j) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  intro h
  let f (i : Fin 2) : ℝ := if i=0 then 1 else 0
  have hconn (a b : Fin 2) : Relation.ReflTransGen (fun i j : Fin 2 => i ≠ j) a b := by
    by_cases he : a=b
    · subst b
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single he
  have hne : ∃ a b, f a ≠ f b := ⟨0,1,by norm_num [f]⟩
  have hh := f03PathCoupling_eigen_bound (fun i j : Fin 2 => i ≠ j)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 f hconn h (by simp) hne
  norm_num at hh

#print axioms f03PathCoupling_eigen_bound
#print axioms f03PathCoupling_centeredRayleigh
#print axioms f03TwoStepEquivariantCoupling
#print axioms f03OrbitEdge_connected
#print axioms f03OrbitBiregularEnergy

end PublicationFormalization.H1053
