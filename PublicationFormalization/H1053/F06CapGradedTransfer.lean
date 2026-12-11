module

public import PublicationFormalization.H1053.F06LefschetzRanks
public import PublicationFormalization.H1053.F02GradedTransfer

open scoped BigOperators Matrix DirectSum

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

public abbrev F06CapQuotient (K : Type*) [Field K] (cap : F06Exponent n) :=
  MvPolynomial (Fin n) K ⧸ f06CapIdeal (R := K) cap

public noncomputable def f06CapLayer (K : Type*) [Field K] (cap : F06Exponent n) (d : Nat) :
    Submodule K (F06CapQuotient K cap) :=
  LinearMap.range ((Ideal.Quotient.mkₐ K (f06CapIdeal cap)).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin n) K d).subtype)

public theorem f06CapLayer_mem (cap : F06Exponent n) (d : Nat) (x : F06CapQuotient K cap) :
    x ∈ f06CapLayer K cap d ↔ ∃ p : MvPolynomial (Fin n) K,
      p.IsHomogeneous d ∧ Ideal.Quotient.mk (f06CapIdeal cap) p = x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val, p.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

public theorem f06CapLayer_mul (K : Type*) [Field K] (cap : F06Exponent n) :
    F02GradedMultiplication (f06CapLayer K cap) := by
  unfold F02GradedMultiplication
  intro i j x hx y hy
  obtain ⟨p, hp, rfl⟩ := (f06CapLayer_mem cap i x).mp hx
  obtain ⟨q, hq, rfl⟩ := (f06CapLayer_mem cap j y).mp hy
  exact (f06CapLayer_mem cap (i + j) _).mpr ⟨p * q, hp.mul hq, map_mul _ _ _⟩

public theorem f06CapLayer_one (K : Type*) [Field K] (cap : F06Exponent n) :
    (1 : F06CapQuotient K cap) ∈ f06CapLayer K cap 0 := by
  apply (f06CapLayer_mem cap 0 1).mpr
  refine ⟨1, ?_, map_one _⟩
  exact MvPolynomial.isHomogeneous_one (Fin n) K

@[expose] public noncomputable def f06CapLefschetzElement (K : Type*) [Field K]
    (cap : F06Exponent n) : f06CapLayer K cap 1 :=
  ⟨Ideal.Quotient.mk (f06CapIdeal cap) (f06LefschetzForm n),
    (f06CapLayer_mem cap 1 _).mpr ⟨_, f06LefschetzForm_homogeneous, rfl⟩⟩

/-- A homogeneous polynomial and its retained representative have
the same class in the actual power quotient. -/
public theorem f06CapLayer_representative (cap : F06Exponent n) (d : Nat)
    (P : MvPolynomial (Fin n) K) (hP : P.IsHomogeneous d) :
    Ideal.Quotient.mk (f06CapIdeal cap) (f06LayerRepresentative cap d (f06LayerProjection cap d P)) =
      Ideal.Quotient.mk (f06CapIdeal cap) P := by
  apply Ideal.Quotient.eq.mpr
  apply (f06MemCapIdealIff cap _).mpr
  intro e he
  rw [MvPolynomial.coeff_sub]
  by_cases hd : f06Weight e = d
  · let j : F06LayerIndex cap d := ⟨e, (f06MemSupport cap e d).mpr ⟨he, hd⟩⟩
    change (f06LayerRepresentative cap d (f06LayerProjection cap d P)).coeff j.val - P.coeff j.val = 0
    rw [f06LayerRepresentative_coeff, f06LayerProjection_apply, sub_self]
  · have hn : e.degree ≠ d := by rwa [Finsupp.degree_eq_sum]
    rw [hP.coeff_eq_zero hn, (f06LayerRepresentative_homogeneous cap d _).coeff_eq_zero hn, sub_self]

/-- Bijection from precisely the retained monomial coefficients to the
homogeneous component inside the actual quotient ring. -/
public noncomputable def f06CapLayerEquiv (K : Type*) [Field K] (cap : F06Exponent n) (d : Nat) :
    (F06LayerIndex cap d → K) ≃ₗ[K] f06CapLayer K cap d := by
  let F := ((Ideal.Quotient.mkₐ K (f06CapIdeal cap)).toLinearMap.comp
    (f06LayerRepresentative cap d)).codRestrict (f06CapLayer K cap d) fun v =>
      (f06CapLayer_mem cap d _).mpr ⟨_, f06LayerRepresentative_homogeneous cap d v, rfl⟩
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    have hq : Ideal.Quotient.mk (f06CapIdeal cap) (f06LayerRepresentative cap d x) =
        Ideal.Quotient.mk (f06CapIdeal cap) (f06LayerRepresentative cap d y) := congrArg Subtype.val h
    have hmem := Ideal.Quotient.eq.mp hq
    funext e
    have he := (f06MemCapIdealIff cap _).mp hmem e.val ((f06MemSupport cap e.val d).mp e.property).1
    rwa [MvPolynomial.coeff_sub, f06LayerRepresentative_coeff, f06LayerRepresentative_coeff,
      sub_eq_zero] at he
  · intro x
    obtain ⟨P, hP, hx⟩ := (f06CapLayer_mem cap d x.val).mp x.property
    refine ⟨f06LayerProjection cap d P, Subtype.ext ?_⟩
    exact (f06CapLayer_representative cap d P hP).trans hx

public theorem f06CapLayerEquiv_apply (cap : F06Exponent n) (d : Nat) (v : F06LayerIndex cap d → K) :
    (f06CapLayerEquiv K cap d v).val = Ideal.Quotient.mk (f06CapIdeal cap) (f06LayerRepresentative cap d v) := by
  unfold f06CapLayerEquiv
  rfl

public theorem f06CapGradedMul_coordinates (cap : F06Exponent n) (i j : Nat) (hij : i ≤ j)
    (P : MvPolynomial (Fin n) K) (hp : P.IsHomogeneous (j - i))
    (v : F06LayerIndex cap i → K) :
    f02GradedMul (f06CapLayer K cap) (f06CapLayer_mul K cap) i j hij
      ⟨Ideal.Quotient.mk (f06CapIdeal cap) P, (f06CapLayer_mem cap (j - i) _).mpr ⟨P, hp, rfl⟩⟩
      (f06CapLayerEquiv K cap i v) =
    f06CapLayerEquiv K cap j ((f06LayerProductMatrix cap i j P).mulVec v) := by
  apply Subtype.ext
  rw [f02GradedMul_val, f06CapLayerEquiv_apply, f06CapLayerEquiv_apply]
  let Q := P * f06LayerRepresentative cap i v
  have hQ : Q.IsHomogeneous j := by
    have h := hp.mul (f06LayerRepresentative_homogeneous cap i v)
    rwa [Nat.sub_add_cancel hij] at h
  have hproj : (f06LayerProductMatrix cap i j P).mulVec v = f06LayerProjection cap j Q := by
    funext t
    rw [f06LayerProductMatrix_mulVec, f06LayerProjection_apply]
  change Ideal.Quotient.mk (f06CapIdeal cap) P *
    Ideal.Quotient.mk (f06CapIdeal cap) (f06LayerRepresentative cap i v) = _
  rw [hproj, ← map_mul]
  exact (f06CapLayer_representative cap j Q hQ).symm

/-- Composition in retained coordinates is multiplication in the
same quotient. The intermediate projection discards only terms already
zero modulo the powers, not potentially contributing coefficients. -/
public theorem f06LayerProductMatrix_comp (cap : F06Exponent n) (a u k : Nat)
    (P Q : MvPolynomial (Fin n) K) (hP : P.IsHomogeneous u) :
    f06LayerProductMatrix cap (a+u) (a+u+k) Q *
        f06LayerProductMatrix cap a (a+u) P =
      f06LayerProductMatrix cap a (a+u+k) (Q*P) := by
  classical
  apply Matrix.mulVec_injective
  funext v t
  rw [← Matrix.mulVec_mulVec, f06LayerProductMatrix_mulVec, f06LayerProductMatrix_mulVec]
  let V := f06LayerRepresentative cap a v
  let W := P * V
  let w := (f06LayerProductMatrix cap a (a+u) P).mulVec v
  have hw : w = f06LayerProjection cap (a+u) W := by
    funext e
    rw [f06LayerProjection_apply]
    exact f06LayerProductMatrix_mulVec cap a (a+u) P v e
  have hW : W.IsHomogeneous (a+u) := by
    simpa only [Nat.add_comm] using hP.mul (f06LayerRepresentative_homogeneous cap a v)
  let mk := Ideal.Quotient.mk (f06CapIdeal (R := K) cap)
  have hc : mk (Q * f06LayerRepresentative cap (a+u) w) = mk ((Q*P)*V) := by
    have hh : mk (f06LayerRepresentative cap (a+u) w) = mk W := by
      rw [hw]
      exact f06CapLayer_representative cap (a+u) W hW
    rw [map_mul, hh, ← map_mul]
    change mk (Q * (P * V)) = _
    rw [mul_assoc]
  have ht := (f06MemCapIdealIff cap _).mp (Ideal.Quotient.eq.mp hc) t.val
    ((f06MemSupport cap t.val _).mp t.property).1
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at ht
  exact ht

/-- The multiplication matrix depends only on the multiplier in the
actual quotient, even for a representative with extra discarded terms. -/
public theorem f06LayerProductMatrix_eq_of_quotient (cap : F06Exponent n) (a b : Nat)
    (P Q : MvPolynomial (Fin n) K)
    (h : Ideal.Quotient.mk (f06CapIdeal cap) P = Ideal.Quotient.mk (f06CapIdeal cap) Q) :
    f06LayerProductMatrix cap a b P = f06LayerProductMatrix cap a b Q := by
  ext t e
  let S := MvPolynomial.monomial e.val (1 : K)
  have he : Ideal.Quotient.mk (f06CapIdeal cap) (P*S) =
      Ideal.Quotient.mk (f06CapIdeal cap) (Q*S) := by rw [map_mul, map_mul, h]
  have ht := (f06MemCapIdealIff cap _).mp (Ideal.Quotient.eq.mp he) t.val
    ((f06MemSupport cap t.val b).mp t.property).1
  rwa [MvPolynomial.coeff_sub, sub_eq_zero] at ht

/-- F02's shift is the verified Lefschetz multiplication matrix after
conjugation by actual quotient-layer coordinates. -/
public theorem f06CapLefschetzShift_coordinates (cap : F06Exponent n) (i j : Nat) (hij : i ≤ j)
    (v : F06LayerIndex cap i → K) :
    f02Shift (f06CapLayer K cap) (f06CapLayer_mul K cap) (f06CapLayer_one K cap)
      (f06CapLefschetzElement K cap) i j hij (f06CapLayerEquiv K cap i v) =
    f06CapLayerEquiv K cap j ((f06LayerProductMatrix cap i j (f06LefschetzForm (K := K) n ^ (j - i))).mulVec v) := by
  let P := f06LefschetzForm (K := K) n ^ (j - i)
  have hp : P.IsHomogeneous (j - i) := by simpa only [one_mul, Nat.mul_one] using
    (f06LefschetzForm_homogeneous (K := K) (n := n)).pow (j - i)
  have h := congrArg Subtype.val (f06CapGradedMul_coordinates cap i j hij P hp v)
  rw [f02GradedMul_val, f06CapLayerEquiv_apply] at h
  apply Subtype.ext
  rw [f02Shift_val, f06CapLayerEquiv_apply]
  change Ideal.Quotient.mk (f06CapIdeal cap) (f06LefschetzForm n : MvPolynomial (Fin n) K) ^ (j - i) *
      Ideal.Quotient.mk (f06CapIdeal cap) (f06LayerRepresentative cap i v) =
    (f06CapLayerEquiv K cap j ((f06LayerProductMatrix cap i j P).mulVec v)).val
  rw [← map_pow]
  exact h

/-- The exact hypothesis consumed by both directions of F02 is now a
theorem in the manuscript's power quotient, including the zero targets
past the socle. -/
public theorem f06CapLefschetzWindow [CharZero K] (cap : F06Exponent n) :
    F02LefschetzWindow (f06CapLayer K cap) (f06CapLayer_mul K cap) (f06CapLayer_one K cap)
      (f06CapLefschetzElement K cap) (f06Weight cap) := by
  unfold F02LefschetzWindow
  intro i j hij
  let k := j - i
  have htarget : i + k = j := by dsimp [k]; omega
  let P := f06LefschetzForm (K := K) n ^ k
  let M (t : Nat) := f06LayerProductMatrix cap i t P
  let E := f06CapLayerEquiv K cap i
  let F := f06CapLayerEquiv K cap j
  let S := f02Shift (f06CapLayer K cap) (f06CapLayer_mul K cap) (f06CapLayer_one K cap)
    (f06CapLefschetzElement K cap) i j hij
  have hS (v) : S (E v) = F ((M j).mulVec v) := f06CapLefschetzShift_coordinates cap i j hij v
  change (i + j ≤ f06Weight cap → Function.Injective S) ∧
    (f06Weight cap ≤ i + j → Function.Surjective S)
  constructor
  · intro hi
    have hh : 2 * i + k ≤ f06Weight cap := by omega
    let W (t : Nat) := Function.Injective (M t).mulVec
    have hM : W j := (congrArg W htarget).mp (f06LefschetzMatrix_injective (K := K) cap i k hh)
    intro v w h
    obtain ⟨v, rfl⟩ := E.surjective v
    obtain ⟨w, rfl⟩ := E.surjective w
    rw [hS, hS] at h
    exact congrArg E (hM (F.injective h))
  · intro hj v
    by_cases ht : j ≤ f06Weight cap
    · have h2 : f06Weight cap ≤ 2 * i + k := by omega
      let W (t : Nat) := Function.Surjective (M t).mulVec
      have hM : W j := (congrArg W htarget).mp
        (f06LefschetzMatrix_surjective (K := K) cap i k h2 (htarget.symm ▸ ht))
      obtain ⟨w, rfl⟩ := F.surjective v
      obtain ⟨u, hu⟩ := hM w
      exact ⟨E u, (hS u).trans (congrArg F hu)⟩
    · have hv : F.symm v = 0 := by
        funext e
        have he := (f06MemSupport cap e.val j).mp e.property
        have hl : f06Weight e.val ≤ f06Weight cap := Finset.sum_le_sum fun i _ => he.1 i
        exact (ht (he.2 ▸ hl)).elim
      have h0 : v = 0 := F.symm.injective (hv.trans (map_zero F.symm).symm)
      exact ⟨0, (map_zero S).trans h0.symm⟩

public noncomputable abbrev F06CapArchiveAssembly (K : Type*) [Field K] (caps counts : List Nat) (u : Nat)
    (hbound : ∀ j, f02SourceDegree counts j ≤ caps.sum - u)
    (g : ∀ j : F02Blocks counts, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree counts j)) :=
  f02ArchivedAssembly (f06CapLayer K (exponentOfList caps.length caps))
    (f06CapLayer_mul K (exponentOfList caps.length caps)) (caps.sum - u) counts hbound g

/-- Use a verified F02 cover edge in the actual power quotient. The
original rank witness is still needed; strong Lefschetz is not a premise. -/
public theorem f06CapArchiveCover [CharZero K] (caps witness target : List Nat) (u H D C : Nat)
    (he : f02CheckEdge caps u H D C witness target true = true)
    (g : ∀ j : F02Blocks witness, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree witness j))
    (hs : Function.Surjective (F06CapArchiveAssembly K caps witness u
      (f02CheckEdge_degree_bounds caps u H D C witness target true he).1 g)) :
    ∃ t : ∀ j : F02Blocks target, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree target j),
      Function.Surjective (F06CapArchiveAssembly K caps target u
        (f02CheckEdge_degree_bounds caps u H D C witness target true he).2 t) := by
  let cap := exponentOfList caps.length caps
  have h := f06CapLefschetzWindow (K := K) cap
  rw [show f06Weight cap = caps.sum from f06Weight_capsList caps] at h
  exact f02ArchiveCover (f06CapLayer K cap) (f06CapLayer_mul K cap) (f06CapLayer_one K cap)
    (f06CapLefschetzElement K cap) caps u H D C witness target he h g hs

public theorem f06CapArchiveInjection [CharZero K] (caps witness target : List Nat) (u H D C : Nat)
    (he : f02CheckEdge caps u H D C witness target false = true)
    (g : ∀ j : F02Blocks witness, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree witness j))
    (hs : Function.Injective (F06CapArchiveAssembly K caps witness u
      (f02CheckEdge_degree_bounds caps u H D C witness target false he).1 g)) :
    ∃ t : ∀ j : F02Blocks target, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree target j),
      Function.Injective (F06CapArchiveAssembly K caps target u
        (f02CheckEdge_degree_bounds caps u H D C witness target false he).2 t) := by
  let cap := exponentOfList caps.length caps
  have h := f06CapLefschetzWindow (K := K) cap
  rw [show f06Weight cap = caps.sum from f06Weight_capsList caps] at h
  exact f02ArchiveInjection (f06CapLayer K cap) (f06CapLayer_mul K cap) (f06CapLayer_one K cap)
    (f06CapLefschetzElement K cap) caps u H D C witness target he h g hs

end PublicationFormalization.H1053
