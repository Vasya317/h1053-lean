module

public import PublicationFormalization.H1053.F06Cokernel
public import PublicationFormalization.H1053.F06IdealLayer

namespace PublicationFormalization.H1053

variable (K : Type*) [Field K]

/-- The index of a single archived form, not of a column. Each form has
one column per permitted multiplier of its block degree. -/
public abbrev F06ArchiveForm (counts : List Nat) := Σ a : Fin counts.length, Fin counts[a.val]

@[expose] public noncomputable def f06ArchiveGenerator (caps counts : List Nat) (u seed : Nat)
    (j : F06ArchiveForm counts) : MvPolynomial (Fin caps.length) K :=
  MvPolynomial.map (Int.castRingHom K) <|
    f06SeededForm (exponentOfList caps.length caps) (caps.sum - u - j.1.val) seed j.1.val j.2.val

public theorem f06ArchiveGenerator_homogeneous (caps counts : List Nat) (u seed : Nat)
    (j : F06ArchiveForm counts) :
    (f06ArchiveGenerator K caps counts u seed j).IsHomogeneous (caps.sum - u - j.1.val) := by
  classical
  rw [f06ArchiveGenerator, f06SeededForm_eq_sum, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  rw [MvPolynomial.map_monomial]
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  exact ((f06MemSupport _ _ _).mp he).2

private noncomputable def rowOrder (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum) :
    F06ArchiveRowIndex caps u ≃ F06LayerIndex (exponentOfList caps.length caps) (caps.sum - u) :=
  Equiv.ofBijective (f06TargetPosition caps u hu) (f06TargetPosition_bijective caps u hu)

private noncomputable def coordinatesInRowOrder (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum) :
    (F06LayerIndex (exponentOfList caps.length caps) (caps.sum - u) → K) ≃ₗ[K]
      (F06ArchiveRowIndex caps u → K) :=
  LinearEquiv.piCongrLeft' K (fun _ => K) (rowOrder caps u hu).symm

private theorem archiveColumn_eq (caps counts : List Nat) (u seed : Nat) (hu : u ≤ caps.sum)
    (j : F06ArchiveColIndex caps counts) (g : F06ArchiveForm counts)
    (hdeg : g.1.val = (columnAt caps counts j).1)
    (hnum : g.2.val = (columnAt caps counts j).2.1) :
    ((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).col j =
      coordinatesInRowOrder K caps u hu (f06LayerProjection (exponentOfList caps.length caps)
        (caps.sum - u) (MvPolynomial.monomial (exponentOfList caps.length (columnAt caps counts j).2.2)
          1 * f06ArchiveGenerator K caps counts u seed g)) := by
  funext i
  change (Int.castRingHom K) (f06ArchiveIntegralMatrix caps counts u seed i j) =
    f06LayerProjection _ _ _ (f06TargetPosition caps u hu i)
  rw [f06LayerProjection_apply, f06TargetPosition_val, f06ArchiveIntegralMatrix_entry,
    ← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one, mul_comm]
  simp [f06ArchiveGenerator, hdeg, hnum]

private theorem archiveRelations_eq (caps counts : List Nat) (u seed : Nat)
    (hu : u ≤ caps.sum) (hdegrees : counts.length ≤ caps.sum - u + 1) :
    (f06LayerRelations (exponentOfList caps.length caps) (caps.sum - u)
      (f06ArchiveGenerator K caps counts u seed) (fun j => caps.sum - u - j.1.val)).map
        (coordinatesInRowOrder K caps u hu).toLinearMap =
      f06ArchiveCoordinateRelations K caps counts u seed := by
  classical
  rw [f06LayerRelations, f06ArchiveCoordinateRelations, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨w, ⟨g, e, he, rfl⟩, rfl⟩
    have hle : g.1.val ≤ caps.sum - u := by
      have hb := g.1.isLt
      omega
    have hd := Nat.sub_sub_self hle
    rw [hd] at he
    obtain ⟨j, hjd, hjn, hje⟩ := f06ColumnAt_exists caps counts g.1.val g.1.isLt g.2.val g.2.isLt e he
    exact ⟨j, (archiveColumn_eq K caps counts u seed hu j g hjd.symm hjn.symm).trans (by
      rw [hje]
      rfl)⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨hd, hn, _, _⟩ := f06ColumnAt_coordinates caps counts j
    let g : F06ArchiveForm counts := ⟨⟨(columnAt caps counts j).1, hd⟩,
      ⟨(columnAt caps counts j).2.1, hn⟩⟩
    let e := exponentOfList caps.length (columnAt caps counts j).2.2
    have hle : (columnAt caps counts j).1 ≤ caps.sum - u := by omega
    refine ⟨_, ⟨g, e, ?_, rfl⟩, (archiveColumn_eq K caps counts u seed hu j g rfl rfl).symm⟩
    change e ∈ f06Support _ (caps.sum - u - (caps.sum - u - (columnAt caps counts j).1))
    rw [Nat.sub_sub_self hle]
    exact f06ColumnAt_mem_support caps counts j

/-- Exact transfer from the ideal degree component of the seeded quotient
to the archive's coordinate quotient; the column space is not assumed. -/
public noncomputable def f06ArchiveDegreeEquiv (caps counts : List Nat) (u seed : Nat)
    (hu : u ≤ caps.sum) (hdegrees : counts.length ≤ caps.sum - u + 1) :
    ((MvPolynomial.homogeneousSubmodule (Fin caps.length) K (caps.sum - u) : Submodule K _) ⧸
      f06IdealDegreeRelations (exponentOfList caps.length caps) (caps.sum - u)
        (f06ArchiveGenerator K caps counts u seed)) ≃ₗ[K]
      ((F06ArchiveRowIndex caps u → K) ⧸ f06ArchiveCoordinateRelations K caps counts u seed) :=
  (f06IdealDegreeEquiv _ _ _ _ (f06ArchiveGenerator_homogeneous K caps counts u seed)).trans
    (Submodule.Quotient.equiv _ _ (coordinatesInRowOrder K caps u hu)
      (archiveRelations_eq K caps counts u seed hu hdegrees))

public abbrev F06ArchiveHilbertLayer (caps counts : List Nat) (u seed : Nat) :=
  (MvPolynomial.homogeneousSubmodule (Fin caps.length) K (caps.sum - u) : Submodule K _) ⧸
    f06IdealDegreeRelations (exponentOfList caps.length caps) (caps.sum - u)
      (f06ArchiveGenerator K caps counts u seed)

/-- The exact Hilbert-function value of this seeded degree follows from a
checked rank. This does not replace the selection of all generic witnesses. -/
public theorem f06ArchiveHilbertValue (caps counts : List Nat) (u seed rank : Nat)
    (hu : u ≤ caps.sum) (hdegrees : counts.length ≤ caps.sum - u + 1)
    (hr : ((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).rank = rank) :
    Module.finrank K (F06ArchiveHilbertLayer K caps counts u seed) = (f06Targets caps u).length - rank :=
  (f06ArchiveDegreeEquiv K caps counts u seed hu hdegrees).finrank_eq.trans
    (f06ArchiveCoordinateCokernelDimension K caps counts u seed rank hr)

end PublicationFormalization.H1053
