module

public import LeanPool.C126.C126RawShapeTransport

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# Actual rank-zero and rank-one shape endpoints

C126 CORE DRE7; literal scientific parent C126-review-007 (CORE DRE6).
UNCOMPILED candidate proof source. The actual Shape definition is unchanged.
These are shape cardinalities; tableau cardinalities are separate accepted facts.
-/

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The actual empty bounded shape. -/
def emptyShape : Shape 0 :=
  ⟨∅, by
    constructor
    · simp
    · intro x hx
      exact False.elim (Finset.notMem_empty x hx)⟩

/-- Cardinality zero forces the empty shape. -/
theorem shape_zero_eq (lam : Shape 0) : lam = emptyShape := by
  apply Subtype.ext
  exact Finset.card_eq_zero.mp lam.property.1

theorem shape_zero_subsingleton : Subsingleton (Shape 0) := by
  refine ⟨fun lam mu => ?_⟩
  exact (shape_zero_eq lam).trans (shape_zero_eq mu).symm

theorem shape_zero_nonempty : Nonempty (Shape 0) := ⟨emptyShape⟩

theorem shape_zero_card : Fintype.card (Shape 0) = 1 := by
  letI : Subsingleton (Shape 0) := shape_zero_subsingleton
  letI : Unique (Shape 0) :=
    { default := emptyShape
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Fintype.card_unique

/-- The entire one-by-one grid is the one-cell shape. -/
def oneCellShape : Shape 1 :=
  ⟨Finset.univ, by
    constructor
    · simp
    · intro x hx y hyrow hycol
      exact Finset.mem_univ y⟩

/-- A cardinal-one subset of the actual one-cell grid is the full grid. -/
theorem shape_one_eq (lam : Shape 1) : lam = oneCellShape := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simpa using lam.property.1.ge

theorem shape_one_subsingleton : Subsingleton (Shape 1) := by
  refine ⟨fun lam mu => ?_⟩
  exact (shape_one_eq lam).trans (shape_one_eq mu).symm

theorem shape_one_nonempty : Nonempty (Shape 1) := ⟨oneCellShape⟩

theorem shape_one_card : Fintype.card (Shape 1) = 1 := by
  letI : Subsingleton (Shape 1) := shape_one_subsingleton
  letI : Unique (Shape 1) :=
    { default := oneCellShape
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Fintype.card_unique

theorem rawShape_zero (lam : Shape 0) : rawShape lam = ∅ := by
  apply Finset.card_eq_zero.mp
  exact rawShape_card lam

theorem covers_zero_one (lam : Shape 0) (mu : Shape 1) : Covers lam mu := by
  change rawShape lam ⊆ rawShape mu
  rw [rawShape_zero lam]
  exact Finset.empty_subset _

end C126YoungOrthogonal

-- UNEXECUTED requests for the owning pinned verifier.
