module

public import LeanPool.C126.C126YoungOrthogonalDefinitions

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# Concrete row-major tableaux

Uncompiled source for C126 CORE DRE6, parent C126-review-006 (DRE5).
The original Shape, Cell, IsTableau, and Tableau definitions are imported
unchanged. The construction uses the literal cardinality lam.property.1.
Its only enumeration step is Finset.orderIsoOfFin on a finite set of
natural-number row-major codes. No positivity restriction on n is used.
-/

noncomputable section
namespace C126YoungOrthogonal

/-- The row-major code of a cell in the bounded n by n grid. -/
def rowMajorCode {n : ℕ} (x : Fin n × Fin n) : ℕ :=
  x.1.val * n + x.2.val

/-- Every cell in an earlier row has a smaller row-major code. -/
theorem rowMajorCode_lt_of_row_lt {n : ℕ} (x y : Fin n × Fin n)
    (hrow : x.1 < y.1) : rowMajorCode x < rowMajorCode y := by
  have hrow' : x.1.val + 1 ≤ y.1.val := Nat.succ_le_of_lt hrow
  calc
    rowMajorCode x = x.1.val * n + x.2.val := rfl
    _ < x.1.val * n + n := Nat.add_lt_add_left x.2.isLt _
    _ = (x.1.val + 1) * n := by ring
    _ ≤ y.1.val * n := Nat.mul_le_mul_right n hrow'
    _ ≤ y.1.val * n + y.2.val := by omega
    _ = rowMajorCode y := rfl

/-- The code has exactly row-major lexicographic order. -/
theorem rowMajorCode_lt_iff {n : ℕ} (x y : Fin n × Fin n) :
    rowMajorCode x < rowMajorCode y ↔
      x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  constructor
  · intro h
    rcases lt_trichotomy x.1 y.1 with hrow | hrow | hrow
    · exact Or.inl hrow
    · refine Or.inr ⟨hrow, ?_⟩
      change x.1.val * n + x.2.val < y.1.val * n + y.2.val at h
      rw [congrArg Fin.val hrow] at h
      change x.2.val < y.2.val
      omega
    · exact False.elim (lt_asymm h (rowMajorCode_lt_of_row_lt y x hrow))
  · rintro (hrow | ⟨hrow, hcol⟩)
    · exact rowMajorCode_lt_of_row_lt x y hrow
    · change x.1.val * n + x.2.val < y.1.val * n + y.2.val
      rw [congrArg Fin.val hrow]
      exact Nat.add_lt_add_left hcol _

/-- A row-major code determines its cell uniquely, including for n = 0. -/
theorem rowMajorCode_injective {n : ℕ} :
    Function.Injective (@rowMajorCode n) := by
  intro x y h
  rcases lt_trichotomy x.1 y.1 with hrow | hrow | hrow
  · exact False.elim ((ne_of_lt (rowMajorCode_lt_of_row_lt x y hrow)) h)
  · refine Prod.ext hrow ?_
    apply Fin.ext
    change x.1.val * n + x.2.val = y.1.val * n + y.2.val at h
    rw [congrArg Fin.val hrow] at h
    exact Nat.add_left_cancel h
  · exact False.elim ((ne_of_lt (rowMajorCode_lt_of_row_lt y x hrow)) h.symm)

/-- Componentwise comparison implies comparison of row-major codes. -/
theorem rowMajorCode_mono {n : ℕ} {x y : Fin n × Fin n}
    (hrow : x.1 ≤ y.1) (hcol : x.2 ≤ y.2) :
    rowMajorCode x ≤ rowMajorCode y := by
  change x.1.val * n + x.2.val ≤ y.1.val * n + y.2.val
  exact Nat.add_le_add (Nat.mul_le_mul_right n hrow) hcol

/-- Precisely the row-major codes of cells belonging to the given shape. -/
def rowMajorCodes {n : ℕ} (lam : Shape n) : Finset ℕ :=
  lam.val.image rowMajorCode

/-- The enumeration has exactly n entries, by the actual shape cardinality. -/
theorem rowMajorCodes_card {n : ℕ} (lam : Shape n) :
    (rowMajorCodes lam).card = n := by
  unfold rowMajorCodes
  exact (Finset.card_image_of_injective lam.val rowMajorCode_injective).trans lam.property.1

/-- The restricted code map lands in its actual finite image. -/
def rowMajorCellCode {n : ℕ} (lam : Shape n) (x : Cell lam) :
    ↥(rowMajorCodes lam) :=
  ⟨rowMajorCode x.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩

/-- Restricting an injective code map to a shape is a bijection onto its image. -/
theorem rowMajorCellCode_bijective {n : ℕ} (lam : Shape n) :
    Function.Bijective (rowMajorCellCode lam) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply rowMajorCode_injective
    exact congrArg Subtype.val h
  · intro v
    have hv : v.val ∈ lam.val.image rowMajorCode := v.property
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
    refine ⟨⟨x, hx⟩, ?_⟩
    exact Subtype.ext hxv

/-- Recover the unique cell from its row-major code. -/
def rowMajorCellCodeEquiv {n : ℕ} (lam : Shape n) :
    Cell lam ≃ ↥(rowMajorCodes lam) :=
  Equiv.ofBijective (rowMajorCellCode lam) (rowMajorCellCode_bijective lam)

/-- The increasing enumeration of all shape-cell codes, with the exact n bound. -/
def rowMajorCodeOrderIso {n : ℕ} (lam : Shape n) :
    Fin n ≃o ↥(rowMajorCodes lam) :=
  (rowMajorCodes lam).orderIsoOfFin (rowMajorCodes_card lam)

/-- Enumerate actual shape cells by row, then by column. -/
def rowMajorEquiv {n : ℕ} (lam : Shape n) : Fin n ≃ Cell lam :=
  (rowMajorCodeOrderIso lam).toEquiv.trans (rowMajorCellCodeEquiv lam).symm

/-- The label assigned to a cell by the increasing code enumeration. -/
def rowMajorRank {n : ℕ} (lam : Shape n) (x : Cell lam) : Fin n :=
  (rowMajorCodeOrderIso lam).symm (rowMajorCellCodeEquiv lam x)

/-- The rank is the literal zero-based index in the sorted list of codes. -/
theorem rowMajorRank_val {n : ℕ} (lam : Shape n) (x : Cell lam) :
    (rowMajorRank lam x).val =
      ((rowMajorCodes lam).sort (· ≤ ·)).idxOf (rowMajorCode x.val) :=
  (rowMajorCodes lam).orderIsoOfFin_symm_apply
    (rowMajorCodes_card lam) (rowMajorCellCodeEquiv lam x)

@[simp]
theorem rowMajorEquiv_symm_apply {n : ℕ} (lam : Shape n) (x : Cell lam) :
    (rowMajorEquiv lam).symm x = rowMajorRank lam x := rfl

/-- Rank and enumeration are inverse on every actual cell. -/
@[simp]
theorem rowMajorEquiv_apply_rank {n : ℕ} (lam : Shape n) (x : Cell lam) :
    rowMajorEquiv lam (rowMajorRank lam x) = x :=
  (rowMajorEquiv lam).apply_symm_apply x

/-- Rank and enumeration are inverse on every label. -/
@[simp]
theorem rowMajorRank_apply_equiv {n : ℕ} (lam : Shape n) (k : Fin n) :
    rowMajorRank lam (rowMajorEquiv lam k) = k :=
  (rowMajorEquiv lam).symm_apply_apply k

/-- Comparison of ranks is exactly comparison of the underlying codes. -/
theorem rowMajorRank_le_iff {n : ℕ} (lam : Shape n) (x y : Cell lam) :
    rowMajorRank lam x ≤ rowMajorRank lam y ↔
      rowMajorCode x.val ≤ rowMajorCode y.val := by
  change (rowMajorCodeOrderIso lam).symm (rowMajorCellCodeEquiv lam x) ≤
      (rowMajorCodeOrderIso lam).symm (rowMajorCellCodeEquiv lam y) ↔
    rowMajorCellCodeEquiv lam x ≤ rowMajorCellCodeEquiv lam y
  exact (rowMajorCodeOrderIso lam).symm.le_iff_le

/-- The labels have exactly the advertised row-major lexicographic order. -/
theorem rowMajorRank_lt_iff {n : ℕ} (lam : Shape n) (x y : Cell lam) :
    rowMajorRank lam x < rowMajorRank lam y ↔
      x.val.1 < y.val.1 ∨ (x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) := by
  calc
    rowMajorRank lam x < rowMajorRank lam y ↔
        rowMajorCode x.val < rowMajorCode y.val :=
      (rowMajorCodeOrderIso lam).symm.lt_iff_lt
    _ ↔ x.val.1 < y.val.1 ∨ (x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) :=
      rowMajorCode_lt_iff x.val y.val

/-- This is the actual product-order monotonicity required by IsTableau. -/
theorem rowMajorRank_mono {n : ℕ} (lam : Shape n) (x y : Cell lam)
    (hrow : x.val.1 ≤ y.val.1) (hcol : x.val.2 ≤ y.val.2) :
    rowMajorRank lam x ≤ rowMajorRank lam y :=
  (rowMajorRank_le_iff lam x y).2 (rowMajorCode_mono hrow hcol)

/-- The concrete enumeration satisfies the unchanged tableau predicate. -/
theorem rowMajorEquiv_isTableau {n : ℕ} (lam : Shape n) :
    IsTableau lam (rowMajorEquiv lam) := by
  intro x y hrow hcol
  change rowMajorRank lam x ≤ rowMajorRank lam y
  exact rowMajorRank_mono lam x y hrow hcol

/-- A concrete row-major tableau for every actual shape. -/
def rowMajorTableau {n : ℕ} (lam : Shape n) : Tableau lam :=
  ⟨rowMajorEquiv lam, rowMajorEquiv_isTableau lam⟩

/-- Source YOUNG_P3_COMPLETE_PROOF §1 and completeness §1: every shape has a tableau. -/
theorem tableau_nonempty {n : ℕ} (lam : Shape n) : Nonempty (Tableau lam) :=
  ⟨rowMajorTableau lam⟩

/-- The source normalization dimension is positive, uniformly including n = 0 and n = 1. -/
theorem tableau_card_pos {n : ℕ} (lam : Shape n) :
    0 < Fintype.card (Tableau lam) :=
  Fintype.card_pos_iff.mpr (tableau_nonempty lam)

end C126YoungOrthogonal

-- UNEXECUTED: acceptance commands for the parent's established Lean environment.
-- These commands have not been run in this delivery environment.
