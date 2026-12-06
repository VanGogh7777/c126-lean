module

public import LeanPool.C126.C126YoungOrthogonalDefinitions

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# C126 CORE DRE7: actual bounded-shape / Nat-grid transport

Scientific parent C126-review-007 (CORE DRE6); counting ancestor DRE5 C1--C9.
UNCOMPILED source. All new proof bodies are supplied; no compiler or axiom
audit was run. The original Shape, Cell and Tableau definitions are unchanged.
-/

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Forget both bounds of an actual bounded cell. -/
def cellCoords {n : ℕ} (x : Fin n × Fin n) : ℕ × ℕ :=
  (x.1.val, x.2.val)

theorem cellCoords_injective {n : ℕ} :
    Function.Injective (@cellCoords n) := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    exact congrArg Prod.fst h
  · apply Fin.ext
    exact congrArg Prod.snd h

/-- The literal raw shape requested by the source. -/
def rawShape {n : ℕ} (lam : Shape n) : Finset (ℕ × ℕ) :=
  lam.val.image (fun x => (x.1.val, x.2.val))

def RawDownClosed (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃x y : ℕ × ℕ⦄, x ∈ s → y ≤ x → y ∈ s

def Covers {n : ℕ} (lam : Shape n) (mu : Shape (n + 1)) : Prop :=
  rawShape lam ⊆ rawShape mu

theorem cellCoords_mem_rawShape_iff {n : ℕ} (lam : Shape n)
    (x : Fin n × Fin n) : cellCoords x ∈ rawShape lam ↔ x ∈ lam.val := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
    have he : y = x := cellCoords_injective hyx
    simpa only [he] using hy
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem rawShape_card {n : ℕ} (lam : Shape n) :
    (rawShape lam).card = n := by
  exact (Finset.card_image_of_injective lam.val cellCoords_injective).trans
    lam.property.1

theorem rawShape_downClosed {n : ℕ} (lam : Shape n) :
    RawDownClosed (rawShape lam) := by
  intro x y hx hyx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  let b : Fin n × Fin n :=
    (⟨y.1, lt_of_le_of_lt hyx.1 a.1.isLt⟩,
     ⟨y.2, lt_of_le_of_lt hyx.2 a.2.isLt⟩)
  have hb : b ∈ lam.val := lam.property.2 a ha b hyx.1 hyx.2
  exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

theorem rawShape_injective (n : ℕ) :
    Function.Injective (@rawShape n) := by
  intro lam mu h
  apply Subtype.ext
  apply Finset.ext
  intro x
  rw [← cellCoords_mem_rawShape_iff lam x,
    ← cellCoords_mem_rawShape_iff mu x, h]

/-- A present cell forces its entire first-column and first-row prefixes.
The two explicit injections give the retained-coordinate bounds. -/
theorem cell_bound_of_mem {n : ℕ} (s : Finset (ℕ × ℕ))
    (hcard : s.card = n) (hdown : RawDownClosed s)
    (x : ℕ × ℕ) (hx : x ∈ s) : x.1 < n ∧ x.2 < n := by
  classical
  let column : Fin (x.1 + 1) → ↥s := fun i =>
    ⟨(i.val, 0), hdown hx ⟨by have hi := i.isLt; omega, Nat.zero_le _⟩⟩
  have hcolumn : Function.Injective column := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : ↥s => z.val.1) h
  have hc : x.1 + 1 ≤ s.card := by
    simpa using Fintype.card_le_of_injective column hcolumn
  let row : Fin (x.2 + 1) → ↥s := fun i =>
    ⟨(0, i.val), hdown hx ⟨Nat.zero_le _, by have hi := i.isLt; omega⟩⟩
  have hrow : Function.Injective row := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : ↥s => z.val.2) h
  have hr : x.2 + 1 ≤ s.card := by
    simpa using Fintype.card_le_of_injective row hrow
  omega

/-- The bounded grid filter used to restore the original Shape type. -/
def boundedRawCells (n : ℕ) (s : Finset (ℕ × ℕ)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun x => cellCoords x ∈ s

theorem boundedRawCells_image (n : ℕ) (s : Finset (ℕ × ℕ))
    (hcard : s.card = n) (hdown : RawDownClosed s) :
    (boundedRawCells n s).image cellCoords = s := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ha).2
  · intro hx
    have hb := cell_bound_of_mem s hcard hdown x hx
    let a : Fin n × Fin n := (⟨x.1, hb.1⟩, ⟨x.2, hb.2⟩)
    refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

/-- Restore all coordinate bounds, rather than identifying different Fin grids. -/
def shapeOfRaw (n : ℕ) (s : Finset (ℕ × ℕ))
    (hcard : s.card = n) (hdown : RawDownClosed s) : Shape n := by
  classical
  refine ⟨boundedRawCells n s, ?_⟩
  constructor
  · have h := Finset.card_image_of_injective
      (boundedRawCells n s) cellCoords_injective
    rw [boundedRawCells_image n s hcard hdown] at h
    exact h.symm.trans hcard
  · intro x hx y hy1 hy2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact hdown (Finset.mem_filter.mp hx).2 ⟨hy1, hy2⟩

theorem shapeOfRaw_spec (n : ℕ) (s : Finset (ℕ × ℕ))
    (hcard : s.card = n) (hdown : RawDownClosed s) :
    rawShape (shapeOfRaw n s hcard hdown) = s := by
  change (boundedRawCells n s).image cellCoords = s
  exact boundedRawCells_image n s hcard hdown

theorem shapeOfRaw_rawShape {n : ℕ} (lam : Shape n) :
    shapeOfRaw n (rawShape lam) (rawShape_card lam)
      (rawShape_downClosed lam) = lam := by
  apply rawShape_injective n
  exact shapeOfRaw_spec n (rawShape lam) (rawShape_card lam)
    (rawShape_downClosed lam)

/-- Recover the actual bounded cell associated with a member of its raw image. -/
def cellOfRaw {n : ℕ} (lam : Shape n) (x : ℕ × ℕ)
    (hx : x ∈ rawShape lam) : Cell lam := by
  have hb := cell_bound_of_mem (rawShape lam) (rawShape_card lam)
    (rawShape_downClosed lam) x hx
  let a : Fin n × Fin n := (⟨x.1, hb.1⟩, ⟨x.2, hb.2⟩)
  refine ⟨a, ?_⟩
  exact (cellCoords_mem_rawShape_iff lam a).mp hx

@[simp]
theorem cellOfRaw_coords {n : ℕ} (lam : Shape n) (x : ℕ × ℕ)
    (hx : x ∈ rawShape lam) :
    cellCoords (cellOfRaw lam x hx).val = x := rfl

/-- An explicit equivalence of cell types; it changes bounds, never labels. -/
def cellRawEquiv {n : ℕ} (lam : Shape n) :
    Cell lam ≃ ↥(rawShape lam) where
  toFun x := ⟨cellCoords x.val, (cellCoords_mem_rawShape_iff lam x.val).mpr x.property⟩
  invFun x := cellOfRaw lam x.val x.property
  left_inv x := by
    apply Subtype.ext
    apply cellCoords_injective
    exact cellOfRaw_coords lam _ _
  right_inv x := by
    apply Subtype.ext
    exact cellOfRaw_coords lam _ _

-- UNEXECUTED requests for the owner's pinned normal verifier.

end C126YoungOrthogonal
