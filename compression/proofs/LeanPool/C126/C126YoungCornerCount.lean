module

public import LeanPool.C126.C126RawShapeTransport
public import Mathlib.Combinatorics.Young.YoungDiagram

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# Concrete Young corners and their actual bounded-shape covers

C126 CORE DRE7, literal scientific parent C126-review-007.
UNCOMPILED: no Lean compiler is available in this delivery environment.

The only YoungDiagram facts imported below concern row lengths and membership.
The corner characterizations, row-shift bijection, and conversion to the actual
Shape cover types are proved here. No differential-poset relation is assumed.
-/

noncomputable section
namespace C126YoungOrthogonal
attribute [local instance] Classical.propDecidable

/-- The unchanged actual shape, regarded as the pinned library's finite lower set. -/
def cornerDiagram {n : ℕ} (lam : Shape n) : YoungDiagram where
  cells := rawShape lam
  isLowerSet := by
    intro x y hyx hx
    exact rawShape_downClosed lam hx hyx

def cornerRowLen {n : ℕ} (lam : Shape n) (r : ℕ) : ℕ :=
  (cornerDiagram lam).rowLen r

theorem rawShape_mem_iff_rowLen {n : ℕ} (lam : Shape n) (r c : ℕ) :
    (r, c) ∈ rawShape lam ↔ c < cornerRowLen lam r := by
  exact YoungDiagram.mem_iff_lt_rowLen (μ := cornerDiagram lam)

theorem cornerRowLen_antitone {n : ℕ} (lam : Shape n) {r s : ℕ}
    (hrs : r ≤ s) : cornerRowLen lam s ≤ cornerRowLen lam r :=
  (cornerDiagram lam).rowLen_anti r s hrs

theorem cornerRowLen_zero_of_ge {n : ℕ} (lam : Shape n) {r : ℕ}
    (hr : n ≤ r) : cornerRowLen lam r = 0 := by
  by_contra h
  have hp : 0 < cornerRowLen lam r := Nat.pos_of_ne_zero h
  have hm : (r, 0) ∈ rawShape lam := (rawShape_mem_iff_rowLen lam r 0).2 hp
  have hb := (cell_bound_of_mem (rawShape lam) (rawShape_card lam)
    (rawShape_downClosed lam) (r, 0) hm).1
  omega

/-- Removing a maximal cell preserves the actual lower ideal. -/
def CornerRemovable {n : ℕ} (lam : Shape n) (x : ℕ × ℕ) : Prop :=
  x ∈ rawShape lam ∧ ∀ y ∈ rawShape lam, x ≤ y → y = x

/-- Insertion is legal precisely when every strict predecessor is already present. -/
def CornerAddable {n : ℕ} (lam : Shape n) (x : ℕ × ℕ) : Prop :=
  x ∉ rawShape lam ∧ ∀ y : ℕ × ℕ, y ≤ x → y ≠ x → y ∈ rawShape lam

theorem cornerRemovable_erase_downClosed {n : ℕ} {lam : Shape n}
    {x : ℕ × ℕ} (hx : CornerRemovable lam x) :
    RawDownClosed ((rawShape lam).erase x) := by
  intro a b ha hba
  obtain ⟨hax, ham⟩ := Finset.mem_erase.mp ha
  refine Finset.mem_erase.mpr ⟨?_, rawShape_downClosed lam ham hba⟩
  intro hbx
  have hxa : x ≤ a := hbx ▸ hba
  exact hax (hx.2 a ham hxa)

theorem cornerAddable_insert_downClosed {n : ℕ} {lam : Shape n}
    {x : ℕ × ℕ} (hx : CornerAddable lam x) :
    RawDownClosed (insert x (rawShape lam)) := by
  intro a b ha hba
  rcases Finset.mem_insert.mp ha with hax | ham
  · subst a
    by_cases hbx : b = x
    · exact Finset.mem_insert.mpr (Or.inl hbx)
    · exact Finset.mem_insert.mpr (Or.inr (hx.2 b hba hbx))
  · exact Finset.mem_insert.mpr (Or.inr (rawShape_downClosed lam ham hba))

/-- Immediate right/down neighbours give the full removable-corner criterion. -/
theorem cornerRemovable_iff_row {n : ℕ} (lam : Shape n) (x : ℕ × ℕ) :
    CornerRemovable lam x ↔
      x.2 + 1 = cornerRowLen lam x.1 ∧
      cornerRowLen lam (x.1 + 1) < cornerRowLen lam x.1 := by
  constructor
  · intro hx
    have hmem : x.2 < cornerRowLen lam x.1 :=
      (rawShape_mem_iff_rowLen lam x.1 x.2).1 hx.1
    have hright : ¬ x.2 + 1 < cornerRowLen lam x.1 := by
      intro h
      have hm := (rawShape_mem_iff_rowLen lam x.1 (x.2 + 1)).2 h
      have he := hx.2 (x.1, x.2 + 1) hm ⟨le_rfl, by omega⟩
      have := congrArg Prod.snd he
      omega
    have hlast : x.2 + 1 = cornerRowLen lam x.1 := by omega
    have hdown : ¬ x.2 < cornerRowLen lam (x.1 + 1) := by
      intro h
      have hm := (rawShape_mem_iff_rowLen lam (x.1 + 1) x.2).2 h
      have he := hx.2 (x.1 + 1, x.2) hm ⟨by omega, le_rfl⟩
      have := congrArg Prod.fst he
      omega
    exact ⟨hlast, by omega⟩
  · rintro ⟨hlast, hdrop⟩
    refine ⟨(rawShape_mem_iff_rowLen lam x.1 x.2).2 (by omega), ?_⟩
    intro y hym hxy
    have hylen := (rawShape_mem_iff_rowLen lam y.1 y.2).1 hym
    have hr : x.1 ≤ y.1 := hxy.1
    have hc : x.2 ≤ y.2 := hxy.2
    have hre : y.1 = x.1 := by
      by_contra hne
      have hs : x.1 + 1 ≤ y.1 := by omega
      have ha := cornerRowLen_antitone lam hs
      omega
    have hce : y.2 = x.2 := by
      rw [hre] at hylen
      omega
    exact Prod.ext hre hce

/-- Every strict predecessor is present iff the cell is at the right end of a
row and that end is below a longer preceding row, or is in the top row. -/
theorem cornerAddable_iff_row {n : ℕ} (lam : Shape n) (x : ℕ × ℕ) :
    CornerAddable lam x ↔
      x.2 = cornerRowLen lam x.1 ∧
      (x.1 = 0 ∨ cornerRowLen lam x.1 < cornerRowLen lam (x.1 - 1)) := by
  constructor
  · intro hx
    have hnmem : ¬ x.2 < cornerRowLen lam x.1 := by
      intro h
      exact hx.1 ((rawShape_mem_iff_rowLen lam x.1 x.2).2 h)
    have hcle : x.2 ≤ cornerRowLen lam x.1 := by
      by_contra h
      have hlt : cornerRowLen lam x.1 < x.2 := by omega
      have hne : (x.1, cornerRowLen lam x.1) ≠ x := by
        intro he
        have := congrArg Prod.snd he
        omega
      have hm := hx.2 (x.1, cornerRowLen lam x.1) ⟨le_rfl, hlt.le⟩ hne
      have hh := (rawShape_mem_iff_rowLen lam x.1 (cornerRowLen lam x.1)).1 hm
      omega
    have hce : x.2 = cornerRowLen lam x.1 := by omega
    refine ⟨hce, ?_⟩
    by_cases hr : x.1 = 0
    · exact Or.inl hr
    · right
      have hne : (x.1 - 1, x.2) ≠ x := by
        intro he
        have := congrArg Prod.fst he
        omega
      have hm := hx.2 (x.1 - 1, x.2) ⟨by omega, le_rfl⟩ hne
      have hh := (rawShape_mem_iff_rowLen lam (x.1 - 1) x.2).1 hm
      simpa only [hce] using hh
  · rintro ⟨hce, hprev⟩
    refine ⟨?_, ?_⟩
    · intro hm
      have hh := (rawShape_mem_iff_rowLen lam x.1 x.2).1 hm
      omega
    · intro y hyx hyne
      have hr : y.1 ≤ x.1 := hyx.1
      have hc : y.2 ≤ x.2 := hyx.2
      apply (rawShape_mem_iff_rowLen lam y.1 y.2).2
      by_cases hre : y.1 = x.1
      · have hne : y.2 ≠ x.2 := by
          intro h
          exact hyne (Prod.ext hre h)
        rw [hre]
        omega
      · have hlt : y.1 < x.1 := by omega
        rcases hprev with hz | hp
        · omega
        · have ha := cornerRowLen_antitone lam (show y.1 ≤ x.1 - 1 by omega)
          omega

abbrev CornerRemoveRows {n : ℕ} (lam : Shape n) :=
  {r : Fin n // cornerRowLen lam (r.val + 1) < cornerRowLen lam r.val}

abbrev CornerAddRows {n : ℕ} (lam : Shape n) :=
  {r : Fin (n + 1) // r.val = 0 ∨
    cornerRowLen lam r.val < cornerRowLen lam (r.val - 1)}

def cornerRemoveCell {n : ℕ} {lam : Shape n} (r : CornerRemoveRows lam) : ℕ × ℕ :=
  (r.val.val, cornerRowLen lam r.val.val - 1)

def cornerAddCell {n : ℕ} {lam : Shape n} (r : CornerAddRows lam) : ℕ × ℕ :=
  (r.val.val, cornerRowLen lam r.val.val)

theorem cornerRemoveCell_removable {n : ℕ} {lam : Shape n}
    (r : CornerRemoveRows lam) : CornerRemovable lam (cornerRemoveCell r) := by
  apply (cornerRemovable_iff_row lam _).2
  have hr := r.property
  change (cornerRowLen lam r.val.val - 1) + 1 = cornerRowLen lam r.val.val ∧ _
  exact ⟨by omega, hr⟩

theorem cornerAddCell_addable {n : ℕ} {lam : Shape n}
    (r : CornerAddRows lam) : CornerAddable lam (cornerAddCell r) := by
  exact (cornerAddable_iff_row lam _).2 ⟨rfl, r.property⟩

/-- The extra element gives the top addable cell; every removable row shifts
down once. The final such shift is the new bottom row when the next length is 0. -/
def cornerRowShift {n : ℕ} (lam : Shape n) :
    Option (CornerRemoveRows lam) → CornerAddRows lam
  | none => ⟨⟨0, by omega⟩, Or.inl rfl⟩
  | some r => ⟨⟨r.val.val + 1, by have := r.val.isLt; omega⟩,
      Or.inr (by simpa using r.property)⟩

theorem cornerRowShift_bijective {n : ℕ} (lam : Shape n) :
    Function.Bijective (cornerRowShift lam) := by
  constructor
  · intro a b hab
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some s =>
            have h := congrArg (fun r : CornerAddRows lam => r.val.val) hab
            change 0 = s.val.val + 1 at h
            omega
    | some r =>
        cases b with
        | none =>
            have h := congrArg (fun r : CornerAddRows lam => r.val.val) hab
            change r.val.val + 1 = 0 at h
            omega
        | some s =>
            congr 1
            apply Subtype.ext
            apply Fin.ext
            have h := congrArg (fun r : CornerAddRows lam => r.val.val) hab
            change r.val.val + 1 = s.val.val + 1 at h
            omega
  · intro r
    by_cases hr : r.val.val = 0
    · refine ⟨none, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      exact hr.symm
    · have hlt : r.val.val - 1 < n := by have := r.val.isLt; omega
      have hdrop : cornerRowLen lam ((r.val.val - 1) + 1) <
          cornerRowLen lam (r.val.val - 1) := by
        have hh := r.property.resolve_left hr
        have he : r.val.val - 1 + 1 = r.val.val := by omega
        simpa only [he] using hh
      let s : CornerRemoveRows lam := ⟨⟨r.val.val - 1, hlt⟩, hdrop⟩
      refine ⟨some s, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      change r.val.val - 1 + 1 = r.val.val
      omega

def cornerRowShiftEquiv {n : ℕ} (lam : Shape n) :
    Option (CornerRemoveRows lam) ≃ CornerAddRows lam :=
  Equiv.ofBijective (cornerRowShift lam) (cornerRowShift_bijective lam)

theorem cornerRow_card {n : ℕ} (lam : Shape n) :
    Fintype.card (CornerAddRows lam) = Fintype.card (CornerRemoveRows lam) + 1 := by
  classical
  have h := (Fintype.card_congr (cornerRowShiftEquiv lam)).symm
  simpa using h

/-- The row after the actual nonzero rows is explicitly an addable bottom row. -/
theorem corner_newBottom_addable {n : ℕ} (lam : Shape n) :
    CornerAddable lam ((cornerDiagram lam).colLen 0, 0) := by
  let h := (cornerDiagram lam).colLen 0
  have hzero : cornerRowLen lam h = 0 := by
    by_contra hz
    have hm : (h, 0) ∈ cornerDiagram lam :=
      (rawShape_mem_iff_rowLen lam h 0).2 (Nat.pos_of_ne_zero hz)
    have hh : h < h := YoungDiagram.mem_iff_lt_colLen.mp hm
    omega
  apply (cornerAddable_iff_row lam _).2
  refine ⟨hzero.symm, ?_⟩
  by_cases hh : h = 0
  · exact Or.inl hh
  · right
    have hm : (h - 1, 0) ∈ cornerDiagram lam :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by change h - 1 < h; omega)
    have hp := (rawShape_mem_iff_rowLen lam (h - 1) 0).1 hm
    change cornerRowLen lam h < cornerRowLen lam (h - 1)
    rw [hzero]
    exact hp

/-- Elementary one-cell difference, proved from inclusion and cardinalities. -/
theorem corner_exists_insert {α : Type*} [DecidableEq α]
    (a b : Finset α) (hab : a ⊆ b) (hc : b.card = a.card + 1) :
    ∃ x : α, x ∉ a ∧ b = insert x a := by
  have hex : ∃ x : α, x ∈ b ∧ x ∉ a := by
    by_contra h
    push_neg at h
    have hba : b ⊆ a := fun x hx => h x hx
    have hh := Finset.card_le_card hba
    omega
  obtain ⟨x, hxb, hxa⟩ := hex
  refine ⟨x, hxa, ?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxb
    · exact hab hy
  · simpa only [Finset.card_insert_of_notMem hxa, hc] using
      (Nat.le_refl (a.card + 1))

abbrev CornerUpperShapes {n : ℕ} (lam : Shape n) :=
  {mu : Shape (n + 1) // Covers lam mu}

abbrev CornerLowerShapes {n : ℕ} (lam : Shape (n + 1)) :=
  {kap : Shape n // Covers kap lam}

def cornerAddShape {n : ℕ} (lam : Shape n) (r : CornerAddRows lam) :
    Shape (n + 1) :=
  shapeOfRaw (n + 1) (insert (cornerAddCell r) (rawShape lam))
    (by rw [Finset.card_insert_of_notMem (cornerAddCell_addable r).1, rawShape_card])
    (cornerAddable_insert_downClosed (cornerAddCell_addable r))

@[simp] theorem cornerAddShape_raw {n : ℕ} (lam : Shape n) (r : CornerAddRows lam) :
    rawShape (cornerAddShape lam r) = insert (cornerAddCell r) (rawShape lam) :=
  shapeOfRaw_spec _ _ _ _

def cornerAddUpper {n : ℕ} (lam : Shape n) (r : CornerAddRows lam) :
    CornerUpperShapes lam :=
  ⟨cornerAddShape lam r, by
    change rawShape lam ⊆ rawShape (cornerAddShape lam r)
    rw [cornerAddShape_raw]
    exact Finset.subset_insert _ _⟩

theorem cornerAddUpper_bijective {n : ℕ} (lam : Shape n) :
    Function.Bijective (cornerAddUpper lam) := by
  constructor
  · intro r s hrs
    have he : insert (cornerAddCell r) (rawShape lam) =
        insert (cornerAddCell s) (rawShape lam) := by
      have hh := congrArg (fun u : CornerUpperShapes lam => rawShape u.val) hrs
      simpa only [cornerAddUpper, cornerAddShape_raw] using hh
    have hm : cornerAddCell r ∈ insert (cornerAddCell s) (rawShape lam) := by
      rw [← he]
      exact Finset.mem_insert_self _ _
    have hx : cornerAddCell r = cornerAddCell s :=
      (Finset.mem_insert.mp hm).resolve_right (cornerAddCell_addable r).1
    apply Subtype.ext
    apply Fin.ext
    exact congrArg Prod.fst hx
  · intro mu
    obtain ⟨x, hxa, hins⟩ := corner_exists_insert (rawShape lam) (rawShape mu.val)
      mu.property (by rw [rawShape_card, rawShape_card])
    have hxm : x ∈ rawShape mu.val := by rw [hins]; exact Finset.mem_insert_self _ _
    have hxadd : CornerAddable lam x := by
      refine ⟨hxa, ?_⟩
      intro y hyx hyne
      have hym := rawShape_downClosed mu.val hxm hyx
      rw [hins] at hym
      exact (Finset.mem_insert.mp hym).resolve_left hyne
    have hchar := (cornerAddable_iff_row lam x).1 hxadd
    have hxbound := (cell_bound_of_mem (rawShape mu.val) (rawShape_card mu.val)
      (rawShape_downClosed mu.val) x hxm).1
    let r : CornerAddRows lam := ⟨⟨x.1, hxbound⟩, hchar.2⟩
    have hcell : cornerAddCell r = x := Prod.ext rfl hchar.1.symm
    refine ⟨r, ?_⟩
    apply Subtype.ext
    apply rawShape_injective (n + 1)
    change rawShape (cornerAddShape lam r) = rawShape mu.val
    rw [cornerAddShape_raw, hcell, ← hins]

def cornerUpperEquiv {n : ℕ} (lam : Shape n) :
    CornerAddRows lam ≃ CornerUpperShapes lam :=
  Equiv.ofBijective (cornerAddUpper lam) (cornerAddUpper_bijective lam)

def cornerRemoveShape {n : ℕ} (lam : Shape (n + 1))
    (r : CornerRemoveRows lam) : Shape n :=
  shapeOfRaw n ((rawShape lam).erase (cornerRemoveCell r))
    (by rw [Finset.card_erase_of_mem (cornerRemoveCell_removable r).1, rawShape_card]; omega)
    (cornerRemovable_erase_downClosed (cornerRemoveCell_removable r))

@[simp] theorem cornerRemoveShape_raw {n : ℕ} (lam : Shape (n + 1))
    (r : CornerRemoveRows lam) :
    rawShape (cornerRemoveShape lam r) = (rawShape lam).erase (cornerRemoveCell r) :=
  shapeOfRaw_spec _ _ _ _

def cornerRemoveLower {n : ℕ} (lam : Shape (n + 1))
    (r : CornerRemoveRows lam) : CornerLowerShapes lam :=
  ⟨cornerRemoveShape lam r, by
    change rawShape (cornerRemoveShape lam r) ⊆ rawShape lam
    rw [cornerRemoveShape_raw]
    exact Finset.erase_subset _ _⟩

theorem cornerRemoveLower_bijective {n : ℕ} (lam : Shape (n + 1)) :
    Function.Bijective (cornerRemoveLower lam) := by
  constructor
  · intro r s hrs
    have he : (rawShape lam).erase (cornerRemoveCell r) =
        (rawShape lam).erase (cornerRemoveCell s) := by
      have hh := congrArg (fun u : CornerLowerShapes lam => rawShape u.val) hrs
      simpa only [cornerRemoveLower, cornerRemoveShape_raw] using hh
    have hx : cornerRemoveCell r = cornerRemoveCell s := by
      by_contra hne
      have hm : cornerRemoveCell r ∈ (rawShape lam).erase (cornerRemoveCell s) :=
        Finset.mem_erase.mpr ⟨hne, (cornerRemoveCell_removable r).1⟩
      rw [← he] at hm
      simp at hm
    apply Subtype.ext
    apply Fin.ext
    exact congrArg Prod.fst hx
  · intro kap
    obtain ⟨x, hxk, hins⟩ := corner_exists_insert (rawShape kap.val) (rawShape lam)
      kap.property (by rw [rawShape_card, rawShape_card])
    have hxm : x ∈ rawShape lam := by rw [hins]; exact Finset.mem_insert_self _ _
    have hxrem : CornerRemovable lam x := by
      refine ⟨hxm, ?_⟩
      intro y hym hxy
      by_contra hne
      have hyk : y ∈ rawShape kap.val := by
        rw [hins] at hym
        exact (Finset.mem_insert.mp hym).resolve_left hne
      exact hxk (rawShape_downClosed kap.val hyk hxy)
    have hchar := (cornerRemovable_iff_row lam x).1 hxrem
    have hxbound := (cell_bound_of_mem (rawShape lam) (rawShape_card lam)
      (rawShape_downClosed lam) x hxm).1
    let r : CornerRemoveRows lam := ⟨⟨x.1, hxbound⟩, hchar.2⟩
    have hcell : cornerRemoveCell r = x := by
      apply Prod.ext
      · rfl
      · change cornerRowLen lam x.1 - 1 = x.2
        omega
    refine ⟨r, ?_⟩
    apply Subtype.ext
    apply rawShape_injective n
    change rawShape (cornerRemoveShape lam r) = rawShape kap.val
    rw [cornerRemoveShape_raw, hcell, hins]
    simp [hxk]

def cornerLowerEquiv {n : ℕ} (lam : Shape (n + 1)) :
    CornerRemoveRows lam ≃ CornerLowerShapes lam :=
  Equiv.ofBijective (cornerRemoveLower lam) (cornerRemoveLower_bijective lam)

/-- The diagonal common-neighbour count for the actual bounded Shape types. -/
theorem cover_self_card {n : ℕ} (lam : Shape (n + 1)) :
    (Finset.univ.filter (fun nu : Shape (n + 2) => Covers lam nu)).card =
      (Finset.univ.filter (fun kap : Shape n => Covers kap lam)).card + 1 := by
  classical
  have hu := (Fintype.card_congr (cornerUpperEquiv lam)).trans
    (Fintype.card_subtype (fun nu : Shape (n + 2) => Covers lam nu))
  have hl := (Fintype.card_congr (cornerLowerEquiv lam)).trans
    (Fintype.card_subtype (fun kap : Shape n => Covers kap lam))
  have hc := cornerRow_card lam
  omega

end C126YoungOrthogonal

-- UNEXECUTED: these requests must run in the owner's pinned environment.
