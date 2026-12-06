module

public import LeanPool.C126.C126RawShapeTransport

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# C126 CORE DRE7: actual largest-label deletion and addition

UNCOMPILED source, with complete proof bodies. The temporary coordinate-entry
chart is proved equivalent to the unchanged actual Tableau API. No alternative
tableau type, branching/counting premise, or dimensional identification is used.
The accepted DRE6 representation/connectivity results are not reproved here.
-/

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Raw coordinates of the actual cell carrying a label. -/
def tableauEntry {n : ℕ} {lam : Shape n} (T : Tableau lam) (i : Fin n) : ℕ × ℕ :=
  cellCoords (T.val i).val

theorem tableauEntry_mem {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (i : Fin n) : tableauEntry T i ∈ rawShape lam :=
  (cellCoords_mem_rawShape_iff lam (T.val i).val).mpr (T.val i).property

theorem tableauEntry_injective {n : ℕ} {lam : Shape n}
    (T : Tableau lam) : Function.Injective (tableauEntry T) := by
  intro i j h
  apply T.val.injective
  apply Subtype.ext
  exact cellCoords_injective h

theorem tableauEntry_surjective {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (x : ℕ × ℕ) (hx : x ∈ rawShape lam) :
    ∃ i : Fin n, tableauEntry T i = x := by
  refine ⟨T.val.symm (cellOfRaw lam x hx), ?_⟩
  change cellCoords (T.val (T.val.symm (cellOfRaw lam x hx))).val = x
  rw [T.val.apply_symm_apply]
  exact cellOfRaw_coords lam x hx

theorem tableauEntry_mono {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (i j : Fin n)
    (h : tableauEntry T i ≤ tableauEntry T j) : i ≤ j := by
  have h' := T.property (T.val i) (T.val j) h.1 h.2
  simpa only [Equiv.symm_apply_apply] using h'

theorem tableauEntries_image {n : ℕ} {lam : Shape n} (T : Tableau lam) :
    Finset.univ.image (tableauEntry T) = rawShape lam := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact tableauEntry_mem T i
  · intro hx
    obtain ⟨i, hi⟩ := tableauEntry_surjective T x hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩

theorem tableau_ext_entries {n : ℕ} {lam : Shape n}
    (T U : Tableau lam) (h : ∀ i, tableauEntry T i = tableauEntry U i) : T = U := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact cellCoords_injective (h i)

/-- Build the original Tableau from an injective, onto raw-coordinate chart
whose inverse labels respect product comparison. Both cell bounds are restored
by cellOfRaw; no Fin n / Fin (n+1) identification occurs. -/
def tableauOfEntries {n : ℕ} (lam : Shape n) (f : Fin n → ℕ × ℕ)
    (hmem : ∀ i, f i ∈ rawShape lam)
    (hinj : Function.Injective f)
    (hsurj : ∀ x, x ∈ rawShape lam → ∃ i, f i = x)
    (hmono : ∀ i j, f i ≤ f j → i ≤ j) : Tableau lam := by
  classical
  let toCell : Fin n → Cell lam := fun i => cellOfRaw lam (f i) (hmem i)
  have hb : Function.Bijective toCell := by
    constructor
    · intro i j h
      apply hinj
      exact congrArg (fun x : Cell lam => cellCoords x.val) h
    · intro x
      obtain ⟨i, hi⟩ := hsurj (cellCoords x.val)
        ((cellCoords_mem_rawShape_iff lam x.val).mpr x.property)
      refine ⟨i, ?_⟩
      apply Subtype.ext
      exact cellCoords_injective hi
  let e : Fin n ≃ Cell lam := Equiv.ofBijective toCell hb
  refine ⟨e, ?_⟩
  intro x y hx hy
  have hf : ∀ z : Cell lam, f (e.symm z) = cellCoords z.val := by
    intro z
    exact congrArg (fun x : Cell lam => cellCoords x.val) (e.apply_symm_apply z)
  apply hmono
  rw [hf x, hf y]
  exact ⟨hx, hy⟩

@[simp]
theorem tableauOfEntries_entry {n : ℕ} (lam : Shape n) (f : Fin n → ℕ × ℕ)
    (hmem : ∀ i, f i ∈ rawShape lam)
    (hinj : Function.Injective f)
    (hsurj : ∀ x, x ∈ rawShape lam → ∃ i, f i = x)
    (hmono : ∀ i j, f i ≤ f j → i ≤ j) (i : Fin n) :
    tableauEntry (tableauOfEntries lam f hmem hinj hsurj hmono) i = f i := rfl

/-- The n retained cells, explicitly indexed by the old labels cast into n+1. -/
def tableauPrefixRaw {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) :
    Finset (ℕ × ℕ) :=
  Finset.univ.image (fun i : Fin n => tableauEntry T i.castSucc)

theorem tableauPrefixRaw_card {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) :
    (tableauPrefixRaw T).card = n := by
  classical
  have hf : Function.Injective (fun i : Fin n => tableauEntry T i.castSucc) := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin (n + 1) => k.val) (tableauEntry_injective T h)
  calc
    (tableauPrefixRaw T).card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_image_of_injective _ hf
    _ = n := by simp

theorem tableauPrefixRaw_downClosed {n : ℕ} {mu : Shape (n + 1)}
    (T : Tableau mu) : RawDownClosed (tableauPrefixRaw T) := by
  intro x y hx hyx
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  have hxmu : x ∈ rawShape mu := by
    simpa only [hi] using tableauEntry_mem T i.castSucc
  have hymu : y ∈ rawShape mu := (rawShape_downClosed mu) hxmu hyx
  obtain ⟨j, hj⟩ := tableauEntry_surjective T y hymu
  have hji : j ≤ i.castSucc := tableauEntry_mono T j i.castSucc (by
    rw [hj, hi]
    exact hyx)
  have hji' : j.val ≤ i.val := hji
  have hjn : j.val < n := lt_of_le_of_lt hji' i.isLt
  let k : Fin n := ⟨j.val, hjn⟩
  have hk : k.castSucc = j := Fin.ext rfl
  refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
  simpa only [hk] using hj

/-- Deletion really has the smaller coordinate bounds, even if mu used row n
or column n before deletion. -/
theorem tableauPrefixRaw_cell_bound {n : ℕ} {mu : Shape (n + 1)}
    (T : Tableau mu) (x : ℕ × ℕ) (hx : x ∈ tableauPrefixRaw T) :
    x.1 < n ∧ x.2 < n :=
  cell_bound_of_mem _ (tableauPrefixRaw_card T) (tableauPrefixRaw_downClosed T) x hx

theorem tableau_last_maximal {n : ℕ} {mu : Shape (n + 1)}
    (T : Tableau mu) (x : ℕ × ℕ) (hx : x ∈ rawShape mu)
    (h : tableauEntry T (Fin.last n) ≤ x) :
    x = tableauEntry T (Fin.last n) := by
  obtain ⟨i, hi⟩ := tableauEntry_surjective T x hx
  have hn : Fin.last n ≤ i := tableauEntry_mono T (Fin.last n) i (by
    rw [hi]
    exact h)
  have hn' : n ≤ i.val := hn
  have hil : i.val < n + 1 := i.isLt
  have hei : i = Fin.last n := Fin.ext (by change i.val = n; omega)
  simpa only [hei] using hi.symm

/-- The prefix is exactly erasure of the largest-label cell, hence that cell
is an actual removable corner rather than only a chosen finite subset. -/
theorem tableauPrefixRaw_eq_erase {n : ℕ} {mu : Shape (n + 1)}
    (T : Tableau mu) :
    tableauPrefixRaw T = (rawShape mu).erase (tableauEntry T (Fin.last n)) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_erase.mpr ⟨?_, tableauEntry_mem T i.castSucc⟩
    intro he
    have hv := congrArg Fin.val (tableauEntry_injective T he)
    change i.val = n at hv
    have hi := i.isLt
    omega
  · intro hx
    obtain ⟨hne, hxmu⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, hi⟩ := tableauEntry_surjective T x hxmu
    have hin : i.val < n := by
      by_contra h
      have hil : i.val < n + 1 := i.isLt
      have hei : i = Fin.last n := Fin.ext (by change i.val = n; omega)
      apply hne
      exact hi.symm.trans (congrArg (tableauEntry T) hei)
    let k : Fin n := ⟨i.val, hin⟩
    have hk : k.castSucc = i := Fin.ext rfl
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by simpa only [hk] using hi⟩

def tableauDeleteShape {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) : Shape n :=
  shapeOfRaw n (tableauPrefixRaw T) (tableauPrefixRaw_card T)
    (tableauPrefixRaw_downClosed T)

@[simp]
theorem tableauDeleteShape_raw {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) :
    rawShape (tableauDeleteShape T) = tableauPrefixRaw T :=
  shapeOfRaw_spec n _ (tableauPrefixRaw_card T) (tableauPrefixRaw_downClosed T)

theorem tableauDeleteShape_covers {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) :
    Covers (tableauDeleteShape T) mu := by
  intro x hx
  rw [tableauDeleteShape_raw] at hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact tableauEntry_mem T i.castSucc

/-- The actual smaller Tableau, with all cells reconstructed in Fin n × Fin n. -/
def tableauDelete {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) :
    Tableau (tableauDeleteShape T) :=
  tableauOfEntries (tableauDeleteShape T) (fun i => tableauEntry T i.castSucc)
    (by
      intro i
      rw [tableauDeleteShape_raw]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    (by
      intro i j h
      apply Fin.ext
      exact congrArg (fun k : Fin (n + 1) => k.val) (tableauEntry_injective T h))
    (by
      intro x hx
      rw [tableauDeleteShape_raw] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, hi⟩)
    (by
      intro i j h
      exact tableauEntry_mono T i.castSucc j.castSucc h)

@[simp]
theorem tableauDelete_entry {n : ℕ} {mu : Shape (n + 1)}
    (T : Tableau mu) (i : Fin n) :
    tableauEntry (tableauDelete T) i = tableauEntry T i.castSucc := rfl

/-- A cover differs by one unique raw cell; the existence is the elementary
finite-set insertion/cardinality identity, with both actual shape cards supplied. -/
theorem covers_exists_insert {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) :
    ∃ x ∉ rawShape lam, insert x (rawShape lam) = rawShape mu := by
  apply Finset.exists_eq_insert_iff.mpr
  refine ⟨h, ?_⟩
  rw [rawShape_card, rawShape_card]

def coverAddedCell {n : ℕ} (lam : Shape n) (mu : Shape (n + 1))
    (h : Covers lam mu) : ℕ × ℕ :=
  Classical.choose (covers_exists_insert h)

theorem coverAddedCell_notMem {n : ℕ} (lam : Shape n) (mu : Shape (n + 1))
    (h : Covers lam mu) : coverAddedCell lam mu h ∉ rawShape lam :=
  (Classical.choose_spec (covers_exists_insert h)).1

theorem coverAddedCell_insert {n : ℕ} (lam : Shape n) (mu : Shape (n + 1))
    (h : Covers lam mu) :
    insert (coverAddedCell lam mu h) (rawShape lam) = rawShape mu :=
  (Classical.choose_spec (covers_exists_insert h)).2

theorem coverAddedCell_mem {n : ℕ} (lam : Shape n) (mu : Shape (n + 1))
    (h : Covers lam mu) : coverAddedCell lam mu h ∈ rawShape mu := by
  rw [← coverAddedCell_insert lam mu h]
  exact Finset.mem_insert_self _ _

theorem eq_coverAddedCell_of_mem_not {n : ℕ} (lam : Shape n) (mu : Shape (n + 1))
    (h : Covers lam mu) (x : ℕ × ℕ)
    (hx : x ∈ rawShape mu) (hnot : x ∉ rawShape lam) :
    x = coverAddedCell lam mu h := by
  rw [← coverAddedCell_insert lam mu h] at hx
  exact (Finset.mem_insert.mp hx).resolve_right hnot

def tableauAddEntries {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) (i : Fin (n + 1)) : ℕ × ℕ :=
  if hi : i.val < n then tableauEntry T ⟨i.val, hi⟩ else coverAddedCell lam mu h

@[simp]
theorem tableauAddEntries_castSucc {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) (i : Fin n) :
    tableauAddEntries h T i.castSucc = tableauEntry T i := by
  change (if hi : i.val < n then tableauEntry T ⟨i.val, hi⟩
    else coverAddedCell lam mu h) = tableauEntry T i
  rw [dif_pos i.isLt]

@[simp]
theorem tableauAddEntries_last {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) :
    tableauAddEntries h T (Fin.last n) = coverAddedCell lam mu h := by
  simp [tableauAddEntries]

theorem tableauAddEntries_mem {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) (i : Fin (n + 1)) :
    tableauAddEntries h T i ∈ rawShape mu := by
  by_cases hi : i.val < n
  · simpa only [tableauAddEntries, dif_pos hi] using h (tableauEntry_mem T ⟨i.val, hi⟩)
  · simpa only [tableauAddEntries, dif_neg hi] using coverAddedCell_mem lam mu h

theorem tableauAddEntries_injective {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) : Function.Injective (tableauAddEntries h T) := by
  intro i j hij
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · have he : tableauEntry T ⟨i.val, hi⟩ = tableauEntry T ⟨j.val, hj⟩ := by
        simpa only [tableauAddEntries, dif_pos hi, dif_pos hj] using hij
      apply Fin.ext
      exact congrArg (fun k : Fin n => k.val) (tableauEntry_injective T he)
    · have he : tableauEntry T ⟨i.val, hi⟩ = coverAddedCell lam mu h := by
        simpa only [tableauAddEntries, dif_pos hi, dif_neg hj] using hij
      exact False.elim (coverAddedCell_notMem lam mu h (he ▸ tableauEntry_mem T ⟨i.val, hi⟩))
  · by_cases hj : j.val < n
    · have he : coverAddedCell lam mu h = tableauEntry T ⟨j.val, hj⟩ := by
        simpa only [tableauAddEntries, dif_neg hi, dif_pos hj] using hij
      exact False.elim (coverAddedCell_notMem lam mu h (he.symm ▸ tableauEntry_mem T ⟨j.val, hj⟩))
    · apply Fin.ext
      have hi' := i.isLt
      have hj' := j.isLt
      omega

theorem tableauAddEntries_surjective {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) (x : ℕ × ℕ) (hx : x ∈ rawShape mu) :
    ∃ i, tableauAddEntries h T i = x := by
  by_cases hxl : x ∈ rawShape lam
  · obtain ⟨i, hi⟩ := tableauEntry_surjective T x hxl
    exact ⟨i.castSucc, (tableauAddEntries_castSucc h T i).trans hi⟩
  · have he := eq_coverAddedCell_of_mem_not lam mu h x hx hxl
    exact ⟨Fin.last n, (tableauAddEntries_last h T).trans he.symm⟩

theorem tableauAddEntries_mono {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) (i j : Fin (n + 1))
    (hij : tableauAddEntries h T i ≤ tableauAddEntries h T j) : i ≤ j := by
  by_cases hj : j.val < n
  · by_cases hi : i.val < n
    · have he : tableauEntry T ⟨i.val, hi⟩ ≤ tableauEntry T ⟨j.val, hj⟩ := by
        simpa only [tableauAddEntries, dif_pos hi, dif_pos hj] using hij
      exact tableauEntry_mono T ⟨i.val, hi⟩ ⟨j.val, hj⟩ he
    · have he : coverAddedCell lam mu h ≤ tableauEntry T ⟨j.val, hj⟩ := by
        simpa only [tableauAddEntries, dif_neg hi, dif_pos hj] using hij
      exact False.elim (coverAddedCell_notMem lam mu h
        ((rawShape_downClosed lam) (tableauEntry_mem T ⟨j.val, hj⟩) he))
  · change i.val ≤ j.val
    have hi' := i.isLt
    have hj' := j.isLt
    omega

/-- Add the unique new cell at label n, rebuilding cells in the larger grid. -/
def tableauAdd {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) : Tableau mu :=
  tableauOfEntries mu (tableauAddEntries h T) (tableauAddEntries_mem h T)
    (tableauAddEntries_injective h T) (tableauAddEntries_surjective h T)
    (tableauAddEntries_mono h T)

@[simp]
theorem tableauAdd_entry_castSucc {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) (i : Fin n) :
    tableauEntry (tableauAdd h T) i.castSucc = tableauEntry T i := by
  simp only [tableauAdd, tableauOfEntries_entry, tableauAddEntries_castSucc]

@[simp]
theorem tableauAdd_entry_last {n : ℕ} {lam : Shape n} {mu : Shape (n + 1)}
    (h : Covers lam mu) (T : Tableau lam) :
    tableauEntry (tableauAdd h T) (Fin.last n) = coverAddedCell lam mu h := by
  simp only [tableauAdd, tableauOfEntries_entry, tableauAddEntries_last]

theorem tableauAdd_delete {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) :
    tableauAdd (tableauDeleteShape_covers T) (tableauDelete T) = T := by
  have hnot : tableauEntry T (Fin.last n) ∉ rawShape (tableauDeleteShape T) := by
    rw [tableauDeleteShape_raw, tableauPrefixRaw_eq_erase]
    simp
  have ha : coverAddedCell (tableauDeleteShape T) mu (tableauDeleteShape_covers T) =
      tableauEntry T (Fin.last n) :=
    (eq_coverAddedCell_of_mem_not (tableauDeleteShape T) mu
      (tableauDeleteShape_covers T) _ (tableauEntry_mem T _) hnot).symm
  apply tableau_ext_entries
  intro i
  by_cases hi : i.val < n
  · let k : Fin n := ⟨i.val, hi⟩
    have hk : k.castSucc = i := Fin.ext rfl
    rw [← hk, tableauAdd_entry_castSucc, tableauDelete_entry]
  · have hil : i.val < n + 1 := i.isLt
    have he : i = Fin.last n := Fin.ext (by change i.val = n; omega)
    rw [he, tableauAdd_entry_last, ha]

def tableauDeleteData {n : ℕ} {mu : Shape (n + 1)} (T : Tableau mu) :
    Σ lam : {lam : Shape n // Covers lam mu}, Tableau lam.val :=
  ⟨⟨tableauDeleteShape T, tableauDeleteShape_covers T⟩, tableauDelete T⟩

def tableauAddData {n : ℕ} {mu : Shape (n + 1)}
    (b : Σ lam : {lam : Shape n // Covers lam mu}, Tableau lam.val) : Tableau mu :=
  tableauAdd b.1.property b.2

/-- Equality of raw entry charts implies equality of the dependent branch
data. Shape equality is proved from the full entry image before transporting
the tableau; no HEq or equality premise is assumed. -/
theorem tableauBranchData_ext {n : ℕ} {mu : Shape (n + 1)}
    (p q : Σ lam : {lam : Shape n // Covers lam mu}, Tableau lam.val)
    (h : ∀ i, tableauEntry p.2 i = tableauEntry q.2 i) : p = q := by
  have hs : p.1.val = q.1.val := by
    apply rawShape_injective n
    calc
      rawShape p.1.val = Finset.univ.image (tableauEntry p.2) := (tableauEntries_image p.2).symm
      _ = Finset.univ.image (tableauEntry q.2) := by
        rw [funext h]
      _ = rawShape q.1.val := tableauEntries_image q.2
  rcases p with ⟨⟨lam, hlam⟩, T⟩
  rcases q with ⟨⟨nu, hnu⟩, U⟩
  dsimp only at hs h
  subst nu
  have hTU : T = U := tableau_ext_entries T U h
  subst U
  rfl

theorem tableauDeleteData_add {n : ℕ} {mu : Shape (n + 1)}
    (b : Σ lam : {lam : Shape n // Covers lam mu}, Tableau lam.val) :
    tableauDeleteData (tableauAddData b) = b := by
  apply tableauBranchData_ext
  intro i
  change tableauEntry (tableauDelete (tableauAdd b.1.property b.2)) i = tableauEntry b.2 i
  rw [tableauDelete_entry, tableauAdd_entry_castSucc]

/-- The literal actual-type largest-label deletion/addition equivalence C1. -/
def tableauLastEquiv {n : ℕ} (mu : Shape (n + 1)) :
    Tableau mu ≃ Σ lam : {lam : Shape n // Covers lam mu}, Tableau lam.val where
  toFun := tableauDeleteData
  invFun := tableauAddData
  left_inv := tableauAdd_delete
  right_inv := tableauDeleteData_add

/-- C2, by the explicit equivalence and finite sigma/subtype cardinalities. -/
theorem tableau_card_recursion {n : ℕ} (mu : Shape (n + 1)) :
    Fintype.card (Tableau mu) =
      ∑ lam : Shape n, if Covers lam mu then Fintype.card (Tableau lam) else 0 := by
  classical
  calc
    Fintype.card (Tableau mu) =
        Fintype.card (Σ lam : {lam : Shape n // Covers lam mu}, Tableau lam.val) :=
      Fintype.card_congr (tableauLastEquiv mu)
    _ = ∑ lam : {lam : Shape n // Covers lam mu}, Fintype.card (Tableau lam.val) :=
      Fintype.card_sigma
    _ = ∑ lam ∈ Finset.univ.filter (fun lam : Shape n => Covers lam mu),
        Fintype.card (Tableau lam) :=
      (Finset.sum_subtype (Finset.univ.filter (fun lam : Shape n => Covers lam mu))
        (by intro lam; simp) (fun lam => Fintype.card (Tableau lam))).symm
    _ = ∑ lam : Shape n, if Covers lam mu then Fintype.card (Tableau lam) else 0 :=
      Finset.sum_filter _ _

-- UNEXECUTED requests for the owner's pinned normal verifier.

end C126YoungOrthogonal
