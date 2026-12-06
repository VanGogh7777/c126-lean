module

public import LeanPool.C126.C126C12EdgeBridge

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# C126 CORE DRE6: actual finite-tableau connectivity

UNCOMPILED proof source. No Lean, Lake, or Elan executable was available in
this delivery environment. The companion CONNECTIVITY_PROOF.md gives the
complete finite derivation and identifies the exact accepted dependencies.

All induction keeps n and the shape fixed. The inner induction counts the
target cell's distance r-k; the outer induction increases the common prefix.
The path relation is the existing C12 LegalPath, with SwapRel output first.
-/

noncomputable section
namespace C126YoungOrthogonal
attribute [local instance] Classical.propDecidable

/-- Agreement of cells at every label strictly below k. -/
def TableauPrefixAgree {n : ℕ} {lam : Shape n}
    (k : ℕ) (T U : Tableau lam) : Prop :=
  ∀ j : Fin n, j.val < k → T.val j = U.val j

/-- The target cell cannot already occur inside the common prefix. -/
lemma tableauPrefix_target_ge {n : ℕ} {lam : Shape n}
    (T U : Tableau lam) (k : Fin n)
    (hp : TableauPrefixAgree k.val T U) :
    k.val ≤ (T.val.symm (U.val k)).val := by
  by_contra h
  have hlt : (T.val.symm (U.val k)).val < k.val := by omega
  have hp' := hp (T.val.symm (U.val k)) hlt
  have hu : U.val k = U.val (T.val.symm (U.val k)) := by
    simpa only [Equiv.apply_symm_apply] using hp'
  have heq := congrArg Fin.val (U.val.injective hu)
  omega

/-- Every intervening cell is incomparable with the target cell. The first
component is exactly the one required by exists_swap_iff_incomparable. -/
lemma tableau_between_incomparable {n : ℕ} {lam : Shape n}
    (T U : Tableau lam) (k r j : Fin n)
    (hp : TableauPrefixAgree k.val T U)
    (hr : T.val r = U.val k)
    (hkj : k.val ≤ j.val) (hjr : j.val < r.val) :
    (¬ ((T.val j).val.1 ≤ (T.val r).val.1 ∧
        (T.val j).val.2 ≤ (T.val r).val.2)) ∧
    (¬ ((T.val r).val.1 ≤ (T.val j).val.1 ∧
        (T.val r).val.2 ≤ (T.val j).val.2)) := by
  constructor
  · rintro ⟨hrow, hcol⟩
    have hxy : T.val j ≠ U.val k := by
      intro he
      have heq := congrArg Fin.val (T.val.injective (he.trans hr.symm))
      omega
    have hrow' : (T.val j).val.1 ≤ (U.val k).val.1 := by
      rw [← hr]
      exact hrow
    have hcol' : (T.val j).val.2 ≤ (U.val k).val.2 := by
      rw [← hr]
      exact hcol
    have hpos_le : U.val.symm (T.val j) ≤ k := by
      simpa only [Equiv.symm_apply_apply] using
        U.property (T.val j) (U.val k) hrow' hcol'
    have hpos_ne : U.val.symm (T.val j) ≠ k := by
      intro he
      apply hxy
      simpa only [Equiv.apply_symm_apply] using congrArg U.val he
    have hpos_le' : (U.val.symm (T.val j)).val ≤ k.val := hpos_le
    have hpos_ne' : (U.val.symm (T.val j)).val ≠ k.val := by
      intro he
      exact hpos_ne (Fin.ext he)
    have hpos_lt : (U.val.symm (T.val j)).val < k.val := by omega
    have hfixed := hp (U.val.symm (T.val j)) hpos_lt
    have heq : U.val.symm (T.val j) = j := by
      apply T.val.injective
      simpa only [Equiv.apply_symm_apply] using hfixed
    have hjk : j.val < k.val := by
      simpa only [heq] using hpos_lt
    omega
  · rintro ⟨hrow, hcol⟩
    have hle : r ≤ j := label_le_of_cell_le T hrow hcol
    have hle' : r.val ≤ j.val := hle
    omega

/-- Forward cells follow the literal definition of SwapRel. -/
lemma tableau_swap_apply {n : ℕ} {lam : Shape n}
    (i : Adj n) (T W : Tableau lam) (h : SwapRel i W T) (j : Fin n) :
    W.val j = T.val (adjPerm i j) := by
  change W.val = (adjPerm i).trans T.val at h
  exact congrArg (fun e : Fin n ≃ Cell lam => e j) h

/-- Inverse positions are updated by the same adjacent involution. -/
lemma tableau_swap_inverse_apply {n : ℕ} {lam : Shape n}
    (i : Adj n) (T W : Tableau lam) (h : SwapRel i W T) (x : Cell lam) :
    W.val.symm x = adjPerm i (T.val.symm x) := by
  change W.val = (adjPerm i).trans T.val at h
  rw [h]
  change (adjPerm i).symm (T.val.symm x) = adjPerm i (T.val.symm x)
  simp [adjPerm]

/-- A swap whose lower label is at least k preserves agreement below k. -/
lemma tableau_prefix_preserved_by_swap {n : ℕ} {lam : Shape n}
    (T W U : Tableau lam) (i : Adj n) (k : ℕ)
    (h : SwapRel i W T) (hki : k ≤ i.val.val)
    (hp : TableauPrefixAgree k T U) : TableauPrefixAgree k W U := by
  intro j hj
  have hji : j ≠ i.val := by
    intro he
    have hv := congrArg Fin.val he
    omega
  have hjnext : j ≠ next i := by
    intro he
    have hv := congrArg Fin.val he
    change j.val = i.val.val + 1 at hv
    omega
  calc
    W.val j = T.val (adjPerm i j) := tableau_swap_apply i T W h j
    _ = T.val j := by
      rw [show adjPerm i j = j from Equiv.swap_apply_of_ne_of_ne hji hjnext]
    _ = U.val j := hp j hj

/-- The finite bubble induction. Its measure is literally the target cell's
inverse-position value minus k; neither n nor the shape changes. -/
private theorem legalPath_bubble_distance {n : ℕ} {lam : Shape n}
    (U : Tableau lam) (k : Fin n) :
    ∀ d : ℕ, ∀ T : Tableau lam,
      TableauPrefixAgree k.val T U →
      (T.val.symm (U.val k)).val - k.val = d →
      ∃ V : Tableau lam, LegalPath T V ∧ TableauPrefixAgree (k.val + 1) V U := by
  intro d
  induction d with
  | zero =>
      intro T hp hd
      have hrge := tableauPrefix_target_ge T U k hp
      have heq : T.val.symm (U.val k) = k := by
        apply Fin.ext
        omega
      have hkcell : T.val k = U.val k := by
        have hh := T.val.apply_symm_apply (U.val k)
        simpa only [heq] using hh
      refine ⟨T, Relation.ReflTransGen.refl, ?_⟩
      intro j hj
      by_cases hjk : j.val < k.val
      · exact hp j hjk
      · have hjeq : j = k := Fin.ext (by omega)
        simpa only [hjeq] using hkcell
  | succ d ih =>
      intro T hp hd
      let r : Fin n := T.val.symm (U.val k)
      have hr : T.val r = U.val k := T.val.apply_symm_apply (U.val k)
      have hkr_le : k.val ≤ r.val := tableauPrefix_target_ge T U k hp
      have hdist : r.val - k.val = Nat.succ d := hd
      have hkr : k.val < r.val := by omega
      have hrpos : 0 < r.val := by omega
      have hrn : r.val < n := r.isLt
      have hn2 : 2 ≤ n := by omega
      have hpred : r.val - 1 < n := by omega
      have hpred_next : r.val - 1 + 1 < n := by omega
      let i : Adj n := ⟨⟨r.val - 1, hpred⟩, hpred_next⟩
      have hinext : next i = r := by
        apply Fin.ext
        change r.val - 1 + 1 = r.val
        omega
      have hki : k.val ≤ i.val.val := by
        change k.val ≤ r.val - 1
        omega
      have hir : i.val.val < r.val := by
        change r.val - 1 < r.val
        omega
      have hinc := (tableau_between_incomparable T U k r i.val hp hr hki hir).1
      have hlegal :
          ¬ ((T.val i.val).val.1 ≤ (T.val (next i)).val.1 ∧
             (T.val i.val).val.2 ≤ (T.val (next i)).val.2) := by
        rw [hinext]
        exact hinc
      obtain ⟨W, hW⟩ := (exists_swap_iff_incomparable T i).2 hlegal
      have hpW : TableauPrefixAgree k.val W U :=
        tableau_prefix_preserved_by_swap T W U i k.val hW hki hp
      have hrW : W.val.symm (U.val k) = i.val := by
        calc
          W.val.symm (U.val k) = adjPerm i (T.val.symm (U.val k)) :=
            tableau_swap_inverse_apply i T W hW (U.val k)
          _ = adjPerm i r := rfl
          _ = i.val := by
            rw [← hinext]
            simp [adjPerm]
      have hdW : (W.val.symm (U.val k)).val - k.val = d := by
        rw [hrW]
        change r.val - 1 - k.val = d
        omega
      obtain ⟨V, hWV, hpV⟩ := ih W hpW hdW
      refine ⟨V, ?_, hpV⟩
      exact Relation.ReflTransGen.head ⟨i, hW⟩ hWV

/-- Extend the common prefix by one using only actual legal adjacent swaps.
If label k already agrees, the inner distance is zero and the path is reflexive. -/
theorem legalPath_extend_prefix {n : ℕ} {lam : Shape n}
    (T U : Tableau lam) (k : ℕ) (hk : k < n)
    (hprefix : ∀ j : Fin n, j.val < k → T.val j = U.val j) :
    ∃ V : Tableau lam, LegalPath T V ∧
      ∀ j : Fin n, j.val < k + 1 → V.val j = U.val j := by
  let kf : Fin n := ⟨k, hk⟩
  exact legalPath_bubble_distance U kf
    ((T.val.symm (U.val kf)).val - k) T hprefix rfl

/-- The actual legal adjacent-swap graph is connected at fixed n and shape. -/
theorem swapGraph_connected {n : ℕ} (lam : Shape n) (T U : Tableau lam) :
    LegalPath T U := by
  have build : ∀ k : ℕ, k ≤ n →
      ∃ V : Tableau lam, LegalPath T V ∧ TableauPrefixAgree k V U := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨T, Relation.ReflTransGen.refl, ?_⟩
        intro j hj
        omega
    | succ k ih =>
        intro hk
        have hkn : k ≤ n := by omega
        obtain ⟨V, hTV, hpV⟩ := ih hkn
        obtain ⟨W, hVW, hpW⟩ := legalPath_extend_prefix V U k (by omega) hpV
        exact ⟨W, Relation.ReflTransGen.trans hTV hVW, hpW⟩
  obtain ⟨V, hTV, hpV⟩ := build n le_rfl
  have hVU : V = U := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    exact hpV j j.isLt
  exact hVU ▸ hTV

end C126YoungOrthogonal
