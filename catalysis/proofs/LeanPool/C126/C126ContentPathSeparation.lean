module

public import LeanPool.C126.C126YoungOrthogonalDefinitions

@[expose] public section


noncomputable section
namespace C126YoungOrthogonal
attribute [local instance] Classical.propDecidable

/-- Matching earlier labels rule out a proper comparable next cell, even
when the two tableaux have different final shapes in the same ambient grid. -/
private lemma cell_eq_of_le_of_prefix_eq {n : ℕ} {lam mu : Shape n}
    (T : Tableau lam) (U : Tableau mu) (k : Fin n)
    (hp : ∀ j : Fin n, j < k → (T.val j).val = (U.val j).val)
    (hr : (T.val k).val.1 ≤ (U.val k).val.1)
    (hc : (T.val k).val.2 ≤ (U.val k).val.2) :
    (T.val k).val = (U.val k).val := by
  have hm : (T.val k).val ∈ mu.val :=
    mu.property.2 _ (U.val k).property _ hr hc
  let x : Cell mu := ⟨(T.val k).val, hm⟩
  let j : Fin n := U.val.symm x
  have hjle : j ≤ k := by
    simpa only [j, Equiv.symm_apply_apply] using U.property x (U.val k) hr hc
  have hjk : j = k := by
    by_contra hne
    have hjlt : j < k := lt_of_le_of_ne hjle hne
    have hjraw : (T.val j).val = (T.val k).val := by
      calc
        (T.val j).val = (U.val j).val := hp j hjlt
        _ = (T.val k).val := by simp [j, x]
    have hjeq : T.val j = T.val k := Subtype.ext hjraw
    exact hne (T.val.injective hjeq)
  have hkx : U.val k = x := by
    simpa only [← hjk, j] using U.val.apply_symm_apply x
  exact (congrArg Subtype.val hkx).symm

/-- Source §6 reconstruction, without a new corner or shape representation. -/
lemma cell_eq_of_content_eq_of_prefix_eq {n : ℕ} {lam mu : Shape n}
    (T : Tableau lam) (U : Tableau mu) (k : Fin n)
    (hp : ∀ j : Fin n, j < k → (T.val j).val = (U.val j).val)
    (hc : content T k = content U k) :
    (T.val k).val = (U.val k).val := by
  have hcontent := hc
  unfold content at hcontent
  by_cases hr : (T.val k).val.1 ≤ (U.val k).val.1
  · have hcol : (T.val k).val.2 ≤ (U.val k).val.2 := by
      change (T.val k).val.2.val ≤ (U.val k).val.2.val
      have hr' : (T.val k).val.1.val ≤ (U.val k).val.1.val := hr
      omega
    exact cell_eq_of_le_of_prefix_eq T U k hp hr hcol
  · have hr' : (U.val k).val.1 ≤ (T.val k).val.1 := le_of_not_ge hr
    have hcol : (U.val k).val.2 ≤ (T.val k).val.2 := by
      change (U.val k).val.2.val ≤ (T.val k).val.2.val
      have hrow : (U.val k).val.1.val ≤ (T.val k).val.1.val := hr'
      omega
    exact (cell_eq_of_le_of_prefix_eq U T k
      (fun j hj => (hp j hj).symm) hr' hcol).symm

/-- Every label's ambient cell is recovered by its content path. -/
theorem rawCellPath_eq_of_contentPath_eq {n : ℕ} {lam mu : Shape n}
    (T : Tableau lam) (U : Tableau mu)
    (hc : ∀ k : Fin n, content T k = content U k) :
    ∀ k : Fin n, (T.val k).val = (U.val k).val := by
  intro k
  have hind : ∀ m : ℕ, ∀ k : Fin n, k.val = m →
      (T.val k).val = (U.val k).val := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk
      apply cell_eq_of_content_eq_of_prefix_eq T U k
      · intro j hj
        exact ih j.val (by change j.val < k.val at hj; omega) j rfl
      · exact hc k
  exact hind k.val k rfl

/-- The full ambient cell image recovers the final shape, including n=0. -/
theorem shape_eq_of_contentPath_eq {n : ℕ} {lam mu : Shape n}
    (T : Tableau lam) (U : Tableau mu)
    (hc : ∀ k : Fin n, content T k = content U k) : lam = mu := by
  have hraw := rawCellPath_eq_of_contentPath_eq T U hc
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    let c : Cell lam := ⟨x, hx⟩
    have heq := hraw (T.val.symm c)
    have heq' : x = (U.val (T.val.symm c)).val := by
      simpa only [Equiv.apply_symm_apply, c] using heq
    rw [heq']
    exact (U.val (T.val.symm c)).property
  · intro hx
    let c : Cell mu := ⟨x, hx⟩
    have heq := hraw (U.val.symm c)
    have heq' : (T.val (U.val.symm c)).val = x := by
      simpa only [Equiv.apply_symm_apply, c] using heq
    rw [← heq']
    exact (T.val (U.val.symm c)).property

/-- First exact source content-path separation target (Y19/C12 input). -/
theorem contentPath_injective {n : ℕ} (lam : Shape n) :
    Function.Injective (fun T : Tableau lam => fun k : Fin n => content T k) := by
  intro T U hc
  have hraw := rawCellPath_eq_of_contentPath_eq T U (fun k => congrFun hc k)
  apply Subtype.ext
  apply Equiv.ext
  intro k
  exact Subtype.ext (hraw k)

/-- Second exact source target: distinct shapes have distinct content paths. -/
theorem contentPath_ne_of_shape_ne {n : ℕ} (lam mu : Shape n) (hne : lam ≠ mu)
    (T : Tableau lam) (U : Tableau mu) :
    ∃ k : Fin n, content T k ≠ content U k := by
  by_contra! h
  exact hne (shape_eq_of_contentPath_eq T U h)

#print axioms C126YoungOrthogonal.cell_eq_of_le_of_prefix_eq
end C126YoungOrthogonal
