module

public import LeanPool.C126.C126YoungGeneratorGap

@[expose] public section


/-!
# Distant commutation for literal Young generators

Source: DRE5 YOUNG_P3_COMPLETE_PROOF, Section 3.2 (Y8).
The proof uses only genuine standard tableaux and the accepted swap criterion.
No representation law, formal nonstandard basis or Fourier identity is assumed.
-/
noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

lemma distant_endpoints {n : ℕ} (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val) :
    i.val ≠ k.val ∧ i.val ≠ next k ∧ next i ≠ k.val ∧ next i ≠ next k := by
  simp only [ne_eq, Fin.ext_iff, next]
  omega

/-- A disjoint adjacent swap leaves both contents in the other gap unchanged. -/
theorem swapRel_gap_distant {n : ℕ} {lam : Shape n} (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val)
    (U T : Tableau lam) (h : SwapRel k U T) : gap U i = gap T i := by
  obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := distant_endpoints i k hfar
  have hcur : U.val i.val = T.val i.val := by
    have hh := congrArg (fun e : Fin n ≃ Cell lam => e i.val) h
    simpa [SwapRel, adjPerm, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne h₀₀ h₀₁] using hh
  have hnxt : U.val (next i) = T.val (next i) := by
    have hh := congrArg (fun e : Fin n ≃ Cell lam => e (next i)) h
    simpa [SwapRel, adjPerm, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne h₁₀ h₁₁] using hh
  simp only [gap,content,hcur,hnxt]

lemma adjPerm_distant_apply {n : ℕ} (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val) (a : Fin n) :
    adjPerm i (adjPerm k a) = adjPerm k (adjPerm i a) := by
  obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := distant_endpoints i k hfar
  by_cases ha₀ : a = i.val
  · subst a
    simp [adjPerm, Equiv.swap_apply_of_ne_of_ne h₀₀ h₀₁,
      Equiv.swap_apply_of_ne_of_ne h₁₀ h₁₁]
  · by_cases ha₁ : a = next i
    · subst a
      simp [adjPerm, Equiv.swap_apply_of_ne_of_ne h₀₀ h₀₁,
        Equiv.swap_apply_of_ne_of_ne h₁₀ h₁₁]
    · by_cases hak₀ : a = k.val
      · subst a
        simp [adjPerm, Equiv.swap_apply_of_ne_of_ne h₀₀.symm h₁₀.symm,
          Equiv.swap_apply_of_ne_of_ne h₀₁.symm h₁₁.symm]
      · by_cases hak₁ : a = next k
        · subst a
          simp [adjPerm, Equiv.swap_apply_of_ne_of_ne h₀₀.symm h₁₀.symm,
            Equiv.swap_apply_of_ne_of_ne h₀₁.symm h₁₁.symm]
        · simp [adjPerm, Equiv.swap_apply_of_ne_of_ne ha₀ ha₁,
            Equiv.swap_apply_of_ne_of_ne hak₀ hak₁]

/-- The opposite intermediate tableau exists for every legal distant two-swap path. -/
theorem swapRel_distant_square {n : ℕ} {lam : Shape n} (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val)
    (U V T : Tableau lam) (hi : SwapRel i U V) (hk : SwapRel k V T) :
    ∃ W : Tableau lam, SwapRel k U W ∧ SwapRel i W T := by
  have hgap := swapRel_gap_distant i k hfar V T hk
  have hlegal : (1 : ℤ) < |gap T i| := by
    rw [← hgap]
    exact (exists_swap_iff V i).1 ⟨U,hi⟩
  obtain ⟨W,hW⟩ := (exists_swap_iff T i).2 hlegal
  refine ⟨W,?_,hW⟩
  unfold SwapRel at hi hk hW ⊢
  apply Equiv.ext
  intro a
  have hi' := congrArg (fun e : Fin n ≃ Cell lam => e a) hi
  have hk' := congrArg (fun e : Fin n ≃ Cell lam => e (adjPerm i a)) hk
  have hW' := congrArg (fun e : Fin n ≃ Cell lam => e (adjPerm k a)) hW
  simp only [Equiv.trans_apply] at hi' hk' hW' ⊢
  rw [hi',hk',hW',adjPerm_distant_apply i k hfar]

theorem exists_swapRel_distant_square_iff {n : ℕ} {lam : Shape n} (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val)
    (U T : Tableau lam) :
    (∃ V : Tableau lam, SwapRel i U V ∧ SwapRel k V T) ↔
      (∃ W : Tableau lam, SwapRel k U W ∧ SwapRel i W T) := by
  constructor
  · rintro ⟨V,hi,hk⟩
    exact swapRel_distant_square i k hfar U V T hi hk
  · rintro ⟨V,hk,hi⟩
    exact swapRel_distant_square k i hfar.symm U V T hk hi

private def swapPart {n : ℕ} (lam : Shape n) (i : Adj n) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  fun U T => if SwapRel i U T then (offDiagonal (gap T i) : ℂ) else 0

private def gapDiagonal {n : ℕ} (lam : Shape n) (i : Adj n) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  Matrix.diagonal (fun T => ((gap T i : ℤ) : ℂ)⁻¹)

private lemma generator_decompose {n : ℕ} (lam : Shape n) (i : Adj n) :
    generator lam i = gapDiagonal lam i + swapPart lam i := by
  ext U T
  by_cases h : U = T
  · subst U; simp [generator,gapDiagonal,swapPart,Matrix.diagonal_apply]
  · simp [generator,gapDiagonal,swapPart,Matrix.diagonal_apply,h]

private lemma diagonal_swapPart_distant {n : ℕ} (lam : Shape n) (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val) :
    gapDiagonal lam i * swapPart lam k = swapPart lam k * gapDiagonal lam i := by
  ext U T
  simp only [gapDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,swapPart]
  by_cases h : SwapRel k U T
  · simp only [h,ite_true]
    rw [swapRel_gap_distant i k hfar U T h]
    exact mul_comm _ _
  · simp [h]

private lemma swapPart_mul_apply {n : ℕ} (lam : Shape n) (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val)
    (U T : Tableau lam) :
    (swapPart lam i * swapPart lam k) U T =
      if ∃ V : Tableau lam, SwapRel i U V ∧ SwapRel k V T then
        (offDiagonal (gap T i) : ℂ) * (offDiagonal (gap T k) : ℂ) else 0 := by
  classical
  rw [Matrix.mul_apply]
  have hterm (V : Tableau lam) :
      swapPart lam i U V * swapPart lam k V T =
      if SwapRel i U V ∧ SwapRel k V T then
        (offDiagonal (gap T i) : ℂ) * (offDiagonal (gap T k) : ℂ) else 0 := by
    by_cases hk : SwapRel k V T
    · have hg := swapRel_gap_distant i k hfar V T hk
      simp [swapPart,hk,hg]
    · simp [swapPart,hk]
  simp only [hterm]
  by_cases h : ∃ V : Tableau lam, SwapRel i U V ∧ SwapRel k V T
  · obtain ⟨V,hi,hk⟩ := h
    rw [if_pos ⟨V,hi,hk⟩]
    rw [Finset.sum_eq_single V]
    · simp [hi,hk]
    · intro W hW hWV
      have hnot : ¬ SwapRel k W T := fun hh => hWV (swapRel_unique k hh hk)
      simp [hnot]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro V hV
    have hh : ¬ (SwapRel i U V ∧ SwapRel k V T) := fun hh => h ⟨V,hh⟩
    simp [hh]

private lemma swapPart_distant {n : ℕ} (lam : Shape n) (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val) :
    swapPart lam i * swapPart lam k = swapPart lam k * swapPart lam i := by
  ext U T
  rw [swapPart_mul_apply lam i k hfar,swapPart_mul_apply lam k i hfar.symm]
  have he := exists_swapRel_distant_square_iff i k hfar U T
  by_cases h : ∃ V : Tableau lam, SwapRel i U V ∧ SwapRel k V T
  · simp only [h,he.mp h,ite_true]
    exact mul_comm _ _
  · have hn : ¬ ∃ V : Tableau lam, SwapRel k U V ∧ SwapRel i V T :=
      fun hh => h (he.mpr hh)
    simp only [h,hn,ite_false]

/-- Source Y8: the literal Young generators commute for disjoint adjacent pairs. -/
theorem generator_distant {n : ℕ} (lam : Shape n) (i k : Adj n)
    (hfar : i.val.val + 1 < k.val.val ∨ k.val.val + 1 < i.val.val) :
    generator lam i * generator lam k = generator lam k * generator lam i := by
  rw [generator_decompose lam i,generator_decompose lam k]
  rw [add_mul,add_mul,mul_add,mul_add,mul_add,mul_add]
  have hdiag : gapDiagonal lam i * gapDiagonal lam k =
      gapDiagonal lam k * gapDiagonal lam i := by
    simp only [gapDiagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext T
    exact mul_comm _ _
  rw [hdiag,diagonal_swapPart_distant lam i k hfar,
    ← diagonal_swapPart_distant lam k i hfar.symm,swapPart_distant lam i k hfar]
  abel

end C126YoungOrthogonal
