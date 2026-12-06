module

public import LeanPool.C126.C126IndividualContentProducts
public import LeanPool.C126.C126CycleContentFactorization
public import LeanPool.C126.C126PhysicalIndividualProductDimension

@[expose] public section


/-! Source-matched individual dimensions of the actual accepted physical Fourier
ranges. The identity uses literal Young-tableau counts and cell contents; it does
not presuppose Schur specialization, hook length, or Weyl dimension identities. -/
noncomputable section
namespace C126PhysicalIndividualContentDimension
open C126YoungOrthogonal C126PhysicalTensorDimension C126IndividualContentProducts
open C126PhysicalIndividualProductDimension C126YoungProduct
open C126FlaggedPhysicalTwirlCodec C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- The actual one-factor physical rank, with the cycle-content bridge proved. -/
theorem q_content_formula {k : ℕ} (A : Type) [Fintype A] (lam : Shape k) :
    (q A k lam : ℂ) =
      ((Fintype.card (Tableau lam) : ℂ) / (k.factorial : ℂ)) *
        contentProduct lam (Fintype.card A : ℂ) := by
  simpa only [Fintype.card_perm, Fintype.card_fin] using
    q_content_formula_of_cycle_factorization A lam
      (C126CycleContentFactorization.young_cycle_factorization k lam (Fintype.card A : ℂ))

/-- The same individual dimension formula over the reals, with a positive coefficient. -/
theorem q_content_formula_real {k : ℕ} (A : Type) [Fintype A] (lam : Shape k) :
    (q A k lam : ℝ) =
      ((Fintype.card (Tableau lam) : ℝ) / (k.factorial : ℝ)) *
        ∏ x : Cell lam, ((Fintype.card A : ℝ) + (cellContent x : ℝ)) := by
  have hc := q_content_formula A lam
  rw [contentProduct_ofNat_eq_real] at hc
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div] using hc

private theorem tableau_card_ne_zero {k : ℕ} (lam : Shape k) :
    Fintype.card (Tableau lam) ≠ 0 := by
  haveI : Nonempty (Tableau lam) := tableau_nonempty lam
  exact Fintype.card_ne_zero

/-- Source row-vanishing, for the actual physical range; the zero and empty cases
are included and no physical occurrence is assumed. -/
theorem q_eq_zero_iff_not_rowsAllowed {k : ℕ} (A : Type) [Fintype A] (lam : Shape k) :
    q A k lam = 0 ↔ ¬ RowsAllowed lam (Fintype.card A) := by
  have hn : (Fintype.card (Tableau lam) : ℂ) ≠ 0 := by
    exact_mod_cast tableau_card_ne_zero lam
  have hd : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  calc
    q A k lam = 0 ↔ (q A k lam : ℂ) = 0 := by norm_cast
    _ ↔ contentProduct lam (Fintype.card A : ℂ) = 0 := by
      rw [q_content_formula, mul_eq_zero]
      simp [div_ne_zero hn hd]
    _ ↔ ¬ RowsAllowed lam (Fintype.card A) := contentProduct_eq_zero_iff lam _

/-- A physical range vanishes exactly beyond the source's row cutoff. -/
theorem q_eq_zero_iff_rowCount_gt {k : ℕ} (A : Type) [Fintype A] (lam : Shape k) :
    q A k lam = 0 ↔ Fintype.card A < rowCount lam := by
  rw [q_eq_zero_iff_not_rowsAllowed, rowsAllowed_iff_rowCount_le]
  exact not_le

/-- Every allowed shape really occurs in the physical tensor power. -/
theorem q_pos_iff_rowCount_le {k : ℕ} (A : Type) [Fintype A] (lam : Shape k) :
    0 < q A k lam ↔ rowCount lam ≤ Fintype.card A := by
  rw [Nat.pos_iff_ne_zero, ne_eq, q_eq_zero_iff_rowCount_gt, not_lt]

/-- The support theorem is independent of the codec's chosen tableau anchor. -/
theorem single_retained_card_eq_q {k : ℕ} (A : Type) [Fintype A] (lam : Shape k)
    (t : ∀ mu : Shape k, Tableau mu) :
    Fintype.card (SingleRetainedIndex A k t lam) = q A k lam := by
  exact C126PhysicalProjectorDimension.retainedIndex_card_anchor_independent
    (singleUnits A k) (singleUnits_laws A k) t rowMajorTableau lam

theorem single_retained_isEmpty_iff {k : ℕ} (A : Type) [Fintype A] (lam : Shape k)
    (t : ∀ mu : Shape k, Tableau mu) :
    IsEmpty (SingleRetainedIndex A k t lam) ↔ Fintype.card A < rowCount lam := by
  rw [← Fintype.card_eq_zero_iff, single_retained_card_eq_q, q_eq_zero_iff_rowCount_gt]

/-- The source's individual content formula applied to each actual codec range. -/
theorem retained_card_content_formula {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : Label j.val (m-j.val), Multiplicity a)
    (a : Label j.val (m-j.val)) :
    (Fintype.card (RetainedIndex (S := S) (T := T) m j t a) : ℂ) =
      (((Fintype.card (Tableau a.1) : ℂ) / (j.val.factorial : ℂ)) *
        contentProduct a.1 (Fintype.card S : ℂ)) *
      (((Fintype.card (Tableau a.2) : ℂ) / ((m-j.val).factorial : ℂ)) *
        contentProduct a.2 (Fintype.card T : ℂ)) := by
  rw [retained_card_factorization, Nat.cast_mul, q_content_formula, q_content_formula]

/-- The exact allowed-label support of each actual two-factor codec range. -/
theorem retained_card_pos_iff {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : Label j.val (m-j.val), Multiplicity a)
    (a : Label j.val (m-j.val)) :
    0 < Fintype.card (RetainedIndex (S := S) (T := T) m j t a) ↔
      rowCount a.1 ≤ Fintype.card S ∧ rowCount a.2 ≤ Fintype.card T := by
  rw [retained_card_factorization, Nat.pos_iff_ne_zero, mul_ne_zero_iff,
    ← Nat.pos_iff_ne_zero, ← Nat.pos_iff_ne_zero, q_pos_iff_rowCount_le,
    q_pos_iff_rowCount_le]

end C126PhysicalIndividualContentDimension
