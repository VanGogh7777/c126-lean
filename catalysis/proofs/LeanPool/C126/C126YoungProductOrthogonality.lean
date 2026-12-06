module

public import LeanPool.C126.C126YoungProductIntertwines
public import LeanPool.C126.C126YoungCoefficientOrthogonality

@[expose] public section


/-! Exact source C26--C27 for the literal Young product representation.
Only finite Fubini and the accepted single-factor coefficient orthogonality
are used; no square count or Fourier completeness enters. -/
noncomputable section
namespace C126YoungProduct
open C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- The actual product multiplicity has positive dimension at every rank,
including empty and singleton symmetric-group factors. -/
theorem multiplicity_card_pos {k l : ℕ} (α : Label k l) :
    0 < Fintype.card (Multiplicity α) := by
  change 0 < Fintype.card (Tableau α.1 × Tableau α.2)
  rw [Fintype.card_prod]
  exact Nat.mul_pos (tableau_card_pos α.1) (tableau_card_pos α.2)

/-- C26: finite Fubini for the actual, potentially unlike-label coefficients. -/
theorem productRep_coefficient_sum_factor {k l : ℕ} (α β : Label k l)
    (a b : Multiplicity α) (c d : Multiplicity β) :
    (∑ g : Group k l, star (productRep α g a b) * productRep β g c d) =
      (∑ g : Equiv.Perm (Fin k),
        star (youngRep α.1 g a.1 b.1) * youngRep β.1 g c.1 d.1) *
      (∑ h : Equiv.Perm (Fin l),
        star (youngRep α.2 h a.2 b.2) * youngRep β.2 h c.2 d.2) := by
  classical
  calc
    (∑ g : Group k l, star (productRep α g a b) * productRep β g c d) =
        ∑ g : Equiv.Perm (Fin k), ∑ h : Equiv.Perm (Fin l),
          (star (youngRep α.1 g a.1 b.1) * youngRep β.1 g c.1 d.1) *
          (star (youngRep α.2 h a.2 b.2) * youngRep β.2 h c.2 d.2) := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro g _
            apply Finset.sum_congr rfl
            intro h _
            simp only [productRep, star_mul]
            ring
    _ = _ := (Fintype.sum_mul_sum _ _).symm

/-- C27: exact same-label coefficient normalization for the actual product. -/
theorem productRep_orthogonality_same {k l : ℕ} (α : Label k l)
    (a b c d : Multiplicity α) :
    (∑ g : Group k l, star (productRep α g a b) * productRep α g c d) =
      if a = c ∧ b = d then
        (Fintype.card (Group k l) : ℂ) /
          (Fintype.card (Multiplicity α) : ℂ)
      else 0 := by
  classical
  rw [productRep_coefficient_sum_factor,
    youngRep_orthogonality_same, youngRep_orthogonality_same]
  by_cases h₁ : a.1 = c.1 ∧ b.1 = d.1
  · by_cases h₂ : a.2 = c.2 ∧ b.2 = d.2
    · have hab : a = c ∧ b = d :=
        ⟨Prod.ext h₁.1 h₂.1, Prod.ext h₁.2 h₂.2⟩
      simp only [h₁, h₂, hab, ↓reduceIte]
      change (_ / _) * (_ / _) =
        (Fintype.card (Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) : ℂ) /
          (Fintype.card (Tableau α.1 × Tableau α.2) : ℂ)
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact div_mul_div_comm _ _ _ _
    · have hab : ¬ (a = c ∧ b = d) := by
        intro h
        exact h₂ ⟨congrArg Prod.snd h.1, congrArg Prod.snd h.2⟩
      simp [h₂, hab]
  · have hab : ¬ (a = c ∧ b = d) := by
      intro h
      exact h₁ ⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2⟩
    simp [h₁, hab]

/-- Cross-label product orthogonality from one unlike single-factor label. -/
theorem productRep_orthogonality_other {k l : ℕ} (α β : Label k l)
    (hαβ : α ≠ β) (a b : Multiplicity α) (c d : Multiplicity β) :
    (∑ g : Group k l, star (productRep α g a b) * productRep β g c d) = 0 := by
  rw [productRep_coefficient_sum_factor]
  by_cases h₁ : α.1 = β.1
  · have h₂ : α.2 ≠ β.2 := fun h => hαβ (Prod.ext h₁ h)
    rw [youngRep_orthogonality_other α.2 β.2 h₂, mul_zero]
  · rw [youngRep_orthogonality_other α.1 β.1 h₁, zero_mul]

end C126YoungProduct
