module

public import LeanPool.C126.C126YoungProductSectorAdjoint

@[expose] public section


/-! Literal real coefficients for DRE5 Young product words. This is not
Fourier completeness or the physical P5 matrix-unit theorem. -/
noncomputable section
namespace C126YoungProduct
open C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

private theorem generator_real {n : ℕ} (lam : Shape n) (i : Adj n)
    (U T : Tableau lam) :
    star (generator lam i U T) = generator lam i U T := by
  have hg : star (((gap T i : ℤ) : ℂ)⁻¹) =
      (((gap T i : ℤ) : ℂ)⁻¹) := by simp
  have ho : star ((offDiagonal (gap T i) : ℂ)) =
      (offDiagonal (gap T i) : ℂ) := by simp
  have hdiag :
      star (if U = T then (((gap T i : ℤ) : ℂ)⁻¹) else 0) =
        (if U = T then (((gap T i : ℤ) : ℂ)⁻¹) else 0) := by
    split_ifs <;> simp [hg]
  have hoff :
      star (if SwapRel i U T then (offDiagonal (gap T i) : ℂ) else 0) =
        (if SwapRel i U T then (offDiagonal (gap T i) : ℂ) else 0) := by
    split_ifs <;> simp [ho]
  simpa only [generator, star_add, hdiag, hoff]

private theorem generatorNat_real {n : ℕ} (lam : Shape n) (i : ℕ)
    (U T : Tableau lam) :
    star (generatorNat lam i U T) = generatorNat lam i U T := by
  by_cases h : i + 1 < n
  · simpa [generatorNat, h] using
      generator_real lam
        ⟨⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩, h⟩ U T
  · simp [generatorNat, h, Matrix.one_apply]

private theorem matrix_mul_real {A : Type*} [Fintype A]
    (X Y : Matrix A A ℂ)
    (hX : ∀ i j, star (X i j) = X i j)
    (hY : ∀ i j, star (Y i j) = Y i j) :
    ∀ i j, star ((X * Y) i j) = (X * Y) i j := by
  classical
  intro i j
  simp only [Matrix.mul_apply, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [star_mul, hX, hY, mul_comm]

private theorem evalMatrixWord_real {n : ℕ} (lam : Shape n)
    (w : List ℕ) :
    ∀ U T, star (evalMatrixWord lam w U T) =
      evalMatrixWord lam w U T := by
  induction w with
  | nil =>
      intro U T
      simp [evalMatrixWord, Matrix.one_apply]
  | cons i w ih =>
      intro U T
      have h := matrix_mul_real (generatorNat lam i)
        (evalMatrixWord lam w) (generatorNat_real lam i) ih U T
      simpa [evalMatrixWord] using h

/-- The actual bubble-word Young matrix has real entries. -/
theorem youngRep_real {n : ℕ} (lam : Shape n)
    (g : Equiv.Perm (Fin n)) (U T : Tableau lam) :
    star (youngRep lam g U T) = youngRep lam g U T :=
  evalMatrixWord_real lam (bubbleWord g) U T

/-- The literal DRE5 product-sector coefficient is real. -/
theorem productRep_real {k l : ℕ} (α : Label k l)
    (g : Group k l) (a b : Multiplicity α) :
    star (productRep α g a b) = productRep α g a b := by
  simp [productRep, star_mul, youngRep_real, mul_comm]

end C126YoungProduct
