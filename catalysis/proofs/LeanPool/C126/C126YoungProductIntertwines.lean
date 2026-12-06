module

public import LeanPool.C126.C126YoungProductRepLaw

@[expose] public section


/-! The literal product coefficient average intertwines the two actual
Young product representations. This is the source C13--C14 averaging step,
not orthogonality or Fourier completeness. -/
noncomputable section
namespace C126YoungProduct
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

theorem productRep_adjoint_inverse {k l : ℕ} (α : Label k l)
    (g : Group k l) :
    (productRep α g)ᴴ = productRep α g⁻¹ := by
  ext a b
  simpa only [Matrix.conjTranspose_apply] using
    productRep_coeffAdjoint α g b a

theorem productCoefficientAverage_intertwines {k l : ℕ}
    (α β : Label k l) (b : Multiplicity α) (d : Multiplicity β)
    (h : Group k l) :
    productRep β h * productCoefficientAverage α β b d =
      productCoefficientAverage α β b d * productRep α h := by
  classical
  let E : Matrix (Multiplicity β) (Multiplicity α) ℂ := rectangularUnit b d
  have hreindex :
      (∑ g : Group k l,
        productRep β (h * g) * E * productRep α g⁻¹) =
      (∑ g : Group k l,
        productRep β g * E * productRep α (g⁻¹ * h)) := by
    have hs := (Equiv.sum_comp (Equiv.mulLeft h)
      (fun g : Group k l => productRep β g * E * productRep α (g⁻¹ * h)))
    calc
      (∑ g : Group k l,
        productRep β (h * g) * E * productRep α g⁻¹) =
          ∑ g : Group k l,
            productRep β (h * g) * E * productRep α ((h * g)⁻¹ * h) := by
              apply Finset.sum_congr rfl
              intro g _
              simp [mul_inv_rev, mul_assoc]
      _ = ∑ g : Group k l,
            productRep β g * E * productRep α (g⁻¹ * h) := by
              have he (g : Group k l) : (Equiv.mulLeft h) g = h * g := rfl
              simpa only [he] using hs
  calc
    productRep β h * productCoefficientAverage α β b d =
        ∑ g : Group k l,
          productRep β (h * g) * E * productRep α g⁻¹ := by
            simp only [productCoefficientAverage, Matrix.mul_sum]
            apply Finset.sum_congr rfl
            intro g _
            dsimp [E]
            simp only [productRep_mul, productRep_adjoint_inverse, Matrix.mul_assoc]
    _ = ∑ g : Group k l,
          productRep β g * E * productRep α (g⁻¹ * h) := hreindex
    _ = productCoefficientAverage α β b d * productRep α h := by
          simp only [productCoefficientAverage, Matrix.sum_mul]
          apply Finset.sum_congr rfl
          intro g _
          dsimp [E]
          simp only [productRep_mul, productRep_adjoint_inverse, Matrix.mul_assoc]

end C126YoungProduct
