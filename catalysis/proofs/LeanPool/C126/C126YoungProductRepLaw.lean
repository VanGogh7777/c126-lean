module

public import LeanPool.C126.C126YoungProductAverage

@[expose] public section


/-! Literal multiplication law for the DRE5 product Young representation. -/
noncomputable section
namespace C126YoungProduct
open C126YoungOrthogonal
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable

theorem productRep_kronecker {k l : ℕ} (α : Label k l)
    (g : Group k l) :
    productRep α g = youngRep α.1 g.1 ⊗ₖ youngRep α.2 g.2 := by
  rfl

theorem productRep_one {k l : ℕ} (α : Label k l) :
    productRep α (1 : Group k l) = 1 := by
  rw [productRep_kronecker]
  simp [youngRep_one]

theorem productRep_mul {k l : ℕ} (α : Label k l)
    (g h : Group k l) :
    productRep α (g * h) = productRep α g * productRep α h := by
  simp only [productRep_kronecker, Prod.fst_mul, Prod.snd_mul, youngRep_mul]
  exact Matrix.mul_kronecker_mul _ _ _ _

end C126YoungProduct
