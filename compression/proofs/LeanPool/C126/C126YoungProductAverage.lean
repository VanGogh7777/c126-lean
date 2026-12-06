module

public import LeanPool.C126.C126YoungProductReal

@[expose] public section


/-! The literal product-sector coefficient average and its entry orientation.
This is the finite entry identity behind source C13–C14, not orthogonality. -/
noncomputable section
namespace C126YoungProduct
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

def rectangularUnit {A B : Type*} [Fintype A] [Fintype B]
    (b : A) (d : B) : Matrix B A ℂ :=
  Matrix.of (fun x y => if x = d ∧ y = b then 1 else 0)

def productCoefficientAverage {k l : ℕ} (α β : Label k l)
    (b : Multiplicity α) (d : Multiplicity β) :
    Matrix (Multiplicity β) (Multiplicity α) ℂ :=
  ∑ g : Group k l,
    productRep β g * rectangularUnit b d * (productRep α g)ᴴ

theorem productCoefficientAverage_apply {k l : ℕ} (α β : Label k l)
    (a b : Multiplicity α) (c d : Multiplicity β) :
    productCoefficientAverage α β b d c a =
      ∑ g : Group k l,
        star (productRep α g a b) * productRep β g c d := by
  classical
  simp only [productCoefficientAverage, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  have hinner (j : Multiplicity α) :
      (∑ x : Multiplicity β,
        if j = b ∧ x = d then productRep β g c x else 0) =
      if j = b then productRep β g c d else 0 := by
    by_cases hj : j = b
    · simp [hj]
    · simp [hj]
  simp [rectangularUnit, Matrix.mul_apply, Matrix.conjTranspose_apply,
    and_comm, hinner, mul_comm]

end C126YoungProduct
