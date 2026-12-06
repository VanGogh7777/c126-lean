module

public import LeanPool.C126.C126SectorPermutationRepresentation

@[expose] public section


/-! A physical Fourier operator on the accepted typed cyclic sector representation.
The only coefficient premise in the adjoint theorem is the inverse-adjoint identity
that Young's orthogonal representation must supply. -/
noncomputable section
namespace C126PhysicalFourierUnits
open C126SectorPermutationRepresentation
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {S T A : Type} [Fintype S] [Fintype T] [Fintype A]
variable (m : ℕ) (j : Fin (m+1))

/-- The imported DRE4 Fourier formula, instantiated on the actual saved-sector
permutation matrices. `D` is the still-to-be-formalized Young representation. -/
def physicalFourier (D : SectorGroup m j → Matrix A A ℂ) (a b : A) :
    Matrix (C126TypedCyclicDraft.Sector S T m j)
      (C126TypedCyclicDraft.Sector S T m j) ℂ :=
  ((Fintype.card A : ℂ) / (Fintype.card (SectorGroup m j) : ℂ)) •
    ∑ g : SectorGroup m j, star (D g a b) • physicalP S T m j g

/-- The inverse-adjoint coefficient identity supplied by a unitary Young matrix. -/
def CoeffAdjoint (D : SectorGroup m j → Matrix A A ℂ) : Prop :=
  ∀ g a b, star (D g a b) = D g⁻¹ b a

/-- The inverse-adjoint coefficient law follows from matrix unitarity and
the group inverse law. This isolates the Young representation obligation. -/
theorem coeffAdjoint_of_unitary (D : SectorGroup m j → Matrix A A ℂ)
    (hunit : ∀ g, (D g)ᴴ = D g⁻¹) : CoeffAdjoint m j D := by
  intro g a b
  have h := congrArg (fun M : Matrix A A ℂ => M b a) (hunit g)
  simpa only [Matrix.conjTranspose_apply] using h

/-- Fourier adjoint over the actual sector action; no MatrixUnits or twirl premise. -/
theorem physicalFourier_adjoint (D : SectorGroup m j → Matrix A A ℂ)
    (hD : CoeffAdjoint m j D) (a b : A) :
    (physicalFourier (S := S) (T := T) m j D a b)ᴴ =
      physicalFourier (S := S) (T := T) m j D b a := by
  classical
  unfold physicalFourier
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hc : star ((Fintype.card A : ℂ) /
      (Fintype.card (SectorGroup m j) : ℂ)) =
      (Fintype.card A : ℂ) / (Fintype.card (SectorGroup m j) : ℂ) := by simp
  rw [hc]
  congr 1
  simp_rw [Matrix.conjTranspose_smul, physicalP_adjoint_inverse]
  simp only [star_star]
  rw [← Equiv.sum_comp (Equiv.inv (SectorGroup m j))
    (fun g => D g a b • physicalP S T m j g⁻¹)]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Equiv.inv_apply, inv_inv]
  rw [hD g b a]

/-- Every actual emitted-reference block commutes with the source's Fourier
operator, for any coefficient family `D`. This uses the accepted physical
permutation commutation theorem rather than a synthetic Schur model. -/
theorem physicalFourier_jointBlock_commutes {Q : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : C126TypedCyclicDraft.Mat S)
    (theta : Q → C126TypedCyclicDraft.Mat T)
    (D : SectorGroup m j → Matrix A A ℂ)
    (a b : A) (t u : T) :
    physicalFourier (S := S) (T := T) m j D a b *
        Matrix.of (fun x y => C126TypedCyclicDraft.jointBlock E rho theta m j (t,x) (u,y)) =
      Matrix.of (fun x y => C126TypedCyclicDraft.jointBlock E rho theta m j (t,x) (u,y)) *
        physicalFourier (S := S) (T := T) m j D a b := by
  classical
  unfold physicalFourier
  simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (star (D g a b) • ·)
    (C126TypedCyclicPermutationSymmetry.jointBlock_reference_commutes
      E rho theta m j g.1 g.2 t u)

end C126PhysicalFourierUnits
