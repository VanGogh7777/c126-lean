module

public import LeanPool.C126.C126YoungFourierCompleteness

@[expose] public section


/-!
# Actual emitted-reference joint codec corollary

The matrix units are proved from actual Young/product completeness in the
imported module. Canonical retained indices are the finite actual projector
ranges; empty ranges are allowed. This is referencewise exact recovery for
the actual jointBlock, not an all-input flag pinching or twirl theorem.
-/
noncomputable section
namespace C126YoungProduct
open C126YoungOrthogonal C126PhysicalFourierUnits
open C126MatrixUnitCommutantCodec C126FiniteBlockCodec
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Actual P5 and actual emitted-reference commutation construct the accepted
finite codec and recover jointBlock. The tableau anchor is free; no physical
nonzero-range assumption is required. -/
theorem sector_physicalFourier_joint_recovery {S T Q : Type}
    [Fintype S] [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : C126TypedCyclicDraft.Mat S) (theta : Q → C126TypedCyclicDraft.Mat T)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : Label j.val (m-j.val), Multiplicity alpha) :
    let F := fun alpha : Label j.val (m-j.val) =>
      physicalFourier (S := S) (T := T) m j (productRep alpha)
    let hF := sector_physicalFourier_matrixUnits (S := S) (T := T) m j
    jointUncoordinates F t (Canonical.rangeFrame F hF t)
      (amplify (decode (Canonical.retainedIndex F hF t) Multiplicity)
        (amplify (encode (Canonical.retainedIndex F hF t) Multiplicity)
          (jointCoordinates F t (Canonical.rangeFrame F hF t)
            (jointBlock E rho theta m j)))) = jointBlock E rho theta m j := by
  classical
  dsimp only
  apply Canonical.physical_joint_recovery
  intro r s alpha a b
  exact (physicalFourier_jointBlock_commutes m j E rho theta
    (productRep alpha) a b r s).symm

end C126YoungProduct
