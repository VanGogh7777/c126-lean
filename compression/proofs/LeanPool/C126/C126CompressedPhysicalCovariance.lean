module

public import LeanPool.C126.C126PhysicalRetainedAction

@[expose] public section


/-! All-input physical covariance of the same composed compressed protocol. -/
noncomputable section
set_option maxHeartbeats 400000
namespace C126CompressedPhysicalCovariance
open C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126CompressedActualCyclicProtocol C126PhysicalTransportedCovariance C126PhysicalRetainedAction
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization C126TypedCyclicActualCovariance
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable

/-- The arbitrary joint matrix is the sum of all reference matrix units tensored
with their full physical coefficient matrices; off-diagonal coefficients remain. -/
theorem reference_expansion {A W : Type} [Fintype W]
    (X : Rect (W × A) (W × A)) :
    X = ∑ w : W, ∑ v : W, (Matrix.single w v (1 : ℂ)) ⊗ₖ
      (Matrix.of (fun a b => X (w,a) (v,b))) := by
  ext ⟨w,a⟩ ⟨v,b⟩
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]

theorem amplify_kronecker {A B W : Type} (f : Rect A A →ₗ[ℂ] Rect B B)
    (U : Rect W W) (X : Rect A A) :
    amplify f (U ⊗ₖ X) = U ⊗ₖ f X := by
  ext ⟨w,a⟩ ⟨v,b⟩
  exact congrArg (fun Z => Z a b) (map_smul f (U w v) X)

theorem linear_eq_on_kronecker {A W B : Type} [Fintype W]
    (L R : Rect (W × A) (W × A) →ₗ[ℂ] Rect B B)
    (h : ∀ (K : Rect W W) (Y : Rect A A), L (K ⊗ₖ Y) = R (K ⊗ₖ Y))
    (X : Rect (W × A) (W × A)) : L X=R X := by
  rw [reference_expansion X]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  exact h _ _

/-- Covariance of a catalyst channel lifts under the actual external physical
action, by complex linearity on every reference matrix unit. -/
theorem amplify_tensor_covariance {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    (f : Rect A A →ₗ[ℂ] Rect B B) (U : Rect W W) (V : Rect A A) (Z : Rect B B)
    (hf : ∀ X, f (V*X*Vᴴ)=Z*f X*Zᴴ)
    (X : Rect (W × A) (W × A)) :
    amplify f ((U⊗ₖV)*X*(U⊗ₖV)ᴴ) = (U⊗ₖZ)*amplify f X*(U⊗ₖZ)ᴴ := by
  change ((amplifyLinear f).comp (conjugateLinear (U⊗ₖV))) X =
    ((conjugateLinear (U⊗ₖZ)).comp (amplifyLinear f)) X
  apply linear_eq_on_kronecker
  intro K Y
  change amplify f ((U⊗ₖV)*(K⊗ₖY)*(U⊗ₖV)ᴴ) =
    (U⊗ₖZ)*amplify f (K⊗ₖY)*(U⊗ₖZ)ᴴ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    amplify_kronecker, hf, amplify_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

variable {S T : Type} [Fintype S] [Fintype T]

def compressedSourceAction (US : Mat S) (UT : Mat T) (m : ℕ) (t : Anchors m) :=
  Matrix.of US ⊗ₖ encodedCatalystAction US UT m t

def compressedTargetAction (US : Mat S) (UT : Mat T) (m : ℕ) (t : Anchors m) :=
  Matrix.of UT ⊗ₖ encodedCatalystAction US UT m t

theorem decoder_source_covariance (US : Mat S) (UT : Mat T) (m : ℕ) (t : Anchors m)
    (X : Rect (S × Encoded (S := S) (T := T) m t) (S × Encoded (S := S) (T := T) m t)) :
    amplify (flaggedDecode m t) (compressedSourceAction US UT m t * X *
      (compressedSourceAction US UT m t)ᴴ) =
      Matrix.of (sourceAction US UT m) * amplify (flaggedDecode m t) X *
        (Matrix.of (sourceAction US UT m))ᴴ := by
  have h := amplify_tensor_covariance (flaggedDecoder (S := S) (T := T) m t)
    (Matrix.of US) (encodedCatalystAction US UT m t) (Matrix.of (catalystAction US UT m))
    (fun Z => flaggedDecode_covariance US UT m t Z) X
  exact h

theorem encoder_target_covariance (US : Mat S) (UT : Mat T) (m : ℕ) (t : Anchors m)
    (X : Rect (T × Cat S T m) (T × Cat S T m)) :
    amplify (flaggedEncode m t) (Matrix.of (targetAction US UT m) * X *
      (Matrix.of (targetAction US UT m))ᴴ) =
      compressedTargetAction US UT m t * amplify (flaggedEncode m t) X *
        (compressedTargetAction US UT m t)ᴴ := by
  have he : flaggedEncode (S := S) (T := T) m t = flaggedEncoder m t := by
    funext Z; exact (flaggedEncoder_eq m t Z).symm
  rw [he]
  exact amplify_tensor_covariance (flaggedEncoder (S := S) (T := T) m t)
    (Matrix.of UT) (Matrix.of (catalystAction US UT m)) (encodedCatalystAction US UT m t)
    (by intro Z; simpa only [flaggedEncoder_eq] using flaggedEncode_covariance US UT m t Z) X

/-- Covariance of the original actual n-copy channel implies covariance of the
SAME compressed protocol under its constructed physical collective action. -/
theorem compressedProtocol_covariance (US : Mat S) (UT : Mat T) (m : ℕ) (t : Anchors m)
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : ∀ X, F (ad (power US (m+1)) X) = ad (power UT (m+1)) (F X))
    (X : Rect (S × Encoded (S := S) (T := T) m t) (S × Encoded (S := S) (T := T) m t)) :
    compressedProtocol m t F (compressedSourceAction US UT m t * X *
      (compressedSourceAction US UT m t)ᴴ) =
      compressedTargetAction US UT m t * compressedProtocol m t F X *
        (compressedTargetAction US UT m t)ᴴ := by
  unfold compressedProtocol
  rw [decoder_source_covariance]
  have he : Matrix.of.symm (Matrix.of (sourceAction US UT m) *
      amplify (flaggedDecode m t) X * (Matrix.of (sourceAction US UT m))ᴴ) =
      ad (sourceAction US UT m) (Matrix.of.symm (amplify (flaggedDecode m t) X)) := by
    apply Matrix.of.injective
    rw [Matrix.of.apply_symm_apply, matrix_ad, Matrix.of.apply_symm_apply]
  rw [he, actualCyclicMap_covariance US UT m F hF, matrix_ad, encoder_target_covariance]

end C126CompressedPhysicalCovariance
