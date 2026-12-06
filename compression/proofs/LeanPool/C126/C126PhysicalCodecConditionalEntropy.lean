module

public import LeanPool.C126.C126CodecConditionalEntropy

@[expose] public section


/-! Exact conditional-entropy preservation for the literal matrix-unit codec.
The whole reference is kept. Every retained range may be zero dimensional. -/
noncomputable section
namespace C126PhysicalCodecConditionalEntropy
open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126QuantumEntropy C126QuantumEntropy.FlaggedBlockDraft
open C126CompressionEntropyTransport C126CompressionJointStructure C126CodecConditionalEntropy
open C126FiniteBlockCodec C126MatrixUnitCommutantCodec
open C126PhysicalFlaggedChannels C126FlaggedPhysicalTwirlCodec
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {J H W : Type} [Fintype J] [Fintype H] [Fintype W]
variable (V M : J → Type) [∀ a, Fintype (V a)] [∀ a, Fintype (M a)]
variable (F : ∀ a, M a → M a → Rect H H) (hF : MatrixUnits M F)
variable (t : ∀ a, M a) (C : ∀ a, Rect H (V a))
variable (hCiso : ∀ a, (C a)ᴴ * C a = 1)
variable (hCrange : ∀ a, C a * (C a)ᴴ = F a (t a) (t a))

/-- Actual retained reference block: every off-diagonal reference coefficient
is transformed by the same accepted multiplicity partial trace. -/
def retainedJoint (X : Rect (W × H) (W × H)) (a : J) :
    Rect (W × V a) (W × V a) :=
  Matrix.of fun x y => retained F t C
    (Matrix.of fun h k => X (x.1,h) (y.1,k)) a x.2 y.2

lemma jointCoordinates_eq_amplify (X : Rect (W × H) (W × H)) :
    jointCoordinates F t C X = amplify (conjugateLinear (synthesis F t C)ᴴ) X := by
  ext x y
  change ((synthesis F t C)ᴴ * (Matrix.of fun h k => X (x.1,h) (y.1,k)) * synthesis F t C) x.2 y.2 =
    ((synthesis F t C)ᴴ * (Matrix.of fun h k => X (x.1,h) (y.1,k)) * (synthesis F t C)ᴴᴴ) x.2 y.2
  rw [Matrix.conjTranspose_conjTranspose]

lemma retainedJoint_positive (X : Rect (W × H) (W × H)) (hX : X.PosSemidef)
    (a : J) : (retainedJoint V M F t C X a).PosSemidef := by
  have hZ := conjugate_amplified_positive (synthesis F t C)ᴴ X hX
  have he : retainedJoint V M F t C X a =
      ∑ b : M a, (amplify (conjugateLinear (synthesis F t C)ᴴ) X).submatrix
        (fun x : W × V a => (x.1, oldEmbedding V M a b x.2))
        (fun x : W × V a => (x.1, oldEmbedding V M a b x.2)) := by
    ext x y
    simp [retainedJoint, retained, Matrix.sum_apply, amplify, conjugateLinear, coordinates]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ => hZ.submatrix _)

include hF hCiso hCrange in
/-- Exact referencewise compression preserves the conditional entropy on the
matrix-unit commutant. Algebraic commutation is the only block-shape premise. -/
theorem conditionalEntropy_commutant_codec [∀ a, Nonempty (M a)]
    (X : Rect (W × H) (W × H)) (hX : X.PosSemidef)
    (hcomm : ∀ r s a b c,
      (Matrix.of fun h k => X (r,h) (s,k)) * F a b c =
        F a b c * (Matrix.of fun h k => X (r,h) (s,k))) :
    conditionalEntropy (amplify (encode V M) (jointCoordinates F t C X)) = conditionalEntropy X := by
  let B := retainedJoint V M F t C X
  have hB : ∀ a, (B a).PosSemidef := retainedJoint_positive V M F t C X hX
  have he := jointCoordinates_eq_jointMixedBlock F hF t C hCiso hCrange X hcomm
  have he' : jointCoordinates F t C X =
      jointMixedBlock V M (fun r s a => Matrix.of (fun v w => B a (r,v) (s,w))) := he
  rw [he', jointEncode_mixedBlock]
  rw [← conditionalEntropy_jointMixedBlock V M B hB, ← he']
  rw [jointCoordinates_eq_amplify]
  apply conditionalEntropy_amplify_isometry _ _ X hX
  have hU := synthesis_coisometry F hF t C hCrange
  ext x y
  by_cases hxy : x = y <;> simpa [Matrix.conjTranspose_conjTranspose, Matrix.one_apply, hxy] using
    congrArg (fun Z => Z x y) hU

variable {S T : Type} [Fintype S] [Fintype T]

/-- Literal physical canonical sector codec, including empty projector ranges. -/
theorem conditionalEntropy_sectorEncode
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a)
    (X : Rect (W × Sector S T m j) (W × Sector S T m j)) (hX : X.PosSemidef)
    (hcomm : ∀ r s a b c,
      (Matrix.of fun h k => X (r,h) (s,k)) * units (S := S) (T := T) m j a b c =
        units (S := S) (T := T) m j a b c * (Matrix.of fun h k => X (r,h) (s,k))) :
    conditionalEntropy (amplify (sectorEncode m j t) X) = conditionalEntropy X := by
  haveI : ∀ a : C126YoungProduct.Label j.val (m-j.val), Nonempty (C126YoungProduct.Multiplicity a) :=
    fun a => ⟨t a⟩
  exact conditionalEntropy_commutant_codec
    (RetainedIndex (S := S) (T := T) m j t) C126YoungProduct.Multiplicity
    (units (S := S) (T := T) m j) (units_laws m j) t (columns m j t)
    (Canonical.rangeFrame_isometry _ (units_laws m j) t)
    (Canonical.rangeFrame_range _ (units_laws m j) t) X hX hcomm

/-- Cyclic flags combine the exact sector equalities as unnormalized blocks. -/
theorem conditionalEntropy_flaggedEncode_jointDiagonal
    (m : ℕ) (t : Anchors m)
    (b : ∀ j : Fin (m+1), Rect (W × Sector S T m j) (W × Sector S T m j))
    (hb : ∀ j, (b j).PosSemidef)
    (hcomm : ∀ j r s a c d,
      (Matrix.of fun h k => b j (r,h) (s,k)) * units (S := S) (T := T) m j a c d =
        units (S := S) (T := T) m j a c d * (Matrix.of fun h k => b j (r,h) (s,k))) :
    conditionalEntropy (amplify (flaggedEncode m t)
      (Matrix.of (jointDiagonal (fun j => Matrix.of.symm (b j))))) =
    conditionalEntropy (Matrix.of (jointDiagonal (fun j => Matrix.of.symm (b j)))) := by
  have he : amplify (flaggedEncode m t)
      (Matrix.of (jointDiagonal (fun j => Matrix.of.symm (b j)))) =
      Matrix.of (jointDiagonal (fun j => Matrix.of.symm (amplify (sectorEncode m j (t j)) (b j)))) := by
    ext ⟨r,j,x⟩ ⟨s,k,y⟩
    by_cases hjk : j = k
    · subst k
      simp only [amplify, Matrix.of_apply, flaggedEncode, C126TypedCyclicDraft.diagonal,
        jointDiagonal, dite_true]
      rfl
    · simp [amplify, flaggedEncode, C126TypedCyclicDraft.diagonal, jointDiagonal, hjk]
  rw [he, conditionalEntropy_jointDiagonal _ _
    (fun j => sectorEncode_amplified_positive m j (t j) (b j) (hb j)),
    conditionalEntropy_jointDiagonal _ b hb]
  apply Finset.sum_congr rfl
  intro j _
  exact conditionalEntropy_sectorEncode m j (t j) (b j) (hb j) (hcomm j)

end C126PhysicalCodecConditionalEntropy
