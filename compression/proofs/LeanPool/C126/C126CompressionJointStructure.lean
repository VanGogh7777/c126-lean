module

public import LeanPool.C126.C126CompressionEntropyTransport
public import LeanPool.C126.C126CompressedActualCyclicProtocol
public import LeanPool.C126.C126TraceNormProducts

@[expose] public section


noncomputable section
namespace C126CompressionJointStructure
open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126QuantumEntropy C126QuantumEntropy.FlaggedBlockDraft
open C126CompressionEntropyTransport C126FiniteBlockCodec
open C126MatrixUnitCommutantCodec C126TraceNormProducts
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {J W : Type} [Fintype J] [Fintype W]
variable (V M : J → Type) [∀ a, Fintype (V a)] [∀ a, Fintype (M a)]

/-- Pure reassociation; the external reference is retained in each block. -/
def mixedJointEquiv : (W × Old V M) ≃ Old (fun a => W × V a) M where
  toFun := fun ⟨w,⟨a,⟨v,b⟩⟩⟩ => ⟨a,⟨⟨w,v⟩,b⟩⟩
  invFun := fun ⟨a,⟨⟨w,v⟩,b⟩⟩ => ⟨w,⟨a,⟨v,b⟩⟩⟩
  left_inv := by rintro ⟨w,a,v,b⟩; rfl
  right_inv := by rintro ⟨a,⟨w,v⟩,b⟩; rfl

lemma jointMixedBlock_reindex
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ) :
    jointMixedBlock V M (fun r s a => Matrix.of (fun v w => X a (r,v) (s,w))) =
      (mixedBlock (fun a => W × V a) M X).submatrix
        (mixedJointEquiv V M) (mixedJointEquiv V M) := by
  ext ⟨r,a,v,b⟩ ⟨s,c,w,d⟩
  by_cases hac : a = c
  · subst c
    simp [jointMixedBlock, Matrix.submatrix, mixedJointEquiv, mixedBlock_same]
  · simp [jointMixedBlock, Matrix.submatrix, mixedJointEquiv, mixedBlock_other, hac]

lemma jointEncode_mixedBlock [∀ a, Nonempty (M a)]
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ) :
    amplify (encode V M)
        (jointMixedBlock V M (fun r s a => Matrix.of (fun v w => X a (r,v) (s,w)))) =
      Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a))) := by
  ext ⟨r,a,v⟩ ⟨s,c,w⟩
  change encode V M (mixedBlock V M (fun a => Matrix.of (fun v w => X a (r,v) (s,w)))) ⟨a,v⟩ ⟨c,w⟩ = _
  rw [encode_mixedBlock]
  by_cases hac : a = c
  · subst c; simp [encRep, jointDiagonal]
  · simp [encRep, jointDiagonal, Matrix.blockDiagonal'_apply, hac]

lemma leftTrace_jointMixedBlock
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ) :
    Matrix.of (leftTrace (jointMixedBlock V M (fun r s a => Matrix.of (fun v w => X a (r,v) (s,w))))) =
      mixedBlock V M (fun a => Matrix.of (leftTrace (Matrix.of.symm (X a)))) := by
  ext ⟨a,v,b⟩ ⟨c,w,d⟩
  by_cases hac : a = c
  · subst c
    simp only [Matrix.of_apply, leftTrace, jointMixedBlock, mixedBlock_same]
    rw [Finset.mul_sum]
    simp only [Finset.sum_mul, Matrix.of_symm_apply]
  · simp [Matrix.of_apply, leftTrace, jointMixedBlock, mixedBlock_other, hac]

lemma leftTrace_jointDiagonal
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ) :
    Matrix.of (leftTrace (jointDiagonal (fun a => Matrix.of.symm (X a)))) = encRep V (fun a => Matrix.of (leftTrace (Matrix.of.symm (X a)))) := by
  rw [C126TypedCyclicDraft.leftTrace_jointDiagonal]
  ext ⟨a,v⟩ ⟨c,w⟩
  by_cases hac : a = c
  · subst c; simp [C126TypedCyclicDraft.diagonal, encRep]
  · simp [C126TypedCyclicDraft.diagonal, encRep, Matrix.blockDiagonal'_apply, hac]


end C126CompressionJointStructure
