module

public import LeanPool.C126.C126CompressionJointStructure
public import LeanPool.C126.C126CodecBlockEntropy

@[expose] public section


noncomputable section
namespace C126CodecConditionalEntropy
open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126QuantumEntropy C126QuantumEntropy.FlaggedBlockDraft
open C126CompressionEntropyTransport C126CompressionJointStructure
open C126FiniteBlockCodec C126MatrixUnitCommutantCodec C126TraceNormProducts
open C126CodecBlockEntropy
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {J W : Type} [Fintype J] [Fintype W]
variable (V M : J → Type) [∀ a, Fintype (V a)] [∀ a, Fintype (M a)]

lemma entropy_jointDiagonal
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ)
    (hX : ∀ a, (X a).PosSemidef) :
    entropy (Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a)))) = ∑ a, entropy (X a) := by
  have he : Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a))) =
      (Matrix.blockDiagonal' X).submatrix jointIndexEquiv jointIndexEquiv := by
    ext ⟨r,a,v⟩ ⟨s,c,w⟩
    by_cases hac : a = c
    · subst c; simp [jointDiagonal, Matrix.submatrix, jointIndexEquiv]
    · simp [jointDiagonal, Matrix.submatrix, jointIndexEquiv, Matrix.blockDiagonal'_apply, hac]
  have hp := posSemidef_blockDiagonal X hX
  have h := entropy_submatrix_equiv jointIndexEquiv (Matrix.blockDiagonal' X) hp.isHermitian
  have hb := entropy_blockDiagonal (fun a => W × V a) X (fun a => (hX a).isHermitian)
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical] at hb h
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical]
  rw [he]
  exact h.trans hb

lemma conditionalEntropy_jointDiagonal
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ)
    (hX : ∀ a, (X a).PosSemidef) :
    conditionalEntropy (Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a)))) =
      ∑ a, conditionalEntropy (X a) := by
  have hs := entropy_jointDiagonal V X hX
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical] at hs
  have hm := entropy_blockDiagonal V (fun a => Matrix.of (leftTrace (Matrix.of.symm (X a))))
    (fun a => (leftTrace_posSemidef (X a) (hX a)).isHermitian)
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical] at hm
  have heMarg : Matrix.of (leftTrace (Matrix.of.symm
      (Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a)))))) =
      Matrix.blockDiagonal' (fun a => Matrix.of (leftTrace (Matrix.of.symm (X a)))) :=
    C126CompressionJointStructure.leftTrace_jointDiagonal V X
  simp only [conditionalEntropy_eq_canonical]
  rw [hs, heMarg, hm, Finset.sum_sub_distrib]

lemma entropy_jointMixedBlock [∀ a, Nonempty (M a)]
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ)
    (hX : ∀ a, (X a).PosSemidef) :
    entropy (jointMixedBlock V M (fun r s a => Matrix.of (fun v w => X a (r,v) (s,w)))) =
      entropy (Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a)))) +
        ∑ a, (Matrix.trace (X a)).re * Real.log (Fintype.card (M a)) := by
  have hp : (mixedBlock (fun a => W × V a) M X).PosSemidef := by
    unfold mixedBlock oldRep
    apply posSemidef_blockDiagonal
    intro a
    apply Matrix.PosSemidef.kronecker
    · change (((Fintype.card (M a) : ℂ)⁻¹) • X a).PosSemidef
      have hs : ((Fintype.card (M a) : ℂ)⁻¹ • X a) =
          ((Fintype.card (M a) : ℝ)⁻¹ : ℝ) • X a := by
        ext i j; simp [Matrix.smul_apply, Complex.real_smul]
      rw [hs]
      exact (hX a).smul (by positivity)
    · exact Matrix.PosSemidef.one
  have he := entropy_submatrix_equiv (mixedJointEquiv V M)
    (mixedBlock (fun a => W × V a) M X) hp.isHermitian
  have hm := entropy_mixedBlock (fun a => W × V a) M X (fun a => (hX a).isHermitian)
  have hb := entropy_blockDiagonal (fun a => W × V a) X (fun a => (hX a).isHermitian)
  have hj := entropy_jointDiagonal V X hX
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical] at hm hb hj
  rw [jointMixedBlock_reindex]
  rw [he]
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical]
  rw [hm]
  change @entropy (Sigma (fun a => W × V a)) _ (fun a b => Classical.propDecidable (a = b))
    (Matrix.blockDiagonal' X) + _ = _
  rw [hb, hj]

/-- The exact mixed multiplicity codec preserves conditional entropy; the
trace-weighted multiplicity entropy cancels even at zero block weights. -/
theorem conditionalEntropy_jointMixedBlock [∀ a, Nonempty (M a)]
    (X : ∀ a, Matrix (W × V a) (W × V a) ℂ)
    (hX : ∀ a, (X a).PosSemidef) :
    conditionalEntropy (jointMixedBlock V M (fun r s a => Matrix.of (fun v w => X a (r,v) (s,w)))) =
      conditionalEntropy (Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a)))) := by
  have hj := entropy_jointMixedBlock V M X hX
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical] at hj
  have hm := entropy_mixedBlock V M
    (fun a => Matrix.of (leftTrace (Matrix.of.symm (X a))))
    (fun a => (leftTrace_posSemidef (X a) (hX a)).isHermitian)
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical] at hm
  have ht (a : J) : Matrix.trace (Matrix.of (leftTrace (Matrix.of.symm (X a)))) = Matrix.trace (X a) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.of_symm_apply, leftTrace, Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp_rw [ht] at hm
  have heOld : Matrix.of (leftTrace (Matrix.of.symm
      (jointMixedBlock V M (fun r s a => Matrix.of (fun v w => X a (r,v) (s,w)))))) =
      mixedBlock V M (fun a => Matrix.of (leftTrace (Matrix.of.symm (X a)))) :=
    C126CompressionJointStructure.leftTrace_jointMixedBlock V M X
  have heNew : Matrix.of (leftTrace (Matrix.of.symm
      (Matrix.of (jointDiagonal (fun a => Matrix.of.symm (X a)))))) =
      encRep V (fun a => Matrix.of (leftTrace (Matrix.of.symm (X a)))) :=
    C126CompressionJointStructure.leftTrace_jointDiagonal V X
  simp only [conditionalEntropy_eq_canonical]
  rw [hj, heOld, heNew, hm]
  ring

end C126CodecConditionalEntropy
