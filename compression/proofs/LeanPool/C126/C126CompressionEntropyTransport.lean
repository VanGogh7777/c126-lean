module

public import LeanPool.C126.C126QuantumPurificationComplementarityDraft
public import LeanPool.C126.C126CodecBlockEntropy
public import LeanPool.C126.C126PhysicalFlaggedChannels
public import LeanPool.C126.C126CompressedActualCyclicProtocol
public import LeanPool.C126.C126QuantumEntropyFlaggedBlockDraft

@[expose] public section


noncomputable section
namespace C126CompressionEntropyTransport
open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126QuantumEntropy C126QuantumPurification C126PsdPurification
open C126PhysicalFlaggedChannels C126FlaggedPhysicalTwirlCodec C126CodecBlockEntropy
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
  [DecidableEq A] [DecidableEq B] [DecidableEq W]

theorem entropy_gram_anyDecidable (K : Matrix A B ℂ) :
    entropy (K * Kᴴ) = entropy (Kᴴ * K) := by
  calc
    entropy (K * Kᴴ) = @entropy A _ (fun a b => Classical.propDecidable (a = b)) (K * Kᴴ) :=
      entropy_decidableEq_irrel _ _ _
    _ = @entropy B _ (fun a b => Classical.propDecidable (a = b)) (Kᴴ * K) := entropy_gram K
    _ = entropy (Kᴴ * K) := entropy_decidableEq_irrel _ _ _

/-- Rectangular isometries preserve the actual trace-CFC entropy on every PSD
operator, including singular operators and empty finite coordinate spaces. -/
theorem entropy_isometry (K : Matrix B A ℂ) (hK : Kᴴ * K = 1)
    (X : Matrix A A ℂ) (hX : X.PosSemidef) :
    entropy (K * X * Kᴴ) = entropy X := by
  let P := purificationFactor X
  have hP : P * Pᴴ = X := purificationFactor_factorization X hX
  have hprod : (K * P) * (K * P)ᴴ = K * X * Kᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P, hP]
  rw [← hprod, entropy_gram_anyDecidable]
  have hinner : (K * P)ᴴ * (K * P) = Pᴴ * P := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ, hK, Matrix.one_mul]
  rw [hinner, ← entropy_gram_anyDecidable, hP]

lemma amplifiedKraus_eq (K : Matrix B A ℂ) :
    amplifiedKraus W K = (1 : Matrix W W ℂ) ⊗ₖ K := by
  ext x y
  by_cases h : x.1 = y.1 <;> simp [amplifiedKraus, Matrix.kronecker_apply, Matrix.one_apply, h]

lemma amplifiedKraus_isometry (K : Matrix B A ℂ) (hK : Kᴴ * K = 1) :
    (amplifiedKraus W K)ᴴ * amplifiedKraus W K = 1 := by
  rw [amplifiedKraus_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  simp [hK]

lemma amplify_conjugate_eq (K : Matrix B A ℂ)
    (X : Matrix (W × A) (W × A) ℂ) :
    amplify (conjugateLinear K) X =
      amplifiedKraus W K * X * (amplifiedKraus W K)ᴴ := by
  ext x y
  exact (amplified_conjugate K X x.1 y.1 x.2 y.2).symm

theorem entropy_amplify_isometry (K : Matrix B A ℂ) (hK : Kᴴ * K = 1)
    (X : Matrix (W × A) (W × A) ℂ) (hX : X.PosSemidef) :
    entropy (amplify (conjugateLinear K) X) = entropy X := by
  rw [amplify_conjugate_eq]
  exact entropy_isometry (amplifiedKraus W K) (by
    ext x y
    by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using
      congrArg (fun Z => Z x y) (amplifiedKraus_isometry (W := W) K hK)) X hX

theorem conditionalEntropy_eq_canonical (X : Matrix (W × A) (W × A) ℂ) :
    conditionalEntropy X =
      @entropy (W × A) _ (fun a b => Classical.propDecidable (a = b)) X -
      @entropy A _ (fun a b => Classical.propDecidable (a = b))
        (Matrix.of (leftTrace (Matrix.of.symm X))) := by
  simp only [conditionalEntropy, entropy_decidableEq_canonical]
  rfl

/-- Conditional entropy is invariant under a local rectangular isometry on the
conditioning system. No trace normalization or faithful state is needed. -/
theorem conditionalEntropy_amplify_isometry (K : Matrix B A ℂ) (hK : Kᴴ * K = 1)
    (X : Matrix (W × A) (W × A) ℂ) (hX : X.PosSemidef) :
    conditionalEntropy (amplify (conjugateLinear K) X) = conditionalEntropy X := by
  have hm := C126CompressedActualCyclicProtocol.leftTrace_amplify (conjugateLinear K) X
  have hp := C126QuantumEntropy.FlaggedBlockDraft.leftTrace_posSemidef X hX
  have hs := entropy_amplify_isometry K hK X hX
  have hsm := entropy_isometry K hK _ hp
  simp only [entropy_decidableEq_canonical] at hs hsm
  unfold conditionalEntropy
  simp only [entropy_decidableEq_canonical]
  change @entropy (W × B) _ (fun a b => Classical.propDecidable (a = b)) _ -
    @entropy B _ (fun a b => Classical.propDecidable (a = b))
      (Matrix.of (leftTrace (Matrix.of.symm (amplify (conjugateLinear K) X)))) =
    @entropy (W × A) _ (fun a b => Classical.propDecidable (a = b)) X -
    @entropy A _ (fun a b => Classical.propDecidable (a = b)) (Matrix.of (leftTrace (Matrix.of.symm X)))
  rw [hs, hm]
  exact congrArg (fun r => @entropy (W × A) _ (fun a b => Classical.propDecidable (a = b)) X - r) hsm

end C126CompressionEntropyTransport
