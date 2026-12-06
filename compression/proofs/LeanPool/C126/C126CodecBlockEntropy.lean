module

public import LeanPool.C126.C126QuantumEntropyFlaggedBlockDraft
public import LeanPool.C126.C126FiniteBlockCodec

@[expose] public section


/-!
Actual entropy of arbitrary finite dependent block diagonals and of the codec's
mixed multiplicity blocks. All representation dimensions may vanish. The mixed
multiplicity spaces are nonempty exactly where reciprocal normalization is used.
No positivity, normalization, or full rank is assumed in these algebraic formulas.
-/
noncomputable section
namespace C126CodecBlockEntropy
open C126QuantumEntropy C126QuantumEntropy.FlaggedBlockDraft C126FiniteBlockCodec
open scoped BigOperators Kronecker Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

theorem entropy_decidableEq_irrel {A : Type} [Fintype A]
    (d₁ d₂ : DecidableEq A) (X : Matrix A A ℂ) :
    @entropy A _ d₁ X = @entropy A _ d₂ X := by
  cases Subsingleton.elim d₁ d₂
  rfl

theorem entropy_decidableEq_canonical {A : Type} [Fintype A]
    (d : DecidableEq A) (X : Matrix A A ℂ) :
    @entropy A _ d X = @entropy A _ (fun a b => Classical.propDecidable (a = b)) X :=
  entropy_decidableEq_irrel _ _ _

theorem entropy_spectral {A : Type} [Fintype A] [d : DecidableEq A]
    (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    entropy X = ∑ i, Real.negMulLog (hX.eigenvalues i) := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  exact entropy_eq_spectral_sum X hX

theorem sum_eigenvalues_trace {A : Type} [Fintype A] [d : DecidableEq A]
    (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    (∑ i, hX.eigenvalues i) = (Matrix.trace X).re := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  exact sum_eigenvalues_eq_real_trace X hX

theorem entropy_kronecker {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    entropy (X ⊗ₖ Y) = (Matrix.trace Y).re * entropy X +
      (Matrix.trace X).re * entropy Y := by
  simpa only [entropy_decidableEq_canonical] using entropy_kronecker_hermitian X Y hX hY

variable {J : Type} [Fintype J] [dJ : DecidableEq J] (V M : J → Type)
  [∀ a, Fintype (V a)] [∀ a, Fintype (M a)]
  [dV : ∀ a, DecidableEq (V a)] [dM : ∀ a, DecidableEq (M a)]

def blockDiagonalUnitary (U : ∀ a, Matrix.unitaryGroup (V a) ℂ) :
    Matrix.unitaryGroup (Σ a, V a) ℂ := by
  refine ⟨Matrix.blockDiagonal' (fun a => (U a : Matrix (V a) (V a) ℂ)), ?_⟩
  rw [Unitary.mem_iff]
  constructor <;> simp only [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul]
  · convert Matrix.blockDiagonal'_one (m' := V) (α := ℂ) using 1
    congr 1
    funext a
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Pi.one_apply] using Unitary.coe_star_mul_self (U a)
  · convert Matrix.blockDiagonal'_one (m' := V) (α := ℂ) using 1
    congr 1
    funext a
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Pi.one_apply] using Unitary.coe_mul_star_self (U a)

theorem blockDiagonal_unitary_diagonalization
    (U : ∀ a, Matrix.unitaryGroup (V a) ℂ) (v : ∀ a, V a → ℝ) :
    Matrix.blockDiagonal' (fun a => Unitary.conjStarAlgAut ℂ _ (U a) (realDiagonal (v a))) =
      Unitary.conjStarAlgAut ℂ _ (blockDiagonalUnitary V U)
        (realDiagonal (fun av : Σ a, V a => v av.1 av.2)) := by
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  change Matrix.blockDiagonal' (fun a => (U a : Matrix (V a) (V a) ℂ) * realDiagonal (v a) *
      (U a : Matrix (V a) (V a) ℂ)ᴴ) =
    Matrix.blockDiagonal' (fun a => (U a : Matrix (V a) (V a) ℂ)) *
      realDiagonal (fun av : Σ a, V a => v av.1 av.2) *
      (Matrix.blockDiagonal' (fun a => (U a : Matrix (V a) (V a) ℂ)))ᴴ
  have hd : realDiagonal (fun av : Σ a, V a => v av.1 av.2) =
      Matrix.blockDiagonal' (fun a => realDiagonal (v a)) := by
    simp [realDiagonal]
  rw [hd, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul]

theorem entropy_blockDiagonal (X : ∀ a, Matrix (V a) (V a) ℂ)
    (hX : ∀ a, (X a).IsHermitian) :
    entropy (Matrix.blockDiagonal' X) = ∑ a, entropy (X a) := by
  have hx : X = fun a => Unitary.conjStarAlgAut ℂ _ (hX a).eigenvectorUnitary
      (realDiagonal (hX a).eigenvalues) := by
    funext a
    exact (hX a).spectral_theorem
  have hb := congrArg Matrix.blockDiagonal' hx
  rw [hb, blockDiagonal_unitary_diagonalization, entropy_unitary_realDiagonal,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  exact (entropy_spectral _ (hX a)).symm

variable {A : Type} [Fintype A] [DecidableEq A]

theorem entropy_real_smul (p : ℝ) (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    entropy (p • X) = p * entropy X + (Matrix.trace X).re * Real.negMulLog p := by
  have hx : p • X = Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
      (realDiagonal (fun i => p * hX.eigenvalues i)) := by
    rw [conjugate_realDiagonal_smul]
    exact congrArg (fun Z : Matrix A A ℂ => p • Z) hX.spectral_theorem
  rw [hx, entropy_unitary_realDiagonal, sum_negMulLog_scale,
    sum_eigenvalues_trace X hX, ← entropy_spectral X hX]
  ring

theorem entropy_one : entropy (1 : Matrix A A ℂ) = 0 := by
  have hd : (1 : Matrix A A ℂ) = realDiagonal (fun _ => (1 : ℝ)) := by
    simp [realDiagonal]
  rw [hd, entropy, cfc_realDiagonal Real.negMulLog Real.continuous_negMulLog]
  simp [realDiagonal]

/-- The normalizing cardinal cancels exactly, with no state normalization premise. -/
theorem entropy_multiplicity_block [Nonempty A]
    {B : Type} [Fintype B] [DecidableEq B] (X : Matrix B B ℂ) (hX : X.IsHermitian) :
    entropy (((Fintype.card A : ℂ)⁻¹ • X) ⊗ₖ (1 : Matrix A A ℂ)) =
      entropy X + (Matrix.trace X).re * Real.log (Fintype.card A) := by
  let c : ℝ := Fintype.card A
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  have hs : ((Fintype.card A : ℂ)⁻¹ • X) = (c⁻¹ : ℝ) • X := by
    ext i j
    simp [c, Matrix.smul_apply, Complex.real_smul]
  rw [hs, entropy_kronecker _ _
    (hX.smul (IsSelfAdjoint.all (c⁻¹ : ℝ))) (Matrix.isHermitian_one),
    entropy_real_smul _ _ hX, entropy_one]
  simp only [Matrix.trace_one, Complex.natCast_re, mul_zero, add_zero]
  change c * (c⁻¹ * entropy X + (Matrix.trace X).re * Real.negMulLog c⁻¹) = _
  simp only [Real.negMulLog_def]
  rw [Real.log_inv]
  change c * (c⁻¹ * entropy X + (Matrix.trace X).re * (-c⁻¹ * -Real.log c)) =
    entropy X + (Matrix.trace X).re * Real.log c
  field_simp

/-- Exact entropy cost of the discarded maximally mixed multiplicities. -/
theorem entropy_mixedBlock [∀ a, Nonempty (M a)]
    (X : ∀ a, Matrix (V a) (V a) ℂ) (hX : ∀ a, (X a).IsHermitian) :
    entropy (mixedBlock V M X) = entropy (encRep V X) +
      ∑ a, (Matrix.trace (X a)).re * Real.log (Fintype.card (M a)) := by
  cases Subsingleton.elim dJ (fun a b => Classical.propDecidable (a = b))
  cases Subsingleton.elim dM (fun _ => fun a b => Classical.propDecidable (a = b))
  change entropy (Matrix.blockDiagonal' (fun a =>
    ((Fintype.card (M a) : ℂ)⁻¹ • X a) ⊗ₖ (1 : Matrix (M a) (M a) ℂ))) = _
  have hS (a : J) : (((Fintype.card (M a) : ℂ)⁻¹ • X a) ⊗ₖ
      (1 : Matrix (M a) (M a) ℂ)).IsHermitian := by
    have hs : ((Fintype.card (M a) : ℂ)⁻¹ • X a) =
        ((Fintype.card (M a) : ℝ)⁻¹ : ℝ) • X a := by
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul]
    rw [hs]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      ((hX a).smul (IsSelfAdjoint.all _)), Matrix.isHermitian_one]
  rw [entropy_blockDiagonal (fun a => V a × M a) _ hS,
    show encRep V X = Matrix.blockDiagonal' X from rfl,
    entropy_blockDiagonal V X hX]
  simp_rw [entropy_multiplicity_block _ (hX _)]
  exact Finset.sum_add_distrib

end C126CodecBlockEntropy
