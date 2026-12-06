module

public import LeanPool.C126.C126TypedCyclicActualReturn
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section


/-!
Compile-free first bridge, 2026-10-22. ZERO kernel/canonical credit.
No compiler, dependency query, or axiom printer was invoked by this author.
Every theorem below has a proof term/tactic script; elaboration is unverified.
The public product theorem quantifies ACTUAL arbitrary finite PSD trace-one
matrices. No product spectrum, desired entropy identity, or desired information
bound is a premise. Natural logarithms and the continuous 0 log 0 convention.
-/
noncomputable section
namespace C126QuantumEntropy
open Matrix C126TypedCyclicDraft
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

variable {A B : Type} [Fintype A] [Fintype B]

/-- Actual finite-matrix von Neumann entropy. On PSD matrices the spectral
summand is -lambda log lambda; Real.negMulLog 0 = 0 retains zero eigenvalues.
The definition is total; physical claims always supply positivity/trace one. -/
def entropy [DecidableEq A] (X : Matrix A A ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog X)).re

/-- Spectral identification from Mathlib's actual spectral theorem/CFC. -/
theorem entropy_eq_spectral_sum (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    entropy X = ∑ i, Real.negMulLog (hX.eigenvalues i) := by
  classical
  rw [entropy, hX.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- Real eigenvalue lists embedded as literal complex diagonal matrices. -/
def realDiagonal [DecidableEq A] (v : A → ℝ) : Matrix A A ℂ :=
  Matrix.diagonal (fun i => (v i : ℂ))

/-- The real diagonal embedding is an actual star algebra homomorphism.
Its CFC naturality below is not an assumed product spectrum. -/
def realDiagonalHom [DecidableEq A] : (A → ℝ) →⋆ₐ[ℝ] Matrix A A ℂ where
  toFun := realDiagonal
  map_zero' := by simp [realDiagonal]
  map_one' := by simp [realDiagonal]
  map_add' v w := by
    change Matrix.diagonal (fun i => ((v i + w i : ℝ) : ℂ)) = _
    simp only [Complex.ofReal_add, realDiagonal, Matrix.diagonal_add]
  map_mul' v w := by
    change Matrix.diagonal (fun i => ((v i * w i : ℝ) : ℂ)) = _
    simp only [Complex.ofReal_mul, realDiagonal, Matrix.diagonal_mul_diagonal]
  commutes' r := by
    ext i j
    by_cases h : i = j
    · subst j; simp [realDiagonal, Matrix.algebraMap_eq_diagonal]
    · simp [realDiagonal, Matrix.algebraMap_eq_diagonal, h]
  map_star' v := by
    ext i j
    by_cases h : i = j
    · subst j; simp [realDiagonal, Matrix.star_eq_conjTranspose]
    · simp [realDiagonal, Matrix.star_eq_conjTranspose, h, Ne.symm h]

lemma realDiagonal_isSelfAdjoint [DecidableEq A] (v : A → ℝ) :
    IsSelfAdjoint (realDiagonal v) :=
  (IsSelfAdjoint.all v).map (realDiagonalHom (A := A))

/-- Nonempty coordinate implementation of the CFC diagonal map. -/
theorem cfc_realDiagonal_nonempty [DecidableEq A] [Nonempty A]
    (f : ℝ → ℝ) (hf : Continuous f) (v : A → ℝ) :
    cfc f (realDiagonal v) = realDiagonal (fun i => f (v i)) := by
  letI : ContinuousFunctionalCalculus ℂ (A → ℂ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  letI : ContinuousFunctionalCalculus ℝ (A → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let vC : A → ℂ := fun i => (v i : ℂ)
  let φ : (A → ℂ) →⋆ₐ[ℂ] Matrix A A ℂ :=
    { Matrix.diagonalAlgHom ℂ with
      map_star' z := by
        ext i j
        by_cases h : i = j
        · subst j; simp
        · simp [h, Ne.symm h] }
  have hv : IsSelfAdjoint vC := by
    ext i
    simp [vC]
  have hp : cfc f vC = fun i => (f (v i) : ℂ) := by
    rw [cfc_map_pi (S := ℂ) (p := IsSelfAdjoint) (q := fun _ => IsSelfAdjoint)
      f vC hf.continuousOn hv (by intro i; change star (vC i) = vC i; simp [vC])]
    funext i
    simpa only [vC, Complex.coe_algebraMap] using
      (cfc_algebraMap (R := ℝ) (A := ℂ) (p := IsSelfAdjoint) (v i) f)
  have hc : Continuous φ := by
    change Continuous (fun z : A → ℂ => Matrix.diagonal z)
    fun_prop
  have hm := StarAlgHomClass.map_cfc φ f vC hf.continuousOn hc hv (hv.map φ)
  rw [hp] at hm
  exact hm.symm

/-- CFC on the diagonal embedding, proved by a genuine star homomorphism.
Only global scalar continuity is used, available for negMulLog at zero. -/
theorem cfc_realDiagonal [DecidableEq A] (f : ℝ → ℝ) (hf : Continuous f)
    (v : A → ℝ) :
    cfc f (realDiagonal v) = realDiagonal (fun i => f (v i)) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h =>
    letI := h
    exact Subsingleton.elim _ _
  | inr h =>
    letI := h
    exact cfc_realDiagonal_nonempty f hf v

/-- Trace of a real diagonal after unitary conjugation, with actual matrices. -/
theorem trace_unitary_realDiagonal [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) (v : A → ℝ) :
    (Matrix.trace (Unitary.conjStarAlgAut ℂ (Matrix A A ℂ) U (realDiagonal v))).re = ∑ i, v i := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [realDiagonal]

/-- Entropy of any ACTUAL unitary diagonalization. The diagonalization need not
be Mathlib's sorted eigenvalue choice; CFC naturality makes the choice irrelevant. -/
theorem entropy_unitary_realDiagonal [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) (v : A → ℝ) :
    entropy (Unitary.conjStarAlgAut ℂ (Matrix A A ℂ) U (realDiagonal v)) =
      ∑ i, Real.negMulLog (v i) := by
  classical
  let φ := Unitary.conjStarAlgAut ℂ (Matrix A A ℂ) U
  have hc : Continuous φ := by
    change Continuous (fun Z : Matrix A A ℂ =>
      (U : Matrix A A ℂ) * Z * star (U : Matrix A A ℂ))
    fun_prop
  have hD := realDiagonal_isSelfAdjoint v
  have hm := StarAlgHomClass.map_cfc φ Real.negMulLog (realDiagonal v)
    Real.continuous_negMulLog.continuousOn hc hD (hD.map φ)
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ (realDiagonal v)))).re = _
  rw [← hm, cfc_realDiagonal Real.negMulLog Real.continuous_negMulLog]
  exact trace_unitary_realDiagonal U _

/-- The tensor unitary is constructed from the two actual spectral bases. -/
def productUnitary [DecidableEq A] [DecidableEq B]
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) :
    Matrix.unitaryGroup (A × B) ℂ :=
  ⟨(U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ),
    Matrix.kronecker_mem_unitary U.property V.property⟩

/-- Explicit Kronecker eigenbasis calculation, before any entropy conclusion.
This theorem derives the product diagonalization; it does not assume it. -/
theorem kronecker_unitary_diagonalization [DecidableEq A] [DecidableEq B]
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (v : A → ℝ) (w : B → ℝ) :
    (Unitary.conjStarAlgAut ℂ (Matrix A A ℂ) U (realDiagonal v)) ⊗ₖ
        (Unitary.conjStarAlgAut ℂ (Matrix B B ℂ) V (realDiagonal w)) =
      Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ) (productUnitary U V)
        (realDiagonal (fun ij : A × B => v ij.1 * w ij.2)) := by
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star,
    Matrix.star_eq_conjTranspose]
  change (((U : Matrix A A ℂ) * realDiagonal v * (U : Matrix A A ℂ)ᴴ) ⊗ₖ
    ((V : Matrix B B ℂ) * realDiagonal w * (V : Matrix B B ℂ)ᴴ)) =
    ((U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ)) *
      realDiagonal (fun ij : A × B => v ij.1 * w ij.2) *
        ((U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ))ᴴ
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_kronecker]
  congr 1
  congr 1
  simp only [realDiagonal, Matrix.diagonal_kronecker_diagonal,
    Complex.ofReal_mul]

/-- Literal product spectral entropy, from the actual two spectral unitaries.
No positivity or full-rank assumption is needed for this algebraic identity. -/
theorem entropy_kronecker_spectral (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    entropy (X ⊗ₖ Y) = ∑ ij : A × B,
      Real.negMulLog (hX.eigenvalues ij.1 * hY.eigenvalues ij.2) := by
  classical
  have hx : X = Unitary.conjStarAlgAut ℂ (Matrix A A ℂ) hX.eigenvectorUnitary
      (realDiagonal hX.eigenvalues) := hX.spectral_theorem
  have hy : Y = Unitary.conjStarAlgAut ℂ (Matrix B B ℂ) hY.eigenvectorUnitary
      (realDiagonal hY.eigenvalues) := hY.spectral_theorem
  have hp : X ⊗ₖ Y = Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ)
      (productUnitary hX.eigenvectorUnitary hY.eigenvectorUnitary)
      (realDiagonal (fun ij : A × B =>
        hX.eigenvalues ij.1 * hY.eigenvalues ij.2)) := by
    calc
      X ⊗ₖ Y =
          (Unitary.conjStarAlgAut ℂ (Matrix A A ℂ) hX.eigenvectorUnitary (realDiagonal hX.eigenvalues)) ⊗ₖ
          (Unitary.conjStarAlgAut ℂ (Matrix B B ℂ) hY.eigenvectorUnitary (realDiagonal hY.eigenvalues)) :=
        congrArg₂ (fun P Q => P ⊗ₖ Q) hx hy
      _ = _ := kronecker_unitary_diagonalization _ _ _ _
  rw [hp]
  exact entropy_unitary_realDiagonal (A := A × B)
    (productUnitary hX.eigenvectorUnitary hY.eigenvectorUnitary)
    (fun ij : A × B => hX.eigenvalues ij.1 * hY.eigenvalues ij.2)

/-- Factorization of the scalar entropy sum. negMulLog_mul includes both zero
cases, so singular density factors do not need an approximation argument. -/
theorem sum_negMulLog_product (v : A → ℝ) (w : B → ℝ) :
    (∑ ij : A × B, Real.negMulLog (v ij.1 * w ij.2)) =
      (∑ j, w j) * (∑ i, Real.negMulLog (v i)) +
      (∑ i, v i) * (∑ j, Real.negMulLog (w j)) := by
  simp only [Fintype.sum_prod_type, Real.negMulLog_mul]
  calc
    (∑ i, ∑ j, (w j * Real.negMulLog (v i) + v i * Real.negMulLog (w j))) =
        ∑ i, ((∑ j, w j) * Real.negMulLog (v i) +
          v i * (∑ j, Real.negMulLog (w j))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

lemma sum_eigenvalues_eq_real_trace (X : Matrix A A ℂ) (hX : X.IsHermitian) :
    (∑ i, hX.eigenvalues i) = (Matrix.trace X).re := by
  classical
  rw [hX.trace_eq_sum_eigenvalues]
  simp

/-- General Hermitian product formula records the normalization factors. -/
theorem entropy_kronecker_hermitian (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    entropy (X ⊗ₖ Y) = (Matrix.trace Y).re * entropy X +
      (Matrix.trace X).re * entropy Y := by
  rw [entropy_kronecker_spectral X Y hX hY, sum_negMulLog_product,
    ← entropy_eq_spectral_sum X hX, ← entropy_eq_spectral_sum Y hY,
    sum_eigenvalues_eq_real_trace X hX, sum_eigenvalues_eq_real_trace Y hY]

/-- Genuine physical product entropy additivity for arbitrary finite PSD
trace-one factors, including rank-deficient factors and symbolic dimensions. -/
theorem entropy_product_density (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Matrix.trace X = 1) (htY : Matrix.trace Y = 1) :
    entropy (X ⊗ₖ Y) = entropy X + entropy Y := by
  rw [entropy_kronecker_hermitian X Y hX.isHermitian hY.isHermitian, htX, htY]
  simp

/-- T is the first factor, C is the ENTIRE second factor. -/
def conditionalEntropy (X : Matrix (A × B) (A × B) ℂ) : ℝ :=
  entropy X - entropy (Matrix.of (leftTrace X))

def mutualInformation (X : Matrix (A × B) (A × B) ℂ) : ℝ :=
  entropy (Matrix.of (rightTrace X)) + entropy (Matrix.of (leftTrace X)) - entropy X

/-- Actual whole-catalyst conditional product identification, no desired
marginal or entropy identity is supplied as a premise. -/
theorem conditionalEntropy_product_density (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : Matrix.trace X = 1) (htY : Matrix.trace Y = 1) :
    conditionalEntropy (X ⊗ₖ Y) = entropy X := by
  have ht : tr X = 1 := htX
  have hm : Matrix.of (leftTrace (X ⊗ₖ Y)) = Y :=
    congrArg Matrix.of (leftTrace_tensor_one X Y ht)
  unfold conditionalEntropy
  rw [hm, entropy_product_density X Y hX hY htX htY]
  ring

/-- Bookkeeping identity for the usual entropy definition of MI. This is not
a nonnegativity or continuity theorem. -/
theorem mutualInformation_eq_entropy_sub_conditional
    (X : Matrix (A × B) (A × B) ℂ) :
    mutualInformation X = entropy (Matrix.of (rightTrace X)) - conditionalEntropy X := by
  unfold mutualInformation conditionalEntropy
  ring

/-- The exact source comparison identity when sigma and tau are the actual
marginals. AFW/mixing/range inequalities are separate, still-unproved joins. -/
theorem mutualInformation_eq_product_conditional_sub
    (X : Matrix (A × B) (A × B) ℂ)
    (sigma : Matrix A A ℂ) (tau : Matrix B B ℂ)
    (hs : sigma.PosSemidef) (ht : tau.PosSemidef)
    (hstr : Matrix.trace sigma = 1) (httr : Matrix.trace tau = 1)
    (hEmit : Matrix.of (rightTrace X) = sigma)
    (_hReturn : Matrix.of (leftTrace X) = tau) :
    mutualInformation X = conditionalEntropy (sigma ⊗ₖ tau) - conditionalEntropy X := by
  rw [mutualInformation_eq_entropy_sub_conditional,
    conditionalEntropy_product_density sigma tau hs ht hstr httr, hEmit]

end C126QuantumEntropy



#print prefix C126QuantumEntropy
