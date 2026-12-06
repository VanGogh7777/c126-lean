module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.NoncommRing

@[expose] public section


/-!
C126 / 017a, faithful binary modular certificates. Focused private PASS.
Current saved-source cold build is pending. It
contains only strict-PD weighted-mean and six root/inverse certificates; the
HS-adjoint theorem is a separate later target.
-/

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace C126ModularHSCertificatesDraft

variable {N : Type*} [Fintype N] [DecidableEq N]

def weighted (q : Fin 2 → ℝ) (X : Fin 2 → Matrix N N ℂ) : Matrix N N ℂ :=
  ∑ i, q i • X i

def rootWeight (q : Fin 2 → ℝ) (i : Fin 2) : ℝ := Real.sqrt (q i)
def rootBlock (Ri : Fin 2 → Matrix N N ℂ) (i : Fin 2) : Matrix N N ℂ :=
  CFC.sqrt (Ri i)
def rootMean (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix N N ℂ) : Matrix N N ℂ :=
  CFC.sqrt (weighted q Ri)
def inverseRootMean (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix N N ℂ) :
    Matrix N N ℂ := (rootMean q Ri)⁻¹

/-- Positive weights and positive-definite blocks make the actual mean faithful. -/
theorem weighted_posDef (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i) (hRi : ∀ i, (Ri i).PosDef) :
    (weighted q Ri).PosDef := by
  classical
  unfold weighted
  exact Matrix.posDef_sum (s := Finset.univ)
    ⟨0, Finset.mem_univ 0⟩
    (fun i _ => (hRi i).smul (hq i))

/-- The source mixture identity; the complex coefficient is the square of
the real square-root weight. -/
theorem root_blocks_weighted (q : Fin 2 → ℝ) (Ri : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i) (hRi : ∀ i, (Ri i).PosDef) :
    (∑ i, (((rootWeight q i : ℝ) : ℂ) * ((rootWeight q i : ℝ) : ℂ)) •
      (rootBlock Ri i * rootBlock Ri i)) = weighted q Ri := by
  classical
  have hi (i : Fin 2) :
      (((rootWeight q i : ℝ) : ℂ) * ((rootWeight q i : ℝ) : ℂ)) •
          (rootBlock Ri i * rootBlock Ri i) = q i • Ri i := by
    simp only [rootWeight, rootBlock]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq i).le,
      CFC.sqrt_mul_sqrt_self (Ri i) (hRi i).posSemidef.nonneg]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (q i) (Ri i)).symm
  simp only [weighted, Fin.sum_univ_two, hi]

/-- These six equations are exactly the arguments of the earlier algebra
draft. `Si` remains arbitrary; it need not commute with `Ri` or `T`. -/
theorem faithful_binary_certificates
    (q : Fin 2 → ℝ) (Ri Si : Fin 2 → Matrix N N ℂ)
    (hq : ∀ i, 0 < q i) (hRi : ∀ i, (Ri i).PosDef) :
    (∑ i, (((rootWeight q i : ℝ) : ℂ) * ((rootWeight q i : ℝ) : ℂ)) •
      (rootBlock Ri i * rootBlock Ri i)) = weighted q Ri ∧
    (∑ i, (((rootWeight q i : ℝ) : ℂ) * ((rootWeight q i : ℝ) : ℂ)) •
      Si i) = weighted q Si ∧
    (∀ i, rootBlock Ri i * (Ri i)⁻¹ * rootBlock Ri i = 1) ∧
    inverseRootMean q Ri * weighted q Ri * inverseRootMean q Ri = 1 ∧
    rootMean q Ri * inverseRootMean q Ri = 1 ∧
    inverseRootMean q Ri * inverseRootMean q Ri = (weighted q Ri)⁻¹ := by
  classical
  let R := weighted q Ri
  let P := rootMean q Ri
  let F := inverseRootMean q Ri
  have hR : R.PosDef := weighted_posDef q Ri hq hRi
  have hP2 : P * P = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  letI : Invertible P :=
    ((CFC.isUnit_sqrt_iff R hR.posSemidef.nonneg).mpr hR.isUnit).invertible
  have hPF : P * F = 1 := Matrix.mul_inv_of_invertible P
  have hFP : F * P = 1 := Matrix.inv_mul_of_invertible P
  have hF2 : F * F = R⁻¹ := by
    calc
      F * F = (P * P)⁻¹ := (Matrix.mul_inv_rev P P).symm
      _ = R⁻¹ := by rw [hP2]
  have hFRF : F * R * F = 1 := by
    rw [← hP2]
    calc
      F * (P * P) * F = (F * P) * (P * F) := by noncomm_ring
      _ = 1 := by rw [hFP, hPF, one_mul]
  have hPi (i : Fin 2) : rootBlock Ri i * (Ri i)⁻¹ * rootBlock Ri i = 1 := by
    let Q := rootBlock Ri i
    have hQ2 : Q * Q = Ri i :=
      CFC.sqrt_mul_sqrt_self (Ri i) (hRi i).posSemidef.nonneg
    letI : Invertible Q :=
      ((CFC.isUnit_sqrt_iff (Ri i) (hRi i).posSemidef.nonneg).mpr
        (hRi i).isUnit).invertible
    rw [← hQ2, Matrix.mul_inv_rev]
    calc
      Q * (Q⁻¹ * Q⁻¹) * Q = (Q * Q⁻¹) * (Q⁻¹ * Q) := by noncomm_ring
      _ = 1 := by rw [Matrix.mul_inv_of_invertible,
        Matrix.inv_mul_of_invertible, one_mul]
  have hS :
      (∑ i, (((rootWeight q i : ℝ) : ℂ) * ((rootWeight q i : ℝ) : ℂ)) •
        Si i) = weighted q Si := by
    have hi (i : Fin 2) :
        (((rootWeight q i : ℝ) : ℂ) * ((rootWeight q i : ℝ) : ℂ)) • Si i =
          q i • Si i := by
      simp only [rootWeight]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq i).le]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (q i) (Si i)).symm
    simp only [weighted, Fin.sum_univ_two, hi]
  exact ⟨root_blocks_weighted q Ri hq hRi, hS, hPi, hFRF, hPF, hF2⟩

end C126ModularHSCertificatesDraft
