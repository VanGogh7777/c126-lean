module

public import LeanPool.C126.C126YoungFourierCompleteness
public import LeanPool.C126.C126YoungProductReal

@[expose] public section


/-! The real Fourier square average. This is derived from the accepted
coefficient orthogonality and completeness; no Frobenius--Schur, Weyl,
Littlewood, or physical dimension identity is assumed. -/
noncomputable section
namespace C126RealFourierSquareAverage
open C126FiniteFourierMatrixUnits
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

section Generic
variable {G J H : Type} [Group G] [Fintype G] [Fintype J] [Fintype H]
variable {M : J → Type} [∀ i, Fintype (M i)]
variable (D : ∀ i, G → Matrix (M i) (M i) ℂ) (hD : FourierFamily D)
include hD

/-- The exact square average of each actual real coefficient. -/
theorem coefficient_square_sum
    (hreal : ∀ i g a b, star (D i g a b) = D i g a b)
    (i : J) (a c : M i) :
    (∑ g : G, D i (g * g) a c) =
      if a = c then (Fintype.card G : ℂ) / (Fintype.card (M i) : ℂ) else 0 := by
  classical
  calc
    _ = ∑ g : G, ∑ b : M i, star (D i g a b) * D i g b c := by
      simp only [hD.mul, Matrix.mul_apply, hreal]
    _ = ∑ b : M i, ∑ g : G, star (D i g a b) * D i g b c := Finset.sum_comm
    _ = _ := by
      simp_rw [hD.orthogonality_same]
      by_cases hac : a = c
      · subst c
        simp [and_self, eq_comm]
      · rw [ite_eq_right hac]
        apply Finset.sum_eq_zero
        intro b _
        have hn : ¬ (a = b ∧ b = c) := fun h => hac (h.1.trans h.2)
        simp [hn]

/-- Completeness gives the literal Fourier inversion kernel. -/
theorem coefficient_kernel (h g : G) :
    (∑ i : J, ∑ a : M i, ∑ b : M i,
      D i h a b * coefficient D i a b g) =
      if g = h then 1 else 0 := by
  classical
  calc
    _ = ∑ i : J, ∑ a : M i, coefficient D i a a (h⁻¹ * g) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [coefficient, hD.mul, Matrix.mul_apply, star_sum, star_mul,
        hD.coeffAdjoint, inv_inv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = if h⁻¹ * g = 1 then 1 else 0 := coefficient_resolution D hD _
    _ = _ := by rw [inv_mul_eq_one]; simp only [eq_comm]

/-- Fourier inversion for any scalar function, in the accepted coefficient
orientation. This can be applied entrywise or to an actual matrix trace. -/
theorem scalar_inversion (f : G → ℂ) (h : G) :
    (∑ i : J, ∑ a : M i, ∑ b : M i,
      D i h a b * (∑ g : G, coefficient D i a b g * f g)) = f h := by
  classical
  calc
    _ = ∑ g : G, (∑ i : J, ∑ a : M i, ∑ b : M i,
        D i h a b * coefficient D i a b g) * f g := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      conv_lhs =>
        arg 2
        ext i
        arg 2
        ext a
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = f h := by simp_rw [coefficient_kernel D hD]; simp

theorem fourier_trace (P : G → Matrix H H ℂ) (i : J) (a b : M i) :
    Matrix.trace (fourier P D i a b) =
      ∑ g : G, coefficient D i a b g * Matrix.trace (P g) := by
  rw [fourier_eq_evaluate]
  simp [evaluate, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- The unnormalized square trace is the sum of the diagonal Fourier traces
with the exact group/tableau factors. -/
theorem trace_square_sum (P : G → Matrix H H ℂ)
    (hreal : ∀ i g a b, star (D i g a b) = D i g a b) :
    (∑ g : G, Matrix.trace (P (g * g))) =
      ∑ i : J, ∑ a : M i,
        ((Fintype.card G : ℂ) / (Fintype.card (M i) : ℂ)) *
          Matrix.trace (fourier P D i a a) := by
  classical
  have hinv (g : G) := scalar_inversion D hD (fun h => Matrix.trace (P h)) (g * g)
  calc
    _ = ∑ g : G, ∑ i : J, ∑ a : M i, ∑ b : M i,
        D i (g * g) a b * Matrix.trace (fourier P D i a b) := by
      apply Finset.sum_congr rfl
      intro g _
      simp_rw [fourier_trace D hD]
      exact (hinv g).symm
    _ = ∑ i : J, ∑ a : M i, ∑ b : M i,
        (∑ g : G, D i (g * g) a b) * Matrix.trace (fourier P D i a b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [coefficient_square_sum D hD hreal]
      simp

/-- Equal diagonal ranks are a consequence of the actual Fourier matrix-unit
products and cyclicity of trace. -/
theorem fourier_diagonal_trace_eq [∀ i, Nonempty (M i)]
    (P : G → Matrix H H ℂ) (hP : ∀ g h, P (g * h) = P g * P h)
    (i : J) (a b : M i) :
    Matrix.trace (fourier P D i a a) = Matrix.trace (fourier P D i b b) := by
  calc
    _ = Matrix.trace (fourier P D i a b * fourier P D i b a) := by
      rw [fourier_mul_same D hD P hP]; simp
    _ = Matrix.trace (fourier P D i b a * fourier P D i a b) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by rw [fourier_mul_same D hD P hP]; simp

/-- The sum of actual retained anchor-projector traces is the square-average
character of the original physical representation. No rank identity is a
premise. Empty physical Hilbert spaces are permitted. -/
theorem anchor_trace_sum_eq_square_average [∀ i, Nonempty (M i)]
    (P : G → Matrix H H ℂ) (hP : ∀ g h, P (g * h) = P g * P h)
    (hreal : ∀ i g a b, star (D i g a b) = D i g a b)
    (anchor : ∀ i, M i) :
    (∑ i : J, Matrix.trace (fourier P D i (anchor i) (anchor i))) =
      (1 / (Fintype.card G : ℂ)) * ∑ g : G, Matrix.trace (P (g * g)) := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  rw [trace_square_sum D hD P hreal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : (Fintype.card (M i) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (M i) ≠ 0)
  have htr (a : M i) := fourier_diagonal_trace_eq D hD P hP i a (anchor i)
  simp_rw [htr]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Generic

namespace Physical
open C126YoungProduct C126YoungOrthogonal
open C126PhysicalFourierUnits C126SectorPermutationRepresentation

/-- Source P5, every rank and every flag: the literal physical retained
Fourier anchors equal a square average of the literal tensor permutation. -/
theorem physical_anchor_trace_sum {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (anchor : ∀ alpha : Label j.val (m-j.val), Multiplicity alpha) :
    (∑ alpha : Label j.val (m-j.val), Matrix.trace
      (physicalFourier (S := S) (T := T) m j (productRep alpha)
        (anchor alpha) (anchor alpha))) =
      (1 / (Fintype.card (SectorGroup m j) : ℂ)) *
        ∑ g : SectorGroup m j, Matrix.trace (physicalP S T m j (g * g)) := by
  letI : ∀ alpha : Label j.val (m-j.val), Nonempty (Multiplicity alpha) :=
    fun alpha => ⟨anchor alpha⟩
  exact anchor_trace_sum_eq_square_average
    (fun alpha : Label j.val (m-j.val) => productRep alpha)
    (productRep_fourierFamily j.val (m-j.val))
    (physicalP S T m j) (physicalP_mul m j) productRep_real anchor

end Physical

end C126RealFourierSquareAverage
