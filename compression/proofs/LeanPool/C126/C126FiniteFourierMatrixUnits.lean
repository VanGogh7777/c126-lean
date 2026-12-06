module

public import LeanPool.C126.C126MatrixUnitCommutantCodec
public import LeanPool.C126.C126PhysicalFourierUnits
public import Mathlib

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# DRE5 generic finite Fourier calculation — UNCOMPILED CANDIDATE SOURCE

No Lean/Lake/Elan executable was available in this DRE5 environment. This file
contains proposed proof source, with no `sorry` or declared axiom, but has not
been elaborated or accepted by a kernel. Its proof-complete mathematical
derivation is FOURIER_MATRIX_UNITS_DERIVATION.md. Do not describe this file as
accepted until the owning pinned project has compiled and audited it.

The hypotheses below are the earlier coefficient identities, not MatrixUnits,
a Schur basis, a physical block form, a twirl identity or codec recovery. The
concrete Young/product proofs in this same DRE5 discharge all these hypotheses
mathematically. This module deliberately keeps that construction separate.
-/

noncomputable section
namespace C126FiniteFourierMatrixUnits

open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {G J H : Type} [Group G] [Fintype G] [Fintype J] [Fintype H]
variable {M : J → Type} [∀ i, Fintype (M i)]

/-- Earlier finite representation-theoretic facts, with explicit orientation. -/
structure FourierFamily
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) : Prop where
  mul : ∀ i g h, D i (g * h) = D i g * D i h
  coeffAdjoint : ∀ i g a b, star (D i g a b) = D i g⁻¹ b a
  orthogonality_same : ∀ i a b c d,
    (∑ g : G, star (D i g a b) * D i g c d) =
      if a = c ∧ b = d then
        (Fintype.card G : ℂ) / (Fintype.card (M i) : ℂ) else 0
  orthogonality_other : ∀ i l (a b : M i) (c d : M l), i ≠ l →
    (∑ g : G, star (D i g a b) * D l g c d) = 0
  complete : ∀ g : G,
    (∑ i : J, (Fintype.card (M i) : ℂ) *
      (∑ a : M i, star (D i g a a))) =
      if g = 1 then (Fintype.card G : ℂ) else 0

def coefficient (D : ∀ i, G → Matrix (M i) (M i) ℂ)
    (i : J) (a b : M i) : G → ℂ :=
  fun g => ((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) *
    star (D i g a b)

def convolution (f h : G → ℂ) : G → ℂ :=
  fun k => ∑ g : G, f g * h (g⁻¹ * k)

/-- Evaluation in any actual finite matrix representation. -/
def evaluate (P : G → Matrix H H ℂ) : (G → ℂ) →ₗ[ℂ] Matrix H H ℂ where
  toFun f := ∑ g : G, f g • P g
  map_add' f h := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Same formula and external scalar as accepted `physicalFourier`. -/
def fourier (P : G → Matrix H H ℂ)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) (i : J) (a b : M i) :
    Matrix H H ℂ :=
  ((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) •
    ∑ g : G, star (D i g a b) • P g

theorem fourier_eq_evaluate (P : G → Matrix H H ℂ)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) (i : J) (a b : M i) :
    fourier P D i a b = evaluate P (coefficient D i a b) := by
  change ((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) •
      (∑ g : G, star (D i g a b) • P g) =
    ∑ g : G, (((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) *
      star (D i g a b)) • P g
  simp only [Finset.smul_sum, smul_smul]

theorem evaluate_convolution (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h) (f h : G → ℂ) :
    evaluate P f * evaluate P h = evaluate P (convolution f h) := by
  classical
  change (∑ g : G, f g • P g) * (∑ q : G, h q • P q) =
    ∑ k : G, (∑ g : G, f g * h (g⁻¹ * k)) • P k
  calc
    _ = ∑ g : G, ∑ q : G, (f g * h q) • P (g * q) := by
      simp only [Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← hP]
      congr 1
      funext g
      congr 1
      funext q
      rw [mul_comm]
    _ = ∑ g : G, ∑ k : G, (f g * h (g⁻¹ * k)) • P k := by
      apply Finset.sum_congr rfl
      intro g _
      let e : G ≃ G :=
        { toFun := fun q => g * q
          invFun := fun k => g⁻¹ * k
          left_inv := by intro q; simp
          right_inv := by intro k; simp }
      apply Fintype.sum_equiv e
      intro q
      simp [e]
    _ = ∑ k : G, ∑ g : G, (f g * h (g⁻¹ * k)) • P k :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.sum_smul]

variable (D : ∀ i, G → Matrix (M i) (M i) ℂ) (hD : FourierFamily D)
include hD

/-- The exact inverse/row-column identity used in the convolution. -/
theorem coefficient_inv_mul (i : J) (g k : G) (c d : M i) :
    star (D i (g⁻¹ * k) c d) =
      ∑ r : M i, D i g r c * star (D i k r d) := by
  rw [hD.mul, Matrix.mul_apply, star_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [star_mul, hD.coeffAdjoint i g⁻¹ c r, inv_inv]
  exact mul_comm _ _

theorem raw_convolution_same (i : J) (a b c d : M i) (k : G) :
    (∑ g : G, star (D i g a b) * star (D i (g⁻¹ * k) c d)) =
      if b = c then
        ((Fintype.card G : ℂ) / (Fintype.card (M i) : ℂ)) *
          star (D i k a d) else 0 := by
  classical
  calc
    _ = ∑ g : G, ∑ r : M i,
        (star (D i g a b) * D i g r c) * star (D i k r d) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [coefficient_inv_mul D hD i g k c d, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ r : M i,
        (∑ g : G, star (D i g a b) * D i g r c) *
          star (D i k r d) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp_rw [hD.orthogonality_same]
      by_cases hbc : b = c
      · simp [hbc, ite_mul]
      · simp [hbc]

theorem raw_convolution_other (i l : J)
    (a b : M i) (c d : M l) (hil : i ≠ l) (k : G) :
    (∑ g : G, star (D i g a b) * star (D l (g⁻¹ * k) c d)) = 0 := by
  calc
    _ = ∑ g : G, ∑ r : M l,
        (star (D i g a b) * D l g r c) * star (D l k r d) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [coefficient_inv_mul D hD l g k c d, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ r : M l,
        (∑ g : G, star (D i g a b) * D l g r c) *
          star (D l k r d) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [hD.orthogonality_other i l a b r c hil, zero_mul]

theorem coefficient_star_inverse (i : J) (a b : M i) (g : G) :
    star (coefficient D i a b g) = coefficient D i b a g⁻¹ := by
  have hc : star ((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) =
      (Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ) := by simp
  simp only [coefficient, star_mul, star_star]
  rw [hc, hD.coeffAdjoint i g⁻¹ b a, inv_inv]
  exact mul_comm _ _

theorem coefficient_convolution_same [∀ i, Nonempty (M i)]
    (i : J) (a b c d : M i) (k : G) :
    convolution (coefficient D i a b) (coefficient D i c d) k =
      if b = c then coefficient D i a d k else 0 := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hd : (Fintype.card (M i) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (M i) ≠ 0)
  have hs :
      convolution (coefficient D i a b) (coefficient D i c d) k =
      (((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) *
        ((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ))) *
        (∑ g : G, star (D i g a b) * star (D i (g⁻¹ * k) c d)) := by
    unfold convolution coefficient
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [hs, raw_convolution_same D hD]
  by_cases hbc : b = c
  · simp only [hbc, ite_true, coefficient]
    field_simp [hN, hd] <;> ring
  · simp [hbc]

theorem coefficient_convolution_other (i l : J)
    (a b : M i) (c d : M l) (hil : i ≠ l) (k : G) :
    convolution (coefficient D i a b) (coefficient D l c d) k = 0 := by
  calc
    _ = (((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) *
        ((Fintype.card (M l) : ℂ) / (Fintype.card G : ℂ))) *
        (∑ g : G, star (D i g a b) * star (D l (g⁻¹ * k) c d)) := by
      unfold convolution coefficient
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = 0 := by rw [raw_convolution_other D hD i l a b c d hil, mul_zero]

theorem coefficient_resolution (g : G) :
    (∑ i : J, ∑ a : M i, coefficient D i a a g) =
      if g = 1 then (1 : ℂ) else 0 := by
  classical
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  calc
    _ = (1 / (Fintype.card G : ℂ)) *
        (∑ i : J, (Fintype.card (M i) : ℂ) *
          (∑ a : M i, star (D i g a a))) := by
      simp only [coefficient, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [hD.complete]
      by_cases hg : g = 1 <;> simp [hg, hN]

theorem fourier_adjoint (P : G → Matrix H H ℂ)
    (hPstar : ∀ g, (P g)ᴴ = P g⁻¹) (i : J) (a b : M i) :
    (fourier P D i a b)ᴴ = fourier P D i b a := by
  calc
    _ = (∑ g : G, coefficient D i a b g • P g)ᴴ := by
      rw [fourier_eq_evaluate]
      rfl
    _ = ∑ g : G, star (coefficient D i a b g) • P g⁻¹ := by
      rw [Matrix.conjTranspose_sum]
      simp_rw [Matrix.conjTranspose_smul, hPstar]
    _ = ∑ g : G, coefficient D i b a g⁻¹ • P g⁻¹ := by
      simp_rw [coefficient_star_inverse D hD]
    _ = ∑ g : G, coefficient D i b a g • P g := by
      simpa only [Equiv.inv_apply] using
        (Equiv.sum_comp (Equiv.inv G)
          (fun g => coefficient D i b a g • P g))
    _ = _ := (fourier_eq_evaluate P D i b a).symm

theorem fourier_mul_same [∀ i, Nonempty (M i)]
    (P : G → Matrix H H ℂ)
    (hPmul : ∀ g h, P (g * h) = P g * P h)
    (i : J) (a b c d : M i) :
    fourier P D i a b * fourier P D i c d =
      if b = c then fourier P D i a d else 0 := by
  classical
  rw [fourier_eq_evaluate, fourier_eq_evaluate,
    evaluate_convolution P hPmul]
  by_cases hbc : b = c
  · have hf : convolution (coefficient D i a b) (coefficient D i c d) =
        coefficient D i a d := by
      funext k
      simpa only [hbc, ite_true] using
        coefficient_convolution_same D hD i a b c d k
    rw [hf]
    simp only [hbc, ite_true, fourier_eq_evaluate]
  · have hf : convolution (coefficient D i a b) (coefficient D i c d) = 0 := by
      funext k
      simpa only [hbc, ite_false, Pi.zero_apply] using
        coefficient_convolution_same D hD i a b c d k
    rw [hf]
    simp only [map_zero, hbc, ite_false]

theorem fourier_mul_other (P : G → Matrix H H ℂ)
    (hPmul : ∀ g h, P (g * h) = P g * P h)
    (i l : J) (a b : M i) (c d : M l) (hil : i ≠ l) :
    fourier P D i a b * fourier P D l c d = 0 := by
  rw [fourier_eq_evaluate, fourier_eq_evaluate,
    evaluate_convolution P hPmul]
  have hf : convolution (coefficient D i a b) (coefficient D l c d) = 0 := by
    funext k
    exact coefficient_convolution_other D hD i l a b c d hil k
  rw [hf, map_zero]

theorem fourier_resolution (P : G → Matrix H H ℂ) (hPone : P 1 = 1) :
    (∑ i : J, ∑ a : M i, fourier P D i a a) = 1 := by
  classical
  calc
    _ = evaluate P (∑ i : J, ∑ a : M i, coefficient D i a a) := by
      simp only [map_sum, fourier_eq_evaluate]
    _ = evaluate P (fun g : G => if g = 1 then (1 : ℂ) else 0) := by
      congr 1
      funext g
      simpa only [Finset.sum_apply] using coefficient_resolution D hD g
    _ = 1 := by simp [evaluate, ite_smul, hPone]

/-- Generic conclusion; concrete Young proofs must discharge `FourierFamily`. -/
theorem fourier_matrixUnits [∀ i, Nonempty (M i)]
    (P : G → Matrix H H ℂ)
    (hPmul : ∀ g h, P (g * h) = P g * P h)
    (hPone : P 1 = 1)
    (hPstar : ∀ g, (P g)ᴴ = P g⁻¹) :
    C126MatrixUnitCommutantCodec.MatrixUnits M (fourier P D) := by
  refine
    { adjoint := ?_
      mul_same := ?_
      mul_other := ?_
      resolution := ?_ }
  · intro i a b
    exact fourier_adjoint D hD P hPstar i a b
  · intro i a b c d
    exact fourier_mul_same D hD P hPmul i a b c d
  · intro i l a b c d hil
    exact fourier_mul_other D hD P hPmul i l a b c d hil
  · exact fourier_resolution D hD P hPone

end C126FiniteFourierMatrixUnits

#check @C126FiniteFourierMatrixUnits.fourier_matrixUnits
