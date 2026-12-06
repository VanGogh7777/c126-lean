module

public import LeanPool.C126.C126ActualPhysicalFourierCodec

@[expose] public section


/-!
# Actual finite-sector permutation averaging and recovery of every output

The average here is the finite uniform conjugation average, not the protocol's
Haar G0 measure/prepare map. It is defined on one fixed cyclic flag sector.
Its invariance is proved by group reindexing. Reference coefficients are all
free, including off-diagonal coefficients; no property of the input is assumed.
-/
noncomputable section
namespace C126FinitePermutationTwirl
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {G H : Type} [Group G] [Fintype G] [Fintype H]

/-- Literal finite uniform conjugation average. -/
def average (P : G → Matrix H H ℂ) (X : Matrix H H ℂ) : Matrix H H ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, P g * X * (P g)ᴴ

/-- Conjugating the actual average only permutes its summation indices. -/
theorem conjugate_average (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (X : Matrix H H ℂ) (h : G) :
    P h * average P X * (P h)ᴴ = average P X := by
  classical
  unfold average
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
  congr 1
  calc
    (∑ g : G, P h * (P g * X * (P g)ᴴ) * (P h)ᴴ) =
        ∑ g : G, P (h * g) * X * (P (h * g))ᴴ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hP, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = ∑ g : G, P g * X * (P g)ᴴ := by
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => P g * X * (P g)ᴴ)

/-- The output commutes with the actual representation; commutation is a
conclusion, rather than a field or a hypothesis on the arbitrary input. -/
theorem average_commutes (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (hiso : ∀ g, (P g)ᴴ * P g = 1)
    (X : Matrix H H ℂ) (h : G) :
    average P X * P h = P h * average P X := by
  calc
    _ = (P h * average P X * (P h)ᴴ) * P h := by
      rw [conjugate_average P hP]
    _ = P h * average P X := by
      rw [Matrix.mul_assoc, hiso, Matrix.mul_one]

/-- The average fixes every commuting input. -/
theorem average_eq_of_commutes (P : G → Matrix H H ℂ)
    (hcoiso : ∀ g, P g * (P g)ᴴ = 1)
    (X : Matrix H H ℂ) (hX : ∀ g, X * P g = P g * X) :
    average P X = X := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have ht (g : G) : P g * X * (P g)ᴴ = X := by
    rw [← hX, Matrix.mul_assoc, hcoiso, Matrix.mul_one]
  simp only [average, ht, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- This finite average is an idempotent projection onto the commutant. -/
theorem average_idempotent (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (hiso : ∀ g, (P g)ᴴ * P g = 1)
    (hcoiso : ∀ g, P g * (P g)ᴴ = 1) (X : Matrix H H ℂ) :
    average P (average P X) = average P X :=
  average_eq_of_commutes P hcoiso _ (average_commutes P hP hiso X)

/-- Every reference matrix coefficient is independently averaged. -/
def jointAverage {R : Type} (P : G → Matrix H H ℂ)
    (X : Matrix (R × H) (R × H) ℂ) : Matrix (R × H) (R × H) ℂ :=
  fun x y => average P (fun h k => X (x.1,h) (y.1,k)) x.2 y.2

end C126FinitePermutationTwirl

namespace C126YoungProduct
open C126YoungOrthogonal C126PhysicalFourierUnits C126SectorPermutationRepresentation
open C126FinitePermutationTwirl C126MatrixUnitCommutantCodec C126FiniteBlockCodec
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {S T : Type} [Fintype S] [Fintype T]

/-- Actual finite source/target permutation twirl on the physical flagged sector. -/
def sectorPermutationTwirl (m : ℕ) (j : Fin (m+1))
    (X : C126TypedCyclicDraft.Mat (Sector S T m j)) :=
  average (physicalP S T m j) X

/-- The actual twirl output commutes with every actual physical Fourier operator,
for any coefficient representation D, without an input symmetry assumption. -/
theorem sectorPermutationTwirl_fourier_commutes {A : Type} [Fintype A]
    (m : ℕ) (j : Fin (m+1))
    (X : C126TypedCyclicDraft.Mat (Sector S T m j))
    (D : SectorGroup m j → Matrix A A ℂ) (a b : A) :
    sectorPermutationTwirl m j X * physicalFourier m j D a b =
      physicalFourier m j D a b * sectorPermutationTwirl m j X := by
  unfold physicalFourier
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (star (D g a b) • ·)
    (average_commutes (physicalP S T m j) (physicalP_mul m j)
      (by
        intro g
        ext x y
        by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using
          congrArg (fun M : Matrix (Sector S T m j) (Sector S T m j) ℂ => M x y)
            (physicalP_adjoint_isometry (S := S) (T := T) m j g)) X g)

/-- All-input, arbitrary-reference recovery of the actual finite twirl output.
The codec and coordinates are the accepted canonical ones from actual P5.
The input need not be positive, normalized, symmetric, or an emitted jointBlock. -/
theorem sectorPermutationTwirl_joint_recovery {R : Type}
    (m : ℕ) (j : Fin (m+1))
    (X : Matrix (R × Sector S T m j) (R × Sector S T m j) ℂ)
    (t : ∀ alpha : Label j.val (m-j.val), Multiplicity alpha) :
    let F := fun alpha : Label j.val (m-j.val) =>
      physicalFourier (S := S) (T := T) m j (productRep alpha)
    let hF := sector_physicalFourier_matrixUnits (S := S) (T := T) m j
    let Y := jointAverage (physicalP S T m j) X
    jointUncoordinates F t (Canonical.rangeFrame F hF t)
      (amplify (decode (Canonical.retainedIndex F hF t) Multiplicity)
        (amplify (encode (Canonical.retainedIndex F hF t) Multiplicity)
          (jointCoordinates F t (Canonical.rangeFrame F hF t) Y))) = Y := by
  classical
  dsimp only
  apply Canonical.physical_joint_recovery
  intro r s alpha a b
  exact sectorPermutationTwirl_fourier_commutes m j
    (fun h k => X (r,h) (s,k)) (productRep alpha) a b

end C126YoungProduct
