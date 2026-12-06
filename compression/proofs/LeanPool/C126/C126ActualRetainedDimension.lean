module

public import LeanPool.C126.C126PhysicalCharacterRank
public import LeanPool.C126.C126RealFourierSquareAverage

@[expose] public section


/-! Exact dimensions of the SAME accepted physical retained Hilbert space,
expressed by the proven real-Fourier square average and actual tensor cycles. -/
noncomputable section
namespace C126ActualRetainedDimension
open C126PhysicalProjectorDimension C126PhysicalCharacterRank
open C126MatrixUnitCommutantCodec C126FlaggedPhysicalTwirlCodec
open C126YoungProduct C126PhysicalFourierUnits C126SectorPermutationRepresentation
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {S T : Type} [Fintype S] [Fintype T]

/-- No choice of spectral range basis affects this physical dimension. -/
theorem retained_card_trace (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (a : C126YoungProduct.Label j.val (m-j.val)) :
    (Fintype.card (RetainedIndex (S := S) (T := T) m j t a) : ℂ) =
      Matrix.trace (physicalFourier (S := S) (T := T) m j (productRep a) (t a) (t a)) := by
  unfold RetainedIndex
  apply retainedIndex_card_trace

/-- Exact square average for the cardinality of the actual encoded sector. -/
theorem sector_card_squareAverage (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    (Fintype.card (EncodedSector (S := S) (T := T) m j t) : ℂ) =
      (1/(Fintype.card (SectorGroup m j) : ℂ)) *
        ∑ g : SectorGroup m j, Matrix.trace (physicalP S T m j (g*g)) := by
  rw [encodedSector_card]
  push_cast
  calc
    _ = ∑ a : C126YoungProduct.Label j.val (m-j.val),
      Matrix.trace (physicalFourier (S := S) (T := T) m j (productRep a) (t a) (t a)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact retained_card_trace m j t a
    _ = _ := C126RealFourierSquareAverage.Physical.physical_anchor_trace_sum m j t

/-- This square-cycle expression is proved from the literal tensor-word action. -/
theorem sector_card_squareCycles (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    (Fintype.card (EncodedSector (S := S) (T := T) m j t) : ℂ) =
      (1/(Fintype.card (SectorGroup m j) : ℂ)) *
        ∑ g : SectorGroup m j,
          (Fintype.card S : ℂ)^cycleCount (g.1*g.1) *
            (Fintype.card T : ℂ)^cycleCount (g.2*g.2) := by
  rw [sector_card_squareAverage]
  simp_rw [physicalP_trace]
  rfl

/-- One-factor normalized square-cycle count.  Its connection to the actual
physical codec, rather than merely a formal power series, is proved below. -/
def squareCycleAverage (d k : ℕ) : ℂ :=
  (1/(Fintype.card (Equiv.Perm (Fin k)) : ℂ)) *
    ∑ p : Equiv.Perm (Fin k), (d : ℂ)^cycleCount (p*p)

/-- Independent source/target sector dimensions factor, directly from the actual
product action. This identity includes k=0 and empty physical ranges. -/
theorem sector_card_factorization (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    (Fintype.card (EncodedSector (S := S) (T := T) m j t) : ℂ) =
      squareCycleAverage (Fintype.card S) j.val *
        squareCycleAverage (Fintype.card T) (m-j.val) := by
  rw [sector_card_squareCycles]
  simp only [squareCycleAverage, Fintype.card_prod, Nat.cast_mul, one_div,
    mul_inv_rev, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Literal dimension of the assembled actual compressed catalyst. -/
theorem encoded_card_squareCycles (m : ℕ) (t : Anchors m) :
    (Fintype.card (Encoded (S := S) (T := T) m t) : ℂ) =
      ∑ j : Fin (m+1),
        squareCycleAverage (Fintype.card S) j.val *
          squareCycleAverage (Fintype.card T) (m-j.val) := by
  change (Fintype.card ((j : Fin (m+1)) × EncodedSector (S := S) (T := T) m j (t j)) : ℂ) = _
  rw [Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact sector_card_factorization m j (t j)

end C126ActualRetainedDimension
