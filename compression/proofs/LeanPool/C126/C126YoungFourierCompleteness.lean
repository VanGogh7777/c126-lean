module

public import LeanPool.C126.C126CoefficientCompletenessConditional
public import LeanPool.C126.C126YoungProductOrthogonality
public import LeanPool.C126.C126YoungProductRepLaw
public import LeanPool.C126.C126FiniteFourierMatrixUnits

@[expose] public section


/-!
# Actual Young trace completeness and physical Fourier matrix units

C22/C28 are discharged by the accepted actual C15/C16, not assumed.
The concrete FourierFamily below uses the literal productRep and the physical
conclusion uses the literal saved physicalFourier on physicalP. No MatrixUnits,
physical occurrence, faithfulness, nonzero retained range, or twirl premise
is introduced. All nonnegative ranks and finite source/target index types,
including empty physical sectors, remain in scope.
-/
noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Actual C15 inhabits exactly the returned conditional interface. -/
theorem sameCoefficientOrthogonality (n : ℕ) :
    SameCoefficientOrthogonality n := by
  intro lam a b c d
  exact youngRep_orthogonality_same lam a b c d

/-- Actual C16 inhabits exactly the returned conditional interface. -/
theorem crossCoefficientOrthogonality (n : ℕ) :
    CrossCoefficientOrthogonality n := by
  intro lam mu hne a b c d
  exact youngRep_orthogonality_other lam mu hne a b c d

/-- Actual C22: no remaining coefficient-orthogonality premise. -/
theorem youngRep_complete (n : ℕ) (g : Equiv.Perm (Fin n)) :
    (∑ lam : Shape n,
      (Fintype.card (Tableau lam) : ℂ) *
        (∑ a : Tableau lam, star (youngRep lam g a a))) =
      if g = 1 then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 :=
  youngRep_complete_of_orthogonality n
    (sameCoefficientOrthogonality n) (crossCoefficientOrthogonality n) g

end C126YoungOrthogonal

namespace C126YoungProduct
open C126YoungOrthogonal C126FiniteFourierMatrixUnits
open C126SectorPermutationRepresentation C126PhysicalFourierUnits
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Actual C28 for every product label and all k,l, including zero. -/
theorem productRep_complete {k l : ℕ} (g : Group k l) :
    (∑ alpha : Label k l,
      (Fintype.card (Multiplicity alpha) : ℂ) *
        (∑ a : Multiplicity alpha, star (productRep alpha g a a))) =
      if g = 1 then (Fintype.card (Group k l) : ℂ) else 0 :=
  productRep_complete_of_orthogonality
    (sameCoefficientOrthogonality k) (crossCoefficientOrthogonality k)
    (sameCoefficientOrthogonality l) (crossCoefficientOrthogonality l) g

/-- All five generic finite Fourier inputs are proved for actual productRep. -/
theorem productRep_fourierFamily (k l : ℕ) :
    FourierFamily (fun alpha : Label k l => productRep alpha) := by
  refine
    { mul := ?_
      coeffAdjoint := ?_
      orthogonality_same := ?_
      orthogonality_other := ?_
      complete := ?_ }
  · intro alpha g h
    exact productRep_mul alpha g h
  · intro alpha g a b
    exact productRep_coeffAdjoint alpha g a b
  · intro alpha a b c d
    by_cases hab : a = c ∧ b = d <;>
      simpa only [hab, ite_true, ite_false] using
        productRep_orthogonality_same alpha a b c d
  · intro alpha beta a b c d hne
    exact productRep_orthogonality_other alpha beta hne a b c d
  · intro g
    by_cases hg : g = 1 <;>
      simpa only [hg, ite_true, ite_false] using productRep_complete g

/-- Literal source P5 on the accepted actual physical sector action. Tableau
nonemptiness supplies generic index anchors; physical ranges may be empty. -/
theorem sector_physicalFourier_matrixUnits {S T : Type}
    [Fintype S] [Fintype T] (m : ℕ) (j : Fin (m+1)) :
    C126MatrixUnitCommutantCodec.MatrixUnits
      (fun alpha : Label j.val (m-j.val) => Multiplicity alpha)
      (fun alpha => physicalFourier (S := S) (T := T) m j (productRep alpha)) := by
  classical
  letI : ∀ alpha : Label j.val (m-j.val), Nonempty (Multiplicity alpha) :=
    fun alpha => Fintype.card_pos_iff.mp (multiplicity_card_pos alpha)
  refine fourier_matrixUnits
    (fun alpha : Label j.val (m-j.val) => productRep alpha)
    (productRep_fourierFamily j.val (m-j.val))
    (physicalP S T m j) (physicalP_mul m j)
    ?_ (physicalP_adjoint_inverse m j)
  have h := physicalP_one (S := S) (T := T) m j
  ext x y
  have he := congrArg (fun A : Matrix (C126TypedCyclicDraft.Sector S T m j)
    (C126TypedCyclicDraft.Sector S T m j) ℂ => A x y) h
  by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using he


end C126YoungProduct
