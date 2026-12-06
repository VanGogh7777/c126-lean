module

public import LeanPool.C126.C126YoungRepAdjoint
public import LeanPool.C126.C126PhysicalFourierUnits

@[expose] public section


/-! The literal DRE5 Young product coefficients on the accepted physical sector.
This module supplies only the inverse-adjoint orientation and its physical
Fourier consequence. It does not assert reality or Fourier completeness. -/
noncomputable section
namespace C126YoungProduct
open C126YoungOrthogonal
open C126SectorPermutationRepresentation
open C126PhysicalFourierUnits
open scoped BigOperators Matrix

abbrev Group (k l : ℕ) :=
  Equiv.Perm (Fin k) × Equiv.Perm (Fin l)

abbrev Label (k l : ℕ) := Shape k × Shape l

abbrev Multiplicity {k l : ℕ} (α : Label k l) :=
  Tableau α.1 × Tableau α.2

/-- The imported DRE5 product of the two actual Young representations. -/
def productRep {k l : ℕ} (α : Label k l)
    (g : Group k l) : Matrix (Multiplicity α) (Multiplicity α) ℂ :=
  fun a b => youngRep α.1 g.1 a.1 b.1 *
    youngRep α.2 g.2 a.2 b.2

/-- The coefficient adjoint is at the inverse permutation and transposed
tableau indices. The entries are not assumed real. -/
theorem productRep_coeffAdjoint {k l : ℕ} (α : Label k l)
    (g : Group k l) (a b : Multiplicity α) :
    star (productRep α g a b) = productRep α g⁻¹ b a := by
  change star (youngRep α.1 g.1 a.1 b.1 * youngRep α.2 g.2 a.2 b.2) =
    youngRep α.1 g.1⁻¹ b.1 a.1 * youngRep α.2 g.2⁻¹ b.2 a.2
  rw [star_mul, youngRep_coeff_adjoint, youngRep_coeff_adjoint]
  exact mul_comm _ _

/-- The imported product group is exactly the accepted physical sector group. -/
theorem sector_coeffAdjoint (m : ℕ) (j : Fin (m+1))
    (α : Label j.val (m-j.val)) :
    CoeffAdjoint m j (productRep α) := by
  intro g a b
  exact productRep_coeffAdjoint α g a b

/-- Young-product physical Fourier units inherit the accepted adjoint theorem
on the actual typed cyclic sector permutation action. -/
theorem sector_physicalFourier_adjoint {S T : Type}
    [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (α : Label j.val (m-j.val)) (a b : Multiplicity α) :
    (physicalFourier (S := S) (T := T) m j (productRep α) a b)ᴴ =
      physicalFourier (S := S) (T := T) m j (productRep α) b a :=
  physicalFourier_adjoint m j (productRep α)
    (sector_coeffAdjoint m j α) a b

end C126YoungProduct
