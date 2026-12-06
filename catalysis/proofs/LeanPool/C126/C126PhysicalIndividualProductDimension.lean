module

public import LeanPool.C126.C126PhysicalTensorDimension

@[expose] public section


/-! Individual retained dimensions of the actual mixed physical Fourier sectors. -/
noncomputable section
namespace C126PhysicalIndividualProductDimension
open C126YoungOrthogonal C126YoungProduct C126PhysicalTensorDimension
open C126PhysicalCharacterRank C126FlaggedPhysicalTwirlCodec
open C126TypedCyclicPhysicalRealization C126SectorPermutationRepresentation
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

theorem productRep_trace {k l : ℕ} (a : Label k l) (g : Group k l) :
    Matrix.trace (productRep a g) =
      Matrix.trace (youngRep a.1 g.1) * Matrix.trace (youngRep a.2 g.2) := by
  simp only [Matrix.trace, Matrix.diag, productRep, Fintype.sum_prod_type,
    ← Finset.sum_mul, ← Finset.mul_sum]

/-- Each actual mixed-sector physical range has the product of the actual one-factor
Fourier ranks. No support/occurrence assumption on either shape is needed. -/
theorem retained_card_factorization {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : Label j.val (m-j.val), Multiplicity a)
    (a : Label j.val (m-j.val)) :
    Fintype.card (RetainedIndex (S := S) (T := T) m j t a) =
      q S j.val a.1 * q T (m-j.val) a.2 := by
  have hc : (Fintype.card (RetainedIndex (S := S) (T := T) m j t a) : ℂ) =
      (q S j.val a.1 : ℂ) * (q T (m-j.val) a.2 : ℂ) := by
    rw [physical_retained_character_formula, q_character_formula, q_character_formula]
    simp only [character, productRep_trace, SectorGroup, Fintype.card_prod,
      Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul,
      Prod.fst_inv, Prod.snd_inv]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro r _
    ring
  exact_mod_cast hc

end C126PhysicalIndividualProductDimension
