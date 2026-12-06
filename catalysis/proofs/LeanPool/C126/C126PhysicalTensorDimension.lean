module

public import LeanPool.C126.C126PhysicalCharacterRank

@[expose] public section


/-! One-factor physical projector ranks and literal two-factor permutation action.
The source's q^d_lambda is the rank of an actual tensor-word Fourier projector. -/
noncomputable section
namespace C126PhysicalTensorDimension
open C126PhysicalProjectorDimension C126PhysicalCharacterRank
open C126YoungOrthogonal C126YoungProduct C126MatrixUnitCommutantCodec
open C126FiniteFourierMatrixUnits C126PhysicalFourierUnits C126FlaggedPhysicalTwirlCodec
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicPermutationSymmetry C126SectorPermutationRepresentation
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable

/-- The actual one-factor tensor-word action. -/
def wordP (A : Type) (k : ℕ) (p : Equiv.Perm (Fin k)) : Rect (Basis A k) (Basis A k) :=
  permutation (sitePermutation A k p)

private theorem permutation_comp {A : Type} [Fintype A] (p q : Equiv.Perm A) :
    permutation (p*q) = permutation p * permutation q := by
  rw [permutation_mul]
  ext x y
  simp [permutation, inclusion, Matrix.submatrix_apply, Equiv.Perm.mul_apply, ← p.symm_apply_eq]

theorem wordP_mul (A : Type) [Fintype A] (k : ℕ) (p q : Equiv.Perm (Fin k)) :
    wordP A k (p*q) = wordP A k p * wordP A k q := by
  rw [wordP, sitePermutation_mul, permutation_comp]
  rfl

theorem wordP_one (A : Type) [Fintype A] (k : ℕ) : wordP A k 1 = 1 := by
  rw [wordP, sitePermutation_one]
  ext x y
  by_cases hxy : x=y <;> simp [permutation, inclusion, Matrix.one_apply, hxy]

theorem wordP_adjoint (A : Type) [Fintype A] (k : ℕ) (p : Equiv.Perm (Fin k)) :
    (wordP A k p)ᴴ = wordP A k p⁻¹ := by
  have hleft : (wordP A k p)ᴴ * wordP A k p = 1 :=
    permutation_isometry (sitePermutation A k p)
  have hright : wordP A k p * wordP A k p⁻¹ = 1 := by
    rw [← wordP_mul, mul_inv_cancel, wordP_one]
  calc
    _ = (wordP A k p)ᴴ * (wordP A k p * wordP A k p⁻¹) := by rw [hright, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

/-- All required Fourier data for the actual one-factor Young representation. -/
theorem young_fourierFamily (k : ℕ) :
    FourierFamily (fun lam : Shape k => youngRep lam) := by
  refine
    { mul := ?_
      coeffAdjoint := ?_
      orthogonality_same := ?_
      orthogonality_other := ?_
      complete := ?_ }
  · intro lam p q; exact youngRep_mul lam p q
  · intro lam p a b; exact youngRep_coeff_adjoint lam p a b
  · intro lam a b c d
    by_cases hab : a=c ∧ b=d <;>
      simpa only [hab, ite_true, ite_false] using youngRep_orthogonality_same lam a b c d
  · intro lam mu a b c d hne
    exact youngRep_orthogonality_other lam mu hne a b c d
  · intro p
    by_cases hp : p=1 <;> simpa only [hp, ite_true, ite_false] using youngRep_complete k p

/-- Literal one-factor Fourier projector/matrix unit on the physical words. -/
abbrev singleUnits (A : Type) [Fintype A] (k : ℕ) :=
  C126FiniteFourierMatrixUnits.fourier (wordP A k) (fun lam : Shape k => youngRep lam)

theorem singleUnits_laws (A : Type) [Fintype A] (k : ℕ) :
    MatrixUnits Tableau (singleUnits A k) := by
  letI : ∀ lam : Shape k, Nonempty (Tableau lam) := fun lam => tableau_nonempty lam
  exact fourier_matrixUnits (fun lam : Shape k => youngRep lam) (young_fourierFamily k)
    (wordP A k) (wordP_mul A k) (wordP_one A k) (wordP_adjoint A k)

/-- Constructed physical one-factor range, with no imposed row-length restriction. -/
abbrev SingleRetainedIndex (A : Type) [Fintype A] (k : ℕ)
    (t : ∀ lam : Shape k, Tableau lam) :=
  Canonical.retainedIndex (singleUnits A k) (singleUnits_laws A k) t

/-- Source q^d_lambda, using a fixed physical range basis solely for cardinality. -/
def q (A : Type) [Fintype A] (k : ℕ) (lam : Shape k) : ℕ :=
  Fintype.card (SingleRetainedIndex A k rowMajorTableau lam)

theorem single_retained_card_trace (A : Type) [Fintype A] (k : ℕ)
    (t : ∀ lam : Shape k, Tableau lam) (lam : Shape k) :
    (Fintype.card (SingleRetainedIndex A k t lam) : ℂ) =
      Matrix.trace (singleUnits A k lam (t lam) (t lam)) := by
  unfold SingleRetainedIndex
  apply retainedIndex_card_trace

theorem q_trace (A : Type) [Fintype A] (k : ℕ) (lam : Shape k) (a : Tableau lam) :
    (q A k lam : ℂ) = Matrix.trace (singleUnits A k lam a a) := by
  rw [q, single_retained_card_trace]
  exact diagonal_trace_eq _ (singleUnits_laws A k) lam _ a

/-- The actual independent sector action is the literal tensor product. -/
theorem physicalP_factorization {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1)) (g : SectorGroup m j) :
    physicalP S T m j g = wordP S j.val g.1 ⊗ₖ wordP T (m-j.val) g.2 := by
  ext x y
  simp only [physicalP, wordP, Matrix.kronecker_apply, permutation, inclusion,
    sectorPermutation, Equiv.prodCongr_apply, Equiv.coe_toEmbedding]
  by_cases hs : x.1 = sitePermutation S j.val g.1 y.1 <;>
    by_cases ht : x.2 = sitePermutation T (m-j.val) g.2 y.2 <;>
      simp [inclusion, Prod.ext_iff, hs, ht]

/-- Source (6.1) for each actual one-factor physical rank. -/
theorem q_character_formula (A : Type) [Fintype A] (k : ℕ) (lam : Shape k) :
    (q A k lam : ℂ) = (Fintype.card (Equiv.Perm (Fin k)) : ℂ)⁻¹ *
      ∑ p : Equiv.Perm (Fin k), Matrix.trace (youngRep lam p⁻¹) *
        (Fintype.card A : ℂ)^cycleCount p := by
  rw [q_trace A k lam (rowMajorTableau lam)]
  have h := anchor_trace_character_formula (wordP A k)
    (fun lam : Shape k => youngRep lam) (fun lam p a b => youngRep_coeff_adjoint lam p a b)
    (singleUnits_laws A k) rowMajorTableau lam
  simpa only [singleUnits, wordP, sitePermutation_trace] using h

end C126PhysicalTensorDimension
