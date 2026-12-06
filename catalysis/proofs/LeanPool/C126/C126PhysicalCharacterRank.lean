module

public import LeanPool.C126.C126PhysicalProjectorDimension

@[expose] public section


/-! Source §6.1 physical rank/character identity.  The q below is always the
cardinality of the accepted codec's actual spectral projector range. -/
noncomputable section
namespace C126PhysicalCharacterRank
open C126PhysicalProjectorDimension C126FiniteFourierMatrixUnits
open C126MatrixUnitCommutantCodec C126PhysicalFourierUnits
open C126YoungOrthogonal C126YoungProduct C126FlaggedPhysicalTwirlCodec
open C126SectorPermutationRepresentation C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {G J H : Type} [Group G] [Fintype G] [Fintype J] [Fintype H]
variable {M : J → Type} [∀ a, Fintype (M a)]

/-- Trace of the literal finite Fourier average. -/
theorem fourier_trace (P : G → Matrix H H ℂ)
    (D : ∀ a, G → Matrix (M a) (M a) ℂ) (a : J) (b c : M a) :
    Matrix.trace (C126FiniteFourierMatrixUnits.fourier P D a b c) =
      ((Fintype.card (M a) : ℂ)/(Fintype.card G : ℂ)) *
        ∑ g : G, star (D a g b c) * Matrix.trace (P g) := by
  simp only [C126FiniteFourierMatrixUnits.fourier, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]

/-- The central physical projector trace is a literal inverse-character sum.
The only coefficient fact used is unitarity's inverse-adjoint orientation. -/
theorem central_fourier_trace (P : G → Matrix H H ℂ)
    (D : ∀ a, G → Matrix (M a) (M a) ℂ)
    (hD : ∀ a g b c, star (D a g b c) = D a g⁻¹ c b) (a : J) :
    (∑ b : M a, Matrix.trace (C126FiniteFourierMatrixUnits.fourier P D a b b)) =
      ((Fintype.card (M a) : ℂ)/(Fintype.card G : ℂ)) *
        ∑ g : G, Matrix.trace (D a g⁻¹) * Matrix.trace (P g) := by
  simp_rw [fourier_trace, hD]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_mul]
  rfl

/-- Actual retained rank = inverse-character average, with the nonzero Young
multiplicity supplied by the anchor itself. No physical occurrence is assumed. -/
theorem retainedIndex_character_formula [DecidableEq H]
    (P : G → Matrix H H ℂ)
    (D : ∀ a, G → Matrix (M a) (M a) ℂ)
    (hD : ∀ a g b c, star (D a g b c) = D a g⁻¹ c b)
    (hF : MatrixUnits M (C126FiniteFourierMatrixUnits.fourier P D)) (t : ∀ a, M a) (a : J) :
    (Fintype.card (Canonical.retainedIndex (C126FiniteFourierMatrixUnits.fourier P D) hF t a) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, Matrix.trace (D a g⁻¹) * Matrix.trace (P g) := by
  have hn : (Fintype.card (M a) : ℂ) ≠ 0 := by
    haveI : Nonempty (M a) := ⟨t a⟩
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (M a) ≠ 0)
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ b : M a, Matrix.trace (C126FiniteFourierMatrixUnits.fourier P D a b b) := by
      simp_rw [diagonal_trace_eq (C126FiniteFourierMatrixUnits.fourier P D) hF a _ (t a)]
      rw [← retainedIndex_card_trace (C126FiniteFourierMatrixUnits.fourier P D) hF t a]
      simp
    _ = _ := central_fourier_trace P D hD a
    _ = _ := by ring

/-- The same rank formula stated directly as an actual anchor trace. -/
theorem anchor_trace_character_formula
    (P : G → Matrix H H ℂ)
    (D : ∀ a, G → Matrix (M a) (M a) ℂ)
    (hD : ∀ a g b c, star (D a g b c) = D a g⁻¹ c b)
    (hF : MatrixUnits M (C126FiniteFourierMatrixUnits.fourier P D))
    (t : ∀ a, M a) (a : J) :
    Matrix.trace (C126FiniteFourierMatrixUnits.fourier P D a (t a) (t a)) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, Matrix.trace (D a g⁻¹) * Matrix.trace (P g) := by
  have hn : (Fintype.card (M a) : ℂ) ≠ 0 := by
    have : Nonempty (M a) := ⟨t a⟩
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (M a) ≠ 0)
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ b : M a, Matrix.trace (C126FiniteFourierMatrixUnits.fourier P D a b b) := by
      simp_rw [diagonal_trace_eq (C126FiniteFourierMatrixUnits.fourier P D) hF a _ (t a)]
      simp
    _ = _ := central_fourier_trace P D hD a
    _ = _ := by ring

/-- Actual Young product character, independent of any real-basis convention. -/
def character {k l : ℕ} (a : C126YoungProduct.Label k l)
    (g : C126YoungProduct.Group k l) : ℂ := Matrix.trace (productRep a g)

/-- Source (6.1), directly on the physical two-factor sector. -/
theorem physical_retained_character_formula {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (a : C126YoungProduct.Label j.val (m-j.val)) :
    (Fintype.card (RetainedIndex (S := S) (T := T) m j t a) : ℂ) =
      (Fintype.card (SectorGroup m j) : ℂ)⁻¹ *
        ∑ g : SectorGroup m j, character a g⁻¹ *
          ((Fintype.card S : ℂ)^cycleCount g.1 *
            (Fintype.card T : ℂ)^cycleCount g.2) := by
  have h := anchor_trace_character_formula
    (physicalP S T m j) (fun a => productRep a)
    (fun a g b c => productRep_coeffAdjoint a g b c)
    (units_laws (S := S) (T := T) m j) t a
  calc
    _ = Matrix.trace (units (S := S) (T := T) m j a (t a) (t a)) := by
      unfold RetainedIndex
      apply retainedIndex_card_trace
    _ = _ := by
      simpa only [character, physicalP_trace, units,
        C126FiniteFourierMatrixUnits.fourier, physicalFourier] using h

/-- The encoded sector is the direct sum of these actual retained ranges. -/
theorem encodedSector_card {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    Fintype.card (EncodedSector (S := S) (T := T) m j t) =
      ∑ a, Fintype.card (RetainedIndex (S := S) (T := T) m j t a) := by
  exact Fintype.card_sigma

/-- Literal dimension of the entire accepted compressed catalyst, with no
extra flag multiplicity and no omission of zero physical ranges. -/
theorem encoded_card {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) :
    Fintype.card (Encoded (S := S) (T := T) m t) =
      ∑ j : Fin (m+1), ∑ a,
        Fintype.card (RetainedIndex (S := S) (T := T) m j (t j) a) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact encodedSector_card m j (t j)

/-- The assembled actual dimension is exactly the finite character/cycle sum. -/
theorem encoded_card_character {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) :
    (Fintype.card (Encoded (S := S) (T := T) m t) : ℂ) =
      ∑ j : Fin (m+1), ∑ a : C126YoungProduct.Label j.val (m-j.val),
        (Fintype.card (SectorGroup m j) : ℂ)⁻¹ *
          ∑ g : SectorGroup m j, character a g⁻¹ *
            ((Fintype.card S : ℂ)^cycleCount g.1 *
              (Fintype.card T : ℂ)^cycleCount g.2) := by
  rw [encoded_card]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  exact physical_retained_character_formula m j (t j) a

end C126PhysicalCharacterRank
