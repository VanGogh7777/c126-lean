module

public import LeanPool.C126.C126SamePhysicalMinimumEigenvalue
public import LeanPool.C126.C126ActualDimensionAsymptotic

@[expose] public section

/-! Final same-physical-protocol quantitative sufficiency. Compact Lie groups
are covered by the more general compact Hausdorff locally connected API.
The criterion uses EVERY element of the source stabilizer inside G0. -/
noncomputable section
namespace C126LiteralMemorySamePhysicalTheorem
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualFullStabilizerCyclicFamilyDraft C126ActualSeedMeanInvariantSpace
open C126ActualSameHaarLawAccuracyDraft C126ActualStableWordDimension
open C126FlaggedPhysicalTwirlCodec C126FullStabilizerFiniteIndexInputDraft
open C126ActualG0FiniteIndexCyclicBindingDraft
open C126ValidMarginQuantitativeCompressedProtocol C126QuantitativeSampleBound
open C126TargetMinimumEigenvalue C126ActualDimensionAsymptotic
open C126ParityMultisetCoefficient
open C126SamePhysicalQuantitativeTheorem (canonicalAnchors)
open C126AbstractCPTPKraus C126ContinuousCyclicCorrelation
open C126ContinuousWholeCatalystSeparability
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [CompactSpace G] [T2Space G] [LocallyConnectedSpace G] [Fintype T]
local notation "K₀" => Subgroup.connectedComponentOfOne G
local instance identityCompact : CompactSpace K₀ :=
 isCompact_iff_compactSpace.mp (isClosed_connectedComponent.isCompact)
local instance identityMeasurable : MeasurableSpace K₀ := borel K₀
local instance identityBorel : BorelSpace K₀ := ⟨rfl⟩
local instance identityFiniteIndex : Subgroup.FiniteIndex K₀ :=
 C126NonnormalFiniteIndex.identityComponent_finiteIndex G
local instance quotientFintype : Fintype (G ⧸ K₀) := (K₀).fintypeQuotientOfFiniteIndex

variable {d : ℕ} (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
 (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
 (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
local notation "U₀" => restrictedRep K₀ US hUS
local notation "V₀" => restrictedRep K₀ UT hUT
local notation "A" => C126ActualCompressedFiniteIndexLift.Ambient K₀ (T := T) (d := d)
local notation "τ" => C126ActualCompressedFiniteIndexLift.state K₀ US hUS UT hUT ρ
local notation "Φ" => C126ActualCompressedFiniteIndexLift.channel K₀ US hUS UT hUT ρ
local notation "ω" => C126ActualCompressedFiniteIndexLift.output K₀ US hUS UT hUT ρ
local notation "W" => C126ActualCompressedFiniteIndexLift.hom K₀ US hUS UT hUT

/-- Source retained-memory theorem for the SAME selected physical witness.
L is fixed before target and tolerance; the literal target spectral minimum
sets the square-inside-floor sample count. The same whole retained catalyst
has the exact source coefficient dimension and an explicit eventual
one-lower-power remainder with leading constant [G:G0]/(2^B p!).
No numerical optimized L, runtime/gate complexity or lower bound is asserted. -/
theorem literal_memory_same_physical_sufficiency :
 ∃ L : ℝ, 0 ≤ L ∧ ∀ (σ : Mat T) (hσ : Density (Matrix.of σ)), (Matrix.of σ).PosDef →
  (∀ g : G, g ∈ K₀ →
   conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
   conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ) →
  0 < minimumEigenvalue (Matrix.of σ) hσ ∧
  (Matrix.of σ-minimumEigenvalue (Matrix.of σ) hσ • (1 : Matrix T T ℂ)).PosSemidef ∧
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
  ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (a : Mat T) (t : Anchors m),
  (
   Density (Matrix.of a) ∧ (Matrix.of a).PosDef ∧
   FullStabilizerInclusion U₀ V₀ ρ a ∧
   m+1 = ⌊((L*riskConstant d) /
     min (1/4) (min (minimumEigenvalue (Matrix.of σ) hσ/2) (δ/3)))^2⌋₊+1 ∧
   familyMean U₀ V₀ ρ hd hρ (m+1) a = σ ∧
   Continuous (W m t) ∧
   CompletelyPositive (Φ a m t) ∧ TracePreserving (Φ a m t) ∧
   (∀ (g : G) (X : Rect (Fin d × A m t) (Fin d × A m t)),
    Φ a m t (((US g : Matrix _ _ ℂ) ⊗ₖ (W m t g : Matrix _ _ ℂ)) * X *
      ((US g : Matrix _ _ ℂ) ⊗ₖ (W m t g : Matrix _ _ ℂ))ᴴ) =
    ((UT g : Matrix _ _ ℂ) ⊗ₖ (W m t g : Matrix _ _ ℂ)) * Φ a m t X *
      ((UT g : Matrix _ _ ℂ) ⊗ₖ (W m t g : Matrix _ _ ℂ))ᴴ) ∧
   Density (τ a hd hρ m t) ∧ Density (ω a hd hρ m t) ∧
   Φ a m t (Matrix.of ρ ⊗ₖ τ a hd hρ m t) = ω a hd hρ m t ∧
   C126NonnormalFiniteIndex.leftMarginal (ω a hd hρ m t) = τ a hd hρ m t ∧
   C126NonnormalFiniteIndex.rightMarginal (ω a hd hρ m t) = Matrix.of σ ∧
   Separable (ω a hd hρ m t) ∧
   distance (ω a hd hρ m t) (Matrix.of σ ⊗ₖ τ a hd hρ m t) < δ ∧
   Fintype.card (A m t) = Fintype.card (G ⧸ K₀) *
     Fintype.card (Encoded (S := Fin d) (T := T) m t) ∧
   Fintype.card (A m t) ≤ Fintype.card (G ⧸ K₀) *
     (m+sourceExponent (Fin d) T).choose (sourceExponent (Fin d) T) ∧
   (δ ≤ min (3/4) (3*minimumEigenvalue (Matrix.of σ) hσ/2) →
    (Fintype.card (A m t) : ℝ) * δ^(2*sourceExponent (Fin d) T) ≤
    (Fintype.card (G ⧸ K₀) : ℝ) * (9*(L*riskConstant d)^2+1)^(sourceExponent (Fin d) T))) ∧
   (Fintype.card (A m t) : ℤ) = (Fintype.card (G ⧸ K₀) : ℤ) *
     PowerSeries.coeff m (sourceFPS (d+Fintype.card T)
       (edgeCount d (Fintype.card T))) ∧
   (N₀ ≤ m+1 →
    ‖(Fintype.card (A m t) : ℝ) - (Fintype.card (G ⧸ K₀) : ℝ) *
      (m+1 : ℝ)^(exponent d (Fintype.card T)) /
        ((2:ℝ)^(edgeCount d (Fintype.card T)) *
          (exponent d (Fintype.card T)).factorial)‖ ≤
     C * (m+1 : ℝ)^(exponent d (Fintype.card T)-1)) := by
 obtain ⟨L,hL,hphysical⟩ :=
   C126SamePhysicalMinimumEigenvalue.same_physical_minimum_eigenvalue_sufficiency
     US hUS UT hUT ρ hd hρ
 refine ⟨L,hL,?_⟩
 intro σ hσ hσfull hH
 obtain ⟨hlam,hmargin,hδall⟩ := hphysical σ hσ hσfull hH
 have hT : 0 < Fintype.card T := by
   letI := density_index_nonempty (Matrix.of σ) hσ
   exact Fintype.card_pos
 have hA : 2 ≤ d+Fintype.card T := by omega
 obtain ⟨C,hC,N₀,hremainder⟩ := ambient_dimension_uniform_bound K₀ d hA
 refine ⟨hlam,hmargin,C,hC,N₀,?_⟩
 intro δ hδ
 obtain ⟨m,a,t,hprotocol⟩ := hδall δ hδ
 refine ⟨m,a,t,hprotocol,?_,?_⟩
 · exact C126AmbientExactCoefficientDimension.ambient_card_coefficient K₀ m t
 · intro hn
   simpa using hremainder (m+1) hn t

end C126LiteralMemorySamePhysicalTheorem
