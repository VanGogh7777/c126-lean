module

public import LeanPool.C126.C126ValidMarginQuantitativeCompressedProtocol

@[expose] public section

/-! Unconditional fixed-source quantitative theorem for the SAME actual
compressed protocol. L precedes the target and every requested delta; the
positive spectral margin is fixed once for each positive-definite target. -/
noncomputable section
namespace C126ActualQuantitativeCompressedProtocol
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualSameHaarLawAccuracyDraft
open C126ActualFullStabilizerCyclicFamilyDraft C126ActualSeedMeanInvariantSpace
open C126OrbitComparisonRate C126FixedSourceUniformOrbitComparison
open C126ActualFiniteSampleExactSeed C126ActualStableWordDimension
open C126FlaggedPhysicalTwirlCodec C126ActualCompressedFamily
open C126AbstractCPTPKraus C126QuantitativeSampleBound
open C126ContinuousCyclicCorrelation C126ContinuousWholeCatalystSeparability
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 300000

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T) (ρ : Mat (Fin d))
 (hd : 0 < d) (hρ : Density (Matrix.of ρ))

/-- No comparator, desired rank, channel, convergence or resource-bound premise.
The returned seed and actual compressed type work at the explicit source n.
All cyclic flags are included in the actual retained dimension. -/
theorem quantitative_compressed_protocol :
 ∃ L : ℝ, 0 ≤ L ∧ ∀ σ : Mat T, Density (Matrix.of σ) →
   (Matrix.of σ).PosDef → FullStabilizerInclusion U V ρ σ →
   ∃ lam : ℝ, 0 < lam ∧
   (Matrix.of σ-lam • (1 : Matrix T T ℂ)).PosSemidef ∧
   ∀ δ : ℝ, 0 < δ →
   ∃ (m : ℕ) (a : Mat T), Density (Matrix.of a) ∧ (Matrix.of a).PosDef ∧
    FullStabilizerInclusion U V ρ a ∧
    m+1 = samples (L*riskConstant d) lam δ ∧
    familyMean U V ρ hd hρ (m+1) a = σ ∧
    ∀ t : Anchors m,
     Fintype.card (Encoded (S := Fin d) (T := T) m t) ≤
       Nat.choose (m+sourceExponent (Fin d) T) (sourceExponent (Fin d) T) ∧
     CompletelyPositive (channel U V ρ a m t) ∧
     TracePreserving (channel U V ρ a m t) ∧
     Density (state U V ρ a hd hρ m t) ∧
     Density (output U V ρ a hd hρ m t) ∧
     channel U V ρ a m t (Matrix.of ρ ⊗ₖ state U V ρ a hd hρ m t) =
       output U V ρ a hd hρ m t ∧
     Matrix.of (leftTrace (Matrix.of.symm (output U V ρ a hd hρ m t))) =
       state U V ρ a hd hρ m t ∧
     rightTrace (Matrix.of.symm (output U V ρ a hd hρ m t)) = σ ∧
     Separable (output U V ρ a hd hρ m t) ∧
     distance (output U V ρ a hd hρ m t)
       (Matrix.of σ ⊗ₖ state U V ρ a hd hρ m t) < δ ∧
     (δ ≤ min (3/4) (3*lam/2) →
      (Fintype.card (Encoded (S := Fin d) (T := T) m t) : ℝ) *
        δ^(2*sourceExponent (Fin d) T) ≤
       (9*(L*riskConstant d)^2+1)^(sourceExponent (Fin d) T)) := by
 obtain ⟨L,hL,hprotocol⟩ :=
   C126ValidMarginQuantitativeCompressedProtocol.quantitative_compressed_protocol_of_margin
     U V ρ hd hρ
 refine ⟨L,hL,?_⟩
 intro σ hσ hσfull hfixed
 obtain ⟨lam,hlam,hmargin⟩ := positiveDefinite_density_has_spectral_margin σ hσ hσfull
 exact ⟨lam,hlam,hmargin,hprotocol σ hσ hfixed lam hlam hmargin⟩

end C126ActualQuantitativeCompressedProtocol
