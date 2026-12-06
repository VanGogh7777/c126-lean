module

public import LeanPool.C126.C126ActualCompressedFamily
public import LeanPool.C126.C126QuantitativeSampleBound

@[expose] public section

/-! Unconditional fixed-source quantitative theorem for the SAME actual
compressed protocol. L precedes the target and every requested delta; the
positive spectral margin is an arbitrary valid target lower bound. -/
noncomputable section
namespace C126ValidMarginQuantitativeCompressedProtocol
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
Unlike the historical existential-margin theorem, the caller may specify any
strictly positive lam satisfying the actual PSD lower-bound condition.
The returned seed and actual compressed type work at the explicit source n.
All cyclic flags are included in the actual retained dimension. -/
theorem quantitative_compressed_protocol_of_margin :
 ∃ L : ℝ, 0 ≤ L ∧ ∀ σ : Mat T, Density (Matrix.of σ) →
   FullStabilizerInclusion U V ρ σ →
   ∀ lam : ℝ, 0 < lam →
   (Matrix.of σ-lam • (1 : Matrix T T ℂ)).PosSemidef →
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
 obtain ⟨L,hL,hcomp⟩ := exists_fixedSource_orbitComparison U V ρ hd hρ
 refine ⟨L,hL,?_⟩
 intro σ hσ hfixed lam hlam hmargin
 intro δ hδ
 let m := samples (L*riskConstant d) lam δ - 1
 have hm : m+1 = samples (L*riskConstant d) lam δ := by
   have hp := samples_pos (L*riskConstant d) lam δ
   dsimp [m];omega
 have hn : ((L*riskConstant d)/min (1/4) (min (lam/2) (δ/3)))^2 < (m+1 : ℕ) := by
   rw [hm]
   exact sample_threshold _ _ _
 obtain ⟨a,ha,hafull,haunit,hafixed,hmean,hret,hemit,hdist⟩ :=
   exact_target_small_correlation_of_orbitComparison U V ρ hd hρ L hL hcomp σ
     hσ hfixed lam δ hlam hδ hmargin m hn
 refine ⟨m,a,ha,hafull,hafixed,hm,hmean,?_⟩
 intro t
 have hp : 0 < Fintype.card (Fin d) + Fintype.card T := by simpa using
   (lt_of_lt_of_le hd (Nat.le_add_right d (Fintype.card T)))
 have hdim := encoded_card_le_source (S := Fin d) (T := T) m t hp
 refine ⟨hdim,channel_CP U V ρ a m t,channel_TP U V ρ a hd ha m t,
   state_density U V ρ a hd hρ ha m t,output_density U V ρ a hd hρ ha m t,
   on_product U V ρ a hd hρ m t,entire_return U V ρ a hd hρ ha m t,?_,
   output_separable U V ρ a hd hρ ha m t,?_,?_⟩
 · rw [emitted_target]
   exact hemit
 · exact (reference_distance_le U V ρ a hd hρ ha σ hσ m t).trans_lt hdist
 · intro hsmall
   have hdimR : (Fintype.card (Encoded (S := Fin d) (T := T) m t) : ℝ) ≤
     ((m+sourceExponent (Fin d) T).choose (sourceExponent (Fin d) T) : ℝ) := by exact_mod_cast hdim
   exact (mul_le_mul_of_nonneg_right hdimR (by positivity)).trans
     (by
       simpa only [m] using binomial_polynomial_bound (L*riskConstant d) lam δ hδ hsmall (sourceExponent (Fin d) T))

end C126ValidMarginQuantitativeCompressedProtocol
