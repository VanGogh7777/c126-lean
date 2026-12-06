module

public import LeanPool.C126.C126SamePhysicalQuantitativeTheorem
public import LeanPool.C126.C126ValidMarginQuantitativeCompressedProtocol
public import LeanPool.C126.C126TargetMinimumEigenvalue

@[expose] public section

/-! Final same-physical-protocol quantitative sufficiency. Compact Lie groups
are covered by the more general compact Hausdorff locally connected API.
The criterion uses EVERY element of the source stabilizer inside G0. -/
noncomputable section
namespace C126SamePhysicalMinimumEigenvalue
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualFullStabilizerCyclicFamilyDraft C126ActualSeedMeanInvariantSpace
open C126ActualSameHaarLawAccuracyDraft C126ActualStableWordDimension
open C126FlaggedPhysicalTwirlCodec C126FullStabilizerFiniteIndexInputDraft
open C126ActualG0FiniteIndexCyclicBindingDraft
open C126ValidMarginQuantitativeCompressedProtocol C126QuantitativeSampleBound
open C126TargetMinimumEigenvalue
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

/-- Source-fixed L; literal smallest target eigenvalue; every delta>0.
The actual finite catalyst includes cyclic flag, actual retained Fourier
ranges and the entire finite ambient coset register. The displayed N is
exactly floor((K_rho/min(1/4,lambda_min/2,delta/3))^2)+1.
The named minimum is proved to be the least actual real spectral value.
The last inequality is the explicit O(delta^(-2p)) bound as delta tends to0.
Neither L, a desired dimension inequality nor a desired physical channel is
an input. The source density may be singular. -/
theorem same_physical_minimum_eigenvalue_sufficiency :
 ∃ L : ℝ, 0 ≤ L ∧ ∀ (σ : Mat T) (hσ : Density (Matrix.of σ)), (Matrix.of σ).PosDef →
  (∀ g : G, g ∈ K₀ →
   conjugate (US g : Matrix (Fin d) (Fin d) ℂ) (Matrix.of ρ) = Matrix.of ρ →
   conjugate (UT g : Matrix T T ℂ) (Matrix.of σ) = Matrix.of σ) →
  0 < minimumEigenvalue (Matrix.of σ) hσ ∧
  (Matrix.of σ-minimumEigenvalue (Matrix.of σ) hσ • (1 : Matrix T T ℂ)).PosSemidef ∧
  ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (a : Mat T) (t : Anchors m),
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
    (Fintype.card (G ⧸ K₀) : ℝ) * (9*(L*riskConstant d)^2+1)^(sourceExponent (Fin d) T)) := by
 obtain ⟨L,hL,hlocal⟩ := quantitative_compressed_protocol_of_margin U₀ V₀ ρ hd hρ
 refine ⟨L,hL,?_⟩
 intro σ hσ hσfull hH
 have hfixed := actual_restricted_full_stabilizer US hUS UT hUT ρ σ hH
 have hlam := minimumEigenvalue_pos (Matrix.of σ) hσ hσfull
 have hmargin := subtract_minimumEigenvalue_posSemidef (Matrix.of σ) hσ
 have hδall := hlocal σ hσ hfixed (minimumEigenvalue (Matrix.of σ) hσ) hlam hmargin
 refine ⟨hlam,hmargin,?_⟩
 intro δ hδ
 obtain ⟨m,a,ha,hafull,hafixed,hm,hmean,hat⟩ := hδall δ hδ
 let t : Anchors m := canonicalAnchors m
 obtain ⟨hdim,hcp,htp,htau,homega,hout,hreturn,hemit,hsep,hdist,hrate⟩ := hat t
 refine ⟨m,a,t,ha,hafull,hafixed,hm,hmean,
   C126ActualCompressedFiniteIndexLift.hom_continuous K₀ US hUS UT hUT
     (C126NonnormalFiniteIndex.identityComponent_open G) m t,
   C126ActualCompressedFiniteIndexLift.channel_CP K₀ US hUS UT hUT ρ a m t,
   C126ActualCompressedFiniteIndexLift.channel_TP K₀ US hUS UT hUT ρ a hd ha m t,
   C126ActualCompressedFiniteIndexLift.channel_covariant K₀ US hUS UT hUT ρ a hd ha m t,
   C126ActualCompressedFiniteIndexLift.state_density K₀ US hUS UT hUT ρ a hd hρ ha m t,
   C126ActualCompressedFiniteIndexLift.output_density K₀ US hUS UT hUT ρ a hd hρ ha m t,
   C126ActualCompressedFiniteIndexLift.on_product K₀ US hUS UT hUT ρ a hd hρ m t,
   C126ActualCompressedFiniteIndexLift.entire_return K₀ US hUS UT hUT ρ a hd hρ ha m t,?_,
   C126ActualCompressedFiniteIndexLift.output_separable K₀ US hUS UT hUT ρ a hd hρ ha m t,?_,
   C126ActualCompressedFiniteIndexLift.dimension_eq K₀ m t,
   C126ActualCompressedFiniteIndexLift.dimension_bound K₀ hd m t,?_⟩
 · rw [C126ActualCompressedFiniteIndexLift.emitted_target]
   apply congrArg Matrix.of
   exact (C126ActualCompressedFamily.emitted_target U₀ V₀ ρ a hd hρ m t).symm.trans hemit
 · rw [C126ActualCompressedFiniteIndexLift.reference_distance_eq]
   exact hdist
 · intro hsmall
   rw [C126ActualCompressedFiniteIndexLift.dimension_eq,Nat.cast_mul,mul_assoc]
   exact mul_le_mul_of_nonneg_left (hrate hsmall) (Nat.cast_nonneg _)

end C126SamePhysicalMinimumEigenvalue
