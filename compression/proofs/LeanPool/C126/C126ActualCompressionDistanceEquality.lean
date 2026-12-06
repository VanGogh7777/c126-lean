module

public import LeanPool.C126.C126ActualCompressedFiniteIndexLift

@[expose] public section


/-! Exact trace-distance preservation for the actual reversible joint compression.
The reverse inequality uses the actual flagged CPTP decoder and exact recovery
of the same Haar/cyclic joint output, rather than an isometry certificate.
The arbitrary reference target need only be a density; neither full rank nor
nonempty retained projector ranges are assumed. -/
noncomputable section
namespace C126ActualCompressedFamily
open Matrix MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126CompressedActualCyclicProtocol C126CompressedPhysicalCovariance
open C126HaarOrbitDataDraft C126ActualFullStabilizerCyclicFamilyDraft
open C126ActualSameHaarLawAccuracyDraft C126ContinuousExpectationBridge
open C126ContinuousCyclicCorrelation C126ContinuousLawPhysicalStates
open C126CompactOrbitAccuracyDraft C126ExactFiniteCopyOrbitBound
open C126AbstractCPTPKraus
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 350000

/-- The complex-linear realization of the same actual physical decoder. -/
theorem decoder_coe {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) :
    (flaggedDecoder (S := S) (T := T) m t :
      Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t) →
        Rect (Cat S T m) (Cat S T m)) = flaggedDecode m t := rfl

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
local instance traceSampleTopology (N : ℕ) : TopologicalSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance traceSampleDiscrete (N : ℕ) : DiscreteTopology (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
local instance traceSampleMeasurable (N : ℕ) : MeasurableSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance traceSampleBorel (N : ℕ) : BorelSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleBorel d N
local instance traceLawProbability (N : ℕ) : IsProbabilityMeasure (familyLaw U ρ hd hρ N) :=
 familyLaw_probability U ρ hd hρ N

/-- The actual original-input output is the correlated output of the same
Haar law, with no supplied output-law or recovery premise. -/
theorem jointOutput_eq_lawOmega (ha : Density (Matrix.of a)) (m : ℕ) :
    jointOutput U V ρ a hd hρ m =
      lawOmega (familyLaw U ρ hd hρ (m+1)) ρ (familyTheta U V ρ a (m+1)) m := by
  exact (compact_continuous_law_realized_actual_endpoints
    (familyLaw U ρ hd hρ (m+1)) ρ (familyTheta U V ρ a (m+1))
    (theta_entries_continuous U V ρ a (m+1)) hρ.2
    (fun q => (familyTheta_density U V ρ a ha (m+1) q).2) m
    (upstream U V ρ a m) (upstream_same_law U V ρ a hd hρ ha m)).1

/-- Decoding the actual compressed joint state restores its entire correlated
uncompressed output, including all emitted-target off-diagonal coefficients. -/
theorem output_recovery (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
    amplify (flaggedDecode m t) (output U V ρ a hd hρ m t) =
      Matrix.of (jointOutput U V ρ a hd hρ m) := by
  let μ := familyLaw U ρ hd hρ (m+1)
  let θ := familyTheta U V ρ a (m+1)
  obtain ⟨E,hE,hEone⟩ := exists_probability_expectation μ
  have hi := compact_continuous_all_entry_integrability μ ρ θ
    (theta_entries_continuous U V ρ a (m+1)) m
  have he := omega_eq_lawOmega μ E hE ρ θ m hi.2.2.2
  unfold output
  rw [jointOutput_eq_lawOmega U V ρ a hd hρ ha m]
  change amplify (flaggedDecode m t)
    (amplify (flaggedEncode m t) (Matrix.of (lawOmega μ ρ θ m))) = _
  rw [← he,actual_omega_recovery]

/-- The actual local joint compression preserves distance to every product
reference xi tensor the full catalyst, by contraction of both physical maps. -/
theorem reference_distance_eq (ha : Density (Matrix.of a)) (ξ : Mat T)
    (hξ : Density (Matrix.of ξ)) (m : ℕ) (t : Anchors m) :
    distance (output U V ρ a hd hρ m t)
      (Matrix.of ξ ⊗ₖ state U V ρ a hd hρ m t) =
    distance (jointOutput U V ρ a hd hρ m)
      (tensor ξ (catalystState U V ρ a hd hρ m)) := by
  apply le_antisymm (reference_distance_le U V ρ a hd hρ ha ξ hξ m t)
  let R := amplifyLinear (flaggedDecoder (S := Fin d) (T := T) m t) (W := T)
  have hp : ∀ X, X.PosSemidef → (R X).PosSemidef := by
    intro X hX
    change (amplify (flaggedDecoder m t) X).PosSemidef
    rw [decoder_coe]
    exact flaggedDecode_amplified_positive m t X hX
  have ht : ∀ X, Matrix.trace (R X) = Matrix.trace X := by
    intro X
    change Matrix.trace (amplify (flaggedDecoder m t) X) = _
    rw [decoder_coe]
    exact flaggedDecode_amplified_trace m t X
  have h := positiveTP_distance R hp ht
    (output U V ρ a hd hρ m t)
    (Matrix.of ξ ⊗ₖ state U V ρ a hd hρ m t)
    (output_density U V ρ a hd hρ ha m t).1.isHermitian
    (tensor_density ξ (Matrix.of.symm (state U V ρ a hd hρ m t))
      hξ (state_density U V ρ a hd hρ ha m t)).1.isHermitian
  have hOutput : R (output U V ρ a hd hρ m t) =
      Matrix.of (jointOutput U V ρ a hd hρ m) := by
    change amplify (flaggedDecoder m t) _ = _
    rw [decoder_coe]
    exact output_recovery U V ρ a hd hρ ha m t
  have hReference : R (Matrix.of ξ ⊗ₖ state U V ρ a hd hρ m t) =
      Matrix.of (tensor ξ (catalystState U V ρ a hd hρ m)) := by
    change amplify (flaggedDecoder m t)
      (Matrix.of (tensor ξ (Matrix.of.symm (state U V ρ a hd hρ m t)))) = _
    rw [amplify_tensor,flaggedDecoder_eq]
    change Matrix.of ξ ⊗ₖ flaggedDecode m t
      (flaggedEncode m t (Matrix.of (catalystState U V ρ a hd hρ m))) = _
    rw [catalyst_recovery]
    rfl
  rw [hOutput,hReference] at h
  exact h

end C126ActualCompressedFamily

namespace C126ActualCompressedFiniteIndexLift
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126FlaggedPhysicalTwirlCodec C126FullStabilizerFiniteIndexInputDraft
open C126ActualFullStabilizerCyclicFamilyDraft
open C126ActualG0FiniteIndexCyclicBindingDraft
open C126ContinuousCyclicCorrelation
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [Fintype T]
variable (K : Subgroup G) [K.FiniteIndex] [CompactSpace K]
local instance traceSubgroupMeasurable : MeasurableSpace K := borel K
local instance traceSubgroupBorel : BorelSpace K := ⟨rfl⟩
local instance traceQuotientFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
variable {d : ℕ} (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
local notation "U₀" => restrictedRep K US hUS
local notation "V₀" => restrictedRep K UT hUT

/-- Actual finite-index induction adds no distance loss: the same equality
holds for its physical encoded output and full finite-index catalyst. -/
theorem original_reference_distance_eq (ha : Density (Matrix.of a)) (ξ : Mat T)
    (hξ : Density (Matrix.of ξ)) (m : ℕ) (t : Anchors m) :
    distance (output K US hUS UT hUT ρ a hd hρ m t)
      (Matrix.of ξ ⊗ₖ state K US hUS UT hUT ρ a hd hρ m t) =
    distance (jointOutput U₀ V₀ ρ a hd hρ m)
      (tensor ξ (catalystState U₀ V₀ ρ a hd hρ m)) := by
  rw [reference_distance_eq K US hUS UT hUT ρ a hd hρ ξ m t]
  exact C126ActualCompressedFamily.reference_distance_eq U₀ V₀ ρ a hd hρ ha ξ hξ m t

end C126ActualCompressedFiniteIndexLift
