module

public import LeanPool.C126Compression

@[expose] public section

noncomputable section

section
namespace C126ActualFullStabilizerCyclicFamilyDraft
open MeasureTheory Filter
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126ContinuousExpectationBridge
open C126ContinuousLawPhysicalStates C126ContinuousCyclicCorrelation
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft
open C126FiniteICMeasurementDraft C126ActualICProductBornRiskDraft
open C126CompactOrbitAccuracyDraft C126ActualSameHaarLawAccuracyDraft
open scoped BigOperators Matrix ComplexOrder Topology Kronecker
attribute [local instance] Classical.propDecidable
attribute [local instance] sampleTopology sampleDiscrete sampleMeasurable sampleBorel
section Family
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (σ : Mat T)
variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))
def lawJoint (m : ℕ) : Mat (T × Catalyst d T m)  :=
  lawOmega (familyLaw U ρ hd hρ (m + 1)) ρ (familyTheta U V ρ σ (m + 1)) m
end Family
end C126ActualFullStabilizerCyclicFamilyDraft
end

section
namespace C126ActualCompressedFamily
open Matrix MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126FlaggedPhysicalTwirlCodec
open C126HaarOrbitDataDraft C126ActualFullStabilizerCyclicFamilyDraft
open C126ActualSameHaarLawAccuracyDraft C126ContinuousExpectationBridge
open C126ContinuousCyclicCorrelation C126ContinuousLawPhysicalStates
open C126CompactOrbitAccuracyDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d))
variable (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
def lawOutput (m : ℕ) (t : Anchors m) :
 Rect (T × Encoded (S := Fin d) (T := T) m t)
   (T × Encoded (S := Fin d) (T := T) m t) :=
 amplify (flaggedEncode m t) (Matrix.of (lawJoint U V ρ a hd hρ m))
end C126ActualCompressedFamily
end

section
namespace C126ActualCompressedFiniteIndexLift
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126FullStabilizerFiniteIndexInputDraft
open C126ActualFullStabilizerCyclicFamilyDraft
open C126FlaggedPhysicalTwirlCodec
open C126ActualCompressedFamily
open C126ContinuousCyclicCorrelation
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [CompactSpace G] [T2Space G] [Fintype T]
variable (K : Subgroup G) [K.FiniteIndex] [CompactSpace K]
attribute [local instance] subgroupMeasurable subgroupBorel quotientFintype
variable {d : ℕ} (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
 (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
 (ρ : Mat (Fin d)) (a : Mat T)
local notation "U₀" => restrictedRep K US hUS
local notation "V₀" => restrictedRep K UT hUT
variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))
def lawOutput (m : ℕ) (t : Anchors m) :
 Rect (T × Ambient K (T := T) (d := d) m t) (T × Ambient K (T := T) (d := d) m t) :=
 @C126NonnormalFiniteIndex.place _ _ T (retainedFintype m t) inferInstance
   (C126NonnormalFiniteIndex.identityCoset K)
   (C126ActualCompressedFamily.lawOutput U₀ V₀ ρ a hd hρ m t)
end C126ActualCompressedFiniteIndexLift
end

namespace C126Expanded.Compression
open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization C126QuantumEntropy
open C126FlaggedPhysicalTwirlCodec C126FullStabilizerFiniteIndexInputDraft
open C126ActualFullStabilizerCyclicFamilyDraft C126ContinuousCyclicCorrelation
open scoped Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
open MeasureTheory C126HaarOrbitDataDraft

section Local
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
/-- Equations (S12) and (S14) for the compact-group family itself. -/
theorem exact_local_compression (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
    (∀ ξ : Mat T, Density (Matrix.of ξ) →
      distance (C126ActualCompressedFamily.lawOutput U V ρ a hd hρ m t)
        (Matrix.of ξ ⊗ₖ C126ActualCompressedFamily.state U V ρ a hd hρ m t) =
      distance (lawJoint U V ρ a hd hρ m) (tensor ξ (catalystState U V ρ a hd hρ m))) ∧
    mutualInformation (C126ActualCompressedFamily.lawOutput U V ρ a hd hρ m t) =
      mutualInformation (Matrix.of (lawJoint U V ρ a hd hρ m)) := by
  have hJoint : jointOutput U V ρ a hd hρ m = lawJoint U V ρ a hd hρ m :=
    C126ActualCompressedFamily.jointOutput_eq_lawOmega U V ρ a hd hρ ha m
  constructor
  · intro ξ hξ
    simpa only [C126ActualCompressedFamily.lawOutput,
      C126ActualCompressedFamily.output, hJoint] using
      (C126ActualCompressedFamily.reference_distance_eq U V ρ a hd hρ ha ξ hξ m t)
  · simpa only [C126ActualCompressedFamily.lawOutput,
      C126ActualCompressedFamily.output, hJoint] using
      (C126ActualCompressedFamily.mutualInformation_eq U V ρ a hd hρ ha m t)
end Local

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [Fintype T]
variable (K : Subgroup G) [K.FiniteIndex] [CompactSpace K]
local instance subgroupMeasurable : MeasurableSpace K := borel K
local instance subgroupBorel : BorelSpace K := ⟨rfl⟩
local instance quotientFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
variable {d : ℕ} (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
local notation "U₀" => restrictedRep K US hUS
local notation "V₀" => restrictedRep K UT hUT


/-- The same equalities after placing the compressed family in the identity
coset of a compact finite-index subgroup. The complete catalyst is retained. -/
theorem exact_lifted_compression (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
    (∀ ξ : Mat T, Density (Matrix.of ξ) →
      distance (C126ActualCompressedFiniteIndexLift.lawOutput K US hUS UT hUT ρ a hd hρ m t)
        (Matrix.of ξ ⊗ₖ C126ActualCompressedFiniteIndexLift.state K US hUS UT hUT ρ a hd hρ m t) =
      distance (lawJoint U₀ V₀ ρ a hd hρ m) (tensor ξ (catalystState U₀ V₀ ρ a hd hρ m))) ∧
    mutualInformation (C126ActualCompressedFiniteIndexLift.lawOutput K US hUS UT hUT ρ a hd hρ m t) =
      mutualInformation (Matrix.of (lawJoint U₀ V₀ ρ a hd hρ m)) := by
  have hJoint : jointOutput U₀ V₀ ρ a hd hρ m = lawJoint U₀ V₀ ρ a hd hρ m :=
    C126ActualCompressedFamily.jointOutput_eq_lawOmega U₀ V₀ ρ a hd hρ ha m
  constructor
  · intro ξ hξ
    simpa only [C126ActualCompressedFiniteIndexLift.lawOutput, C126ActualCompressedFiniteIndexLift.output,
      C126ActualCompressedFamily.lawOutput, C126ActualCompressedFamily.output, hJoint] using
      (C126ActualCompressedFiniteIndexLift.original_reference_distance_eq
        K US hUS UT hUT ρ a hd hρ ha ξ hξ m t)
  · simpa only [C126ActualCompressedFiniteIndexLift.lawOutput, C126ActualCompressedFiniteIndexLift.output,
      C126ActualCompressedFamily.lawOutput, C126ActualCompressedFamily.output, hJoint] using
      (C126ActualCompressedFiniteIndexLift.original_mutualInformation_eq
        K US hUS UT hUT ρ a hd hρ ha m t)

end C126Expanded.Compression
end
