module

public import LeanPool.C126.C126PhysicalCodecConditionalEntropy
public import LeanPool.C126.C126ActualCompressionDistanceEquality

@[expose] public section


/-! Exact mutual-information preservation by the actual mixed-multiplicity
compression. The proof cancels the derived entropy of the discarded maximally
mixed multiplicities; it does not assume quantum data processing. -/
noncomputable section
namespace C126ActualCompressionInformationEquality
open Matrix MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126QuantumEntropy C126PhysicalCodecConditionalEntropy
open C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126CompressedActualCyclicProtocol C126PhysicalFourierUnits C126YoungProduct
open C126ActualCompressedFamily C126ContinuousExpectationBridge
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {S T Q : Type} [Fintype S] [Fintype T]

/-- The literal actual joint family, rather than just its catalyst marginal,
has exactly the same conditional entropy after the accepted compression. -/
theorem conditionalEntropy_omega
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (m : ℕ) (t : Anchors m)
    (hOmega : (Matrix.of (omega E rho theta m)).PosSemidef) :
    conditionalEntropy (amplify (flaggedEncode m t) (Matrix.of (omega E rho theta m))) =
      conditionalEntropy (Matrix.of (omega E rho theta m)) := by
  let b : ∀ j : Fin (m+1), Rect (T × Sector S T m j) (T × Sector S T m j) :=
    fun j => ((m+1 : ℕ) : ℂ)⁻¹ • Matrix.of (jointBlock E rho theta m j)
  have he : Matrix.of (omega E rho theta m) =
      Matrix.of (jointDiagonal (fun j => Matrix.of.symm (b j))) := by
    ext ⟨r,j,x⟩ ⟨s,k,y⟩
    by_cases hjk : j = k
    · subst k; simp [omega, jointDiagonal, b, Matrix.smul_apply]
    · simp [omega, jointDiagonal, hjk]
  have hb (j : Fin (m+1)) : (b j).PosSemidef := by
    have heBlock : b j = (Matrix.of (omega E rho theta m)).submatrix
        (fun x : T × Sector S T m j => (x.1,⟨j,x.2⟩))
        (fun x : T × Sector S T m j => (x.1,⟨j,x.2⟩)) := by
      ext x y
      simp [b, omega, jointDiagonal, Matrix.smul_apply, Matrix.submatrix]
    rw [heBlock]
    exact hOmega.submatrix _
  rw [he]
  apply conditionalEntropy_flaggedEncode_jointDiagonal m t b hb
  intro j r s a c d
  have hc : (Matrix.of fun h k => b j (r,h) (s,k)) =
      ((m+1 : ℕ) : ℂ)⁻¹ • (Matrix.of fun h k => jointBlock E rho theta m j (r,h) (s,k)) := by
    ext x y
    simp [b, Matrix.smul_apply]
  rw [hc, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  exact (physicalFourier_jointBlock_commutes m j E rho theta (productRep a) c d r s).symm

/-- Exact source MI equality. Singular states and zero physical retained ranges
are admitted. Only positivity of the actual joint family is needed here. -/
theorem mutualInformation_omega
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (m : ℕ) (t : Anchors m)
    (hOmega : (Matrix.of (omega E rho theta m)).PosSemidef) :
    mutualInformation (amplify (flaggedEncode m t) (Matrix.of (omega E rho theta m))) =
      mutualInformation (Matrix.of (omega E rho theta m)) := by
  rw [mutualInformation_eq_entropy_sub_conditional,
    mutualInformation_eq_entropy_sub_conditional, conditionalEntropy_omega E rho theta m t hOmega]
  have hm := rightTrace_amplify (flaggedEncode (S := S) (T := T) m t)
    (flaggedEncode_trace m t) (Matrix.of (omega E rho theta m))
  exact congrArg (fun z : Mat T => entropy (Matrix.of z) -
    conditionalEntropy (Matrix.of (omega E rho theta m))) hm

end C126ActualCompressionInformationEquality

namespace C126ActualCompressedFamily
open Matrix MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126QuantumEntropy C126ActualCompressionInformationEquality
open C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126HaarOrbitDataDraft C126ActualFullStabilizerCyclicFamilyDraft
open C126ActualSameHaarLawAccuracyDraft C126ContinuousExpectationBridge
open C126ContinuousCyclicCorrelation C126ContinuousLawPhysicalStates
open C126CompactOrbitAccuracyDraft C126ExactFiniteCopyOrbitBound
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
local instance informationSampleTopology (N : ℕ) : TopologicalSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance informationSampleDiscrete (N : ℕ) : DiscreteTopology (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
local instance informationSampleMeasurable (N : ℕ) : MeasurableSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance informationSampleBorel (N : ℕ) : BorelSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleBorel d N
local instance informationLawProbability (N : ℕ) : IsProbabilityMeasure (familyLaw U ρ hd hρ N) :=
 familyLaw_probability U ρ hd hρ N

/-- Same corrected seed, Haar law, n, physical channel and joint output. Exact
compression preserves actual quantum mutual information, with no full-rank
or nonzero retained-range assumption and no information certificate premise. -/
theorem mutualInformation_eq (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
    mutualInformation (output U V ρ a hd hρ m t) =
      mutualInformation (Matrix.of (jointOutput U V ρ a hd hρ m)) := by
  let μ := familyLaw U ρ hd hρ (m+1)
  let θ := familyTheta U V ρ a (m+1)
  obtain ⟨E,hE,hEone⟩ := exists_probability_expectation μ
  have hi := compact_continuous_all_entry_integrability μ ρ θ
    (theta_entries_continuous U V ρ a (m+1)) m
  have he := omega_eq_lawOmega μ E hE ρ θ m hi.2.2.2
  have hj : jointOutput U V ρ a hd hρ m = omega E ρ θ m := by
    rw [jointOutput_eq_lawOmega U V ρ a hd hρ ha m]
    exact he.symm
  have hOmega : (Matrix.of (omega E ρ θ m)).PosSemidef := by
    rw [← hj]
    exact (actual_physical_bounds U V ρ a hd hρ ha m).2.2.1.1
  unfold output
  rw [hj]
  exact mutualInformation_omega E ρ θ m t hOmega

end C126ActualCompressedFamily

namespace C126CompressionInformationTransport
open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126QuantumEntropy C126QuantumEntropy.FlaggedBlockDraft
open C126CompressionEntropyTransport C126FiniteIndexEmbeddingTransportDraft
open C126NonnormalFiniteIndex
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {A D Q : Type} [Fintype A] [Fintype D] [Fintype Q]

/-- The actual one-coset placement only adds zero eigenvalues. -/
theorem entropy_place (q : Q) (X : Matrix (A × D) (A × D) ℂ) (hX : X.PosSemidef) :
    entropy (place q X) = entropy X := by
  rw [place_eq_component_conjugation]
  apply entropy_isometry _ _ X hX
  have h := componentInclusion_isometry (A := A) (D := D) q
  ext x y
  by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using congrArg (fun Z => Z x y) h

theorem entropy_embedState (q : Q) (X : Matrix D D ℂ) (hX : X.PosSemidef) :
    entropy (embedState q X) = entropy X := by
  apply entropy_isometry _ _ X hX
  exact inclusion_isometry (fiberEmbedding (D := D) q)

/-- Local finite-index induction preserves exact mutual information, including
singular states; the finite coset register is in its one supported component. -/
theorem mutualInformation_place (q : Q) (X : Matrix (A × D) (A × D) ℂ) (hX : X.PosSemidef) :
    mutualInformation (place q X) = mutualInformation X := by
  have hJ := entropy_place q X hX
  have hM := entropy_embedState q (Matrix.of (leftTrace (Matrix.of.symm X)))
    (leftTrace_posSemidef X hX)
  simp only [C126CodecBlockEntropy.entropy_decidableEq_canonical] at hJ hM
  have hL : Matrix.of (leftTrace (Matrix.of.symm (place q X))) =
      embedState q (Matrix.of (leftTrace (Matrix.of.symm X))) := leftMarginal_place q X
  have hR : Matrix.of (rightTrace (Matrix.of.symm (place q X))) =
      Matrix.of (rightTrace (Matrix.of.symm X)) := rightMarginal_place q X
  have hCE : conditionalEntropy (place q X) = conditionalEntropy X := by
    rw [conditionalEntropy_eq_canonical, conditionalEntropy_eq_canonical, hJ, hL, hM]
  rw [mutualInformation_eq_entropy_sub_conditional,
    mutualInformation_eq_entropy_sub_conditional, hCE]
  exact congrArg (fun Z : Matrix A A ℂ => entropy Z - conditionalEntropy X) hR
end C126CompressionInformationTransport

namespace C126ActualCompressedFiniteIndexLift
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization C126QuantumEntropy
open C126FlaggedPhysicalTwirlCodec C126FullStabilizerFiniteIndexInputDraft
open C126ActualFullStabilizerCyclicFamilyDraft C126ActualG0FiniteIndexCyclicBindingDraft
open C126CompressionInformationTransport
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [Fintype T]
variable (K : Subgroup G) [K.FiniteIndex] [CompactSpace K]
local instance informationSubgroupMeasurable : MeasurableSpace K := borel K
local instance informationSubgroupBorel : BorelSpace K := ⟨rfl⟩
local instance informationQuotientFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
variable {d : ℕ} (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Mat (Fin d)) (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
local notation "U₀" => restrictedRep K US hUS
local notation "V₀" => restrictedRep K UT hUT

/-- The source MI equality survives the actual finite-index lift; the same
physical output and complete ambient catalyst are used throughout. -/
theorem original_mutualInformation_eq (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
    mutualInformation (output K US hUS UT hUT ρ a hd hρ m t) =
      mutualInformation (Matrix.of (jointOutput U₀ V₀ ρ a hd hρ m)) := by
  unfold output
  rw [mutualInformation_place _ _
    (C126ActualCompressedFamily.output_density U₀ V₀ ρ a hd hρ ha m t).1]
  exact C126ActualCompressedFamily.mutualInformation_eq U₀ V₀ ρ a hd hρ ha m t

end C126ActualCompressedFiniteIndexLift
