module

public import LeanPool.C126.C126ActualCompressedFamily
public import LeanPool.C126.C126ContinuousRetainedRep
public import LeanPool.C126.C126ActualG0FiniteIndexCyclicBindingDraft
public import LeanPool.C126.C126NonnormalFiniteIndexContinuity
public import LeanPool.C126.C126FiniteIndexEmbeddingTransportDraft

@[expose] public section

/-! Finite-index induction of the actual physically compressed cyclic channel.
The subgroup action is the ordinary continuous action on the actual retained
Fourier ranges. The finite Kraus family is derived from the actual CP/TP map. -/
noncomputable section
namespace C126ActualCompressedFiniteIndexLift
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126FullStabilizerFiniteIndexInputDraft
open C126ActualFullStabilizerCyclicFamilyDraft C126AbstractCPTPKraus
open C126FlaggedPhysicalTwirlCodec C126PhysicalTransportedCovariance
open C126CompressedPhysicalCovariance C126ActualCompressedFamily
open C126ContinuousRetainedRep C126ActualStableWordDimension
open C126ActualG0FiniteIndexCyclicBindingDraft
open C126FiniteIndexEmbeddingTransportDraft C126ContinuousCyclicCorrelation
open C126ContinuousWholeCatalystSeparability
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 300000

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [CompactSpace G] [T2Space G] [Fintype T]
variable (K : Subgroup G) [K.FiniteIndex] [CompactSpace K]
local instance subgroupMeasurable : MeasurableSpace K := borel K
local instance subgroupBorel : BorelSpace K := ⟨rfl⟩
local instance quotientFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
variable {d : ℕ} (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
 (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
 (ρ : Mat (Fin d)) (a : Mat T)
local notation "U₀" => restrictedRep K US hUS
local notation "V₀" => restrictedRep K UT hUT

abbrev Retained (m : ℕ) (t : Anchors m) := Encoded (S := Fin d) (T := T) m t
abbrev Ambient (m : ℕ) (t : Anchors m) :=
 C126NonnormalFiniteIndex.Cat (G ⧸ K) (Retained (T := T) (d := d) m t)
abbrev retainedFintype (m : ℕ) (t : Anchors m) :
    Fintype (Retained (T := T) (d := d) m t) := inferInstance

def localHom (m : ℕ) (t : Anchors m) : K →* Matrix.unitaryGroup (Retained (T := T) (d := d) m t) ℂ :=
 unitaryHom (retainedRep U₀ V₀ m t)

theorem localHom_matrix (m : ℕ) (t : Anchors m) (k : K) :
 (localHom K US hUS UT hUT m t k : Matrix _ _ ℂ) =
 encodedCatalystAction (Matrix.of.symm ((U₀).matrix k)) (Matrix.of.symm ((V₀).matrix k)) m t := rfl

def hom (m : ℕ) (t : Anchors m) : G →* Matrix.unitaryGroup (Ambient K (T := T) (d := d) m t) ℂ :=
 recastUnitaryHom _ _ (C126NonnormalFiniteIndex.inducedRepresentation K
   (classicalUnitaryHom (localHom K US hUS UT hUT m t)))

theorem hom_matrix (m : ℕ) (t : Anchors m) (g : G) :
 (hom K US hUS UT hUT m t g : Matrix _ _ ℂ) =
 C126NonnormalFiniteIndex.inducedMatrix K
   (classicalUnitaryHom (localHom K US hUS UT hUT m t)) g := by
 rw [hom,recastUnitaryHom_matrix]
 rfl

theorem hom_continuous (hK : IsOpen (K : Set G)) (m : ℕ) (t : Anchors m) :
 Continuous (hom K US hUS UT hUT m t) :=
 recastUnitaryHom_continuous _ _ _
   (C126NonnormalFiniteIndex.continuous_inducedRepresentation K hK _
     (classicalUnitaryHom_continuous _ (unitaryHom_continuous (retainedRep U₀ V₀ m t))))

def kraus (m : ℕ) (t : Anchors m) := canonicalKraus (channel U₀ V₀ ρ a m t)

theorem kraus_eq (m : ℕ) (t : Anchors m) :
 krausLinear (kraus K US hUS UT hUT ρ a m t) = channel U₀ V₀ ρ a m t :=
 canonicalKraus_linear_eq _ (channel_CP U₀ V₀ ρ a m t)

variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))

def state (m : ℕ) (t : Anchors m) : Rect (Ambient K (T := T) (d := d) m t) (Ambient K (T := T) (d := d) m t) :=
 @C126NonnormalFiniteIndex.embedState _ _ (retainedFintype m t)
   (C126NonnormalFiniteIndex.identityCoset K)
   (C126ActualCompressedFamily.state U₀ V₀ ρ a hd hρ m t)

def channel (m : ℕ) (t : Anchors m) :
 Rect (Fin d × Ambient K (T := T) (d := d) m t) (Fin d × Ambient K (T := T) (d := d) m t) →ₗ[ℂ]
 Rect (T × Ambient K (T := T) (d := d) m t) (T × Ambient K (T := T) (d := d) m t) :=
 C126NonnormalFiniteIndex.liftChannel K (classicalUnitaryHom US) (classicalUnitaryHom UT) (kraus K US hUS UT hUT ρ a m t)

def output (m : ℕ) (t : Anchors m) :
 Rect (T × Ambient K (T := T) (d := d) m t) (T × Ambient K (T := T) (d := d) m t) :=
 C126NonnormalFiniteIndex.place (C126NonnormalFiniteIndex.identityCoset K)
   (C126ActualCompressedFamily.output U₀ V₀ ρ a hd hρ m t)

theorem channel_CP (m : ℕ) (t : Anchors m) :
 CompletelyPositive (channel K US hUS UT hUT ρ a m t) := by
 intro W _ Z hZ
 exact C126NonnormalFiniteIndex.liftChannel_amplified_posSemidef K (classicalUnitaryHom US) (classicalUnitaryHom UT) _ Z hZ

include hd in
theorem channel_TP (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 TracePreserving (channel K US hUS UT hUT ρ a m t) := by
 intro X
 exact C126NonnormalFiniteIndex.liftChannel_trace K (classicalUnitaryHom US) (classicalUnitaryHom UT) _
   (complete_recast _ _ _ (canonicalKraus_complete _ (C126ActualCompressedFamily.channel_CP U₀ V₀ ρ a m t)
     (C126ActualCompressedFamily.channel_TP U₀ V₀ ρ a hd ha m t))) X

include hd in
theorem channel_covariant (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m)
 (g : G) (X) :
 channel K US hUS UT hUT ρ a m t
   (((US g : Matrix _ _ ℂ) ⊗ₖ (hom K US hUS UT hUT m t g : Matrix _ _ ℂ)) * X *
    ((US g : Matrix _ _ ℂ) ⊗ₖ (hom K US hUS UT hUT m t g : Matrix _ _ ℂ))ᴴ) =
 ((UT g : Matrix _ _ ℂ) ⊗ₖ (hom K US hUS UT hUT m t g : Matrix _ _ ℂ)) *
   channel K US hUS UT hUT ρ a m t X *
   ((UT g : Matrix _ _ ℂ) ⊗ₖ (hom K US hUS UT hUT m t g : Matrix _ _ ℂ))ᴴ := by
 have hc : C126NonnormalFiniteIndex.SubgroupCovariant K (classicalUnitaryHom US)
   (classicalUnitaryHom UT) (classicalUnitaryHom (localHom K US hUS UT hUT m t))
   (kraus K US hUS UT hUT ρ a m t) := by
   intro k Y
   rw [kraus_eq]
   simpa only [classicalUnitaryHom_matrix,localHom_matrix,
     C126CompressedPhysicalCovariance.compressedSourceAction,
     C126CompressedPhysicalCovariance.compressedTargetAction,Matrix.of.apply_symm_apply,restrictedRep] using
     C126ActualCompressedFamily.channel_covariant U₀ V₀ ρ a hd ha m t k Y
 simpa only [channel,C126NonnormalFiniteIndex.globalAction,hom_matrix,
   classicalUnitaryHom_matrix] using
   C126NonnormalFiniteIndex.liftChannel_covariance K (classicalUnitaryHom US)
     (classicalUnitaryHom UT) (classicalUnitaryHom (localHom K US hUS UT hUT m t))
     (kraus K US hUS UT hUT ρ a m t) hc g X

theorem state_density (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 Density (state K US hUS UT hUT ρ a hd hρ m t) :=
 C126NonnormalFiniteIndex.embedState_density _ _
   (C126ActualCompressedFamily.state_density U₀ V₀ ρ a hd hρ ha m t)

theorem on_product (m : ℕ) (t : Anchors m) :
 channel K US hUS UT hUT ρ a m t
   (Matrix.of ρ ⊗ₖ state K US hUS UT hUT ρ a hd hρ m t) =
 output K US hUS UT hUT ρ a hd hρ m t := by
 unfold channel state output
 rw [C126NonnormalFiniteIndex.actual_output,kraus_eq,
   C126ActualCompressedFamily.on_product]

theorem output_density (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 Density (output K US hUS UT hUT ρ a hd hρ m t) := by
 have h := (C126ActualCompressedFamily.output_density U₀ V₀ ρ a hd hρ ha m t)
 unfold output
 rw [place_eq_component_conjugation]
 constructor
 · exact h.1.mul_mul_conjTranspose_same _
 · apply Eq.trans (trace_embedded _ ?_ _ ) h.2
   have hi := componentInclusion_isometry (A := T) (D := Retained (T := T) (d := d) m t)
     (C126NonnormalFiniteIndex.identityCoset K)
   ext x y
   by_cases he : x=y <;> simpa only [Matrix.one_apply,he] using congrArg (fun M => M x y) hi

theorem entire_return (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 C126NonnormalFiniteIndex.leftMarginal (output K US hUS UT hUT ρ a hd hρ m t) =
 state K US hUS UT hUT ρ a hd hρ m t := by
 unfold output state
 rw [C126NonnormalFiniteIndex.leftMarginal_place]
 apply congrArg _
 exact C126ActualCompressedFamily.entire_return U₀ V₀ ρ a hd hρ ha m t

theorem emitted_target (m : ℕ) (t : Anchors m) :
 C126NonnormalFiniteIndex.rightMarginal (output K US hUS UT hUT ρ a hd hρ m t) =
 Matrix.of (rightTrace (jointOutput U₀ V₀ ρ a hd hρ m)) := by
 unfold output
 rw [C126NonnormalFiniteIndex.rightMarginal_place]
 exact congrArg Matrix.of (C126ActualCompressedFamily.emitted_target U₀ V₀ ρ a hd hρ m t)

theorem output_separable (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 Separable (output K US hUS UT hUT ρ a hd hρ m t) :=
 separable_place _ _ (C126ActualCompressedFamily.output_separable U₀ V₀ ρ a hd hρ ha m t)

theorem reference_distance_le (ha : Density (Matrix.of a)) (σ : Mat T)
 (hσ : Density (Matrix.of σ)) (m : ℕ) (t : Anchors m) :
 distance (output K US hUS UT hUT ρ a hd hρ m t)
   (Matrix.of σ ⊗ₖ state K US hUS UT hUT ρ a hd hρ m t) ≤
 distance (jointOutput U₀ V₀ ρ a hd hρ m)
   (tensor σ (catalystState U₀ V₀ ρ a hd hρ m)) := by
 unfold output state
 rw [C126NonnormalFiniteIndex.tensor_embedState,distance_place]
 exact C126ActualCompressedFamily.reference_distance_le U₀ V₀ ρ a hd hρ ha σ hσ m t

include hd in
theorem dimension_bound (m : ℕ) (t : Anchors m) :
 Fintype.card (Ambient K (T := T) (d := d) m t) ≤
 Fintype.card (G ⧸ K) * (m+sourceExponent (Fin d) T).choose (sourceExponent (Fin d) T) := by
 have hp : 0 < Fintype.card (Fin d) + Fintype.card T := by
   simpa using (lt_of_lt_of_le hd (Nat.le_add_right d (Fintype.card T)))
 have h := encoded_card_le_source (S := Fin d) (T := T) m t hp
 change Fintype.card ((q : G ⧸ K) × Retained (T := T) (d := d) m t) ≤ _
 rw [Fintype.card_sigma]
 simpa using Nat.mul_le_mul_left (Fintype.card (G ⧸ K)) h

/-- The finite coset register is included as an exact Hilbert-space factor. -/
theorem dimension_eq (m : ℕ) (t : Anchors m) :
 Fintype.card (Ambient K (T := T) (d := d) m t) =
 Fintype.card (G ⧸ K) * Fintype.card (Encoded (S := Fin d) (T := T) m t) := by
 change Fintype.card ((q : G ⧸ K) × Retained (T := T) (d := d) m t) = _
 rw [Fintype.card_sigma]
 simp

/-- The same distance before/after finite-index embedding; no index loss. -/
theorem reference_distance_eq (σ : Mat T) (m : ℕ) (t : Anchors m) :
 distance (output K US hUS UT hUT ρ a hd hρ m t)
   (Matrix.of σ ⊗ₖ state K US hUS UT hUT ρ a hd hρ m t) =
 distance (C126ActualCompressedFamily.output U₀ V₀ ρ a hd hρ m t)
   (Matrix.of σ ⊗ₖ C126ActualCompressedFamily.state U₀ V₀ ρ a hd hρ m t) := by
 unfold output state
 rw [C126NonnormalFiniteIndex.tensor_embedState,distance_place]

end C126ActualCompressedFiniteIndexLift
