module

public import LeanPool.C126.C126CompressedPhysicalCovariance
public import LeanPool.C126.C126AbstractCPTPKraus
public import LeanPool.C126.C126FixedSourceUniformOrbitComparison
public import LeanPool.C126.C126ActualStableWordDimension

@[expose] public section


/-! The actual physical codec composed with the actual corrected Haar cyclic
channel. All states and all-input CPTP properties refer to the same n, seed,
encoder and upstream channel. No channel, recovery, risk or dimension premise. -/
noncomputable section
namespace C126ActualCompressedFamily
open Matrix MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126CompressedActualCyclicProtocol C126CompressedPhysicalCovariance
open C126PhysicalTransportedCovariance C126PhysicalRetainedAction
open C126HaarOrbitDataDraft C126ActualFullStabilizerCyclicFamilyDraft
open C126ActualSameHaarLawAccuracyDraft C126ContinuousExpectationBridge
open C126ContinuousCyclicCorrelation C126ContinuousLawPhysicalStates
open C126CompactOrbitAccuracyDraft C126ExactFiniteCopyOrbitBound
open C126ContinuousWholeCatalystSeparability
open C126AbstractCPTPKraus
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 250000

theorem encoder_coe {S T : Type} [Fintype S] [Fintype T] (m : ℕ) (t : Anchors m) :
 (flaggedEncoder (S := S) (T := T) m t : Rect (Cat S T m) (Cat S T m) →
   Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t)) =
 flaggedEncode m t := funext (flaggedEncoder_eq m t)

/-- Positive TP contraction of the actual half trace distance, with arbitrary
finite dimensions and no Kraus or contraction certificate premise. -/
theorem positiveTP_distance {A B : Type} [Fintype A] [Fintype B]
    (F : Rect A A →ₗ[ℂ] Rect B B)
    (hpos : ∀ X, X.PosSemidef → (F X).PosSemidef)
    (htr : ∀ X, Matrix.trace (F X) = Matrix.trace X)
    (X Y : Rect A A) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    distance (F X) (F Y) ≤ distance X Y := by
  let R : Mat A →ₗ[ℂ] Mat B :=
    { toFun := fun Z => Matrix.of.symm (F (Matrix.of Z))
      map_add' := fun Z W => congrArg Matrix.of.symm (map_add F (Matrix.of Z) (Matrix.of W))
      map_smul' := fun z Z => congrArg Matrix.of.symm (map_smul F z (Matrix.of Z)) }
  have h := positive_tracePreserving_traceNorm_bound R
    (fun Z hZ => hpos _ hZ) (fun Z => htr _) (Matrix.of.symm (X-Y)) (hX.sub hY)
  change C126TraceNormCore.traceNorm (F X-F Y)/2 ≤ C126TraceNormCore.traceNorm (X-Y)/2
  have he : R (Matrix.of.symm (X-Y)) = Matrix.of.symm (F X-F Y) := by
    change Matrix.of.symm (F (Matrix.of (Matrix.of.symm (X-Y)))) = _
    rw [Matrix.of.apply_symm_apply,map_sub]
  rw [he] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d))
-- Target seed has its own index type.
variable (a : Mat T) (hd : 0 < d) (hρ : Density (Matrix.of ρ))
local instance sampleTopology (N : ℕ) : TopologicalSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (N : ℕ) : DiscreteTopology (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
local instance sampleMeasurable (N : ℕ) : MeasurableSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (N : ℕ) : BorelSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleBorel d N
local instance lawProbability (N : ℕ) : IsProbabilityMeasure (familyLaw U ρ hd hρ N) :=
 familyLaw_probability U ρ hd hρ N

/-- The actual Haar-integral catalyst is exactly recovered by the actual codec. -/
theorem catalyst_recovery (m : ℕ) (t : Anchors m) :
 flaggedDecode m t (flaggedEncode m t (Matrix.of (catalystState U V ρ a hd hρ m))) =
   Matrix.of (catalystState U V ρ a hd hρ m) := by
 let μ := familyLaw U ρ hd hρ (m+1)
 let θ := familyTheta U V ρ a (m+1)
 obtain ⟨E,hE,hEone⟩ := exists_probability_expectation μ
 have hi := compact_continuous_all_entry_integrability μ ρ θ
   (theta_entries_continuous U V ρ a (m+1)) m
 have he := tau_eq_lawTau μ E hE ρ θ m hi.2.2.1
 change flaggedDecode m t (flaggedEncode m t (Matrix.of (lawTau μ ρ θ m))) = _
 rw [← he,actual_tau_recovery]
 exact congrArg Matrix.of he

/-- Same actual finite cyclic channel, wrapped by the physical decoder/encoder. -/
def channel (m : ℕ) (t : Anchors m) :
 Rect (Fin d × Encoded (S := Fin d) (T := T) m t)
   (Fin d × Encoded (S := Fin d) (T := T) m t) →ₗ[ℂ]
 Rect (T × Encoded (S := Fin d) (T := T) m t)
   (T × Encoded (S := Fin d) (T := T) m t) :=
 compressedLinear m t (upstreamKraus U V ρ a m)

def state (m : ℕ) (t : Anchors m) :
 Rect (Encoded (S := Fin d) (T := T) m t) (Encoded (S := Fin d) (T := T) m t) :=
 flaggedEncode m t (Matrix.of (catalystState U V ρ a hd hρ m))

def output (m : ℕ) (t : Anchors m) :
 Rect (T × Encoded (S := Fin d) (T := T) m t)
   (T × Encoded (S := Fin d) (T := T) m t) :=
 amplify (flaggedEncode m t) (Matrix.of (jointOutput U V ρ a hd hρ m))

theorem channel_eq (m : ℕ) (t : Anchors m) (X) :
 channel U V ρ a m t X = compressedProtocol m t (upstream U V ρ a m) X :=
 compressedLinear_eq m t _ _ (upstream_represents U V ρ a m) X

theorem channel_CP (m : ℕ) (t : Anchors m) : CompletelyPositive (channel U V ρ a m t) := by
 intro W _ X hX
 have he : channel U V ρ a m t = compressedProtocol m t (upstream U V ρ a m) :=
   funext (channel_eq U V ρ a m t)
 rw [he]
 exact compressedProtocol_amplified_positive m t _ _ (upstream_represents U V ρ a m) X hX

include hd in
theorem channel_TP (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 TracePreserving (channel U V ρ a m t) := by
 intro X
 rw [channel_eq]
 exact compressedProtocol_trace m t _ _ (upstream_represents U V ρ a m)
   (upstream_complete U V ρ a hd ha m) X

include hd in
theorem channel_covariant (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m)
 (g : G) (X) :
 channel U V ρ a m t
   (compressedSourceAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m t * X *
    (compressedSourceAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m t)ᴴ) =
 compressedTargetAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m t *
   channel U V ρ a m t X *
   (compressedTargetAction (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m t)ᴴ := by
 rw [channel_eq,channel_eq]
 exact compressedProtocol_covariance _ _ m t _ (upstream_covariant U V ρ a hd ha m g) X

/-- The actual physical product input produces exactly the encoded original output. -/
theorem on_product (m : ℕ) (t : Anchors m) :
 channel U V ρ a m t (Matrix.of ρ ⊗ₖ state U V ρ a hd hρ m t) =
   output U V ρ a hd hρ m t := by
 rw [channel_eq]
 unfold compressedProtocol state
 change amplify (flaggedEncode m t) (Matrix.of (actualCyclicMap m (upstream U V ρ a m)
   (Matrix.of.symm (amplify (flaggedDecoder m t)
   (Matrix.of (tensor ρ (Matrix.of.symm (flaggedEncode m t
   (Matrix.of (catalystState U V ρ a hd hρ m)))))))))) = _
 rw [amplify_tensor,Matrix.of.apply_symm_apply,flaggedDecoder_eq,catalyst_recovery]
 rfl

/-- Complete positivity implies ordinary positivity by a one-dimensional reference. -/
theorem positive_of_CP {A B : Type} [Fintype A] [Fintype B]
 (F : Rect A A →ₗ[ℂ] Rect B B) (hF : CompletelyPositive F)
 (X : Rect A A) (hX : X.PosSemidef) : (F X).PosSemidef := by
 have h := hF PUnit (X.submatrix Prod.snd Prod.snd) (hX.submatrix Prod.snd)
 have he : (amplify F (X.submatrix Prod.snd Prod.snd)).submatrix
     (fun b => (PUnit.unit,b)) (fun b => (PUnit.unit,b)) = F X := by rfl
 rw [← he]
 exact h.submatrix _

theorem state_density (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 Density (state U V ρ a hd hρ m t) := by
 constructor
 · have hp : CompletelyPositive (flaggedEncoder (S := Fin d) (T := T) m t) := by
     intro W _ X hX
     rw [encoder_coe]
     exact flaggedEncode_amplified_positive m t X hX
   have h := positive_of_CP (flaggedEncoder (S := Fin d) (T := T) m t) hp
     _ (catalystState_density U V ρ a hd hρ ha m).1
   rw [flaggedEncoder_eq] at h
   exact h
 · rw [state,flaggedEncode_trace]
   exact (catalystState_density U V ρ a hd hρ ha m).2

theorem output_density (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 Density (output U V ρ a hd hρ m t) := by
 have ho := (actual_physical_bounds U V ρ a hd hρ ha m).2.2.1
 exact ⟨flaggedEncode_amplified_positive m t _ ho.1,
   (flaggedEncode_amplified_trace m t _).trans ho.2⟩

theorem entire_return (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 Matrix.of (leftTrace (Matrix.of.symm (output U V ρ a hd hρ m t))) =
   state U V ρ a hd hρ m t := by
 unfold output state
 rw [← encoder_coe]
 rw [leftTrace_amplify,Matrix.of.symm_apply_apply,
   whole_catalyst_return U V ρ a hd hρ ha m,flaggedEncoder_eq]

theorem emitted_target (m : ℕ) (t : Anchors m) :
 rightTrace (Matrix.of.symm (output U V ρ a hd hρ m t)) =
   rightTrace (jointOutput U V ρ a hd hρ m) := by
 unfold output
 rw [rightTrace_amplify _ (flaggedEncode_trace m t),Matrix.of.symm_apply_apply]

/-- The actual compression cannot increase distance to ANY reference target;
this applies in particular to the corrected exact sigma at the chosen n. -/
theorem reference_distance_le (ha : Density (Matrix.of a)) (σ : Mat T)
 (hσ : Density (Matrix.of σ)) (m : ℕ) (t : Anchors m) :
 distance (output U V ρ a hd hρ m t)
   (Matrix.of σ ⊗ₖ state U V ρ a hd hρ m t) ≤
 distance (jointOutput U V ρ a hd hρ m)
   (tensor σ (catalystState U V ρ a hd hρ m)) := by
 let F := amplifyLinear (flaggedEncoder (S := Fin d) (T := T) m t) (W := T)
 have hp : ∀ X, X.PosSemidef → (F X).PosSemidef := by
   intro X hX
   change (amplify (flaggedEncoder m t) X).PosSemidef
   rw [encoder_coe]
   exact flaggedEncode_amplified_positive m t X hX
 have ht : ∀ X, Matrix.trace (F X) = Matrix.trace X := by
   intro X
   change Matrix.trace (amplify (flaggedEncoder m t) X) = _
   rw [encoder_coe]
   exact flaggedEncode_amplified_trace m t X
 have h := positiveTP_distance F hp ht
   (Matrix.of (jointOutput U V ρ a hd hρ m))
   (Matrix.of (tensor σ (catalystState U V ρ a hd hρ m)))
   (actual_physical_bounds U V ρ a hd hρ ha m).2.2.1.1.isHermitian
   (tensor_density σ _ hσ (catalystState_density U V ρ a hd hρ ha m)).1.isHermitian
 have he : F (Matrix.of (tensor σ (catalystState U V ρ a hd hρ m))) =
    Matrix.of σ ⊗ₖ state U V ρ a hd hρ m t := by
   change amplify (flaggedEncoder m t) _ = _
   rw [amplify_tensor,flaggedEncoder_eq]
   rfl
 rw [he] at h
 have heout : F (Matrix.of (jointOutput U V ρ a hd hρ m)) =
    output U V ρ a hd hρ m t := by
   change amplify (flaggedEncoder m t) _ = _
   rw [encoder_coe]
   rfl
 rw [heout] at h
 exact h

/-- The same local physical compression preserves exact finite separability. -/
theorem output_separable (ha : Density (Matrix.of a)) (m : ℕ) (t : Anchors m) :
 Separable (output U V ρ a hd hρ m t) := by
 let F := (amplifyLinear (flaggedEncoder (S := Fin d) (T := T) m t)
   (W := T)).restrictScalars ℝ
 let L : Mat (T × Catalyst d T m) →ₗ[ℝ] Mat (T × Encoded (S := Fin d) (T := T) m t) :=
   { toFun := fun X => Matrix.of.symm (F (Matrix.of X))
     map_add' := fun X Y => congrArg Matrix.of.symm (map_add F (Matrix.of X) (Matrix.of Y))
     map_smul' := fun r X => congrArg Matrix.of.symm (map_smul F r (Matrix.of X)) }
 have hp : L '' productDensity T (Catalyst d T m) ⊆
   productDensity T (Encoded (S := Fin d) (T := T) m t) := by
   rintro _ ⟨Y,⟨x,y,hx,hy,rfl⟩,rfl⟩
   have hcp : CompletelyPositive (flaggedEncoder (S := Fin d) (T := T) m t) := by
     intro W _ X hX
     rw [encoder_coe]
     exact flaggedEncode_amplified_positive m t X hX
   have hpos := positive_of_CP (flaggedEncoder (S := Fin d) (T := T) m t) hcp (Matrix.of y) hy.1
   rw [flaggedEncoder_eq] at hpos
   refine ⟨x,Matrix.of.symm (flaggedEncode m t (Matrix.of y)),hx,
     ⟨hpos,(flaggedEncode_trace m t (Matrix.of y)).trans hy.2⟩,?_⟩
   apply Matrix.of.injective
   change amplify (flaggedEncoder m t) (Matrix.of (tensor x y)) = _
   rw [amplify_tensor,flaggedEncoder_eq]
 have hs := actual_output_separable U V ρ a hd hρ ha m
 have hm : L (jointOutput U V ρ a hd hρ m) ∈
   L '' convexHull ℝ (productDensity T (Catalyst d T m)) := ⟨_,hs,rfl⟩
 rw [L.image_convexHull] at hm
 have hf := convexHull_mono hp hm
 change Matrix.of.symm (amplify (flaggedEncoder m t)
   (Matrix.of (jointOutput U V ρ a hd hρ m))) ∈ _ at hf
 rw [encoder_coe] at hf
 exact hf

end C126ActualCompressedFamily
