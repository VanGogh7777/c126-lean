module

public import LeanPool.C126.C126UniformRiskExactifier

@[expose] public section


/-!
CORE_DRE3 §§4–6 conditional quantitative rate for the actual source-only
IC/Haar estimator, in the accepted trace norm. The orbit-Lipschitz constant L
is EXPLICIT input. Neither compact-Lie smooth-orbit existence of L nor physical
Schur compression is proved. Thus this file alone implies no unconditional
polynomial retained memory statement.
Private draft; compiler and ordinary axiom audit pending.
-/
noncomputable section
set_option maxHeartbeats 2000000
namespace C126OrbitComparisonRate
open MeasureTheory Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualSameHaarLawAccuracyDraft C126ActualSeedMeanInvariantSpace
open C126ActualCorrectedRisk C126ContinuousCyclicCorrelation
open C126TraceNormCore C126UniformRiskExactifier
open C126ActualFullRankPhysicalSufficiency C126ActualFullStabilizerCyclicFamilyDraft
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace
attribute [local instance] Classical.propDecidable

local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N

/-- The accepted singular-value sum is bounded by the ordered entry l1 sum.
This comparison is used only on the source estimator, never on the catalyst. -/
theorem traceNorm_le_entry_sum {A : Type} [Fintype A] [DecidableEq A] (X : Mat A) :
    traceNorm X ≤ ∑ i, ∑ j, ‖X i j‖ := by
  let b : OrthonormalBasis A ℂ (EuclideanSpace ℂ A) := EuclideanSpace.basisFun A ℂ
  let T := Matrix.toEuclideanLin X
  obtain ⟨B, hB, heq⟩ := exists_dualPair_eq_traceNorm X
  have hcoord (i j : A) : b.repr (T (b i)) j = X j i := by
    change (Matrix.toLpLin 2 2 (Matrix.of X) (b i)).ofLp j = X j i
    rw [Matrix.toLpLin_apply]
    simp [b, Matrix.mulVec_single_one]
  have hcol (i : A) : ‖T (b i)‖ ≤ ∑ j, ‖X j i‖ := by
    rw [← b.sum_repr (T (b i))]
    calc
      ‖∑ j, b.repr (T (b i)) j • b j‖ ≤ ∑ j, ‖b.repr (T (b i)) j • b j‖ := norm_sum_le _ _
      _ = ∑ j, ‖X j i‖ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_smul, hcoord, OrthonormalBasis.norm_eq_one, mul_one]
  rw [← heq]
  change (complexPair B T).re ≤ _
  calc
    (complexPair B T).re ≤ ‖complexPair B T‖ := Complex.re_le_norm _
    _ = ‖∑ i, inner ℂ (B (b i)) (T (b i))‖ := by rw [complexPair_eq_sum B T b]
    _ ≤ ∑ i, ‖inner ℂ (B (b i)) (T (b i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖T (b i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hb : ‖B (b i)‖ ≤ 1 := by
        simpa only [OrthonormalBasis.norm_eq_one, mul_one] using B.le_of_opNorm_le hB (b i)
      exact (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (T (b i))])
    _ ≤ ∑ i, ∑ j, ‖X j i‖ := Finset.sum_le_sum (fun i _ => hcol i)
    _ = ∑ i, ∑ j, ‖X i j‖ := Finset.sum_comm

/-- The source's half trace distance is at most half its empirical coordinate
loss. This factor cancels the factor two from nearest-orbit projection. -/
theorem distance_le_coord_half {A : Type} [Fintype A] [DecidableEq A] (X Y : Mat A) :
    distance X Y ≤ coord X Y / 2 := by
  have h := traceNorm_le_entry_sum (X - Y)
  change traceNorm (X-Y) / 2 ≤ _
  exact div_le_div_of_nonneg_right h (by norm_num)

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

/-- D3.9 as an explicit premise on the fixed source, not a source-independent
constant and not an unproved Lie theorem hidden in a definition. -/
def OrbitComparison (L : ℝ) : Prop :=
  ∀ a : Mat T, Density (Matrix.of a) → FullStabilizerInclusion U V ρ a →
    ∀ g : G, distance (orbit V a g) a ≤ L * distance (orbit U ρ g) ρ

/-- Conjugating both source orbit points identifies the residual source loss
in the same group order used by the actual Haar estimator. -/
lemma residual_source_distance (g h : G) :
    distance (orbit U ρ (g*h)) ρ = distance (orbit U ρ h) (orbit U ρ g⁻¹) := by
  calc
    distance (orbit U ρ (g*h)) ρ =
        distance (orbit U (orbit U ρ h) g) (orbit U (orbit U ρ g⁻¹) g) := by
      rw [orbit_cancel, orbit_mul]
    _ = distance (orbit U ρ h) (orbit U ρ g⁻¹) :=
      distance_conjugate (U.matrix g) (Matrix.of (orbit U ρ h))
        (Matrix.of (orbit U ρ g⁻¹)) (U.unitary g).1

/-- Under the stated fixed-source orbit comparison, the genuine SAME law has
risk ≤ K/sqrt N uniformly over every H-invariant target preparation seed.
K=L*d*(2d-1)^2/2 is the explicit source diagnostic constant in (5.2). -/
theorem familyError_le_from_orbitComparison (L : ℝ) (hL : 0 ≤ L)
    (hcomp : OrbitComparison U V ρ L) (a : Mat T)
    (ha : Density (Matrix.of a)) (hfixed : FullStabilizerInclusion U V ρ a)
    {N : ℕ} (hN : 0 < N) :
    familyError U V ρ a hd hρ N ≤ L * riskConstant d / Real.sqrt (N : ℝ) := by
  rw [familyError_integral]
  have hp (g : G) (z : Sample d N) :
      distance (familyTheta U V ρ a N (g,z)) a ≤
        (L/2) * sourceError U ρ N g z := by
    rw [familyTheta_orbit]
    calc
      distance (orbit V a (g * estimate U ρ N z)) a ≤
          L * distance (orbit U ρ (g * estimate U ρ N z)) ρ := hcomp a ha hfixed _
      _ = L * distance (orbit U ρ (estimate U ρ N z)) (orbit U ρ g⁻¹) := by
        rw [residual_source_distance]
      _ ≤ L * (sourceError U ρ N g z / 2) :=
        mul_le_mul_of_nonneg_left (distance_le_coord_half _ _) hL
      _ = (L/2) * sourceError U ρ N g z := by ring
  have hb (g : G) : (∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
      distance (familyTheta U V ρ a N (g,z)) a) ≤
        L * riskConstant d / Real.sqrt (N : ℝ) := by
    calc
      (∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
          distance (familyTheta U V ρ a N (g,z)) a) ≤
          ∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
            ((L/2) * sourceError U ρ N g z) :=
        Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hp g z)
          (haarWeight U ρ hd hρ N z g).coe_nonneg)
      _ = (L/2) * ∑ z : Sample d N, (haarWeight U ρ hd hρ N z g : ℝ) *
          sourceError U ρ N g z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ (L/2) * (2 * riskConstant d / Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (actual_orbit_risk U ρ hd hρ hN g) (by positivity)
      _ = L * riskConstant d / Real.sqrt (N : ℝ) := by ring
  have hcont : Continuous (fun g : G => ∑ z : Sample d N,
      (haarWeight U ρ hd hρ N z g : ℝ) * distance (familyTheta U V ρ a N (g,z)) a) := by
    apply continuous_finsetSum
    intro z _
    have hc : Continuous (fun g : G => (haarWeight U ρ hd hρ N z g : ℝ)) :=
      continuous_subtype_val.comp (C126WeightedCommonLawDraft.bornWeight_continuous
        (U.tensorPower N) (C126ActualICProductBornRiskDraft.productPOVM d N)
        (power ρ N) (C126ActualICProductBornRiskDraft.productPOVM_posSemidef hd N)
        (C126ContinuousLawPhysicalStates.power_density ρ hρ N) z)
    exact hc.mul ((familyLoss_continuous U V ρ a N).comp (continuous_id.prodMk continuous_const))
  have hi := integral_mono
    (C126SameLawAccuracyRealDraft.real_integrable_of_compact_continuous normalizedHaar _ hcont)
    (integrable_const (L * riskConstant d / Real.sqrt (N : ℝ))) hb
  simpa using hi

/-- Exact scalar threshold from D3.11, with strict n>(K/eta)^2. -/
lemma rate_lt_of_sample_threshold (K η : ℝ) (hK : 0 ≤ K) (hη : 0 < η)
    {N : ℕ} (hN : (K/η)^2 < (N : ℝ)) : K / Real.sqrt (N : ℝ) < η := by
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
  apply (div_lt_iff₀ hsqrt).2
  have hs : (Real.sqrt (N : ℝ))^2 = N := Real.sq_sqrt hNpos.le
  have hratio : K/η < Real.sqrt (N : ℝ) := by
    nlinarith [div_nonneg hK hη.le]
  simpa only [mul_comm] using (div_lt_iff₀ hη).mp hratio

/-- The source's concrete integer n=floor((K/eta)^2)+1 satisfies the strict
threshold, including K=0 (then n=1). -/
lemma floor_sample_threshold (K η : ℝ) :
    (K/η)^2 < (⌊(K/η)^2⌋₊ + 1 : ℕ) := by
  simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (((K/η)^2) : ℝ))

/-- Conditional D3.11 for a specified actual cyclic length n=m+1. The premise
is the fixed-source orbit comparison, not the risk, exact target or desired
correlation conclusion. Physical seed correction and correlation are derived.
The actual Schur codec and polynomial retained dimension remain separate. -/
theorem exact_target_small_correlation_of_orbitComparison (L : ℝ) (hL : 0 ≤ L)
    (hcomp : OrbitComparison U V ρ L) (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hfixed : FullStabilizerInclusion U V ρ σ)
    (lam δ : ℝ) (hlam : 0 < lam) (hδ : 0 < δ)
    (hmargin : (Matrix.of σ - lam • (1 : Matrix T T ℂ)).PosSemidef)
    (m : ℕ)
    (hN : ((L * riskConstant d) / min (1/4) (min (lam/2) (δ/3)))^2 < (m+1 : ℕ)) :
    ∃ ν : Mat T,
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      FullStabilizerInclusion U V ρ ν ∧
      familyMean U V ρ hd hρ (m+1) ν = σ ∧
      leftTrace (jointOutput U V ρ ν hd hρ m) = catalystState U V ρ ν hd hρ m ∧
      rightTrace (jointOutput U V ρ ν hd hρ m) = σ ∧
      distance (jointOutput U V ρ ν hd hρ m)
        (tensor σ (catalystState U V ρ ν hd hρ m)) < δ := by
  let η : ℝ := min (1/4) (min (lam/2) (δ/3))
  have hη : 0 < η := by dsimp [η]; positivity
  have hK : 0 ≤ L * riskConstant d := by
    dsimp [riskConstant]
    positivity
  let α : ℝ := L * riskConstant d / Real.sqrt (m+1 : ℕ)
  have hα0 : 0 ≤ α := div_nonneg hK (Real.sqrt_nonneg _)
  have hα : α < η := rate_lt_of_sample_threshold (L * riskConstant d) η hK hη hN
  have hrisk : ∀ a : Mat T, Density (Matrix.of a) →
      FullStabilizerInclusion U V ρ a → familyError U V ρ a hd hρ (m+1) ≤ α := by
    intro a ha hfix
    exact familyError_le_from_orbitComparison U V ρ hd hρ L hL hcomp a ha hfix (Nat.succ_pos m)
  obtain ⟨ν, hν, hνfull, hνunit, hνfix, hmean, _, _, hriskν⟩ :=
    exists_exact_seed_of_uniform_risk U V ρ hd hρ (m+1) σ hσ hfixed
      α lam δ hα0 hα hmargin hrisk
  refine ⟨ν, hν, hνfull, hνunit, hνfix, hmean,
    whole_catalyst_return U V ρ ν hd hρ hν m, ?_, ?_⟩
  · rw [emitted_mean U V ρ ν hd hρ hν m]
    exact hmean
  · exact (corrected_joint_reference_bound U V ρ hd hρ ν σ hν hσ m).trans_lt hriskν

end C126OrbitComparisonRate
