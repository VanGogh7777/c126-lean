module

public import LeanPool.C126.C126ActualFullRankPhysicalSufficiency
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-!
CORE_DRE3 §§5–6: conditional seed-uniform risk to restricted exactification.
The inverse, strict density perturbation, same-law correction transfer and
actual emitted-factor joint bound are accepted DRE2 results and reused.
The hypothesis is actual preparation-uniform orbit risk, not exactification.
No Lie comparison, Schur normal form or resource polynomial is asserted here.
Private draft; compiler and ordinary axiom audit pending.
-/
noncomputable section
set_option maxHeartbeats 2000000
namespace C126UniformRiskExactifier
open Matrix
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualSameHaarLawAccuracyDraft C126ActualSeedMeanInvariantSpace
open C126ActualFiniteSampleExactSeed C126ActualMeanPointwiseConvergence
open C126ActualCorrectedRisk C126ActualFullRankPhysicalSufficiency
open C126ActualFullStabilizerCyclicFamilyDraft
open C126TraceNormCore C126TraceNormProducts C126RestrictedTraceNormInverse
open C126ContinuousCyclicCorrelation
open C126QuantumJordanMixture
open scoped BigOperators Matrix ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N

section Jordan
variable {T : Type} [Fintype T]

/-- The actual spectral Jordan parts add to the accepted Gram absolute value. -/
lemma parts_add {X : Matrix T T ℂ} (hX : X.IsHermitian) :
    positivePart hX + negativePart hX = absolutePart hX := by
  change spectralMap hX (fun x => max x 0) +
    spectralMap hX (fun x => max (-x) 0) = spectralMap hX abs
  rw [← spectralMap_add]
  congr 1
  funext x
  exact (abs_eq_max_add_max_neg x).symm

/-- A unitary fixing X fixes its actual spectral absolute value, by uniqueness
of the positive Gram root. No simultaneous eigenbasis premise is supplied. -/
lemma absolutePart_conjugate_fixed (W X : Matrix T T ℂ)
    (hW : Wᴴ * W = 1) (hX : X.IsHermitian)
    (hfix : conjugate W X = X) :
    conjugate W (absolutePart hX) = absolutePart hX := by
  rw [← sqrt_gram_eq_absolutePart hX, ← sqrt_conjugate W (Xᴴ * X) hW
    (Matrix.posSemidef_conjTranspose_mul_self X)]
  rw [← conjugate_gram W X hW, hfix]

/-- Both actual Jordan parts are fixed by every unitary fixing X. -/
lemma parts_conjugate_fixed (W X : Matrix T T ℂ)
    (hW : Wᴴ * W = 1) (hX : X.IsHermitian)
    (hfix : conjugate W X = X) :
    conjugate W (positivePart hX) = positivePart hX ∧
    conjugate W (negativePart hX) = negativePart hX := by
  have hs : conjugate W (positivePart hX) + conjugate W (negativePart hX) =
      positivePart hX + negativePart hX := by
    calc
      _ = conjugate W (positivePart hX + negativePart hX) := by
        simp only [conjugate, Matrix.mul_add, Matrix.add_mul]
      _ = absolutePart hX := by
        rw [parts_add, absolutePart_conjugate_fixed W X hW hX hfix]
      _ = positivePart hX + negativePart hX := (parts_add hX).symm
  have hd : conjugate W (positivePart hX) - conjugate W (negativePart hX) =
      positivePart hX - negativePart hX := by
    calc
      _ = conjugate W (positivePart hX - negativePart hX) := by
        simp only [conjugate, Matrix.mul_sub, Matrix.sub_mul]
      _ = X := by rw [positivePart_sub_negativePart, hfix]
      _ = positivePart hX - negativePart hX := (positivePart_sub_negativePart hX).symm
  constructor <;> ext i j
  · have hs' := congrFun (congrFun hs i) j
    have hd' := congrFun (congrFun hd i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hs' hd'
    linear_combination (hs' + hd') / 2
  · have hs' := congrFun (congrFun hs i) j
    have hd' := congrFun (congrFun hd i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hs' hd'
    linear_combination (hs' - hd') / 2
end Jordan

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

/-- Actual seed-uniform risk implies the source's kappa ≤ 2 alpha estimate,
expressed directly as NearIdentity at 2 alpha, including the zero subspace. -/
theorem nearIdentity_of_uniform_risk (N : ℕ) (α : ℝ)
    (hrisk : ∀ a : Mat T, Density (Matrix.of a) →
      FullStabilizerInclusion U V ρ a → familyError U V ρ a hd hρ N ≤ α) :
    NearIdentity (fixedTracelessHermitian U V ρ)
      (familyMeanOnFixed U V ρ hd hρ N) (2 * α) := by
  intro X
  let x : Mat T := Matrix.of.symm X.val
  change traceNorm (familyMean U V ρ hd hρ N x - x) ≤
    (2 * α) * traceNorm x
  by_cases hzero : traceNorm x = 0
  · have hXzero : x = 0 :=
      (traceNorm_eq_zero_iff_of_isHermitian X.property.1).mp hzero
    rw [hXzero, show familyMean U V ρ hd hρ N 0 = 0 from
      (familyMeanReal U V ρ hd hρ N).map_zero]
    simp only [sub_zero, traceNorm_zero, mul_zero, le_refl]
  · let t : ℝ := traceNorm x / 2
    have ht : 0 < t := by dsimp [t]; exact half_pos (lt_of_le_of_ne
      (traceNorm_nonneg x) (Ne.symm hzero))
    let P : Matrix T T ℂ := positivePart X.property.1
    let M : Matrix T T ℂ := negativePart X.property.1
    let a : Mat T := t⁻¹ • Matrix.of.symm P
    let b : Mat T := t⁻¹ • Matrix.of.symm M
    have htr := traceless_parts_traces X.property.1 X.property.2.1
    have ha : Density (Matrix.of a) :=
      density_normalize_part P t ht (positivePart_posSemidef _) htr.1
    have hb : Density (Matrix.of b) :=
      density_normalize_part M t ht (negativePart_posSemidef _) htr.2
    have hparts : FullStabilizerInclusion U V ρ a ∧
        FullStabilizerInclusion U V ρ b := by
      constructor <;> intro g hg
      · have hh := (parts_conjugate_fixed (V.matrix g) x (V.unitary g).1
          X.property.1 (X.property.2.2 g hg)).1
        change orbit V (t⁻¹ • Matrix.of.symm P) g = t⁻¹ • Matrix.of.symm P
        rw [orbit_real_smul]
        exact congrArg (fun Z : Mat T => t⁻¹ • Z) hh
      · have hh := (parts_conjugate_fixed (V.matrix g) x (V.unitary g).1
          X.property.1 (X.property.2.2 g hg)).2
        change orbit V (t⁻¹ • Matrix.of.symm M) g = t⁻¹ • Matrix.of.symm M
        rw [orbit_real_smul]
        exact congrArg (fun Z : Mat T => t⁻¹ • Z) hh
    have hdecomp : x = t • a - t • b := by
      dsimp [a, b]
      rw [smul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, one_smul]
      exact (positivePart_sub_negativePart X.property.1).symm
    have hmean (Z : Mat T) : familyMean U V ρ hd hρ N (t • Z) =
        t • familyMean U V ρ hd hρ N Z :=
      (familyMeanReal U V ρ hd hρ N).map_smul t Z
    have heq : familyMean U V ρ hd hρ N x - x =
        t • (familyMean U V ρ hd hρ N a - a) +
          -(t • (familyMean U V ρ hd hρ N b - b)) := by
      rw [hdecomp]
      rw [show familyMean U V ρ hd hρ N (t • a - t • b) =
          familyMean U V ρ hd hρ N (t • a) -
            familyMean U V ρ hd hρ N (t • b) from
          (familyMeanReal U V ρ hd hρ N).map_sub _ _, hmean, hmean]
      module
    have hna := (familyMean_residual_le U V ρ hd hρ N a).trans
      (mul_le_mul_of_nonneg_left (hrisk a ha hparts.1) (by norm_num : (0 : ℝ) ≤ 2))
    have hnb := (familyMean_residual_le U V ρ hd hρ N b).trans
      (mul_le_mul_of_nonneg_left (hrisk b hb hparts.2) (by norm_num : (0 : ℝ) ≤ 2))
    rw [heq]
    calc
      traceNorm (t • (familyMean U V ρ hd hρ N a - a) +
          -(t • (familyMean U V ρ hd hρ N b - b))) ≤
          traceNorm (t • (familyMean U V ρ hd hρ N a - a)) +
            traceNorm (-(t • (familyMean U V ρ hd hρ N b - b))) := traceNorm_add_le _ _
      _ = t * traceNorm (familyMean U V ρ hd hρ N a - a) +
          t * traceNorm (familyMean U V ρ hd hρ N b - b) := by
        rw [traceNorm_neg, C126RestrictedTraceNormConvergence.traceNorm_real_smul_abs,
          C126RestrictedTraceNormConvergence.traceNorm_real_smul_abs, abs_of_pos ht]
      _ ≤ t * (2 * α) + t * (2 * α) :=
        add_le_add (mul_le_mul_of_nonneg_left hna ht.le)
          (mul_le_mul_of_nonneg_left hnb ht.le)
      _ = (2 * α) * traceNorm x := by dsimp [t]; ring

/-- Scalar estimates behind D3.11. Strict alpha<1/4 suffices for the inverse
and yields correction≤2alpha and corrected risk≤3alpha. -/
lemma alpha_estimates (α lam δ : ℝ) (hα0 : 0 ≤ α)
    (hα : α < min (1/4) (min (lam/2) (δ/3))) :
    0 < 1 - 2*α ∧ 2*α < 1 ∧
    α / (1-2*α) ≤ 2*α ∧ α / (1-2*α) < lam ∧
    α + α / (1-2*α) ≤ 3*α ∧ 3*α < δ := by
  have hq : α < 1/4 := lt_of_lt_of_le hα (min_le_left _ _)
  have hlam : α < lam/2 := lt_of_lt_of_le hα
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδ : α < δ/3 := lt_of_lt_of_le hα
    ((min_le_right _ _).trans (min_le_right _ _))
  have hden : 0 < 1 - 2*α := by linarith
  have hb : α / (1-2*α) ≤ 2*α := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  exact ⟨hden, by linarith, hb, hb.trans_lt (by linarith), by linarith, by linarith⟩

/-- Quantitative exactification at a SPECIFIED finite N under actual uniform
risk. The same source-only family prepares a physical fixed seed, its mean is
exactly sigma, and its genuine corrected risk obeys the source formula. -/
theorem exists_exact_seed_of_uniform_risk (N : ℕ) (σ : Mat T)
    (hσ : Density (Matrix.of σ))
    (hfixed : FullStabilizerInclusion U V ρ σ)
    (α lam δ : ℝ) (hα0 : 0 ≤ α)
    (hα : α < min (1/4) (min (lam/2) (δ/3)))
    (hmargin : (Matrix.of σ - lam • (1 : Matrix T T ℂ)).PosSemidef)
    (hrisk : ∀ a : Mat T, Density (Matrix.of a) →
      FullStabilizerInclusion U V ρ a → familyError U V ρ a hd hρ N ≤ α) :
    ∃ ν : Mat T,
      Density (Matrix.of ν) ∧ (Matrix.of ν).PosDef ∧ IsUnit (Matrix.of ν) ∧
      FullStabilizerInclusion U V ρ ν ∧ familyMean U V ρ hd hρ N ν = σ ∧
      traceNorm (ν - σ) / 2 ≤ α / (1-2*α) ∧
      error (familyLaw U ρ hd hρ N) (familyTheta U V ρ ν N) σ ≤
        α + α / (1-2*α) ∧
      error (familyLaw U ρ hd hρ N) (familyTheta U V ρ ν N) σ < δ := by
  have hs := alpha_estimates α lam δ hα0 hα
  have hb : traceNorm (familyMean U V ρ hd hρ N σ - σ) / 2 ≤ α := by
    have h := (familyMean_residual_le U V ρ hd hρ N σ).trans
      (mul_le_mul_of_nonneg_left (hrisk σ hσ hfixed) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have hbdiv := div_le_div_of_nonneg_right hb hs.1.le
  obtain ⟨ν, hν, hνfull, hνunit, hνfixed, hνmean, hνbound⟩ :=
    exists_fullRank_exact_seed U V ρ hd hρ N σ hσ hfixed (2*α) lam
      (by positivity) hs.2.1 (nearIdentity_of_uniform_risk U V ρ hd hρ N α hrisk)
      hmargin (hbdiv.trans_lt hs.2.2.2.1)
  have hc := hνbound.trans hbdiv
  have he : error (familyLaw U ρ hd hρ N) (familyTheta U V ρ ν N) σ ≤
      α + α / (1-2*α) :=
    (family_corrected_risk_le_of_distance_bound U V ρ hd hρ N ν σ _ hc).trans
      (add_le_add (hrisk σ hσ hfixed) le_rfl)
  exact ⟨ν, hν, hνfull, hνunit, hνfixed, hνmean, hc, he,
    he.trans_lt (hs.2.2.2.2.1.trans_lt hs.2.2.2.2.2)⟩

end C126UniformRiskExactifier
