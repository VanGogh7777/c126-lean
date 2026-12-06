module

public import LeanPool.C126.C126ActualFullRankPhysicalSufficiency
public import LeanPool.C126.C126RestrictedTraceNormConvergence

@[expose] public section


/-!
A route to the fixed-source orbit bound using accepted qualitative finite-copy
exactification, without Lie-theoretic assumptions or a desired comparator.
This module proves actual positive trace-preserving contraction and recursive
tensor telescoping, then constructs one finite-copy exact covariant preparation
for each full-rank invariant density.  Uniformity over all invariant seeds is a
separate finite-dimensional spanning step.
-/
noncomputable section
namespace C126ExactFiniteCopyOrbitBound
open Matrix MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousCyclicCorrelation C126TypedCyclicActualCovariance
open C126TraceNormCore C126TraceNormProducts C126QuantumJordanMixture
open C126HaarOrbitDataDraft C126HaarCovarianceDraft C126HaarChoiCoreDraft
open C126CompactOrbitAccuracyDraft C126ChoiKrausRealization
open C126ActualSeedMeanInvariantSpace C126ActualFullRankPhysicalSufficiency
open C126ActualSameHaarLawAccuracyDraft C126ActualICProductBornRiskDraft
open scoped BigOperators Matrix ComplexOrder Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 300000

/-- Positive trace-preserving linear maps contract the accepted singular-value
trace norm on every Hermitian input, by the actual full Jordan decomposition. -/
theorem positive_tracePreserving_traceNorm_bound
    {A B : Type} [Fintype A] [Fintype B]
    (F : Mat A →ₗ[ℂ] Mat B)
    (hpos : ∀ X : Mat A, (Matrix.of X).PosSemidef → (Matrix.of (F X)).PosSemidef)
    (htr : ∀ X : Mat A, Matrix.trace (Matrix.of (F X)) = Matrix.trace (Matrix.of X))
    (X : Mat A) (hX : (Matrix.of X).IsHermitian) :
    traceNorm (F X) ≤ traceNorm X := by
  let P : Mat A := positivePart hX
  let M : Mat A := negativePart hX
  have hdecomp : P - M = X := positivePart_sub_negativePart hX
  have hnorm (Z : Mat A) (hZ : (Matrix.of Z).PosSemidef) :
      traceNorm (F Z) = (Matrix.trace (Matrix.of Z)).re := by
    calc
      traceNorm (F Z) = (tr (F Z)).re := traceNorm_positive_trace (Matrix.of (F Z)) (hpos Z hZ)
      _ = (Matrix.trace (Matrix.of Z)).re := by
        change (Matrix.trace (Matrix.of (F Z))).re = _
        rw [htr]
  calc
    traceNorm (F X) = traceNorm (F P - F M) := by rw [← map_sub, hdecomp]
    _ ≤ traceNorm (F P) + traceNorm (F M) := by
      simpa only [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le (F P) (-(F M))
    _ = (Matrix.trace (Matrix.of P)).re + (Matrix.trace (Matrix.of M)).re := by
      rw [hnorm P (positivePart_posSemidef hX), hnorm M (negativePart_posSemidef hX)]
    _ = traceNorm X := (traceNorm_eq_parts_traces hX).symm

lemma density_traceNorm_one {A : Type} [Fintype A] (X : Mat A)
    (hX : Density (Matrix.of X)) : traceNorm X = 1 := by
  exact (traceNorm_positive_trace (Matrix.of X) hX.1).trans (by
    change (Matrix.trace (Matrix.of X)).re = 1
    rw [hX.2]; rfl)

lemma traceNorm_tensor_raw {A B : Type} [Fintype A] [Fintype B] (X : Mat A) (Y : Mat B) :
    traceNorm (tensor X Y) = traceNorm X * traceNorm Y :=
  traceNorm_tensor (Matrix.of X) (Matrix.of Y)

/-- Exact recursive tensor telescoping for the accepted actual tensor powers. -/
theorem power_traceNorm_sub_le {A : Type} [Fintype A] (X Y : Mat A)
    (hX : Density (Matrix.of X)) (hY : Density (Matrix.of Y)) (N : ℕ) :
    traceNorm (power X N - power Y N) ≤ (N : ℝ) * traceNorm (X-Y) := by
  induction N with
  | zero => simp only [power, sub_self, traceNorm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ N ih =>
    have hsplit : power X (N+1) - power Y (N+1) =
        tensor (X-Y) (power X N) + tensor Y (power X N - power Y N) := by
      funext a b
      change X a.1 b.1 * power X N a.2 b.2 - Y a.1 b.1 * power Y N a.2 b.2 =
        (X a.1 b.1-Y a.1 b.1) * power X N a.2 b.2 +
          Y a.1 b.1 * (power X N a.2 b.2-power Y N a.2 b.2)
      ring
    rw [hsplit]
    calc
      traceNorm (tensor (X-Y) (power X N) + tensor Y (power X N-power Y N)) ≤
          traceNorm (tensor (X-Y) (power X N)) + traceNorm (tensor Y (power X N-power Y N)) :=
        traceNorm_add_le _ _
      _ = traceNorm (X-Y) + traceNorm (power X N-power Y N) := by
        rw [traceNorm_tensor_raw, traceNorm_tensor_raw,
          density_traceNorm_one _ (C126ContinuousLawPhysicalStates.power_density X hX N),
          density_traceNorm_one Y hY, mul_one, one_mul]
      _ ≤ traceNorm (X-Y) + N * traceNorm (X-Y) := add_le_add_right ih _
      _ = (N+1 : ℕ) * traceNorm (X-Y) := by push_cast; ring

lemma power_one_traceNorm_sub {A : Type} [Fintype A] (X Y : Mat A) :
    traceNorm (power X 1 - power Y 1) = traceNorm (X-Y) := by
  have heq : power X 1-power Y 1 = tensor (X-Y) (fun (_ : PUnit) (_ : PUnit) => (1 : ℂ)) := by
    funext a b
    rcases a with ⟨a,u⟩
    rcases b with ⟨b,v⟩
    cases u; cases v
    change X a b * 1 - Y a b * 1 = (X a b-Y a b)*1
    ring
  rw [heq]
  change @traceNorm (A × PUnit) inferInstance
    (tensor (X-Y) (fun (_ : PUnit) (_ : PUnit) => (1 : ℂ))) = traceNorm (X-Y)
  rw [traceNorm_tensor_raw]
  have hu : traceNorm (fun (_ : PUnit) (_ : PUnit) => (1 : ℂ)) = 1 := traceNorm_unit
  rw [hu, mul_one]

section Actual
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

lemma orbit_power {A : Type} [Fintype A] [DecidableEq A] (W : Rep G A)
    (X : Mat A) (N : ℕ) (g : G) :
    orbit (W.tensorPower N) (power X N) g = power (orbit W X g) N := by
  change ad (power (Matrix.of.symm (W.matrix g)) N) (power X N) = _
  exact (power_ad (Matrix.of.symm (W.matrix g)) X N).symm

/-- The one-output actual Haar channel equals the same accepted mean, including
its trailing one-dimensional tensor unit, for the same sample size and seed. -/
lemma haar_one_output_eq_mean (N : ℕ) (ν : Mat T) (hν : Density (Matrix.of ν)) :
    haarChannel (U.tensorPower N) V (productPOVM d N) ν (estimate U ρ N) 1
      (power ρ N) = power (familyMean U V ρ hd hρ N ν) 1 := by
  funext a b
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  cases u; cases v
  erw [haarChannel_all_input (U.tensorPower N) V (productPOVM d N) ν
    (estimate U ρ N) (productPOVM_posSemidef hd N) hν]
  change (∫ g, ∑ z : Sample d N,
    pair (effect (U.tensorPower N) (productPOVM d N) g z) (Matrix.of (power ρ N)) *
      (theta V ν (estimate U ρ N) g z a b * 1) ∂normalizedHaar) =
        familyMean U V ρ hd hρ N ν a b * 1
  simp only [mul_one]
  exact (familyMean_weighted U V ρ hd hρ N ν a b).symm

include hd hρ in
/-- For each full-rank full-stabilizer-fixed target, the accepted qualitative
exactifier constructs a finite positive trace-preserving covariant map taking
rho^N to that target. Consequently its entire orbit has a finite Lipschitz
constant N against the source orbit. This is derived, not postulated. -/
theorem fullRank_fixed_orbit_bound (σ : Mat T)
    (hσ : Density (Matrix.of σ)) (hσfull : (Matrix.of σ).PosDef)
    (hfixed : FullStabilizerInclusion U V ρ σ) :
    ∃ N : ℕ, 0 < N ∧ ∀ g : G,
      distance (orbit V σ g) σ ≤ (N : ℝ) * distance (orbit U ρ g) ρ := by
  obtain ⟨m,ν,hν,_,_,_,hmean,_⟩ :=
    exists_exact_seed_small_risk U V ρ hd hρ σ hσ hσfull hfixed 1 (by norm_num)
  let N := m+1
  let F := haarChannel (U.tensorPower N) V (productPOVM d N) ν (estimate U ρ N) 1
  have hFexact : F (power ρ N) = power σ 1 := by
    rw [haar_one_output_eq_mean U V ρ hd hρ N ν hν, hmean]
  have hFcomplete := haarChannel_complete (U.tensorPower N) V (productPOVM d N)
    ν (estimate U ρ N) (productPOVM_posSemidef hd N) (productPOVM_complete hd N) hν 1
  have hFpos (X : Mat (Basis (Fin d) N)) (hX : (Matrix.of X).PosSemidef) :
      (Matrix.of (F X)).PosSemidef := choiLinear_posSemidef _ X hX
  have hFtr (X : Mat (Basis (Fin d) N)) :
      Matrix.trace (Matrix.of (F X)) = Matrix.trace (Matrix.of X) :=
    applyKraus_trace _ hFcomplete (Matrix.of X)
  refine ⟨N, Nat.succ_pos _, ?_⟩
  intro g
  have hcov : F (power (orbit U ρ g) N) = power (orbit V σ g) 1 := by
    rw [← orbit_power U ρ N g]
    change F (ad (Matrix.of.symm ((U.tensorPower N).matrix g)) (power ρ N)) = _
    rw [haarChannel_covariant (U.tensorPower N) V (productPOVM d N) ν
      (estimate U ρ N) (productPOVM_posSemidef hd N) hν 1 g, hFexact]
    exact (power_ad (Matrix.of.symm (V.matrix g)) σ 1).symm
  have hc := positive_tracePreserving_traceNorm_bound F hFpos hFtr
    (power (orbit U ρ g) N - power ρ N)
    ((C126ContinuousLawPhysicalStates.power_density _ (orbit_density U ρ hρ g) N).1.isHermitian.sub
      (C126ContinuousLawPhysicalStates.power_density _ hρ N).1.isHermitian)
  rw [map_sub, hcov, hFexact, power_one_traceNorm_sub] at hc
  have hp := power_traceNorm_sub_le (orbit U ρ g) ρ (orbit_density U ρ hρ g) hρ N
  change traceNorm (orbit V σ g-σ)/2 ≤ N * (traceNorm (orbit U ρ g-ρ)/2)
  linarith only [hc,hp]

end Actual
end C126ExactFiniteCopyOrbitBound
