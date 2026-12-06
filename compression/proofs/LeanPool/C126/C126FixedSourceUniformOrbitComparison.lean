module

public import LeanPool.C126.C126ExactFiniteCopyOrbitBound
public import LeanPool.C126.C126OrbitComparisonRate

@[expose] public section


/-!
The fixed-source, seed-uniform orbit comparator is derived from the accepted
qualitative actual Haar/IC exactifier. A finite real basis of full-stabilizer-
fixed traceless Hermitians is perturbed about the maximally mixed state. Each
resulting full-rank density has an actual finite-copy exact covariant map, hence
an orbit Lipschitz bound. Finite-dimensional coordinate bounds make one constant
uniform over every invariant density, including boundary densities. This proves
the original compact-Lie conclusion for arbitrary compact groups; no Lie slice,
derivative certificate, desired orbit bound, or rate is assumed.
-/
noncomputable section
namespace C126FixedSourceUniformOrbitComparison
open Matrix MeasureTheory
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126TraceNormCore C126RestrictedTraceNormConvergence
open C126ActualSeedMeanInvariantSpace C126ActualMeanPointwiseConvergence
open C126SharpDensityPerturbation C126ContinuousCyclicCorrelation
open C126ExactFiniteCopyOrbitBound
open scoped BigOperators Matrix ComplexOrder Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (hd : 0 < d) (hρ : Density (Matrix.of ρ))

/-- The actual target orbit displacement is real linear in its seed. -/
def displacement (g : G) : Mat T →ₗ[ℝ] Mat T :=
  { toFun := fun X => orbit V X g - X
    map_add' := by intro X Y; rw [orbit_add]; abel
    map_smul' := by intro r X; rw [orbit_real_smul, smul_sub]; rfl }

lemma displacement_maximallyMixed (g : G) :
    displacement V g (maximallyMixed (T := T)) = 0 := by
  simp only [displacement, LinearMap.coe_mk, AddHom.coe_mk, maximallyMixed_fixed, sub_self]

include hd hρ in
/-- Every actual invariant traceless Hermitian direction has a finite source
orbit bound, derived via a physical full-rank perturbation and its finite-copy
exact covariant preparation. The direction need not be positive or nonzero. -/
theorem fixed_direction_bound [Nonempty T] (X : fixedTracelessHermitian U V ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G,
      traceNorm (displacement V g X.val) ≤ C * traceNorm (orbit U ρ g-ρ) := by
  let lam : ℝ := (Fintype.card T : ℝ)⁻¹
  have hlam : 0 < lam := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let r : ℝ := lam / (traceNorm X.val + 1)
  have hden : 0 < traceNorm X.val + 1 := by linarith [traceNorm_nonneg X.val]
  have hr : 0 < r := div_pos hlam hden
  have hrmul : r * (traceNorm X.val+1) = lam := div_mul_cancel₀ _ hden.ne'
  let Y : Mat T := r • X.val
  have hY : Y ∈ fixedTracelessHermitian U V ρ :=
    (fixedTracelessHermitian U V ρ).smul_mem r X.property
  have hsmall : traceNorm Y/2 < lam := by
    change traceNorm (r • X.val)/2 < lam
    rw [traceNorm_real_smul_abs, abs_of_pos hr]
    nlinarith [traceNorm_nonneg X.val]
  have hmargin : (Matrix.of (maximallyMixed (T := T)) -
      lam • (1 : Matrix T T ℂ)).PosSemidef := by
    change (lam • (1 : Matrix T T ℂ) - lam • (1 : Matrix T T ℂ)).PosSemidef
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  let σ : Mat T := maximallyMixed (T := T) + Y
  have hphys := fullRank_density_add_of_half_traceNorm_lt
    (Matrix.of (maximallyMixed (T := T))) (Matrix.of Y) lam
    maximallyMixed_density hY.1 hY.2.1 hmargin hsmall
  have hfixed : FullStabilizerInclusion U V ρ σ := by
    intro g hg
    change orbit V (maximallyMixed (T := T)+Y) g = maximallyMixed (T := T)+Y
    rw [orbit_add, maximallyMixed_fixed, hY.2.2 g hg]
  obtain ⟨N,hN,hbound⟩ := fullRank_fixed_orbit_bound U V ρ hd hρ σ hphys.1 hphys.2.1 hfixed
  refine ⟨(N : ℝ)/r, div_nonneg (Nat.cast_nonneg _) hr.le, ?_⟩
  intro g
  have heq : displacement V g σ = r • displacement V g X.val := by
    change displacement V g (maximallyMixed (T := T)+r • X.val) = _
    rw [map_add, map_smul, displacement_maximallyMixed, zero_add]
  have hb := hbound g
  change traceNorm (displacement V g σ)/2 ≤ N * (traceNorm (orbit U ρ g-ρ)/2) at hb
  rw [heq, traceNorm_real_smul_abs, abs_of_pos hr] at hb
  calc
    traceNorm (displacement V g X.val) ≤ ((N : ℝ) * traceNorm (orbit U ρ g-ρ))/r :=
      (le_div_iff₀ hr).mpr (by linarith)
    _ = (N : ℝ)/r * traceNorm (orbit U ρ g-ρ) := by ring

/-- Finite-sum triangle inequality for the same accepted trace norm. -/
theorem traceNorm_sum_le {ι A : Type} [Fintype A] (s : Finset ι) (X : ι → Mat A) :
    traceNorm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, traceNorm (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, traceNorm_zero, le_refl]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

include hd hρ in
/-- Fixed-source seed-uniform orbit comparison, discharged from the original
ordinary continuous compact-group representations, source density and FULL
stabilizer. The constant depends on that fixed source and the representations;
it is independent of target seed, rank, sample size and tolerance. -/
theorem exists_fixedSource_orbitComparison :
    ∃ L : ℝ, 0 ≤ L ∧ C126OrbitComparisonRate.OrbitComparison U V ρ L := by
  rcases isEmpty_or_nonempty T with hT | hT
  · letI := hT
    refine ⟨0, le_rfl, ?_⟩
    intro a ha _ _
    have ht : Matrix.trace (Matrix.of a) = 0 := by simp [Matrix.trace]
    exact False.elim (one_ne_zero (ha.2.symm.trans ht))
  · letI := hT
    let W : Submodule ℝ (Matrix T T ℂ) := fixedTracelessHermitian U V ρ
    let traceGroup : NormedAddCommGroup W :=
      (hermitianTraceNorm W (fun X => X.property.1)).toNormedAddCommGroup
    letI : TopologicalSpace W := traceGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
    letI : NormedAddCommGroup W := traceGroup
    letI : NormedSpace ℝ W :=
      { norm_smul_le r X := by
          change traceNorm (r • (X : Matrix T T ℂ)) ≤ |r| * traceNorm (X : Matrix T T ℂ)
          exact (traceNorm_real_smul_abs r (X : Matrix T T ℂ)).le }
    let incl : W →ₗ[ℝ] Mat T :=
      { toFun := fun X => Matrix.of.symm X.val
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let b := Module.finBasis ℝ W
    choose C hC hbound using (fun i => fixed_direction_bound U V ρ hd hρ (b i))
    let R (i : Fin (Module.finrank ℝ W)) : ℝ := ‖(b.coord i).toContinuousLinearMap‖
    let L : ℝ := ∑ i, 2 * R i * C i
    have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (hC i))
    refine ⟨L,hL,?_⟩
    intro a ha hfixed g
    let X : W := ⟨a-maximallyMixed (T := T), by
      refine ⟨ha.1.isHermitian.sub maximallyMixed_density.1.isHermitian, ?_, ?_⟩
      · change Matrix.trace (Matrix.of a - Matrix.of (maximallyMixed (T := T))) = 0
        rw [Matrix.trace_sub, ha.2, maximallyMixed_density.2, sub_self]
      · intro h hh
        rw [C126ActualFiniteSampleExactSeed.orbit_sub, hfixed h hh, maximallyMixed_fixed]⟩
    have hXbound : ‖X‖ ≤ 2 := by
      change traceNorm (a-maximallyMixed (T := T)) ≤ 2
      have ht := traceNorm_add_le a (-(maximallyMixed (T := T)))
      rw [traceNorm_neg, density_traceNorm_one a ha,
        density_traceNorm_one _ maximallyMixed_density] at ht
      calc
        traceNorm (a-maximallyMixed (T := T)) ≤ 1+1 := by simpa only [sub_eq_add_neg] using ht
        _ = 2 := by norm_num
    have hcoord (i) : |b.repr X i| ≤ 2 * R i := by
      have hb := (b.coord i).toContinuousLinearMap.le_opNorm X
      change |b.repr X i| ≤ R i * ‖X‖ at hb
      exact hb.trans (by nlinarith [norm_nonneg (b.coord i).toContinuousLinearMap])
    have hexp : displacement V g a =
        ∑ i, (b.repr X i) • displacement V g (incl (b i)) := by
      have hdecomp : a = maximallyMixed (T := T) + incl X := by
        change a = maximallyMixed (T := T) + (a-maximallyMixed (T := T))
        abel
      rw [hdecomp, map_add, displacement_maximallyMixed, zero_add]
      have hx : incl X = ∑ i, (b.repr X i) • incl (b i) := by
        have h := congrArg incl (b.sum_repr X)
        simpa only [map_sum, map_smul] using h.symm
      rw [hx, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (displacement V g).map_smul (b.repr X i) (incl (b i))
    have hs := traceNorm_sum_le Finset.univ
      (fun i => (b.repr X i) • displacement V g (incl (b i)))
    rw [← hexp] at hs
    have hb : traceNorm (displacement V g a) ≤ L * traceNorm (orbit U ρ g-ρ) := by
      calc
        traceNorm (displacement V g a) ≤
            ∑ i, traceNorm ((b.repr X i) • displacement V g (incl (b i))) := hs
        _ = ∑ i, |b.repr X i| * traceNorm (displacement V g (incl (b i))) := by
          apply Finset.sum_congr rfl
          intro i _
          exact traceNorm_real_smul_abs _ _
        _ ≤ ∑ i, (2 * R i) * (C i * traceNorm (orbit U ρ g-ρ)) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul (hcoord i) (hbound i g) (traceNorm_nonneg _) (by dsimp [R]; positivity)
        _ = L * traceNorm (orbit U ρ g-ρ) := by
          dsimp only [L]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    change traceNorm (displacement V g a)/2 ≤ L * (traceNorm (orbit U ρ g-ρ)/2)
    linarith only [hb]

end C126FixedSourceUniformOrbitComparison

#check @C126FixedSourceUniformOrbitComparison.exists_fixedSource_orbitComparison
