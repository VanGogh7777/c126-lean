/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Matrix
import LeanPool.C126.C126QualitativeOperationalClassification
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Topology.Algebra.Group.Quotient
import LeanPool.C126.C126LiteralMemorySamePhysicalTheorem
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import LeanPool.C126.C126PhysicalIndividualContentDimension

/-! Accepted proof applications for the C126 v0.6 catalysis results. -/

/- Theorem 1. Residual symmetry and attainable targets. -/

@[expose] public section
noncomputable section
namespace C126Qualitative

open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder
attribute [local instance] Classical.propDecidable

abbrev Op (A : Type) := Matrix A A ℂ

def Density {A : Type} [Fintype A] (X : Op A) : Prop :=
  X.PosSemidef ∧ Matrix.trace X = 1

/-- Half the sum of the singular values of the matrix difference. -/
def traceDistance {A : Type} [Fintype A] (X Y : Op A) : ℝ := by
  classical
  exact (Matrix.toEuclideanLin (X - Y)).singularValues.sum (fun _ s => s) / 2

def targetMarginal {T C : Type} [Fintype C] (ω : Op (T × C)) : Op T :=
  fun s t => ∑ a, ω (s, a) (t, a)

def catalystMarginal {T C : Type} [Fintype T] (ω : Op (T × C)) : Op C :=
  fun a b => ∑ s, ω (s, a) (s, b)

/-- Finite convex mixtures of density products across target and whole catalyst. -/
def Separable {T C : Type} [Fintype T] [Fintype C] (ω : Op (T × C)) : Prop :=
  (ω : (T × C) → (T × C) → ℂ) ∈ convexHull ℝ
    {z | ∃ (a : Op T) (b : Op C), Density a ∧ Density b ∧
      z = fun i j => a i.1 j.1 * b i.2 j.2}

def entropy {A : Type} [Fintype A] [DecidableEq A] (X : Op A) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog X)).re

/-- Von Neumann mutual information of the target and the entire catalyst. -/
def mutualInformation {T C : Type} [Fintype T] [Fintype C] (ω : Op (T × C)) : ℝ :=
  entropy (targetMarginal ω) + entropy (catalystMarginal ω) - entropy ω

/-- Apply the channel to every block of the reference-extended operator. -/
def amplify {A B W : Type} (Φ : Op A →ₗ[ℂ] Op B) (Z : Op (W × A)) : Op (W × B) :=
  Matrix.of fun x y => Φ (Matrix.of fun a b => Z (x.1, a) (y.1, b)) x.2 y.2

def CompletelyPositive {A B : Type} (Φ : Op A →ₗ[ℂ] Op B) : Prop :=
  ∀ (W : Type) [Fintype W] (Z : Op (W × A)), Z.PosSemidef → (amplify Φ Z).PosSemidef

def TracePreserving {A B : Type} [Fintype A] [Fintype B] (Φ : Op A →ₗ[ℂ] Op B) : Prop :=
  ∀ X, Matrix.trace (Φ X) = Matrix.trace X

variable {G S T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- The entire source stabilizer inside the ambient identity component fixes the target. -/
def IdentityCriterion (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (σ : Op T) : Prop :=
  ∀ g : G, g ∈ Subgroup.connectedComponentOfOne G →
    (US g : Op S) * ρ * (US g : Op S)ᴴ = ρ →
    (UT g : Op T) * σ * (UT g : Op T)ᴴ = σ

/-- An unrestricted finite protocol with exact return of the whole catalyst.
The predicate P describes the catalyst input and the joint output of this same map. -/
def HasProtocol (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (P : ∀ (C : Type) [Fintype C] [DecidableEq C], Op C → Op (T × C) → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C),
    ∃ (UC : G →* Matrix.unitaryGroup C ℂ), Continuous UC ∧
    ∃ (τ : Op C), Density τ ∧
    ∃ (Φ : Op (S × C) →ₗ[ℂ] Op (T × C)),
      CompletelyPositive Φ ∧ TracePreserving Φ ∧
      (∀ (g : G) (X : Op (S × C)),
        Φ (((US g : Op S) ⊗ₖ (UC g : Op C)) * X * ((US g : Op S) ⊗ₖ (UC g : Op C))ᴴ) =
          ((UT g : Op T) ⊗ₖ (UC g : Op C)) * Φ X * ((UT g : Op T) ⊗ₖ (UC g : Op C))ᴴ) ∧
      catalystMarginal (Φ (ρ ⊗ₖ τ)) = τ ∧ P C τ (Φ (ρ ⊗ₖ τ))

def ExactReachable (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (σ : Op T) : Prop :=
  HasProtocol US UT ρ (fun _ _ _ _ ω => targetMarginal ω = σ)

/-- At each positive tolerance the finite protocol may be chosen anew. -/
def ApproxReachable (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (σ : Op T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ σ' : Op T, Density σ' ∧ ExactReachable US UT ρ σ' ∧ traceDistance σ' σ < ε

open C126ActualG0FiniteIndexCyclicBindingDraft
attribute [local instance] C126ActualG0FullRankPhysicalSufficiency.identityComponentCompact
  C126ActualG0FullRankPhysicalSufficiency.identityComponentMeasurable
  C126ActualG0FullRankPhysicalSufficiency.identityComponentBorel
  C126ActualG0FullRankPhysicalSufficiency.identityComponentFiniteIndex
  C126ActualG0FiniteIndexCyclicBindingDraft.identityCosetFintype

section Classification

variable {A : Type} [Fintype A] {d : ℕ} [CompactSpace G] [T2Space G] [LocallyConnectedSpace G]
variable (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup A ℂ) (hUT : Continuous UT)
  (ρ : Op (Fin d)) (hd : 0 < d) (hρ : Density ρ) (σ : Op A) (hσ : Density σ)
include hUS hUT hd hρ hσ

/-- Theorem 1, Eq. (5). The closure criterion applies to every target density. -/
theorem approximate_reachable_iff :
    ApproxReachable US UT ρ σ ↔ IdentityCriterion US UT ρ σ := by
  exact C126QualitativeOperationalClassification.approximate_reachable_iff
    US hUS UT hUT ρ hd hρ σ hσ

/-- Theorem 1. A positive-definite target is exactly reachable iff it satisfies the criterion. -/
theorem positiveDefinite_exact_reachable_iff (hfull : σ.PosDef) :
    ExactReachable US UT ρ σ ↔ IdentityCriterion US UT ρ σ := by
  exact C126QualitativeOperationalClassification.positiveDefinite_exact_reachable_iff
    US hUS UT hUT ρ hd hρ σ hσ hfull

/-- Theorem 1. Independent tolerances bound target error and the separable output's distance
to the product of its actual target marginal with the exactly returned whole catalyst. -/
theorem approximate_separable_small_correlation
    (hH : IdentityCriterion US UT ρ σ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    HasProtocol US UT ρ (fun _ _ _ τ ω =>
      Density ω ∧ Separable ω ∧ traceDistance (targetMarginal ω) σ < ε ∧
        traceDistance ω (targetMarginal ω ⊗ₖ τ) < δ) := by
  obtain ⟨_, hcorr, hemit⟩ := ambient_errors_tendsto_zero US hUS UT hUT ρ σ hd hρ hσ hH
  obtain ⟨m, htarget, hjoint⟩ :=
    (((tendsto_order.mp hemit).2 ε hε).and ((tendsto_order.mp hcorr).2 δ hδ)).exists
  refine ⟨AmbientCatalyst (G := G) (d := d) (T := A) m, inferInstance, inferInstance,
    ambientCatalystHom US hUS UT hUT m, ambientCatalystHom_continuous US hUS UT hUT m,
    ambientTau US hUS UT hUT ρ σ hd hρ m, ambientTau_density US hUS UT hUT ρ σ hd hρ hσ m,
    ambientChannel US hUS UT hUT ρ σ m, ?_, ?_, ambientChannel_covariant US hUS UT hUT ρ σ hd hσ m,
    ambient_whole_return US hUS UT hUT ρ σ hd hρ hσ m, ambientOutput_density US hUS UT hUT ρ σ hd hρ hσ m,
    ambientOutput_separable US hUS UT hUT ρ σ hd hρ hσ m, htarget, hjoint⟩
  · intro W _ Z hZ
    exact C126ActualG0FullRankPhysicalSufficiency.ambientChannel_completely_positive
      US hUS UT hUT ρ σ m W Z hZ
  · exact C126ActualG0FullRankPhysicalSufficiency.ambientChannel_trace US hUS UT hUT ρ hd σ hσ m

/-- Theorem 1. A single exact finite protocol gives separability and both arbitrarily small
trace-distance correlation and mutual information with the whole catalyst. -/
theorem positiveDefinite_exact_separable_small_information
    (hfull : σ.PosDef) (hH : IdentityCriterion US UT ρ σ) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    HasProtocol US UT ρ (fun _ _ _ τ ω =>
      Density ω ∧ targetMarginal ω = σ ∧ Separable ω ∧ traceDistance ω (σ ⊗ₖ τ) < δ ∧
        0 ≤ mutualInformation ω ∧ mutualInformation ω < η) := by
  obtain ⟨m, ν, _, _, _, _, _, hUC, hτ, _, hCP, hTP, hCov, _, _, hJoint,
      hReturn, hEmit, hSep, hDistance, hNonneg, hInfo⟩ :=
    C126ActualG0FullRankInformationSufficiency.fullRank_exact_physical_small_mutualInformation
      US hUS UT hUT ρ hd hρ σ hσ hfull hH δ η hδ hη
  refine ⟨AmbientCatalyst (G := G) (d := d) (T := A) m, inferInstance, inferInstance,
    ambientCatalystHom US hUS UT hUT m, hUC, ambientTau US hUS UT hUT ρ ν hd hρ m, hτ,
    ambientChannel US hUS UT hUT ρ ν m, ?_, hTP, hCov, hReturn, hJoint, hEmit, hSep, hDistance,
    hNonneg, hInfo⟩
  intro W _ Z hZ
  exact hCP W Z hZ

end Classification
end C126Qualitative
end
end

/- Theorem 2. A sufficient bound on retained memory. -/

@[expose] public section

noncomputable section
namespace C126Memory

open scoped BigOperators ComplexOrder Kronecker Matrix
attribute [local instance] Classical.propDecidable

abbrev Op (I : Type) := Matrix I I ℂ

def Density {I : Type} [Fintype I] (x : Op I) : Prop :=
  x.PosSemidef ∧ Matrix.trace x = 1

/-- Operational correlation distance, half the sum of singular values of the difference. -/
def distance {I : Type} [Fintype I] (x y : Op I) : ℝ :=
  (Matrix.toEuclideanLin (x - y)).singularValues.sum (fun _ s => s) / 2

/-- A finite convex combination of products across the target and the ENTIRE catalyst. -/
def Separable {T M : Type} [Fintype T] [Fintype M] (ω : Op (T × M)) : Prop :=
  ω ∈ convexHull ℝ {z | ∃ (s : Op T) (t : Op M), Density s ∧ Density t ∧ z = s ⊗ₖ t}

/-- Complete positivity on every finite reference, including its off-diagonal blocks. -/
def CompletelyPositive {I J : Type} (Φ : Op I →ₗ[ℂ] Op J) : Prop :=
  ∀ (R : Type) [Fintype R] (z : Op (R × I)), z.PosSemidef →
    (Matrix.of (fun x y : R × J =>
      Φ (Matrix.of fun i j => z (x.1, i) (y.1, j)) x.2 y.2)).PosSemidef

/-- One physical channel, catalyst and joint output in target-first tensor order. -/
def HasProtocol {G S T M : Type} [Group G] [TopologicalSpace G]
    [Fintype S] [Fintype T] [Fintype M] [DecidableEq S] [DecidableEq T] [DecidableEq M]
    (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (σ : Op T) (δ : ℝ) : Prop :=
  ∃ (W : G →* Matrix.unitaryGroup M ℂ) (Φ : Op (S × M) →ₗ[ℂ] Op (T × M))
    (τ : Op M) (ω : Op (T × M)),
    Continuous W ∧ CompletelyPositive Φ ∧ (∀ x, Matrix.trace (Φ x) = Matrix.trace x) ∧
    (∀ g (x : Op (S × M)),
      Φ (((US g : Op S) ⊗ₖ (W g : Op M)) * x * ((US g : Op S) ⊗ₖ (W g : Op M))ᴴ) =
        ((UT g : Op T) ⊗ₖ (W g : Op M)) * Φ x * ((UT g : Op T) ⊗ₖ (W g : Op M))ᴴ) ∧
    Density τ ∧ Density ω ∧ Φ (ρ ⊗ₖ τ) = ω ∧
    (fun i j => ∑ t : T, ω (t, i) (t, j)) = τ ∧
    (fun i j => ∑ c : M, ω (i, c) (j, c)) = σ ∧
    Separable ω ∧ distance ω (σ ⊗ₖ τ) < δ

def edges (d e : ℕ) : ℕ := d.choose 2 + e.choose 2
def degree (d e : ℕ) : ℕ := d + e + edges d e - 1

/-- Integer coefficient of z^m in (1-z)^(-(d+e)) (1-z²)^(-B). -/
def dimensionCoefficient (d e m : ℕ) : ℤ :=
  PowerSeries.coeff m
    ((PowerSeries.invOneSubPow ℤ (d + e)).val *
      PowerSeries.expand 2 (by decide) (PowerSeries.invOneSubPow ℤ (edges d e)).val)

def orbitRisk (d : ℕ) (L : ℝ) : ℝ := L * ((d : ℝ) * (2 * (d : ℝ) - 1)^2 / 2)

/-- C126, v0.6, Theorem 2 (p. 6). The coefficient, finite bound and leading term
measure the whole catalyst of one legal protocol. The tolerance fixes the construction
sample n = m + 1. The leading-term guarantee below concerns the selected samples. -/
theorem retained_memory {G T : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [LocallyConnectedSpace G] [Fintype T]
    {d : ℕ} (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
    (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
    (ρ : Op (Fin d)) (hd : 0 < d) (hρ : Density ρ) :
    let G₀ := Subgroup.connectedComponentOfOne G
    let r := Nat.card (G ⧸ G₀)
    let e := Fintype.card T
    let p := degree d e
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (σ : Op T), Density σ → σ.PosDef →
      (∀ g : G, g ∈ G₀ → (US g : Op (Fin d)) * ρ * (US g : Op (Fin d))ᴴ = ρ →
        (UT g : Op T) * σ * (UT g : Op T)ᴴ = σ) →
      ∃ μ : ℝ, IsLeast (spectrum ℝ σ) μ ∧ 0 < μ ∧ (σ - μ • (1 : Op T)).PosSemidef ∧
      ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, m + 1 = ⌊(orbitRisk d L / min (1/4) (min (μ/2) (δ/3)))^2⌋₊ + 1 ∧
      ∃ (M : Type) (fM : Fintype M) (eqM : DecidableEq M), letI := fM; letI := eqM
        HasProtocol (M := M) US UT ρ σ δ ∧
        (Fintype.card M : ℤ) = (r : ℤ) * dimensionCoefficient d e m ∧
        Fintype.card M ≤ r * (m + p).choose p ∧
        (δ ≤ min (3/4) (3*μ/2) →
          (Fintype.card M : ℝ) * δ^(2*p) ≤ (r : ℝ) * (9*(orbitRisk d L)^2+1)^p) ∧
        (n₀ ≤ m+1 →
          ‖(Fintype.card M : ℝ) - (r : ℝ) * (m+1 : ℝ)^p / ((2:ℝ)^(edges d e) * p.factorial)‖ ≤
            C * (m+1 : ℝ)^(p-1)) := by
  classical
  let K := Subgroup.connectedComponentOfOne G
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : K.FiniteIndex := C126NonnormalFiniteIndex.identityComponent_finiteIndex G
  letI : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex
  obtain ⟨L, hL, hall⟩ :=
    C126LiteralMemorySamePhysicalTheorem.literal_memory_same_physical_sufficiency
      US hUS UT hUT ρ hd hρ
  refine ⟨L, hL, ?_⟩
  intro σ hσ hpos hH
  obtain ⟨hμ, hmargin, C, hC, N, hN⟩ := hall σ hσ hpos hH
  refine ⟨_, C126TargetMinimumEigenvalue.minimumEigenvalue_isLeast_spectrum σ hσ,
    hμ, hmargin, C, hC, max 1 N, Nat.le_max_left .., ?_⟩
  intro δ hδ
  obtain ⟨m, a, t, hprotocol, hcoeff, hasym⟩ := hN δ hδ
  obtain ⟨_, _, _, hsample, _, hW, hcp, htp, hcov, hτ, hω, hΦ, hreturn,
    htarget, hsep, hdist, _, hbin, hrate⟩ := hprotocol
  have hp : C126ActualStableWordDimension.sourceExponent (Fin d) T = degree d (Fintype.card T) := by
    simp only [C126ActualStableWordDimension.sourceExponent, Fintype.card_fin, degree,
      edges, Nat.add_assoc]
  let M := C126ActualCompressedFiniteIndexLift.Ambient K (T := T) (d := d) m t
  refine ⟨m, hsample, M, inferInstance, inferInstanceAs (DecidableEq
    (C126ActualCompressedFiniteIndexLift.Ambient K (T := T) (d := d) m t)), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, _, _, _, hW, hcp, htp, hcov, hτ, hω, hΦ, hreturn, htarget, hsep, hdist⟩
  · simpa only [Nat.card_eq_fintype_card, M, K, dimensionCoefficient,
      C126ParityMultisetCoefficient.sourceFPS, edges, C126ActualDimensionAsymptotic.edgeCount]
      using hcoeff
  · simpa only [Nat.card_eq_fintype_card, hp] using hbin
  · intro hsmall
    have hsmall' : δ ≤ min (3/4)
        (3 * C126TargetMinimumEigenvalue.minimumEigenvalue (Matrix.of σ) hσ / 2) := by
      exact hsmall
    have hbound := hrate hsmall'
    simpa only [Nat.card_eq_fintype_card, M, K, hp, orbitRisk,
      C126ActualSameHaarLawAccuracyDraft.riskConstant] using hbound
  · intro hn
    simpa only [Nat.card_eq_fintype_card, M, K, degree, C126ActualDimensionAsymptotic.exponent,
      edges, C126ActualDimensionAsymptotic.edgeCount] using hasym (le_trans (Nat.le_max_right 1 N) hn)

end C126Memory
end
end

/- Supplement S4.1. Physical projector ranks and sector support. -/

@[expose] public section

/-! C126 v0.6 supplement §S4.1, p. 4, (S15), (S17) and (S18). -/

noncomputable section
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

namespace C126Pilot.Dimensions
open C126YoungOrthogonal C126TypedCyclicDraft C126TypedCyclicPermutationSymmetry
open C126TypedCyclicPhysicalRealization C126PhysicalProjectorDimension

/-- Each occupied row, with zero-based indices, fits in the physical alphabet. -/
def RowsFit {k : ℕ} (lam : Shape k) (d : ℕ) : Prop :=
  ∀ x : Cell lam, x.val.1.val < d

/-- The diagonal Fourier matrix unit on the tensor-word space, at any tableau anchor. -/
def projector (A : Type) {k : ℕ} (lam : Shape k) (t : Tableau lam) :
    Matrix (Basis A k) (Basis A k) ℂ :=
  ((Fintype.card (Tableau lam) : ℂ) / (Fintype.card (Equiv.Perm (Fin k)) : ℂ)) •
    ∑ p : Equiv.Perm (Fin k), star (youngRep lam p t t) • permutation (sitePermutation A k p)

/-- The corresponding Fourier matrix unit for independently permuted word factors. -/
def mixedProjector (S T : Type) {k l : ℕ} (lam : Shape k) (mu : Shape l)
    (u : Tableau lam) (v : Tableau mu) :
    Matrix (Basis S k × Basis T l) (Basis S k × Basis T l) ℂ :=
  ((Fintype.card (Tableau lam × Tableau mu) : ℂ) /
      (Fintype.card (Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) : ℂ)) •
    ∑ g : Equiv.Perm (Fin k) × Equiv.Perm (Fin l),
      star (youngRep lam g.1 u u * youngRep mu g.2 v v) •
      permutation (Equiv.prodCongr (sitePermutation S k g.1) (sitePermutation T l g.2))

/-- (S15), (S17). The common trace of all physical tableau projectors is a natural
rank. Its character average and cell-content product agree, and it vanishes
exactly when a cell exceeds the available row count. -/
theorem physical_content_and_row_support (A : Type) [Fintype A] {k : ℕ} (lam : Shape k) :
    ∃ r : ℕ, (∀ t : Tableau lam, (r : ℂ) = Matrix.trace (projector A lam t)) ∧
      (r : ℂ) = (Fintype.card (Equiv.Perm (Fin k)) : ℂ)⁻¹ *
        (∑ p : Equiv.Perm (Fin k), Matrix.trace (youngRep lam p⁻¹) *
          (Fintype.card A : ℂ) ^ cycleCount p) ∧
      (r : ℂ) = ((Fintype.card (Tableau lam) : ℂ) / (k.factorial : ℂ)) *
        (∏ x : Cell lam, ((Fintype.card A : ℂ) + (((x.val.2.val : ℤ) - (x.val.1.val : ℤ)) : ℂ))) ∧
      (r = 0 ↔ ¬ RowsFit lam (Fintype.card A)) ∧
      (0 < r ↔ RowsFit lam (Fintype.card A)) := by
  refine ⟨C126PhysicalTensorDimension.q A k lam, C126PhysicalTensorDimension.q_trace A k lam,
    C126PhysicalTensorDimension.q_character_formula A k lam,
    (by simpa only [C126IndividualContentProducts.contentProduct,
      C126IndividualContentProducts.cellContent, Int.cast_sub] using
        C126PhysicalIndividualContentDimension.q_content_formula A lam),
    C126PhysicalIndividualContentDimension.q_eq_zero_iff_not_rowsAllowed A lam, ?_⟩
  exact (C126PhysicalIndividualContentDimension.q_pos_iff_rowCount_le A lam).trans
    (C126IndividualContentProducts.rowsAllowed_iff_rowCount_le lam (Fintype.card A)).symm

/-- (S18). The rank at a mixed physical anchor factors as the product of the two
one-factor projector traces, and it occurs precisely when both row bounds hold. -/
theorem physical_mixed_rank_and_support (S T : Type) [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1)) (lam : Shape j.val) (mu : Shape (m-j.val))
    (u : Tableau lam) (v : Tableau mu) :
    ∃ r : ℕ, (r : ℂ) = Matrix.trace (mixedProjector S T lam mu u v) ∧
      (r : ℂ) = Matrix.trace (projector S lam u) * Matrix.trace (projector T mu v) ∧
      (0 < r ↔ RowsFit lam (Fintype.card S) ∧ RowsFit mu (Fintype.card T)) := by
  let a : C126YoungProduct.Label j.val (m - j.val) := (lam, mu)
  let t : ∀ b : C126YoungProduct.Label j.val (m - j.val), C126YoungProduct.Multiplicity b :=
    fun b => (C126YoungOrthogonal.rowMajorTableau b.1, C126YoungOrthogonal.rowMajorTableau b.2)
  let F := C126FlaggedPhysicalTwirlCodec.units (S := S) (T := T) m j
  have hF := C126FlaggedPhysicalTwirlCodec.units_laws (S := S) (T := T) m j
  refine ⟨Fintype.card (C126FlaggedPhysicalTwirlCodec.RetainedIndex (S := S) (T := T) m j t a),
    ?_, ?_, ?_⟩
  · calc
      _ = Matrix.trace (F a (t a) (t a)) :=
        C126PhysicalProjectorDimension.retainedIndex_card_trace F hF t a
      _ = _ := C126PhysicalProjectorDimension.diagonal_trace_eq F hF a (t a) (u, v)
  · have h := C126PhysicalIndividualProductDimension.retained_card_factorization
      (S := S) (T := T) m j t a
    have hs : (C126PhysicalTensorDimension.q S j.val lam : ℂ) =
        Matrix.trace (projector S lam u) := C126PhysicalTensorDimension.q_trace S j.val lam u
    have ht : (C126PhysicalTensorDimension.q T (m-j.val) mu : ℂ) =
        Matrix.trace (projector T mu v) := C126PhysicalTensorDimension.q_trace T (m-j.val) mu v
    calc
      _ = (C126PhysicalTensorDimension.q S j.val lam : ℂ) *
          (C126PhysicalTensorDimension.q T (m-j.val) mu : ℂ) := by
            simpa only [Nat.cast_mul, a] using congrArg (fun n : ℕ => (n : ℂ)) h
      _ = _ := congrArg₂ (fun x y : ℂ => x * y) hs ht
  · exact (C126PhysicalIndividualContentDimension.retained_card_pos_iff
      (S := S) (T := T) m j t a).trans
      (and_congr (C126IndividualContentProducts.rowsAllowed_iff_rowCount_le lam _).symm
        (C126IndividualContentProducts.rowsAllowed_iff_rowCount_le mu _).symm)

end C126Pilot.Dimensions
