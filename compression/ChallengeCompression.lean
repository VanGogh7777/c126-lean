module
public import Mathlib
@[expose] public section
noncomputable section
/-! C126 v0.6, supplement §S3, equations (S12) and (S14), and article Appendix B.
The two targets below compare the accepted entrywise Haar integral for the actual cyclic joint against its encoded joint,
then against its finite-index placement. The source, seed, sample count, tableau anchors
and target reference stay fixed in each comparison. All matrices, channels and
their measures are defined below. The associated constructor obligations are audited
against the preserved accepted declarations.
-/

/- C126TypedCyclicActualReturn -/
section
namespace C126TypedCyclicDraft
open scoped BigOperators
abbrev Mat (A : Type) := A → A → ℂ
def tensor {A B : Type} (x : Mat A) (y : Mat B) : Mat (A × B) :=
  fun a b => x a.1 b.1 * y a.2 b.2
def leftTrace {A B : Type} [Fintype A] (x : Mat (A × B)) : Mat B :=
  fun b c => ∑ a, x (a, b) (a, c)
def rightTrace {A B : Type} [Fintype B] (x : Mat (A × B)) : Mat A :=
  fun a c => ∑ b, x (a, b) (c, b)
def Basis (A : Type) : ℕ → Type
  | 0 => PUnit
  | k + 1 => A × Basis A k
def basisFintype (A : Type) [Fintype A] :
    (k : ℕ) → Fintype (Basis A k)
  | 0 => by
      change Fintype PUnit
      infer_instance
  | k + 1 => by
      change Fintype (A × Basis A k)
      letI : Fintype (Basis A k) := basisFintype A k
      infer_instance
instance instBasisFintype (A : Type) [Fintype A] (k : ℕ) :
    Fintype (Basis A k) := basisFintype A k
def power {A : Type} (x : Mat A) : (k : ℕ) → Mat (Basis A k)
  | 0 => fun _ _ => 1
  | k + 1 => tensor x (power x k)
abbrev Sector (S T : Type) (m : ℕ) (j : Fin (m + 1)) :=
  Basis S j.val × Basis T (m - j.val)
def atom {S T : Type} (rho : Mat S) (theta : Mat T)
    (m : ℕ) (j : Fin (m + 1)) : Mat (Sector S T m j) :=
  tensor (power rho j.val) (power theta (m - j.val))
def diagonal {K : Type} {B : K → Type} (a : ∀ j, Mat (B j)) :
    Mat (Sigma B) := by
  classical
  exact fun ⟨j, x⟩ ⟨k, y⟩ => if h : j = k then a k (h ▸ x) y else 0
def jointDiagonal {K T : Type} {B : K → Type}
    (a : ∀ j, Mat (T × B j)) : Mat (T × Sigma B) := by
  classical
  exact fun ⟨t, ⟨j, x⟩⟩ ⟨u, ⟨k, y⟩⟩ =>
    if h : j = k then a k (t, h ▸ x) (u, y) else 0
abbrev Cat (S T : Type) (m : ℕ) := (j : Fin (m + 1)) × Sector S T m j
end C126TypedCyclicDraft
end

/- C126TypedCyclicPhysicalRealization -/
section
namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
abbrev Rect (B A : Type) := Matrix B A ℂ
def inclusion {A B : Type} (e : A ↪ B) : Rect B A := by
  classical
  exact fun b a => if b = e a then 1 else 0
def permutation {A B : Type} (e : A ≃ B) : Rect B A :=
  inclusion e.toEmbedding
def sectorEmbedding {J A : Type} {B : J → Type} (j : J) :
    (A × B j) ↪ (A × Sigma B) where
  toFun x := (x.1, ⟨j, x.2⟩)
  inj' := by rintro ⟨a,x⟩ ⟨b,y⟩ h; cases h; rfl
def includeSector {J : Type} (A : Type) (B : J → Type) (j : J) :
    Rect (A × Sigma B) (A × B j) := inclusion (sectorEmbedding j)
def place {J A : Type} [Fintype A] {B : J → Type} [∀ j, Fintype (B j)]
    (j : J) (Y : Rect (A × B j) (A × B j)) : Rect (A × Sigma B) (A × Sigma B) :=
  includeSector A B j * Y * (includeSector A B j)ᴴ
end C126TypedCyclicPhysicalRealization
namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
def applyKraus {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (X : Rect A A) : Rect B B :=
  ∑ r, V r * X * (V r)ᴴ
end C126TypedCyclicPhysicalRealization
namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
end C126TypedCyclicPhysicalRealization
namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
end C126TypedCyclicPhysicalRealization
namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
def amplify {A B W : Type} (Φ : Rect A A → Rect B B)
    (Z : Rect (W × A) (W × A)) : Rect (W × B) (W × B) :=
  Matrix.of fun x y => Φ (Matrix.of fun a b => Z (x.1,a) (y.1,b)) x.2 y.2
def Density {A : Type} [Fintype A] (X : Rect A A) : Prop :=
  X.PosSemidef ∧ Matrix.trace X = 1
end C126TypedCyclicPhysicalRealization
namespace C126TypedCyclicPhysicalRealization
open C126TypedCyclicDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
theorem applyKraus_add {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (X Y : Rect A A) :
    applyKraus V (X + Y) = applyKraus V X + applyKraus V Y := by
  simp only [applyKraus, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
theorem applyKraus_smul {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) (c : ℂ) (X : Rect A A) :
    applyKraus V (c • X) = c • applyKraus V X := by
  simp only [applyKraus, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
def krausLinear {A B R : Type} [Fintype A] [Fintype R]
    (V : R → Rect B A) : Rect A A →ₗ[ℂ] Rect B B where
  toFun := applyKraus V
  map_add' := applyKraus_add V
  map_smul' := applyKraus_smul V
end C126TypedCyclicPhysicalRealization
end

/- C126ContinuousExpectationBridge -/
section
namespace C126ContinuousExpectationBridge
open MeasureTheory
open C126TypedCyclicDraft
variable {Q : Type} [MeasurableSpace Q] (mu : Measure Q)
def entrywiseIntegral {A : Type} (X : Q → Mat A) : Mat A :=
  fun a b => ∫ q, X q a b ∂mu
def lawTau {S T : Type} (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    Mat (Cat S T m) :=
  fun x y => ((m + 1 : ℕ) : ℂ)⁻¹ *
    diagonal (fun j => entrywiseIntegral mu (fun q => atom rho (theta q) m j)) x y
def lawOmega {S T : Type} (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    Mat (T × Cat S T m) :=
  fun x y => ((m + 1 : ℕ) : ℂ)⁻¹ *
    jointDiagonal (fun j => entrywiseIntegral mu
      (fun q => tensor (theta q) (atom rho (theta q) m j))) x y
section ContinuousEntries
variable [TopologicalSpace Q]
omit [MeasurableSpace Q] in
theorem continuous_power_entry {T : Type} (theta : Q → Mat T)
    (hc : ∀ a b, Continuous (fun q => theta q a b)) (k : ℕ) :
    ∀ a b, Continuous (fun q => power (theta q) k a b) := by
  induction k with
  | zero => intro a b; exact continuous_const
  | succ k ih =>
    intro a b
    exact (hc a.1 b.1).mul (ih a.2 b.2)
end ContinuousEntries
end C126ContinuousExpectationBridge
end

/- C126ContinuousLawPhysicalStates -/
section
namespace C126ContinuousLawPhysicalStates
open MeasureTheory C126TypedCyclicDraft C126ContinuousExpectationBridge
open C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {Q : Type} [MeasurableSpace Q] (mu : Measure Q)
omit [MeasurableSpace Q] in
theorem power_density {A : Type} [Fintype A] (X : Mat A)
    (hX : Density (Matrix.of X)) (k : ℕ) : Density (Matrix.of (power X k)) := by
  sorry
end C126ContinuousLawPhysicalStates
end

/- C126TypedCyclicActualCovariance -/
section
namespace C126TypedCyclicActualCovariance
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable
def rawMul {A : Type} [Fintype A] (U V : Mat A) : Mat A :=
  Matrix.of.symm (Matrix.of U * Matrix.of V)
def rawOne (A : Type) [DecidableEq A] : Mat A := Matrix.of.symm 1
def UnitaryAt {A : Type} [Fintype A] [DecidableEq A] (U : Mat A) : Prop :=
  (Matrix.of U)ᴴ * Matrix.of U = 1 ∧ Matrix.of U * (Matrix.of U)ᴴ = 1
@[simp] theorem matrix_rawMul {A : Type} [Fintype A] (U V : Mat A) :
    Matrix.of (rawMul U V) = Matrix.of U * Matrix.of V := by
  exact Matrix.of.apply_symm_apply _
@[simp] theorem matrix_rawOne (A : Type) [DecidableEq A] :
    Matrix.of (rawOne A) = 1 := by exact Matrix.of.apply_symm_apply _
theorem power_unitary {A : Type} [Fintype A] [DecidableEq A]
    (U : Mat A) (hU : UnitaryAt U) (k : ℕ) : UnitaryAt (power U k) := by
  sorry
theorem power_rawMul {A : Type} [Fintype A] (U V : Mat A) (k : ℕ) :
    power (rawMul U V) k = rawMul (power U k) (power V k) := by
  sorry
theorem power_rawOne {A : Type} [Fintype A] [DecidableEq A] (k : ℕ) :
    power (rawOne A) k = rawOne (Basis A k) := by
  sorry
end C126TypedCyclicActualCovariance
end

/- C126TraceNormCore -/
section
namespace C126TraceNormCore
open C126TypedCyclicDraft
open scoped BigOperators ComplexOrder InnerProductSpace
def traceNorm {A : Type} [Fintype A] (x : Mat A) : ℝ := by
  classical
  exact (Matrix.toEuclideanLin x).singularValues.sum (fun _ s => s)
end C126TraceNormCore
end

/- C126ContinuousCyclicCorrelation -/
section
namespace C126ContinuousCyclicCorrelation
open MeasureTheory C126TypedCyclicDraft C126ContinuousExpectationBridge
open C126ContinuousLawPhysicalStates C126TypedCyclicPhysicalRealization
open C126TraceNormCore
open scoped BigOperators ComplexOrder
attribute [local instance] Classical.propDecidable
def distance {A : Type} [Fintype A] (x y : Mat A) : ℝ := traceNorm (x - y) / 2
end C126ContinuousCyclicCorrelation
end

/- C126NonnormalFiniteIndexPilot -/
section
namespace C126NonnormalFiniteIndex
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
abbrev Cat (Q D : Type) := Sigma (fun _ : Q => D)
abbrev Sq (A : Type) := Matrix A A ℂ
section Cosets
variable {G : Type} [Group G] (K : Subgroup G)
def identityCoset : G ⧸ K := QuotientGroup.mk (1 : G)
end Cosets
end C126NonnormalFiniteIndex
end

/- C126NonnormalFiniteIndexPhysicalLift -/
section
namespace C126NonnormalFiniteIndex
open C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
abbrev place {Q D A : Type} [Fintype D] [Fintype A]
    (q : Q) (Y : Sq (A × D)) : Sq (A × Cat Q D) :=
  C126TypedCyclicPhysicalRealization.place (B := fun _ : Q => D) q Y
section WholeReturn
variable {Q D A : Type} [Fintype Q] [Fintype D] [Fintype A]
def fiberEmbedding (q : Q) : D ↪ Cat Q D where
  toFun a := ⟨q,a⟩
  inj' := by intro a b h; cases h; rfl
def embedState (q : Q) (tau : Sq D) : Sq (Cat Q D) :=
  inclusion (fiberEmbedding (D := D) q) * tau * (inclusion (fiberEmbedding (D := D) q))ᴴ
end WholeReturn
end C126NonnormalFiniteIndex
end

/- C126HaarChoiCoreDraft -/
section
namespace C126HaarChoiCoreDraft
open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y]
  [DecidableEq A] [DecidableEq B]
def pair (E X : Rect A A) : ℂ := ∑ i, ∑ j, E j i * X i j
theorem pair_nonneg (E X : Rect A A) (hE : E.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ pair E X := by
  sorry
end C126HaarChoiCoreDraft
end

/- C126HaarOrbitDataDraft -/
section
namespace C126HaarOrbitDataDraft
open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open C126TypedCyclicActualCovariance C126HaarChoiCoreDraft
open TopologicalSpace Measure
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {G : Type} [Group G] [TopologicalSpace G]
variable {A T Y : Type} [Fintype A] [Fintype T] [Fintype Y]
  [DecidableEq A] [DecidableEq T]
structure Rep (G A : Type) [Group G] [TopologicalSpace G]
    [Fintype A] [DecidableEq A] where
  matrix : G → Rect A A
  one : matrix 1 = 1
  mul : ∀ g k, matrix (g * k) = matrix g * matrix k
  unitary : ∀ g, (matrix g)ᴴ * matrix g = 1 ∧ matrix g * (matrix g)ᴴ = 1
  continuous : Continuous matrix
def conjugate (U X : Rect A A) : Rect A A := U * X * Uᴴ
def effect (U : Rep G A) (E₀ : Y → Rect A A) (g : G) (z : Y) : Rect A A :=
  conjugate (U.matrix g) (E₀ z)
def theta (V : Rep G T) (σ : Mat T) (h : Y → G) (g : G) (z : Y) : Mat T :=
  Matrix.of.symm (conjugate (V.matrix g) (conjugate (V.matrix (h z)) (Matrix.of σ)))
theorem effect_posSemidef (U : Rep G A) (E₀ : Y → Rect A A)
    (hE : ∀ z, (E₀ z).PosSemidef) (g : G) (z : Y) :
    (effect U E₀ g z).PosSemidef := (hE z).mul_mul_conjTranspose_same _
def Rep.tensorPower (U : Rep G A) (N : ℕ) : Rep G (Basis A N) where
  matrix g := Matrix.of (power (Matrix.of.symm (U.matrix g)) N)
  one := by
    rw [U.one]
    change Matrix.of (power (rawOne A) N) = 1
    rw [power_rawOne, matrix_rawOne]
  mul g k := by
    rw [U.mul]
    change Matrix.of (power (rawMul (Matrix.of.symm (U.matrix g))
      (Matrix.of.symm (U.matrix k))) N) = _
    rw [power_rawMul, matrix_rawMul]
  unitary g := power_unitary (Matrix.of.symm (U.matrix g)) (U.unitary g) N
  continuous := continuous_matrix (fun a b => continuous_power_entry
    (fun g => Matrix.of.symm (U.matrix g))
    (fun i j => U.continuous.matrix_elem i j) N a b)
section Compact
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
def normalizedHaar : Measure G :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts G)
end Compact
end C126HaarOrbitDataDraft
end

/- C126WeightedCommonLawDraft -/
section
namespace C126WeightedCommonLawDraft
open MeasureTheory C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousExpectationBridge C126ContinuousLawPhysicalStates
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
section WeightedMeasure
variable {G Y : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [Fintype Y] [TopologicalSpace Y] [DiscreteTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure G) [IsProbabilityMeasure ν]
  (w : Y → G → NNReal) (hwc : ∀ z, Continuous (w z))
  (hws : ∀ g, ∑ z, w z g = 1)
def weightedSlice (z : Y) : Measure (G × Y) :=
  Measure.map (fun g => (g,z)) (ν.withDensity (fun g => (w z g : ENNReal)))
def law : Measure (G × Y) := ∑ z, weightedSlice ν w z
end WeightedMeasure
section BornWeights
variable {G : Type} [Group G] [TopologicalSpace G]
variable {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
  (U : Rep G A) (E₀ : Y → Rect A A) (ρ : Mat A)
  (hE : ∀ z, (E₀ z).PosSemidef) (hρ : Density (Matrix.of ρ))
def bornWeight (z : Y) (g : G) : NNReal :=
  ⟨(pair (effect U E₀ g z) (Matrix.of ρ)).re,
    (Complex.nonneg_iff.mp (pair_nonneg _ _ (effect_posSemidef U E₀ hE g z) hρ.1)).1⟩
end BornWeights
section ActualCommonLaw
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable {A T Y : Type} [Fintype A] [Fintype T] [Fintype Y]
  [DecidableEq A] [DecidableEq T]
  [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (U : Rep G A) (V : Rep G T) (E₀ : Y → Rect A A)
  (ρ : Mat A) (σ : Mat T) (h : Y → G)
  (hE : ∀ z, (E₀ z).PosSemidef) (hSum : ∑ z, E₀ z = 1)
  (hρ : Density (Matrix.of ρ)) (hσ : Density (Matrix.of σ))
def commonTheta (q : G × Y) : Mat T := theta V σ h q.1 q.2
def commonLaw : Measure (G × Y) :=
  law normalizedHaar (bornWeight U E₀ ρ hE hρ)
end ActualCommonLaw
end C126WeightedCommonLawDraft
end

/- C126FiniteICMeasurementDraft -/
section
namespace C126FiniteICMeasurementDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
abbrev Pair (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}
abbrev Phase := Bool × Bool
abbrev Outcome (d : ℕ) := Fin d ⊕ (Pair d × Phase)
theorem twoAtLeast : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
local notation "realTwo" => (@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 _ twoAtLeast))

def c (d : ℕ) : ℝ := realTwo * d - 1
def unit {d : ℕ} (i : Fin d) : Fin d → ℂ := fun k => if k = i then 1 else 0
def phase : Phase → ℂ
  | (false, false) => 1
  | (false, true) => -1
  | (true, false) => Complex.I
  | (true, true) => -Complex.I
def ray {d : ℕ} (i j : Fin d) (ζ : ℂ) : Fin d → ℂ := unit i + ζ • unit j
def outer {A : Type} (v : A → ℂ) : Matrix A A ℂ := Matrix.vecMulVec v (star v)
def effect (d : ℕ) : Outcome d → Matrix (Fin d) (Fin d) ℂ
  | .inl i => ((c d)⁻¹ : ℝ) • outer (unit i)
  | .inr (ij,s) => ((realTwo * c d)⁻¹ : ℝ) • outer (ray ij.1.1 ij.1.2 (phase s))
def pairOutcome {d : ℕ} (q : Pair d) (imag minus : Bool) : Outcome d :=
  .inr (q,(imag,minus))
def reconstruct {d : ℕ} (f : Outcome d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if hij : i < j then
    let q : Pair d := ⟨(i,j),hij⟩
    (c d / realTwo : ℝ) •
      (((f (pairOutcome q false false) - f (pairOutcome q false true) : ℝ) : ℂ) +
       Complex.I * ((f (pairOutcome q true true) - f (pairOutcome q true false) : ℝ) : ℂ))
  else if hji : j < i then
    let q : Pair d := ⟨(j,i),hji⟩
    star ((c d / realTwo : ℝ) •
      (((f (pairOutcome q false false) - f (pairOutcome q false true) : ℝ) : ℂ) +
       Complex.I * ((f (pairOutcome q true true) - f (pairOutcome q true false) : ℝ) : ℂ)))
  else ((c d * f (.inl i) : ℝ) : ℂ)
end C126FiniteICMeasurementDraft
end

/- C126FiniteProductRiskDraft -/
section
namespace C126FiniteProductRiskDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126ContinuousLawPhysicalStates C126TypedCyclicActualCovariance
open C126HaarChoiCoreDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq A]
def productEffect (E : Y → Mat A) : (N : ℕ) → Basis Y N → Mat (Basis A N)
  | 0, _ => fun _ _ => 1
  | N+1, z => tensor (E z.1) (productEffect E N z.2)
section FiniteMoments
variable [DecidableEq Y]
def indicator (a y : Y) : ℝ := if y = a then 1 else 0
def count (a : Y) : (N : ℕ) → Basis Y N → ℝ
  | 0, _ => 0
  | N+1, z => indicator a z.1 + count a N z.2
def frequency (a : Y) (N : ℕ) (z : Basis Y N) : ℝ := count a N z / N
end FiniteMoments
end C126FiniteProductRiskDraft
end

/- C126ActualICProductBornRiskDraft -/
section
namespace C126ActualICProductBornRiskDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126ContinuousLawPhysicalStates
open C126HaarChoiCoreDraft C126FiniteICMeasurementDraft
open C126FiniteProductRiskDraft
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
def rawEffect (d : ℕ) (y : Outcome d) : Mat (Fin d) :=
  Matrix.of.symm (effect d y)
def productPOVM (d N : ℕ) (z : Basis (Outcome d) N) :
    Matrix (Basis (Fin d) N) (Basis (Fin d) N) ℂ :=
  Matrix.of (productEffect (rawEffect d) N z)
theorem productPOVM_posSemidef {d : ℕ} (hd : 0 < d) (N : ℕ)
    (z : Basis (Outcome d) N) : (productPOVM d N z).PosSemidef := by
  sorry
end C126ActualICProductBornRiskDraft
end

/- C126CompactOrbitAccuracyDraft -/
section
namespace C126CompactOrbitAccuracyDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126TraceNormCore
open C126ContinuousCyclicCorrelation
open scoped BigOperators Matrix Topology
attribute [local instance] Classical.propDecidable
def coord {A : Type} [Fintype A] (X Z : Mat A) : ℝ := ∑ i, ∑ j, ‖X i j - Z i j‖
section GroupOrbit
variable {G A T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Fintype A] [Fintype T] [DecidableEq A] [DecidableEq T]
def orbit (U : Rep G A) (ρ : Mat A) (g : G) : Mat A :=
  Matrix.of.symm (conjugate (U.matrix g) (Matrix.of ρ))
theorem exists_nearest (U : Rep G A) (ρ X : Mat A) :
    ∃ h : G, ∀ k : G, coord X (orbit U ρ h) ≤ coord X (orbit U ρ k) := by
  sorry
def nearest (U : Rep G A) (ρ X : Mat A) : G := Classical.choose (exists_nearest U ρ X)
end GroupOrbit
end C126CompactOrbitAccuracyDraft
end

/- C126ActualSameHaarLawAccuracyDraft -/
section
namespace C126ActualSameHaarLawAccuracyDraft
open MeasureTheory Filter
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126ContinuousLawPhysicalStates
open C126ContinuousExpectationBridge C126ContinuousCyclicCorrelation
open C126HaarChoiCoreDraft C126HaarOrbitDataDraft
open C126WeightedCommonLawDraft C126CompactOrbitAccuracyDraft
open C126FiniteICMeasurementDraft C126FiniteProductRiskDraft
open C126ActualICProductBornRiskDraft
open scoped BigOperators Matrix ComplexOrder Topology
attribute [local instance] Classical.propDecidable
abbrev Sample (d N : ℕ) := Basis (Outcome d) N
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) := ⊥
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  discreteTopology_bot _
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) := ⊤
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  ⟨borel_eq_top_of_discrete.symm⟩
def empirical (d N : ℕ) (z : Sample d N) : Mat (Fin d) :=
  Matrix.of.symm (reconstruct (fun a => frequency a N z))
section Family
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (σ : Mat T)
def estimate (N : ℕ) (z : Sample d N) : G := nearest U ρ (empirical d N z)
variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))
theorem familyPowerDensity (d : ℕ) (ρ : Mat (Fin d))
    (hρ : Density (Matrix.of ρ)) (N : ℕ) :
    Density (Matrix.of (power ρ N)) := power_density ρ hρ N

def familyLaw (N : ℕ) : Measure (G × Sample d N) :=
  commonLaw (U.tensorPower N) (productPOVM d N) (power ρ N)
    (productPOVM_posSemidef hd N) (familyPowerDensity d ρ hρ N)
def familyTheta (N : ℕ) : G × Sample d N → Mat T :=
  commonTheta V σ (estimate U ρ N)
end Family
end C126ActualSameHaarLawAccuracyDraft
end

/- C126QuantumEntropyProductDraft -/
section
namespace C126QuantumEntropy
open Matrix C126TypedCyclicDraft
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable
variable {A B : Type} [Fintype A] [Fintype B]
def entropy [DecidableEq A] (X : Matrix A A ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog X)).re
def mutualInformation (X : Matrix (A × B) (A × B) ℂ) : ℝ :=
  entropy (Matrix.of (rightTrace X)) + entropy (Matrix.of (leftTrace X)) - entropy X
end C126QuantumEntropy
end

/- C126ActualFullStabilizerCyclicFamilyDraft -/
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
local instance sampleTopology (d N : ℕ) : TopologicalSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (d N : ℕ) : DiscreteTopology (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
local instance sampleMeasurable (d N : ℕ) : MeasurableSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (d N : ℕ) : BorelSpace (Sample d N) :=
  C126ActualSameHaarLawAccuracyDraft.sampleBorel d N
section Family
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype T] [DecidableEq T]
variable {d : ℕ} (U : Rep G (Fin d)) (V : Rep G T)
  (ρ : Mat (Fin d)) (σ : Mat T)
abbrev Catalyst (d : ℕ) (T : Type) (m : ℕ) := Cat (Fin d) T m
variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))
def catalystState (m : ℕ) : Mat (Catalyst d T m) :=
  lawTau (familyLaw U ρ hd hρ (m + 1)) ρ (familyTheta U V ρ σ (m + 1)) m
def lawJoint (m : ℕ) : Mat (T × Catalyst d T m)  :=
  lawOmega (familyLaw U ρ hd hρ (m + 1)) ρ (familyTheta U V ρ σ (m + 1)) m
end Family
end C126ActualFullStabilizerCyclicFamilyDraft
end

/- C126FullStabilizerFiniteIndexInputDraft -/
section
namespace C126FullStabilizerFiniteIndexInputDraft
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126CompactOrbitAccuracyDraft
open C126ActualFullStabilizerCyclicFamilyDraft
open scoped Matrix Kronecker
attribute [local instance] Classical.propDecidable
section Restriction
variable {G A : Type} [Group G] [TopologicalSpace G]
  [Fintype A] [DecidableEq A]
def restrictedRep (K : Subgroup G) (U : G →* Matrix.unitaryGroup A ℂ)
    (hU : Continuous U) : Rep K A where
  matrix k := (U (k : G) : Matrix A A ℂ)
  one := by
    change (U (1 : G) : Matrix A A ℂ) = 1
    simp only [map_one, Matrix.UnitaryGroup.one_val]
  mul k l := by
    change (U ((k : G) * (l : G)) : Matrix A A ℂ) = _
    simp only [map_mul, Matrix.UnitaryGroup.mul_val]
  unitary k := (U (k : G)).2
  continuous := (continuous_subtype_val.comp hU).comp continuous_subtype_val
end Restriction
end C126FullStabilizerFiniteIndexInputDraft
end

/- C126FiniteBlockCodec -/
section
namespace C126FiniteBlockCodec
open C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {J : Type} [Fintype J] (V M : J → Type)
  [∀ a, Fintype (V a)] [∀ a, Fintype (M a)]
abbrev Old := Σ a, V a × M a
abbrev Enc := Σ a, V a
abbrev Label := Σ a, M a
def encEmbedding (a : J) : V a ↪ Enc V where
  toFun v := ⟨a,v⟩
  inj' := by intro x y h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
def oldEmbedding (a : J) (b : M a) : V a ↪ Old V M where
  toFun v := ⟨a,(v,b)⟩
  inj' := by intro x y h; exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
def encI (a : J) : Rect (Enc V) (V a) := inclusion (encEmbedding V a)
def oldI (a : J) (b : M a) : Rect (Old V M) (V a) := inclusion (oldEmbedding V M a b)
def encoderKraus (q : Label M) : Rect (Enc V) (Old V M) :=
  encI V q.1 * (oldI V M q.1 q.2)ᴴ
def encode : Rect (Old V M) (Old V M) →ₗ[ℂ] Rect (Enc V) (Enc V) :=
  krausLinear (encoderKraus V M)
end C126FiniteBlockCodec
end

/- C126TypedCyclicPermutationSymmetry -/
section
namespace C126TypedCyclicPermutationSymmetry
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable
def wordsEquiv (A : Type) : (k : ℕ) → Basis A k ≃ (Fin k → A) :=
  Nat.rec (motive := fun k => Basis A k ≃ (Fin k → A))
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => PUnit.unit
      left_inv := fun x => PUnit.casesOn (motive := fun y => PUnit.unit = y) x rfl
      right_inv := fun _ => funext (fun i => Fin.elim0 i) }
    (fun k ih =>
      (Equiv.prodCongr (Equiv.refl A) ih).trans
        (Fin.consEquiv (fun _ : Fin (k + 1) => A)))
def sitePermutation (A : Type) (k : ℕ) (p : Equiv.Perm (Fin k)) :
    Equiv.Perm (Basis A k) :=
  (wordsEquiv A k).trans
    ((Equiv.arrowCongr p (Equiv.refl A)).trans (wordsEquiv A k).symm)
def sectorPermutation (S T : Type) (m : ℕ) (j : Fin (m+1))
    (p : Equiv.Perm (Fin j.val)) (q : Equiv.Perm (Fin (m-j.val))) :
    Equiv.Perm (Sector S T m j) :=
  Equiv.prodCongr (sitePermutation S j.val p) (sitePermutation T (m-j.val) q)
end C126TypedCyclicPermutationSymmetry
end

/- C126MatrixUnitCommutantCodec -/
section
namespace C126MatrixUnitCommutantCodec
open C126TypedCyclicPhysicalRealization C126FiniteBlockCodec
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable
variable {J H : Type} [Fintype J] [Fintype H]
variable (V M : J → Type) [∀ a, Fintype (V a)] [∀ a, Fintype (M a)]
structure MatrixUnits (F : ∀ a, M a → M a → Rect H H) : Prop where
  adjoint : ∀ a b c, (F a b c)ᴴ = F a c b
  mul_same : ∀ a b c d e,
    F a b c * F a d e = if c = d then F a b e else 0
  mul_other : ∀ a c (b d : M a) (e f : M c), a ≠ c →
    F a b d * F c e f = 0
  resolution : (∑ a, ∑ b, F a b b) = 1
namespace ProjectionBasis
variable [DecidableEq H]
variable (P : Rect H H) (hP : P.IsHermitian)
def Index := {i : H // hP.eigenvalues i ≠ 0}
instance instFintypeIndex : Fintype (Index P hP) := by unfold Index; infer_instance
def columns : Rect H (Index P hP) :=
  fun h i => hP.eigenvectorUnitary h i.val
end ProjectionBasis
variable {V M}
variable (F : ∀ a, M a → M a → Rect H H) (hF : MatrixUnits M F)
variable (t : ∀ a, M a) (C : ∀ a, Rect H (V a))
variable (hCiso : ∀ a, (C a)ᴴ * C a = 1)
variable (hCrange : ∀ a, C a * (C a)ᴴ = F a (t a) (t a))
def frame (a : J) (b : M a) : Rect H (V a) := F a b (t a) * C a
def synthesis : Rect H (Old V M) :=
  fun h x => frame F t C x.1 x.2.2 h x.2.1
def coordinates (X : Rect H H) : Rect (Old V M) (Old V M) :=
  (synthesis F t C)ᴴ * X * synthesis F t C
namespace Canonical
variable [DecidableEq H]
include hF in
theorem anchorHermitian (a : J) : (F a (t a) (t a)).IsHermitian :=
  hF.adjoint a (t a) (t a)
def retainedIndex (a : J) :=
  ProjectionBasis.Index (F a (t a) (t a)) (anchorHermitian F hF t a)
instance instFintypeRetainedIndex (a : J) : Fintype (retainedIndex F hF t a) := by
  unfold retainedIndex; infer_instance
def rangeFrame (a : J) : Rect H (retainedIndex F hF t a) :=
  ProjectionBasis.columns (F a (t a) (t a)) (anchorHermitian F hF t a)
end Canonical
end C126MatrixUnitCommutantCodec
end

/- C126SectorPermutationRepresentation -/
section
namespace C126SectorPermutationRepresentation
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicPermutationSymmetry
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
abbrev SectorGroup (m : ℕ) (j : Fin (m+1)) :=
  Equiv.Perm (Fin j.val) × Equiv.Perm (Fin (m-j.val))
def physicalP (S T : Type) (m : ℕ) (j : Fin (m+1))
    (g : SectorGroup m j) : Matrix (Sector S T m j) (Sector S T m j) ℂ :=
  permutation (sectorPermutation S T m j g.1 g.2)
end C126SectorPermutationRepresentation
end

/- C126PhysicalFourierUnits -/
section
namespace C126PhysicalFourierUnits
open C126SectorPermutationRepresentation
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
variable {S T A : Type} [Fintype S] [Fintype T] [Fintype A]
variable (m : ℕ) (j : Fin (m+1))
def physicalFourier (D : SectorGroup m j → Matrix A A ℂ) (a b : A) :
    Matrix (C126TypedCyclicDraft.Sector S T m j)
      (C126TypedCyclicDraft.Sector S T m j) ℂ :=
  ((Fintype.card A : ℂ) / (Fintype.card (SectorGroup m j) : ℂ)) •
    ∑ g : SectorGroup m j, star (D g a b) • physicalP S T m j g
end C126PhysicalFourierUnits
end

/- C126YoungOrthogonalDefinitions -/
section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
def IsShape {n : ℕ} (s : Finset (Fin n × Fin n)) : Prop :=
  s.card = n ∧
    ∀ x ∈ s, ∀ y : Fin n × Fin n,
      y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ s
def Shape (n : ℕ) : Type :=
  {s : Finset (Fin n × Fin n) // IsShape s}
instance (n : ℕ) : Fintype (Shape n) := by
  classical
  haveI : Finite (Shape n) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _
abbrev Cell {n : ℕ} (lam : Shape n) :=
  {x : Fin n × Fin n // x ∈ lam.val}
def IsTableau {n : ℕ} (lam : Shape n) (e : Fin n ≃ Cell lam) : Prop :=
  ∀ x y : Cell lam,
    x.val.1 ≤ y.val.1 → x.val.2 ≤ y.val.2 → e.symm x ≤ e.symm y
def Tableau {n : ℕ} (lam : Shape n) : Type :=
  {e : Fin n ≃ Cell lam // IsTableau lam e}
instance {n : ℕ} (lam : Shape n) : Fintype (Tableau lam) := by
  classical
  haveI : Finite (Tableau lam) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _
def content {n : ℕ} {lam : Shape n} (T : Tableau lam) (k : Fin n) : ℤ :=
  (((T.val k).val.2.val : ℕ) : ℤ) - (((T.val k).val.1.val : ℕ) : ℤ)
abbrev Adj (n : ℕ) := {i : Fin n // i.val + 1 < n}
def next {n : ℕ} (i : Adj n) : Fin n :=
  ⟨i.val.val + 1, i.property⟩
def adjPerm {n : ℕ} (i : Adj n) : Equiv.Perm (Fin n) :=
  Equiv.swap i.val (next i)
def gap {n : ℕ} {lam : Shape n} (T : Tableau lam) (i : Adj n) : ℤ :=
  content T (next i) - content T i.val
def offDiagonal (a : ℤ) : ℝ :=
  Real.sqrt (1 - ((a : ℝ)⁻¹) ^ 2)
def SwapRel {n : ℕ} {lam : Shape n} (i : Adj n)
    (U T : Tableau lam) : Prop :=
  U.val = (adjPerm i).trans T.val
def generator {n : ℕ} (lam : Shape n) (i : Adj n) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  fun U T =>
    (if U = T then ((gap T i : ℤ) : ℂ)⁻¹ else 0) +
    (if SwapRel i U T then (offDiagonal (gap T i) : ℂ) else 0)
def adjNat (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : i + 1 < n then
    Equiv.swap ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩ ⟨i+1,h⟩
  else 1
def generatorNat {n : ℕ} (lam : Shape n) (i : ℕ) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  if h : i + 1 < n then
    generator lam ⟨⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩, h⟩
  else 1
def evalMatrixWord {n : ℕ} (lam : Shape n) (w : List ℕ) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  (w.map (generatorNat lam)).prod
def bubbleSortStep {n : ℕ}
    (st : Equiv.Perm (Fin n) × List ℕ) (k : Fin n) :
    Equiv.Perm (Fin n) × List ℕ :=
  let p := (st.1.symm k).val
  let is := List.range' p (k.val - p)
  (is.foldl (fun g i => g * adjNat n i) st.1, st.2 ++ is)
def bubbleWord {n : ℕ} (g : Equiv.Perm (Fin n)) : List ℕ :=
  (((List.finRange n).reverse.foldl bubbleSortStep (g, [])).2).reverse
def youngRep {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  evalMatrixWord lam (bubbleWord g)
end C126YoungOrthogonal
end

/- C126YoungProductSectorAdjoint -/
section
namespace C126YoungProduct
open C126YoungOrthogonal
open C126SectorPermutationRepresentation
open C126PhysicalFourierUnits
open scoped BigOperators Matrix
abbrev Group (k l : ℕ) :=
  Equiv.Perm (Fin k) × Equiv.Perm (Fin l)
abbrev Label (k l : ℕ) := Shape k × Shape l
abbrev Multiplicity {k l : ℕ} (α : Label k l) :=
  Tableau α.1 × Tableau α.2
def productRep {k l : ℕ} (α : Label k l)
    (g : Group k l) : Matrix (Multiplicity α) (Multiplicity α) ℂ :=
  fun a b => youngRep α.1 g.1 a.1 b.1 *
    youngRep α.2 g.2 a.2 b.2
end C126YoungProduct
end

/- C126FlaggedPhysicalTwirlCodec -/
section
namespace C126FlaggedPhysicalTwirlCodec
open C126YoungProduct C126PhysicalFourierUnits C126SectorPermutationRepresentation
open C126MatrixUnitCommutantCodec C126FiniteBlockCodec
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
variable {S T : Type} [Fintype S] [Fintype T]
abbrev units (m : ℕ) (j : Fin (m+1)) :=
  fun alpha : C126YoungProduct.Label j.val (m-j.val) =>
    physicalFourier (S := S) (T := T) m j (productRep alpha)
theorem units_laws (m : ℕ) (j : Fin (m+1)) :
    MatrixUnits C126YoungProduct.Multiplicity (units (S := S) (T := T) m j) := by
  sorry
abbrev RetainedIndex (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha) :=
  Canonical.retainedIndex (units (S := S) (T := T) m j) (units_laws (S := S) (T := T) m j) t
abbrev EncodedSector (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha) :=
  Enc (RetainedIndex (S := S) (T := T) m j t)
abbrev columns (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha) :=
  Canonical.rangeFrame (units (S := S) (T := T) m j) (units_laws (S := S) (T := T) m j) t
def sectorEncode (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha)
    (X : Matrix (Sector S T m j) (Sector S T m j) ℂ) :
    Matrix (EncodedSector (S := S) (T := T) m j t)
      (EncodedSector (S := S) (T := T) m j t) ℂ :=
  encode (RetainedIndex (S := S) (T := T) m j t) Multiplicity
    (coordinates (units (S := S) (T := T) m j) t (columns (S := S) (T := T) m j t) X)
abbrev Anchors (m : ℕ) :=
  ∀ j : Fin (m+1), ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha
abbrev Encoded (m : ℕ) (t : Anchors m) :=
  (j : Fin (m+1)) × EncodedSector (S := S) (T := T) m j (t j)
def flaggedEncode (m : ℕ) (t : Anchors m)
    (X : Matrix (Cat S T m) (Cat S T m) ℂ) :
    Matrix (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t) ℂ :=
  diagonal (fun j => sectorEncode m j (t j) ((fun x y => X ⟨j,x⟩ ⟨j,y⟩)))
end C126FlaggedPhysicalTwirlCodec
end

/- C126ActualCompressedFamily -/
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
local instance sampleTopology (N : ℕ) : TopologicalSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleTopology d N
local instance sampleDiscrete (N : ℕ) : DiscreteTopology (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleDiscrete d N
local instance sampleMeasurable (N : ℕ) : MeasurableSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleMeasurable d N
local instance sampleBorel (N : ℕ) : BorelSpace (Sample d N) :=
 C126ActualSameHaarLawAccuracyDraft.sampleBorel d N
def state (m : ℕ) (t : Anchors m) :
 Rect (Encoded (S := Fin d) (T := T) m t) (Encoded (S := Fin d) (T := T) m t) :=
 flaggedEncode m t (Matrix.of (catalystState U V ρ a hd hρ m))
def lawOutput (m : ℕ) (t : Anchors m) :
 Rect (T × Encoded (S := Fin d) (T := T) m t)
   (T × Encoded (S := Fin d) (T := T) m t) :=
 amplify (flaggedEncode m t) (Matrix.of (lawJoint U V ρ a hd hρ m))
end C126ActualCompressedFamily
end

/- C126ActualCompressedFiniteIndexLift -/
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
variable (hd : 0 < d) (hρ : Density (Matrix.of ρ))
def state (m : ℕ) (t : Anchors m) : Rect (Ambient K (T := T) (d := d) m t) (Ambient K (T := T) (d := d) m t) :=
 @C126NonnormalFiniteIndex.embedState _ _ (retainedFintype m t)
   (C126NonnormalFiniteIndex.identityCoset K)
   (C126ActualCompressedFamily.state U₀ V₀ ρ a hd hρ m t)
def lawOutput (m : ℕ) (t : Anchors m) :
 Rect (T × Ambient K (T := T) (d := d) m t) (T × Ambient K (T := T) (d := d) m t) :=
 @C126NonnormalFiniteIndex.place _ _ T (retainedFintype m t) inferInstance
   (C126NonnormalFiniteIndex.identityCoset K)
   (C126ActualCompressedFamily.lawOutput U₀ V₀ ρ a hd hρ m t)
end C126ActualCompressedFiniteIndexLift
end
noncomputable section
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
  sorry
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
  sorry

end C126Expanded.Compression
end
end
