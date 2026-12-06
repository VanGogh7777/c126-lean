module

public import LeanPool.C126.C126MixedSourceMoments
public import LeanPool.C126.C126PsdPurification
public import LeanPool.C126.C126StationaryComplementaryOutput
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


/-!
C126 / 017a: actual finite-matrix residual-source covariance.

Adapted from the pinned compile-free draft. Guarded focused compile receipts
and actual axiom audit results are preserved beside this source.
The physical unitary/isometry hypotheses are stronger than the algebra needs.
Covariance below is pointwise in a SOURCE-STABILIZING unitary. It is not a
claim of full ambient-group covariance for an asymmetric consumed source.
The moments module is imported solely for its actual associated W and pullback.
-/

open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder

namespace C126ResidualSourceCovariance

variable {C A B R E I O : Type*}
variable [Fintype C] [Fintype A] [Fintype B] [Fintype R] [Fintype E]
variable [Fintype I] [Fintype O]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B] [DecidableEq R]
variable [DecidableEq E] [DecidableEq I] [DecidableEq O]

/-- Ordinary finite partial trace over the second factor. -/
def traceRight (z : Matrix (C × B) (C × B) ℂ) : Matrix C C ℂ :=
  fun c d => ∑ b, z (c, b) (d, b)

/-- Ordinary finite partial trace over the first factor. -/
def traceLeft (z : Matrix (C × B) (C × B) ℂ) : Matrix B B ℂ :=
  fun b e => ∑ c, z (c, b) (c, e)

/-- The actual physical joint output before either marginal is taken. -/
def jointOutput (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (x : Matrix C C ℂ) :
    Matrix (C × B) (C × B) ℂ :=
  V * (x ⊗ₖ η) * Vᴴ

def catalystOutput (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (x : Matrix C C ℂ) : Matrix C C ℂ :=
  traceRight (jointOutput η V x)

/-- The actual catalyst output as a complex-linear Schrödinger map. -/
def catalystOutputLinearMap (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ) : Matrix C C ℂ →ₗ[ℂ] Matrix C C ℂ where
  toFun := catalystOutput η V
  map_add' x y := by
    unfold catalystOutput jointOutput
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
    ext c d
    simp only [traceRight, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' z x := by
    unfold catalystOutput jointOutput
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
    ext c d
    simp only [traceRight, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]

/-- If B includes discarded degrees of freedom, this is the whole B marginal.
A further finite partial trace gives the physical retained target marginal. -/
def targetOutput (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (x : Matrix C C ℂ) : Matrix B B ℂ :=
  traceLeft (jointOutput η V x)

/-- Exact finite-sum characterization, paired with every system observable. -/
theorem trace_traceRight (X : Matrix C C ℂ)
    (z : Matrix (C × B) (C × B) ℂ) :
    Matrix.trace (X * traceRight z) =
      Matrix.trace ((X ⊗ₖ (1 : Matrix B B ℂ)) * z) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, traceRight,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  exact Finset.sum_comm

/-- Exact finite-sum characterization, paired with every environment observable. -/
theorem trace_traceLeft (D : Matrix B B ℂ)
    (z : Matrix (C × B) (C × B) ℂ) :
    Matrix.trace (D * traceLeft z) =
      Matrix.trace (((1 : Matrix C C ℂ) ⊗ₖ D) * z) := by
  classical
  have hentry (c : C) (b : B) :
      (∑ d, ∑ e, ((1 : Matrix C C ℂ) c d * D b e) * z (d, e) (c, b)) =
        ∑ e, D b e * z (c, e) (c, b) := by
    calc
      _ = ∑ e, ∑ d,
          ((1 : Matrix C C ℂ) c d * D b e) * z (d, e) (c, b) := Finset.sum_comm
      _ = _ := by simp [Matrix.one_apply]
  calc
    _ = ∑ b, ∑ e, ∑ c, D b e * z (c, e) (c, b) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, traceLeft,
        Finset.mul_sum]
    _ =
        ∑ b, ∑ c, ∑ e, D b e * z (c, e) (c, b) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ e, D b e * z (c, e) (c, b) := Finset.sum_comm
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
      simp_rw [hentry]

/-- Rectangular trace duality; no positivity or isometry is required. -/
theorem sandwich_trace (V : Matrix O I ℂ) (s : Matrix I I ℂ)
    (T : Matrix O O ℂ) :
    Matrix.trace (T * (V * s * Vᴴ)) =
      Matrix.trace (s * (Vᴴ * T * V)) := by
  calc
    _ = Matrix.trace (Vᴴ * (T * (V * s))) :=
      Matrix.trace_mul_cycle' T (V * s) Vᴴ
    _ = Matrix.trace ((Vᴴ * T * V) * s) := by
      simp only [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_comm _ _

/-- The tensor conjugation rule with all factors present. -/
theorem conjugate_kronecker (UC x : Matrix C C ℂ) (UA η : Matrix A A ℂ) :
    (UC ⊗ₖ UA) * (x ⊗ₖ η) * (UC ⊗ₖ UA)ᴴ =
      (UC * x * UCᴴ) ⊗ₖ (UA * η * UAᴴ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

/-- Joint output transport from the actual rectangular intertwiner. -/
theorem intertwiner_sandwich (L : Matrix O O ℂ) (V : Matrix O I ℂ)
    (K s : Matrix I I ℂ) (h : L * V = V * K) :
    L * (V * s * Vᴴ) * Lᴴ = V * (K * s * Kᴴ) * Vᴴ := by
  have hadj : Vᴴ * Lᴴ = Kᴴ * Vᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h
  calc
    _ = (L * V) * s * (Vᴴ * Lᴴ) := by simp only [Matrix.mul_assoc]
    _ = (V * K) * s * (Kᴴ * Vᴴ) := by rw [h, hadj]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Partial trace over B cancels only the B unitary. -/
theorem traceRight_unitary_transport (UC : Matrix C C ℂ) (UB : Matrix B B ℂ)
    (hUB : UBᴴ * UB = 1) (z : Matrix (C × B) (C × B) ℂ) :
    traceRight ((UC ⊗ₖ UB) * z * (UC ⊗ₖ UB)ᴴ) =
      UC * traceRight z * UCᴴ := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have hK : (UC ⊗ₖ UB)ᴴ * (X ⊗ₖ (1 : Matrix B B ℂ)) * (UC ⊗ₖ UB) =
      (UCᴴ * X * UC) ⊗ₖ (1 : Matrix B B ℂ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUB]
  calc
    _ = Matrix.trace ((X ⊗ₖ (1 : Matrix B B ℂ)) *
        ((UC ⊗ₖ UB) * z * (UC ⊗ₖ UB)ᴴ)) := trace_traceRight X _
    _ = Matrix.trace (z * ((UCᴴ * X * UC) ⊗ₖ (1 : Matrix B B ℂ))) := by
      rw [sandwich_trace, hK]
    _ = Matrix.trace (((UCᴴ * X * UC) ⊗ₖ (1 : Matrix B B ℂ)) * z) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((UCᴴ * X * UC) * traceRight z) :=
      (trace_traceRight _ z).symm
    _ = Matrix.trace (traceRight z * (UCᴴ * X * UC)) := Matrix.trace_mul_comm _ _
    _ = _ := (sandwich_trace UC (traceRight z) X).symm

/-- Partial trace over C cancels only the C unitary. -/
theorem traceLeft_unitary_transport (UC : Matrix C C ℂ) (UB : Matrix B B ℂ)
    (hUC : UCᴴ * UC = 1) (z : Matrix (C × B) (C × B) ℂ) :
    traceLeft ((UC ⊗ₖ UB) * z * (UC ⊗ₖ UB)ᴴ) =
      UB * traceLeft z * UBᴴ := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro D
  have hK : (UC ⊗ₖ UB)ᴴ * ((1 : Matrix C C ℂ) ⊗ₖ D) * (UC ⊗ₖ UB) =
      (1 : Matrix C C ℂ) ⊗ₖ (UBᴴ * D * UB) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUC]
  calc
    _ = Matrix.trace (((1 : Matrix C C ℂ) ⊗ₖ D) *
        ((UC ⊗ₖ UB) * z * (UC ⊗ₖ UB)ᴴ)) := trace_traceLeft D _
    _ = Matrix.trace (z * ((1 : Matrix C C ℂ) ⊗ₖ (UBᴴ * D * UB))) := by
      rw [sandwich_trace, hK]
    _ = Matrix.trace (((1 : Matrix C C ℂ) ⊗ₖ (UBᴴ * D * UB)) * z) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((UBᴴ * D * UB) * traceLeft z) := (trace_traceLeft _ z).symm
    _ = Matrix.trace (traceLeft z * (UBᴴ * D * UB)) := Matrix.trace_mul_comm _ _
    _ = _ := (sandwich_trace UB (traceLeft z) D).symm

/-- Source invariance is exactly the condition used here. An asymmetric eta
does not give this equality for an arbitrary ambient-group element. -/
theorem actual_joint_covariance (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (UC : Matrix C C ℂ) (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hη : UA * η * UAᴴ = η)
    (hint : (UC ⊗ₖ UB) * V = V * (UC ⊗ₖ UA)) (x : Matrix C C ℂ) :
    jointOutput η V (UC * x * UCᴴ) =
      (UC ⊗ₖ UB) * jointOutput η V x * (UC ⊗ₖ UB)ᴴ := by
  unfold jointOutput
  calc
    _ = V * ((UC ⊗ₖ UA) * (x ⊗ₖ η) * (UC ⊗ₖ UA)ᴴ) * Vᴴ := by
      rw [conjugate_kronecker, hη]
    _ = _ := (intertwiner_sandwich (UC ⊗ₖ UB) V (UC ⊗ₖ UA) (x ⊗ₖ η) hint).symm

theorem actual_catalyst_covariance (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (UC : Matrix C C ℂ) (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUB : UBᴴ * UB = 1) (hη : UA * η * UAᴴ = η)
    (hint : (UC ⊗ₖ UB) * V = V * (UC ⊗ₖ UA)) (x : Matrix C C ℂ) :
    catalystOutput η V (UC * x * UCᴴ) = UC * catalystOutput η V x * UCᴴ := by
  unfold catalystOutput
  rw [actual_joint_covariance η V UC UA UB hη hint,
    traceRight_unitary_transport UC UB hUB]

theorem actual_target_covariance (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (UC : Matrix C C ℂ) (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUC : UCᴴ * UC = 1) (hη : UA * η * UAᴴ = η)
    (hint : (UC ⊗ₖ UB) * V = V * (UC ⊗ₖ UA)) (x : Matrix C C ℂ) :
    targetOutput η V (UC * x * UCᴴ) = UB * targetOutput η V x * UBᴴ := by
  unfold targetOutput
  rw [actual_joint_covariance η V UC UA UB hη hint,
    traceLeft_unitary_transport UC UB hUC]

/-- If B = target × discarded environment, the retained physical target
inherits the same residual covariance by one more actual partial trace. -/
theorem actual_retained_target_covariance {T F : Type*}
    [Fintype T] [Fintype F] [DecidableEq T] [DecidableEq F]
    (η : Matrix A A ℂ) (V : Matrix (C × (T × F)) (C × A) ℂ)
    (UC : Matrix C C ℂ) (UA : Matrix A A ℂ)
    (UT : Matrix T T ℂ) (UF : Matrix F F ℂ)
    (hUC : UCᴴ * UC = 1) (hUF : UFᴴ * UF = 1) (hη : UA * η * UAᴴ = η)
    (hint : (UC ⊗ₖ (UT ⊗ₖ UF)) * V = V * (UC ⊗ₖ UA))
    (x : Matrix C C ℂ) :
    traceRight (targetOutput η V (UC * x * UCᴴ)) =
      UT * traceRight (targetOutput η V x) * UTᴴ := by
  rw [actual_target_covariance η V UC UA (UT ⊗ₖ UF) hUC hη hint,
    traceRight_unitary_transport UT UF hUF]

/-- Actual stationarity is the premise, never a desired target-output equality. -/
theorem rotated_actual_fixed_point (η : Matrix A A ℂ)
    (V : Matrix (C × B) (C × A) ℂ)
    (UC : Matrix C C ℂ) (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUB : UBᴴ * UB = 1) (hη : UA * η * UAᴴ = η)
    (hint : (UC ⊗ₖ UB) * V = V * (UC ⊗ₖ UA))
    (τ : Matrix C C ℂ) (hfixed : catalystOutput η V τ = τ) :
    catalystOutput η V (UC * τ * UCᴴ) = UC * τ * UCᴴ := by
  rw [actual_catalyst_covariance η V UC UA UB hUB hη hint, hfixed]

/-- A density remains a density, including rank-deficient tau. -/
theorem rotated_density (UC τ : Matrix C C ℂ) (hUC : UCᴴ * UC = 1)
    (hτ : τ.PosSemidef) (htrace : Matrix.trace τ = 1) :
    (UC * τ * UCᴴ).PosSemidef ∧ Matrix.trace (UC * τ * UCᴴ) = 1 := by
  refine ⟨hτ.mul_mul_conjTranspose_same UC, ?_⟩
  calc
    Matrix.trace (UC * τ * UCᴴ) = Matrix.trace ((UCᴴ * UC) * τ) := by
      rw [Matrix.trace_mul_cycle]
    _ = 1 := by rw [hUC, Matrix.one_mul, htrace]

/-- This pointwise predicate is the residual source stabilizer condition.
No group/Lie/normal-form machinery is introduced. -/
def sourceStabilizes {G : Type*} (UA : G → Matrix A A ℂ) (η : Matrix A A ℂ)
    (g : G) : Prop := UA g * η * (UA g)ᴴ = η

/-- Apply only at a supplied residual-source stabilizer element. -/
theorem residual_rotated_actual_fixed_point {G : Type*}
    (η : Matrix A A ℂ) (V : Matrix (C × B) (C × A) ℂ)
    (UC : G → Matrix C C ℂ) (UA : G → Matrix A A ℂ) (UB : G → Matrix B B ℂ)
    (g : G) (hg : sourceStabilizes UA η g) (hUB : (UB g)ᴴ * UB g = 1)
    (hint : (UC g ⊗ₖ UB g) * V = V * (UC g ⊗ₖ UA g))
    (τ : Matrix C C ℂ) (hfixed : catalystOutput η V τ = τ) :
    catalystOutput η V (UC g * τ * (UC g)ᴴ) = UC g * τ * (UC g)ᴴ :=
  rotated_actual_fixed_point η V (UC g) (UA g) (UB g) hUB hg hint τ hfixed

/-! Direct identification with the existing actual associated W. -/

open C126MixedSourceMoments C126PsdPurification

/-- Schrödinger/Heisenberg trace duality for the actual mixed source contraction.
The eta indices b,a preserve the source module's trace convention. -/
theorem trace_sourceExpectation (η : Matrix A A ℂ) (x : Matrix C C ℂ)
    (M : Matrix (C × A) (C × A) ℂ) :
    Matrix.trace (x * sourceExpectation η M) = Matrix.trace ((x ⊗ₖ η) * M) := by
  change (∑ c, ∑ d, x c d * ∑ b, ∑ a, η b a * M (d, a) (c, b)) =
    ∑ cb, ∑ da, (x cb.1 da.1 * η cb.2 da.2) * M da cb
  simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro c hc
  exact Finset.sum_comm

/-- The existing actual W's product-observable expectations equal those of
V(x tensor p p†)V†. This is an actual-map identity, not output equality of two
stationary inputs. It reuses the accepted pullback, not its moment proof. -/
theorem associated_actual_pairing (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (x X : Matrix C C ℂ) (D : Matrix B B ℂ) :
    Matrix.trace ((X ⊗ₖ (D ⊗ₖ (1 : Matrix R R ℂ))) *
      (associatedStinespring p V * x * (associatedStinespring p V)ᴴ)) =
    Matrix.trace ((X ⊗ₖ D) * jointOutput (purifiedDensity p) V x) := by
  rw [sandwich_trace, associatedStinespring_pullback, purifiedStinespring_pullback,
    trace_sourceExpectation]
  exact (sandwich_trace V (x ⊗ₖ purifiedDensity p) (X ⊗ₖ D)).symm

theorem associated_actual_catalyst_map (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (x : Matrix C C ℂ) :
    traceRight (associatedStinespring p V * x * (associatedStinespring p V)ᴴ) =
      catalystOutput (purifiedDensity p) V x := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  calc
    _ = Matrix.trace ((X ⊗ₖ (1 : Matrix (B × R) (B × R) ℂ)) *
        (associatedStinespring p V * x * (associatedStinespring p V)ᴴ)) :=
      trace_traceRight X _
    _ = Matrix.trace ((X ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ (1 : Matrix R R ℂ))) *
        (associatedStinespring p V * x * (associatedStinespring p V)ᴴ)) := by
      rw [Matrix.one_kronecker_one]
    _ = Matrix.trace ((X ⊗ₖ (1 : Matrix B B ℂ)) *
        jointOutput (purifiedDensity p) V x) := associated_actual_pairing p V x X 1
    _ = _ := (trace_traceRight X _).symm

/-- Existing physical targetOutput is exactly the two finite partial traces. -/
theorem associated_target_nested_traces (W : Matrix (C × (B × R)) C ℂ)
    (x : Matrix C C ℂ) :
    C126StationaryComplementaryOutput.targetOutput W x =
      traceRight (traceLeft (W * x * Wᴴ)) :=
  C126StationaryComplementaryOutput.targetOutput_eq_traceAncilla_traceSystem W x

theorem associated_actual_target_map (p : Matrix A R ℂ)
    (V : Matrix (C × B) (C × A) ℂ) (x : Matrix C C ℂ) :
    C126StationaryComplementaryOutput.targetOutput (associatedStinespring p V) x =
      targetOutput (purifiedDensity p) V x := by
  rw [associated_target_nested_traces]
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro D
  calc
    _ = Matrix.trace ((D ⊗ₖ (1 : Matrix R R ℂ)) *
        traceLeft (associatedStinespring p V * x * (associatedStinespring p V)ᴴ)) :=
      trace_traceRight D _
    _ = Matrix.trace (((1 : Matrix C C ℂ) ⊗ₖ
        (D ⊗ₖ (1 : Matrix R R ℂ))) *
        (associatedStinespring p V * x * (associatedStinespring p V)ᴴ)) :=
      trace_traceLeft _ _
    _ = Matrix.trace (((1 : Matrix C C ℂ) ⊗ₖ D) *
        jointOutput (purifiedDensity p) V x) := associated_actual_pairing p V x 1 D
    _ = _ := (trace_traceLeft D _).symm

theorem psd_actual_catalyst_map (η : Matrix A A ℂ) (hη : η.PosSemidef)
    (V : Matrix (C × B) (C × A) ℂ) (x : Matrix C C ℂ) :
    traceRight (associatedStinespring (purificationFactor η) V * x *
      (associatedStinespring (purificationFactor η) V)ᴴ) = catalystOutput η V x := by
  simpa only [purifiedDensity, purificationFactor_factorization η hη] using
    associated_actual_catalyst_map (purificationFactor η) V x

/-- Exact physical trace-duality interface for the PSD-associated W.
No duality premise, covariance premise, invertibility, normalization or isometry
premise is needed for this finite-matrix identity. -/
theorem psd_actual_catalyst_trace_duality (η : Matrix A A ℂ) (hη : η.PosSemidef)
    (V : Matrix (C × B) (C × A) ℂ) (X Z : Matrix C C ℂ) :
    Matrix.trace (catalystOutputLinearMap η V X * Z) =
      Matrix.trace (X * ((associatedStinespring (purificationFactor η) V)ᴴ *
        (Z ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) *
          associatedStinespring (purificationFactor η) V)) := by
  change Matrix.trace (catalystOutput η V X * Z) = _
  rw [Matrix.trace_mul_comm, ← psd_actual_catalyst_map η hη V X,
    trace_traceRight, sandwich_trace]

theorem psd_actual_target_map (η : Matrix A A ℂ) (hη : η.PosSemidef)
    (V : Matrix (C × B) (C × A) ℂ) (x : Matrix C C ℂ) :
    C126StationaryComplementaryOutput.targetOutput
      (associatedStinespring (purificationFactor η) V) x = targetOutput η V x := by
  simpa only [purifiedDensity, purificationFactor_factorization η hη] using
    associated_actual_target_map (purificationFactor η) V x

/-- Direct actual-PSD-W stationarity join. No invariant purification is needed. -/
theorem psd_W_rotated_actual_fixed_point (η : Matrix A A ℂ) (hηpsd : η.PosSemidef)
    (V : Matrix (C × B) (C × A) ℂ)
    (UC : Matrix C C ℂ) (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (hUB : UBᴴ * UB = 1) (hη : UA * η * UAᴴ = η)
    (hint : (UC ⊗ₖ UB) * V = V * (UC ⊗ₖ UA))
    (τ : Matrix C C ℂ)
    (hfixed : traceRight (associatedStinespring (purificationFactor η) V * τ *
      (associatedStinespring (purificationFactor η) V)ᴴ) = τ) :
    traceRight (associatedStinespring (purificationFactor η) V *
      (UC * τ * UCᴴ) * (associatedStinespring (purificationFactor η) V)ᴴ) =
        UC * τ * UCᴴ := by
  rw [psd_actual_catalyst_map η hηpsd V] at hfixed ⊢
  exact rotated_actual_fixed_point η V UC UA UB hUB hη hint τ hfixed

end C126ResidualSourceCovariance
