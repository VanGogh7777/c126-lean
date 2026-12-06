module

public import LeanPool.C126.C126TypedCyclicPhysicalRealization
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section


/-!
# Exact finite-label multiplicity codec

This module constructs genuine finite Kraus channels between the literal spaces
`Σ a, V a × M a` and `Σ a, V a`. Every multiplicity is explicitly finite;
decoder completeness and recovery additionally require each `M a` nonempty.
No nonemptiness of the label or representation spaces is needed.

The encoder discards cross-sector coherences and traces each multiplicity.
The decoder discards cross-sector coherences and prepares the maximally mixed
multiplicity in each sector. Both are complex-linear, TP on all complex inputs,
and positive under every finite reference amplification. Their covariance is
proved for arbitrary block matrices `U a`, hence in particular for the specified
ordinary unitary representations. No Schur-Weyl theorem is assumed or proved.

Recovery is claimed exactly on the literal block algebra, including arbitrary
off-diagonal outside-reference blocks. It is not claimed for general old-space
operators or coherent encoded sector superpositions.
-/
noncomputable section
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

@[simp] theorem encEmbedding_apply (a : J) (v : V a) :
    encEmbedding V a v = ⟨a,v⟩ := rfl
@[simp] theorem oldEmbedding_apply (a : J) (b : M a) (v : V a) :
    oldEmbedding V M a b v = ⟨a,(v,b)⟩ := rfl

def encI (a : J) : Rect (Enc V) (V a) := inclusion (encEmbedding V a)
def oldI (a : J) (b : M a) : Rect (Old V M) (V a) := inclusion (oldEmbedding V M a b)

@[simp] theorem encI_apply (a : J) (x : Enc V) (v : V a) :
    encI V a x v = if x = ⟨a,v⟩ then 1 else 0 := by
  classical
  by_cases h : x = ⟨a,v⟩ <;> simp [encI, inclusion, h]
@[simp] theorem oldI_apply (a : J) (b : M a) (x : Old V M) (v : V a) :
    oldI V M a b x v = if x = ⟨a,(v,b)⟩ then 1 else 0 := by
  classical
  by_cases h : x = ⟨a,(v,b)⟩ <;> simp [oldI, inclusion, h]

def encoderKraus (q : Label M) : Rect (Enc V) (Old V M) :=
  encI V q.1 * (oldI V M q.1 q.2)ᴴ

theorem encI_isometry (a : J) : (encI V a)ᴴ * encI V a = 1 :=
  inclusion_isometry (encEmbedding V a)
theorem oldI_isometry (a : J) (b : M a) : (oldI V M a b)ᴴ * oldI V M a b = 1 :=
  inclusion_isometry (oldEmbedding V M a b)

theorem old_resolution :
    (∑ a, ∑ b, oldI V M a b * (oldI V M a b)ᴴ) = (1 : Rect (Old V M) (Old V M)) := by
  classical
  ext x y
  have hsum : (∑ z : Old V M, (if x = z then (1 : ℂ) else 0) *
      star (if y = z then (1 : ℂ) else 0)) = (1 : Rect (Old V M) (Old V M)) x y := by
    simp [Matrix.one_apply, eq_comm]
  rw [Fintype.sum_sigma] at hsum
  simp only [Fintype.sum_prod_type] at hsum
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [oldI_apply]
  change (∑ a, ∑ b : M a, ∑ v : V a,
    (if x = ⟨a,(v,b)⟩ then (1 : ℂ) else 0) *
      star (if y = ⟨a,(v,b)⟩ then (1 : ℂ) else 0)) = _
  rw [show (∑ a, ∑ b : M a, ∑ v : V a,
    (if x = ⟨a,(v,b)⟩ then (1 : ℂ) else 0) *
      star (if y = ⟨a,(v,b)⟩ then (1 : ℂ) else 0)) =
    (∑ a, ∑ v : V a, ∑ b : M a,
    (if x = ⟨a,(v,b)⟩ then (1 : ℂ) else 0) *
      star (if y = ⟨a,(v,b)⟩ then (1 : ℂ) else 0)) by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm]
  exact hsum

theorem enc_resolution :
    (∑ a, encI V a * (encI V a)ᴴ) = (1 : Rect (Enc V) (Enc V)) := by
  classical
  ext x y
  have hsum : (∑ z : Enc V, (if x = z then (1 : ℂ) else 0) *
      star (if y = z then (1 : ℂ) else 0)) = (1 : Rect (Enc V) (Enc V)) x y := by
    simp [Matrix.one_apply, eq_comm]
  rw [Fintype.sum_sigma] at hsum
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    encI_apply] using hsum

theorem encoder_complete : Complete (encoderKraus V M) := by
  classical
  unfold Complete
  rw [Fintype.sum_sigma]
  simp only [encoderKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h (a : J) (b : M a) :
      oldI V M a b * (encI V a)ᴴ * (encI V a * (oldI V M a b)ᴴ) =
        oldI V M a b * (oldI V M a b)ᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (encI V a)ᴴ, encI_isometry,
      Matrix.one_mul]
  simp_rw [h]
  exact old_resolution V M

def scale (a : J) : ℂ := ((Real.sqrt (Fintype.card (M a) : ℝ))⁻¹ : ℝ)

theorem scale_weight (a : J) :
    star (scale M a) * scale M a = (Fintype.card (M a) : ℂ)⁻¹ := by
  simp only [scale, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    inv_mul_eq_iff_eq_mul₀]
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

def decoderKraus (q : Label M) : Rect (Old V M) (Enc V) :=
  scale M q.1 • (encoderKraus V M q)ᴴ

theorem decoder_weight (a : J) (b : M a) :
    (decoderKraus V M ⟨a,b⟩)ᴴ * decoderKraus V M ⟨a,b⟩ =
      (Fintype.card (M a) : ℂ)⁻¹ • (encI V a * (encI V a)ᴴ) := by
  simp only [decoderKraus, encoderKraus, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (scale M a), scale_weight]
  congr 1
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (oldI V M a b)ᴴ,
    oldI_isometry, Matrix.one_mul]

theorem decoder_complete [∀ a, Nonempty (M a)] : Complete (decoderKraus V M) := by
  classical
  unfold Complete
  rw [Fintype.sum_sigma]
  simp_rw [decoder_weight]
  have hc (a : J) : (Fintype.card (M a) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (M a) ≠ 0)
  have hs (a : J) :
      (∑ _b : M a, (Fintype.card (M a) : ℂ)⁻¹ • (encI V a * (encI V a)ᴴ)) =
      encI V a * (encI V a)ᴴ := by
    simp only [Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (hc a), one_smul]
  simp_rw [hs]
  exact enc_resolution V

def encode : Rect (Old V M) (Old V M) →ₗ[ℂ] Rect (Enc V) (Enc V) :=
  krausLinear (encoderKraus V M)
def decode : Rect (Enc V) (Enc V) →ₗ[ℂ] Rect (Old V M) (Old V M) :=
  krausLinear (decoderKraus V M)

theorem encode_trace (X : Rect (Old V M) (Old V M)) :
    Matrix.trace (encode V M X) = Matrix.trace X :=
  applyKraus_trace _ (encoder_complete V M) X

theorem decode_trace [∀ a, Nonempty (M a)] (Y : Rect (Enc V) (Enc V)) :
    Matrix.trace (decode V M Y) = Matrix.trace Y :=
  applyKraus_trace _ (decoder_complete V M) Y

theorem encode_amplified_positive {W : Type} [Fintype W]
    (X : Rect (W × Old V M) (W × Old V M)) (hX : X.PosSemidef) :
    (amplify (encode V M) X).PosSemidef :=
  amplify_applyKraus_posSemidef _ X hX

theorem decode_amplified_positive {W : Type} [Fintype W]
    (Y : Rect (W × Enc V) (W × Enc V)) (hY : Y.PosSemidef) :
    (amplify (decode V M) Y).PosSemidef :=
  amplify_applyKraus_posSemidef _ Y hY


def encRep (U : ∀ a, Rect (V a) (V a)) : Rect (Enc V) (Enc V) :=
  Matrix.blockDiagonal' U

def oldRep (U : ∀ a, Rect (V a) (V a)) : Rect (Old V M) (Old V M) :=
  Matrix.blockDiagonal' (fun a => U a ⊗ₖ (1 : Rect (M a) (M a)))

theorem encRep_left (U : ∀ a, Rect (V a) (V a)) (a : J) :
    encRep V U * encI V a = encI V a * U a := by
  classical
  conv_lhs => rw [encI, mul_inclusion]
  ext x v
  rcases x with ⟨c,w⟩
  by_cases h : c = a
  · subst c
    simp [encRep, encI_apply, Matrix.mul_apply]
  · have hn (z : V a) : (⟨c,w⟩ : Enc V) ≠ ⟨a,z⟩ := by
      intro he; exact h (congrArg Sigma.fst he)
    simp [encRep, Matrix.blockDiagonal'_apply_ne _ w v h,
      Matrix.mul_apply, hn]

theorem oldRep_left (U : ∀ a, Rect (V a) (V a)) (a : J) (b : M a) :
    oldRep V M U * oldI V M a b = oldI V M a b * U a := by
  classical
  conv_lhs => rw [oldI, mul_inclusion]
  ext x v
  rcases x with ⟨c,w,d⟩
  by_cases h : c = a
  · subst c
    by_cases hb : b = d
    · subst d
      simp [oldRep, Matrix.one_apply, Matrix.mul_apply, oldI_apply, eq_comm]
    · simp [oldRep, Matrix.kronecker_apply, Matrix.one_apply, Matrix.mul_apply,
        oldI_apply, Sigma.mk.inj_iff, Prod.mk.injEq, eq_comm, mul_ite, hb]
  · have hn (z : V a) : (⟨c,(w,d)⟩ : Old V M) ≠ ⟨a,(z,b)⟩ := by
      intro he; exact h (congrArg Sigma.fst he)
    simp [oldRep, Matrix.blockDiagonal'_apply_ne (fun a => U a ⊗ₖ (1 : Rect (M a) (M a))) (w,d) (v,b) h,
      Matrix.mul_apply, hn]

theorem encRep_adjoint (U : ∀ a, Rect (V a) (V a)) :
    (encRep V U)ᴴ = encRep V (fun a => (U a)ᴴ) := by
  simp [encRep]

theorem oldRep_adjoint (U : ∀ a, Rect (V a) (V a)) :
    (oldRep V M U)ᴴ = oldRep V M (fun a => (U a)ᴴ) := by
  simp [oldRep, Matrix.conjTranspose_kronecker]

theorem encRep_right (U : ∀ a, Rect (V a) (V a)) (a : J) :
    (encI V a)ᴴ * encRep V U = U a * (encI V a)ᴴ := by
  have h := congrArg Matrix.conjTranspose (encRep_left V (fun a => (U a)ᴴ) a)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    encRep_adjoint] using h

theorem oldRep_right (U : ∀ a, Rect (V a) (V a)) (a : J) (b : M a) :
    (oldI V M a b)ᴴ * oldRep V M U = U a * (oldI V M a b)ᴴ := by
  have h := congrArg Matrix.conjTranspose (oldRep_left V M (fun a => (U a)ᴴ) a b)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    oldRep_adjoint] using h

theorem encoder_intertwines (U : ∀ a, Rect (V a) (V a)) (q : Label M) :
    encoderKraus V M q * oldRep V M U = encRep V U * encoderKraus V M q := by
  unfold encoderKraus
  rw [Matrix.mul_assoc, oldRep_right, ← Matrix.mul_assoc, ← encRep_left,
    Matrix.mul_assoc]

theorem decoder_intertwines (U : ∀ a, Rect (V a) (V a)) (q : Label M) :
    decoderKraus V M q * encRep V U = oldRep V M U * decoderKraus V M q := by
  simp only [decoderKraus, encoderKraus, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, encRep_right, ← Matrix.mul_assoc, ← oldRep_left,
    Matrix.mul_assoc]

theorem kraus_covariance {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    (K : R → Rect B A) (U : Rect A A) (W : Rect B B)
    (h : ∀ r, K r * U = W * K r) (X : Rect A A) :
    applyKraus K (U * X * Uᴴ) = W * applyKraus K X * Wᴴ := by
  unfold applyKraus
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  have hh := congrArg Matrix.conjTranspose (h r)
  simp only [Matrix.conjTranspose_mul] at hh
  calc
    K r * (U * X * Uᴴ) * (K r)ᴴ = (K r * U) * X * ((K r * U)ᴴ) := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h r]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem encode_covariance (U : ∀ a, Rect (V a) (V a))
    (X : Rect (Old V M) (Old V M)) :
    encode V M (oldRep V M U * X * (oldRep V M U)ᴴ) =
      encRep V U * encode V M X * (encRep V U)ᴴ :=
  kraus_covariance _ _ _ (encoder_intertwines V M U) X

theorem decode_covariance (U : ∀ a, Rect (V a) (V a))
    (Y : Rect (Enc V) (Enc V)) :
    decode V M (encRep V U * Y * (encRep V U)ᴴ) =
      oldRep V M U * decode V M Y * (oldRep V M U)ᴴ :=
  kraus_covariance _ _ _ (decoder_intertwines V M U) Y


theorem encRep_sum (U : ∀ a, Rect (V a) (V a)) :
    encRep V U = ∑ a, encI V a * U a * (encI V a)ᴴ := by
  calc
    encRep V U = encRep V U * (∑ a, encI V a * (encI V a)ᴴ) := by
      rw [enc_resolution, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Matrix.mul_assoc, encRep_left]

theorem oldRep_sum (U : ∀ a, Rect (V a) (V a)) :
    oldRep V M U = ∑ a, ∑ b, oldI V M a b * U a * (oldI V M a b)ᴴ := by
  calc
    oldRep V M U = oldRep V M U *
        (∑ a, ∑ b, oldI V M a b * (oldI V M a b)ᴴ) := by
      rw [old_resolution, Matrix.mul_one]
    _ = _ := by
      simp only [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← Matrix.mul_assoc, oldRep_left]

theorem encoder_block_term (X : ∀ a, Rect (V a) (V a)) (a : J) (b : M a) :
    encoderKraus V M ⟨a,b⟩ * oldRep V M X * (encoderKraus V M ⟨a,b⟩)ᴴ =
      encI V a * X a * (encI V a)ᴴ := by
  have hs : (oldI V M a b)ᴴ * oldRep V M X * oldI V M a b = X a := by
    rw [oldRep_right, Matrix.mul_assoc, oldI_isometry, Matrix.mul_one]
  calc
    _ = encI V a * ((oldI V M a b)ᴴ * oldRep V M X * oldI V M a b) *
        (encI V a)ᴴ := by
      simp [encoderKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hs]

theorem encode_block (X : ∀ a, Rect (V a) (V a)) :
    encode V M (oldRep V M X) = encRep V (fun a => (Fintype.card (M a) : ℂ) • X a) := by
  change applyKraus (encoderKraus V M) (oldRep V M X) = _
  unfold applyKraus
  rw [Fintype.sum_sigma, encRep_sum]
  simp only [encoder_block_term, Finset.sum_const, Finset.card_univ,
    Matrix.mul_smul, Matrix.smul_mul, Nat.cast_smul_eq_nsmul]

theorem decoder_block_term (X : ∀ a, Rect (V a) (V a)) (a : J) (b : M a) :
    decoderKraus V M ⟨a,b⟩ * encRep V X * (decoderKraus V M ⟨a,b⟩)ᴴ =
      (Fintype.card (M a) : ℂ)⁻¹ • (oldI V M a b * X a * (oldI V M a b)ᴴ) := by
  have hs : (encI V a)ᴴ * encRep V X * encI V a = X a := by
    rw [encRep_right, Matrix.mul_assoc, encI_isometry, Matrix.mul_one]
  simp only [decoderKraus, encoderKraus, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [scale_weight]
  congr 1
  calc
    _ = oldI V M a b * ((encI V a)ᴴ * encRep V X * encI V a) *
        (oldI V M a b)ᴴ := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hs]

theorem decode_block (X : ∀ a, Rect (V a) (V a)) :
    decode V M (encRep V X) =
      oldRep V M (fun a => (Fintype.card (M a) : ℂ)⁻¹ • X a) := by
  change applyKraus (decoderKraus V M) (encRep V X) = _
  unfold applyKraus
  rw [Fintype.sum_sigma, oldRep_sum]
  simp only [decoder_block_term, Matrix.mul_smul, Matrix.smul_mul]

def mixedBlock (X : ∀ a, Rect (V a) (V a)) : Rect (Old V M) (Old V M) :=
  oldRep V M (fun a => (Fintype.card (M a) : ℂ)⁻¹ • X a)

theorem encode_mixedBlock [∀ a, Nonempty (M a)] (X : ∀ a, Rect (V a) (V a)) :
    encode V M (mixedBlock V M X) = encRep V X := by
  unfold mixedBlock
  rw [encode_block]
  congr 1
  funext a
  have hc : (Fintype.card (M a) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (M a) ≠ 0)
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem decode_encode_mixedBlock [∀ a, Nonempty (M a)]
    (X : ∀ a, Rect (V a) (V a)) :
    decode V M (encode V M (mixedBlock V M X)) = mixedBlock V M X := by
  rw [encode_mixedBlock, decode_block]
  rfl


theorem encode_amplified_trace {W : Type} [Fintype W]
    (X : Rect (W × Old V M) (W × Old V M)) :
    Matrix.trace (amplify (encode V M) X) = Matrix.trace X :=
  amplify_trace _ (encode_trace V M) X

theorem decode_amplified_trace [∀ a, Nonempty (M a)] {W : Type} [Fintype W]
    (Y : Rect (W × Enc V) (W × Enc V)) :
    Matrix.trace (amplify (decode V M) Y) = Matrix.trace Y :=
  amplify_trace _ (decode_trace V M) Y

/-- Literal within-sector coefficient: Xα ⊗ I_Mα / card Mα. -/
theorem mixedBlock_same (X : ∀ a, Rect (V a) (V a))
    (a : J) (v w : V a) (b d : M a) :
    mixedBlock V M X ⟨a,(v,b)⟩ ⟨a,(w,d)⟩ =
      (Fintype.card (M a) : ℂ)⁻¹ * X a v w * (if b = d then 1 else 0) := by
  classical
  simp [mixedBlock, oldRep, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]

/-- Cross-sector coefficients really vanish; no coherent block labels survive. -/
theorem mixedBlock_other (X : ∀ a, Rect (V a) (V a))
    (a c : J) (v : V a) (w : V c) (b : M a) (d : M c) (h : a ≠ c) :
    mixedBlock V M X ⟨a,(v,b)⟩ ⟨c,(w,d)⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne
    (fun a => ((Fintype.card (M a) : ℂ)⁻¹ • X a) ⊗ₖ (1 : Rect (M a) (M a)))
    (v,b) (w,d) h

/-- Every outside-reference block has the exact mixed multiplicity form.
The W off-diagonal coefficients are retained. -/
def jointMixedBlock {W : Type} (X : W → W → ∀ a, Rect (V a) (V a)) :
    Rect (W × Old V M) (W × Old V M) :=
  Matrix.of fun x y => mixedBlock V M (X x.1 y.1) x.2 y.2

theorem jointMixedBlock_block {W : Type} (X : W → W → ∀ a, Rect (V a) (V a))
    (w v : W) :
    (Matrix.of fun a b => jointMixedBlock V M X (w,a) (v,b)) = mixedBlock V M (X w v) := rfl

theorem amplified_decode_encode_jointMixedBlock [∀ a, Nonempty (M a)]
    {W : Type} (X : W → W → ∀ a, Rect (V a) (V a)) :
    amplify (decode V M) (amplify (encode V M) (jointMixedBlock V M X)) =
      jointMixedBlock V M X := by
  ext x y
  rcases x with ⟨w,a⟩
  rcases y with ⟨v,b⟩
  change decode V M (encode V M (mixedBlock V M (X w v))) a b =
    mixedBlock V M (X w v) a b
  rw [decode_encode_mixedBlock]

/-- All-complex-input action of each actual encoder Kraus matrix. -/
theorem encoder_term (X : Rect (Old V M) (Old V M)) (a : J) (b : M a) :
    encoderKraus V M ⟨a,b⟩ * X * (encoderKraus V M ⟨a,b⟩)ᴴ =
      encI V a * (X.submatrix (oldEmbedding V M a b) (oldEmbedding V M a b)) *
        (encI V a)ᴴ := by
  have hc : (oldI V M a b)ᴴ * X * oldI V M a b =
      X.submatrix (oldEmbedding V M a b) (oldEmbedding V M a b) := by
    rw [oldI, adj_inclusion_mul, mul_inclusion]
    rfl
  calc
    _ = encI V a * ((oldI V M a b)ᴴ * X * oldI V M a b) * (encI V a)ᴴ := by
      simp [encoderKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hc]

/-- Equation (1.1): discard cross-sector coefficients and sum the literal
multiplicity diagonal. No state, positivity or block-algebra premise on X. -/
theorem encode_action (X : Rect (Old V M) (Old V M)) :
    encode V M X = encRep V (fun a =>
      ∑ b : M a, X.submatrix (oldEmbedding V M a b) (oldEmbedding V M a b)) := by
  change applyKraus (encoderKraus V M) X = _
  unfold applyKraus
  rw [Fintype.sum_sigma, encRep_sum]
  simp only [encoder_term, Matrix.mul_sum, Matrix.sum_mul]

/-- All-complex-input action of each actual decoder Kraus matrix. -/
theorem decoder_term (Y : Rect (Enc V) (Enc V)) (a : J) (b : M a) :
    decoderKraus V M ⟨a,b⟩ * Y * (decoderKraus V M ⟨a,b⟩)ᴴ =
      (Fintype.card (M a) : ℂ)⁻¹ •
        (oldI V M a b * (Y.submatrix (encEmbedding V a) (encEmbedding V a)) *
          (oldI V M a b)ᴴ) := by
  have hc : (encI V a)ᴴ * Y * encI V a =
      Y.submatrix (encEmbedding V a) (encEmbedding V a) := by
    rw [encI, adj_inclusion_mul, mul_inclusion]
    rfl
  simp only [decoderKraus, encoderKraus, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [scale_weight]
  congr 1
  calc
    _ = oldI V M a b * ((encI V a)ᴴ * Y * encI V a) * (oldI V M a b)ᴴ := by
      simp [Matrix.mul_assoc]
    _ = _ := by rw [hc]

/-- Equation (1.1): dephase encoded sector labels and prepare I_Mα / card Mα.
The formula holds for every complex Y, including coherent input sector labels. -/
theorem decode_action (Y : Rect (Enc V) (Enc V)) :
    decode V M Y = oldRep V M (fun a => (Fintype.card (M a) : ℂ)⁻¹ •
      Y.submatrix (encEmbedding V a) (encEmbedding V a)) := by
  change applyKraus (decoderKraus V M) Y = _
  unfold applyKraus
  rw [Fintype.sum_sigma, oldRep_sum]
  simp only [decoder_term, Matrix.mul_smul, Matrix.smul_mul]

end C126FiniteBlockCodec
