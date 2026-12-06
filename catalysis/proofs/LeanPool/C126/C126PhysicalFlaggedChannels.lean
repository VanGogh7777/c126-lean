module

public import LeanPool.C126.C126FlaggedPhysicalTwirlCodec

@[expose] public section


/-! Physical encoder/decoder channel properties for the literal accepted maps.
No positivity or trace-preservation certificate is a premise. -/
noncomputable section
namespace C126PhysicalFlaggedChannels
open C126FlaggedPhysicalTwirlCodec C126FiniteBlockCodec C126MatrixUnitCommutantCodec
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/-- Conjugation is complex linear, with rectangular domain/codomain allowed. -/
def conjugateLinear {A B : Type} [Fintype A] (K : Rect B A) :
    Rect A A →ₗ[ℂ] Rect B B where
  toFun X := K * X * Kᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem conjugate_amplified_positive {A B W : Type}
    [Fintype A] [Fintype B] [Fintype W]
    (K : Rect B A) (X : Rect (W × A) (W × A)) (hX : X.PosSemidef) :
    (amplify (conjugateLinear K) X).PosSemidef := by
  have he : amplify (conjugateLinear K) X =
      amplifiedKraus W K * X * (amplifiedKraus W K)ᴴ := by
    ext x y
    exact (amplified_conjugate K X x.1 y.1 x.2 y.2).symm
  rw [he]
  exact hX.mul_mul_conjTranspose_same _

theorem conjugate_trace {A B : Type} [Fintype A] [Fintype B]
    (K : Rect B A) (hK : Kᴴ * K = 1) (X : Rect A A) :
    Matrix.trace (conjugateLinear K X) = Matrix.trace X := by
  change Matrix.trace (K * X * Kᴴ) = _
  rw [Matrix.trace_mul_cycle, hK, Matrix.one_mul]

variable {S T : Type} [Fintype S] [Fintype T]

abbrev sectorSynthesis (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a) :=
  synthesis (units (S := S) (T := T) m j) t (columns (S := S) (T := T) m j t)

theorem sectorSynthesis_unitary (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a) :
    (sectorSynthesis (S := S) (T := T) m j t)ᴴ * sectorSynthesis (S := S) (T := T) m j t = 1 ∧
    sectorSynthesis (S := S) (T := T) m j t * (sectorSynthesis (S := S) (T := T) m j t)ᴴ = 1 :=
by
  have h := Canonical.synthesis_unitary _ (units_laws (S := S) (T := T) m j) t
  constructor
  · ext x y
    by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using
      congrArg (fun Z => Z x y) h.1
  · ext x y
    by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using
      congrArg (fun Z => Z x y) h.2

def sectorEncoder (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a) :
    Rect (Sector S T m j) (Sector S T m j) →ₗ[ℂ]
      Rect (EncodedSector (S := S) (T := T) m j t) (EncodedSector (S := S) (T := T) m j t) :=
  (encode (RetainedIndex m j t) C126YoungProduct.Multiplicity).comp
    (conjugateLinear (sectorSynthesis (S := S) (T := T) m j t)ᴴ)

def sectorDecoder (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a) :
    Rect (EncodedSector (S := S) (T := T) m j t) (EncodedSector (S := S) (T := T) m j t) →ₗ[ℂ]
      Rect (Sector S T m j) (Sector S T m j) :=
  (conjugateLinear (sectorSynthesis (S := S) (T := T) m j t)).comp
    (decode (RetainedIndex m j t) C126YoungProduct.Multiplicity)

@[simp] theorem sectorEncoder_eq (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a)
    (X : Rect (Sector S T m j) (Sector S T m j)) :
    sectorEncoder m j t X = sectorEncode m j t X := by
  simp only [sectorEncoder, LinearMap.comp_apply, conjugateLinear, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.conjTranspose_conjTranspose, sectorEncode, coordinates, sectorSynthesis]

@[simp] theorem sectorDecoder_eq (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a)
    (X : Rect (EncodedSector (S := S) (T := T) m j t) (EncodedSector (S := S) (T := T) m j t)) :
    sectorDecoder m j t X = sectorDecode m j t X := rfl

theorem sectorEncode_trace (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a)
    (X : Rect (Sector S T m j) (Sector S T m j)) :
    Matrix.trace (sectorEncode m j t X) = Matrix.trace X := by
  unfold sectorEncode
  rw [encode_trace]
  simpa only [conjugateLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose, coordinates, sectorSynthesis] using conjugate_trace (sectorSynthesis (S := S) (T := T) m j t)ᴴ
    (by
      ext x y
      by_cases hxy : x = y <;> simpa [Matrix.conjTranspose_conjTranspose, Matrix.one_apply, hxy] using
        congrArg (fun Z => Z x y) (sectorSynthesis_unitary (S := S) (T := T) m j t).2) X

theorem sectorDecode_trace (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a)
    (X : Rect (EncodedSector (S := S) (T := T) m j t) (EncodedSector (S := S) (T := T) m j t)) :
    Matrix.trace (sectorDecode m j t X) = Matrix.trace X := by
  haveI : ∀ a : C126YoungProduct.Label j.val (m-j.val), Nonempty (C126YoungProduct.Multiplicity a) := fun a => ⟨t a⟩
  change Matrix.trace (conjugateLinear (sectorSynthesis (S := S) (T := T) m j t)
    (decode (RetainedIndex m j t) C126YoungProduct.Multiplicity X)) = _
  rw [conjugate_trace _ (by
    ext x y
    by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using
      congrArg (fun Z => Z x y) (sectorSynthesis_unitary (S := S) (T := T) m j t).1), decode_trace]

theorem amplify_comp {A B C W : Type} (f : Rect A A → Rect B B)
    (g : Rect B B → Rect C C) (X : Rect (W × A) (W × A)) :
    amplify (g ∘ f) X = amplify g (amplify f X) := rfl

theorem sectorEncode_amplified_positive {W : Type} [Fintype W]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a)
    (X : Rect (W × Sector S T m j) (W × Sector S T m j)) (hX : X.PosSemidef) :
    (amplify (sectorEncode m j t) X).PosSemidef := by
  have he : (sectorEncode (S := S) (T := T) m j t) =
      (encode (RetainedIndex m j t) C126YoungProduct.Multiplicity) ∘
        conjugateLinear (sectorSynthesis (S := S) (T := T) m j t)ᴴ := by
    funext Z; exact (sectorEncoder_eq m j t Z).symm
  rw [he, amplify_comp]
  exact encode_amplified_positive _ _ _ (conjugate_amplified_positive _ X hX)

theorem sectorDecode_amplified_positive {W : Type} [Fintype W]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a)
    (X : Rect (W × EncodedSector (S := S) (T := T) m j t)
      (W × EncodedSector (S := S) (T := T) m j t)) (hX : X.PosSemidef) :
    (amplify (sectorDecode m j t) X).PosSemidef := by
  change (amplify ((conjugateLinear (sectorSynthesis (S := S) (T := T) m j t)) ∘
    (decode (RetainedIndex m j t) C126YoungProduct.Multiplicity)) X).PosSemidef
  rw [amplify_comp]
  exact conjugate_amplified_positive _ _ (decode_amplified_positive _ _ X hX)

/-- Assemble different physical sector channels after extracting their literal
flag diagonal blocks. The outside reference is never pinched. -/
def flagChannel {J : Type} {B C : J → Type}
    (f : ∀ j, Rect (B j) (B j) →ₗ[ℂ] Rect (C j) (C j)) :
    Rect (Sigma B) (Sigma B) →ₗ[ℂ] Rect (Sigma C) (Sigma C) where
  toFun X := Matrix.of (diagonal (fun j => f j (fun x y => X ⟨j,x⟩ ⟨j,y⟩)))
  map_add' X Y := by
    ext ⟨j,x⟩ ⟨k,y⟩
    change (diagonal (fun j => f j (fun x y => (X+Y) ⟨j,x⟩ ⟨j,y⟩))) ⟨j,x⟩ ⟨k,y⟩ =
      (diagonal (fun j => f j (fun x y => X ⟨j,x⟩ ⟨j,y⟩))) ⟨j,x⟩ ⟨k,y⟩ +
      (diagonal (fun j => f j (fun x y => Y ⟨j,x⟩ ⟨j,y⟩))) ⟨j,x⟩ ⟨k,y⟩
    by_cases h : j = k
    · subst k
      simp only [diagonal, dite_true]
      exact congrArg (fun Z => Z x y) (map_add (f j)
        (fun x y => X ⟨j,x⟩ ⟨j,y⟩) (fun x y => Y ⟨j,x⟩ ⟨j,y⟩))
    · simp [diagonal, h]
  map_smul' c X := by
    ext ⟨j,x⟩ ⟨k,y⟩
    change (diagonal (fun j => f j (fun x y => (c • X) ⟨j,x⟩ ⟨j,y⟩))) ⟨j,x⟩ ⟨k,y⟩ =
      c * (diagonal (fun j => f j (fun x y => X ⟨j,x⟩ ⟨j,y⟩))) ⟨j,x⟩ ⟨k,y⟩
    by_cases h : j = k
    · subst k
      simp only [diagonal, dite_true]
      exact congrArg (fun Z => Z x y) (map_smul (f j) c (fun x y => X ⟨j,x⟩ ⟨j,y⟩))
    · simp [diagonal, h]

@[simp] theorem flagChannel_apply {J : Type} {B C : J → Type}
    (f : ∀ j, Rect (B j) (B j) →ₗ[ℂ] Rect (C j) (C j))
    (X : Rect (Sigma B) (Sigma B)) :
    flagChannel f X = Matrix.of (diagonal (fun j => f j (fun x y => X ⟨j,x⟩ ⟨j,y⟩))) := rfl

theorem flagChannel_trace {J : Type} [Fintype J] {B C : J → Type}
    [∀ j, Fintype (B j)] [∀ j, Fintype (C j)]
    (f : ∀ j, Rect (B j) (B j) →ₗ[ℂ] Rect (C j) (C j))
    (hf : ∀ j X, Matrix.trace (f j X) = Matrix.trace X)
    (X : Rect (Sigma B) (Sigma B)) :
    Matrix.trace (flagChannel f X) = Matrix.trace X := by
  simp only [flagChannel_apply, Matrix.trace, Matrix.diag, Fintype.sum_sigma, Matrix.of_apply,
    diagonal, dite_true]
  apply Finset.sum_congr rfl
  intro j _
  exact hf j (fun x y => X ⟨j,x⟩ ⟨j,y⟩)

theorem amplify_flagChannel {J W : Type} {B C : J → Type}
    (f : ∀ j, Rect (B j) (B j) →ₗ[ℂ] Rect (C j) (C j))
    (X : Rect (W × Sigma B) (W × Sigma B)) :
    amplify (flagChannel f) X =
      Matrix.of (jointDiagonal (fun j => amplify (f j) (Matrix.of (compress (Matrix.of.symm X) j)))) := by
  ext ⟨w,j,x⟩ ⟨v,k,y⟩
  by_cases h : j = k
  · subst k; simp [amplify, flagChannel_apply, diagonal, jointDiagonal, compress]; rfl
  · simp [amplify, flagChannel_apply, diagonal, jointDiagonal, h]

theorem flagChannel_amplified_positive {J W : Type} [Fintype J] [Fintype W]
    {B C : J → Type} [∀ j, Fintype (B j)] [∀ j, Fintype (C j)]
    (f : ∀ j, Rect (B j) (B j) →ₗ[ℂ] Rect (C j) (C j))
    (hf : ∀ j (Z : Rect (W × B j) (W × B j)), Z.PosSemidef →
      (amplify (f j) Z).PosSemidef)
    (X : Rect (W × Sigma B) (W × Sigma B)) (hX : X.PosSemidef) :
    (amplify (flagChannel f) X).PosSemidef := by
  rw [amplify_flagChannel, jointDiagonal_eq_sum_place]
  apply Matrix.posSemidef_sum
  intro j _
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply hf
  exact hX.submatrix (sectorEmbedding (A := W) (B := B) j)

/-- Complex-linear realization of the actual globally flagged encoder. -/
def flaggedEncoder (m : ℕ) (t : Anchors m) :
    Rect (Cat S T m) (Cat S T m) →ₗ[ℂ]
      Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t) :=
  flagChannel (fun j => sectorEncoder m j (t j))

/-- Complex-linear realization of the actual globally flagged decoder. -/
def flaggedDecoder (m : ℕ) (t : Anchors m) :
    Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t) →ₗ[ℂ]
      Rect (Cat S T m) (Cat S T m) :=
  flagChannel (fun j => sectorDecoder m j (t j))

@[simp] theorem flaggedEncoder_eq (m : ℕ) (t : Anchors m)
    (X : Rect (Cat S T m) (Cat S T m)) :
    flaggedEncoder m t X = flaggedEncode m t X := by
  unfold flaggedEncoder flagChannel flaggedEncode sectorEncoder sectorEncode
  simp only [LinearMap.comp_apply, conjugateLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_conjTranspose]
  rfl

@[simp] theorem flaggedDecoder_eq (m : ℕ) (t : Anchors m)
    (X : Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t)) :
    flaggedDecoder m t X = flaggedDecode m t X := rfl

theorem flaggedEncode_trace (m : ℕ) (t : Anchors m)
    (X : Rect (Cat S T m) (Cat S T m)) :
    Matrix.trace (flaggedEncode m t X) = Matrix.trace X := by
  rw [← flaggedEncoder_eq]
  apply flagChannel_trace
  intro j X
  rw [sectorEncoder_eq, sectorEncode_trace]

theorem flaggedDecode_trace (m : ℕ) (t : Anchors m)
    (X : Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t)) :
    Matrix.trace (flaggedDecode m t X) = Matrix.trace X := by
  rw [← flaggedDecoder_eq]
  apply flagChannel_trace
  intro j X
  rw [sectorDecoder_eq, sectorDecode_trace]

theorem flaggedEncode_amplified_positive {W : Type} [Fintype W]
    (m : ℕ) (t : Anchors m) (X : Rect (W × Cat S T m) (W × Cat S T m))
    (hX : X.PosSemidef) : (amplify (flaggedEncode m t) X).PosSemidef := by
  have he : flaggedEncode (S := S) (T := T) m t = flaggedEncoder m t := by
    funext Z; exact (flaggedEncoder_eq m t Z).symm
  rw [he]
  apply flagChannel_amplified_positive _ _ X hX
  intro j Z hZ
  have he' : (sectorEncoder (S := S) (T := T) m j (t j) : _ → _) = sectorEncode m j (t j) := by
    funext Z; exact sectorEncoder_eq m j (t j) Z
  rw [he']
  exact sectorEncode_amplified_positive m j (t j) Z hZ

theorem flaggedDecode_amplified_positive {W : Type} [Fintype W]
    (m : ℕ) (t : Anchors m)
    (X : Rect (W × Encoded (S := S) (T := T) m t) (W × Encoded (S := S) (T := T) m t))
    (hX : X.PosSemidef) : (amplify (flaggedDecode m t) X).PosSemidef := by
  change (amplify (flaggedDecoder m t) X).PosSemidef
  apply flagChannel_amplified_positive _ _ X hX
  intro j Z hZ
  exact sectorDecode_amplified_positive m j (t j) Z hZ

theorem flaggedEncode_amplified_trace {W : Type} [Fintype W]
    (m : ℕ) (t : Anchors m) (X : Rect (W × Cat S T m) (W × Cat S T m)) :
    Matrix.trace (amplify (flaggedEncode m t) X) = Matrix.trace X :=
  amplify_trace _ (flaggedEncode_trace m t) X

theorem flaggedDecode_amplified_trace {W : Type} [Fintype W]
    (m : ℕ) (t : Anchors m)
    (X : Rect (W × Encoded (S := S) (T := T) m t) (W × Encoded (S := S) (T := T) m t)) :
    Matrix.trace (amplify (flaggedDecode m t) X) = Matrix.trace X :=
  amplify_trace _ (flaggedDecode_trace m t) X

end C126PhysicalFlaggedChannels
