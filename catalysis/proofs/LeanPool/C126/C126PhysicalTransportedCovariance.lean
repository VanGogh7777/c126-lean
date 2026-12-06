module

public import LeanPool.C126.C126CompressedActualCyclicProtocol

@[expose] public section


/-! Actual collective-action covariance of the physical compression maps.
The block action is defined from the same actual Fourier projector ranges.
Commutation with permutations/Fourier units is derived from tensor powers. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace C126PhysicalTransportedCovariance
open C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126CompressedActualCyclicProtocol C126MatrixUnitCommutantCodec C126FiniteBlockCodec
open C126YoungProduct C126PhysicalFourierUnits C126SectorPermutationRepresentation
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicPermutationSymmetry C126TypedCyclicActualCovariance
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
variable {S T : Type} [Fintype S] [Fintype T]

/-- The literal physical tensor action commutes with literal site permutations.
This holds even for arbitrary one-site matrices, hence for every physical unitary. -/
theorem collective_permutation_commutes (US : Mat S) (UT : Mat T)
    (m : ℕ) (j : Fin (m+1)) (g : SectorGroup m j) :
    Matrix.of (sectorAction US UT m j) * physicalP S T m j g =
      physicalP S T m j g * Matrix.of (sectorAction US UT m j) := by
  apply Eq.symm
  apply permutation_intertwines
  funext x y
  have h := atom_sitePermutation US UT m j g.1 g.2
    ((sectorPermutation S T m j g.1 g.2).symm x)
    ((sectorPermutation S T m j g.1 g.2).symm y)
  simpa only [Equiv.apply_symm_apply, sectorAction, relabel] using h.symm

theorem collective_fourier_commutes (US : Mat S) (UT : Mat T)
    (m : ℕ) (j : Fin (m+1))
    (a : C126YoungProduct.Label j.val (m-j.val)) (b c : Multiplicity a) :
    Matrix.of (sectorAction US UT m j) * units m j a b c =
      units m j a b c * Matrix.of (sectorAction US UT m j) := by
  unfold units physicalFourier
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (star (productRep a g b c) • ·)
    (collective_permutation_commutes US UT m j g)

/-- The retained action is an actual compression of the original collective
operator to the canonical anchor projector range; it is never a supplied action. -/
def retainedAction (US : Mat S) (UT : Mat T) (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :=
  anchorCoefficient (columns (S := S) (T := T) m j t) (Matrix.of (sectorAction US UT m j))

def encodedSectorAction (US : Mat S) (UT : Mat T) (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :=
  encRep (RetainedIndex (S := S) (T := T) m j t) (retainedAction US UT m j t)

/-- P9: same physical Fourier/synthesis coordinates put the actual collective
operator into retained-action tensor identity on each multiplicity. -/
theorem collective_coordinates (US : Mat S) (UT : Mat T)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    coordinates (units m j) t (columns m j t) (Matrix.of (sectorAction US UT m j)) =
      oldRep (RetainedIndex (S := S) (T := T) m j t) Multiplicity
        (retainedAction US UT m j t) := by
  exact coordinates_eq_oldRep _ (units_laws m j) t _
    (Canonical.rangeFrame_isometry _ (units_laws m j) t)
    (Canonical.rangeFrame_range _ (units_laws m j) t) _
    (collective_fourier_commutes US UT m j)

/-- Unitary coordinate conjugation preserves products, for rectangular bases. -/
theorem conjugate_mul {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (K : Rect B A) (hK : Kᴴ * K = 1) (X Y : Rect A A) :
    conjugateLinear K (X * Y) = conjugateLinear K X * conjugateLinear K Y := by
  change K * (X*Y) * Kᴴ = (K*X*Kᴴ)*(K*Y*Kᴴ)
  calc
    _ = K * X * (Kᴴ * K) * Y * Kᴴ := by rw [hK]; simp [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem conjugate_adjoint {A B : Type} [Fintype A] (K : Rect B A) (X : Rect A A) :
    conjugateLinear K Xᴴ = (conjugateLinear K X)ᴴ := by
  simp [conjugateLinear, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem sector_coordinates_conjugate (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (U X : Rect (Sector S T m j) (Sector S T m j)) :
    coordinates (units m j) t (columns m j t) (U*X*Uᴴ) =
      coordinates (units m j) t (columns m j t) U *
        coordinates (units m j) t (columns m j t) X *
          (coordinates (units m j) t (columns m j t) U)ᴴ := by
  let K := (sectorSynthesis (S := S) (T := T) m j t)ᴴ
  have hK : Kᴴ*K = 1 := by
    ext x y
    by_cases h : x = y <;> simpa [K, Matrix.one_apply, h] using
      congrArg (fun Z => Z x y) (sectorSynthesis_unitary (S := S) (T := T) m j t).2
  have h := congrArg (fun Z => Z) (conjugate_mul K hK (U*X) Uᴴ)
  rw [conjugate_mul K hK U X, conjugate_adjoint] at h
  simpa only [K, conjugateLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_conjTranspose, coordinates, sectorSynthesis] using h

theorem sectorEncode_covariance (US : Mat S) (UT : Mat T)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (X : Rect (Sector S T m j) (Sector S T m j)) :
    sectorEncode m j t (Matrix.of (sectorAction US UT m j) * X *
      (Matrix.of (sectorAction US UT m j))ᴴ) =
      encodedSectorAction US UT m j t * sectorEncode m j t X *
        (encodedSectorAction US UT m j t)ᴴ := by
  unfold sectorEncode
  rw [sector_coordinates_conjugate, collective_coordinates]
  exact encode_covariance _ _ _ _

theorem transport_conjugate {H K : Type} [Fintype H] [Fintype K] [DecidableEq H]
    (W : Rect H K) (hW : W*Wᴴ = 1) (U : Rect H H) (D : Rect K K) :
    W * ((Wᴴ*U*W)*D*(Wᴴ*U*W)ᴴ)*Wᴴ = U*(W*D*Wᴴ)*Uᴴ := by
  calc
    _ = (W*Wᴴ)*U*(W*D*Wᴴ)*Uᴴ*(W*Wᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [hW]; simp only [Matrix.one_mul, Matrix.mul_one]

theorem sectorDecode_covariance (US : Mat S) (UT : Mat T)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (Y : Rect (EncodedSector (S := S) (T := T) m j t)
      (EncodedSector (S := S) (T := T) m j t)) :
    sectorDecode m j t (encodedSectorAction US UT m j t * Y *
      (encodedSectorAction US UT m j t)ᴴ) =
      Matrix.of (sectorAction US UT m j) * sectorDecode m j t Y *
        (Matrix.of (sectorAction US UT m j))ᴴ := by
  have hW := (sectorSynthesis_unitary (S := S) (T := T) m j t).2
  have hU := collective_coordinates US UT m j t
  unfold sectorDecode
  rw [show encodedSectorAction US UT m j t =
    encRep (RetainedIndex (S := S) (T := T) m j t) (retainedAction US UT m j t) from rfl,
    decode_covariance, ← hU]
  exact transport_conjugate (sectorSynthesis (S := S) (T := T) m j t) hW _ _

/-- Compression of arbitrary cross-flag input after a block collective action. -/
theorem blockDiagonal_conjugate_block {J : Type} [Fintype J] [DecidableEq J] {B : J → Type}
    [∀ j, Fintype (B j)] (U : ∀ j, Rect (B j) (B j))
    (X : Rect (Sigma B) (Sigma B)) (j : J) :
    (Matrix.blockDiagonal' U * X * (Matrix.blockDiagonal' U)ᴴ).submatrix
      (Sigma.mk j) (Sigma.mk j) = U j * X.submatrix (Sigma.mk j) (Sigma.mk j) * (U j)ᴴ := by
  ext x y
  simp [Matrix.mul_apply, Fintype.sum_sigma, Matrix.blockDiagonal'_apply,
    Matrix.conjTranspose_apply, eq_comm]

theorem flagChannel_blockDiagonal {J : Type} [DecidableEq J] {B C : J → Type}
    (f : ∀ j, Rect (B j) (B j) →ₗ[ℂ] Rect (C j) (C j))
    (X : Rect (Sigma B) (Sigma B)) :
    flagChannel f X = Matrix.blockDiagonal' (fun j => f j (X.submatrix (Sigma.mk j) (Sigma.mk j))) := by
  ext ⟨j,x⟩ ⟨k,y⟩
  by_cases h : j = k
  · subst k; simp [flagChannel_apply, diagonal]; rfl
  · simp [flagChannel_apply, diagonal, Matrix.blockDiagonal'_apply, h]

theorem flagChannel_covariance {J : Type} [Fintype J] [DecidableEq J] {B C : J → Type}
    [∀ j, Fintype (B j)] [∀ j, Fintype (C j)]
    (f : ∀ j, Rect (B j) (B j) →ₗ[ℂ] Rect (C j) (C j))
    (U : ∀ j, Rect (B j) (B j)) (V : ∀ j, Rect (C j) (C j))
    (hf : ∀ j X, f j (U j * X * (U j)ᴴ) = V j * f j X * (V j)ᴴ)
    (X : Rect (Sigma B) (Sigma B)) :
    flagChannel f (Matrix.blockDiagonal' U * X * (Matrix.blockDiagonal' U)ᴴ) =
      Matrix.blockDiagonal' V * flagChannel f X * (Matrix.blockDiagonal' V)ᴴ := by
  rw [flagChannel_blockDiagonal, flagChannel_blockDiagonal]
  rw [Matrix.blockDiagonal'_conjTranspose V, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  apply congrArg Matrix.blockDiagonal'
  funext j
  rw [blockDiagonal_conjugate_block]
  exact hf j _

theorem diagonal_matrix_typed {J : Type} [DecidableEq J] {B : J → Type}
    (U : ∀ j, Mat (B j)) :
    Matrix.of (diagonal U) = Matrix.blockDiagonal' (fun j => Matrix.of (U j)) := by
  ext ⟨j,x⟩ ⟨k,y⟩
  by_cases h : j = k
  · subst k; simp [diagonal]
  · simp [diagonal, Matrix.blockDiagonal'_apply, h]

/-- Actual transported physical collective action on the entire compressed
catalyst, preserving its saved cyclic flag order. -/
def encodedCatalystAction (US : Mat S) (UT : Mat T) (m : ℕ) (t : Anchors m) :
    Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t) :=
  Matrix.blockDiagonal' (fun j => encodedSectorAction US UT m j (t j))

set_option maxHeartbeats 200000 in
theorem flaggedEncode_covariance (US : Mat S) (UT : Mat T)
    (m : ℕ) (t : Anchors m) (X : Rect (Cat S T m) (Cat S T m)) :
    flaggedEncode m t (Matrix.of (catalystAction US UT m) * X *
      (Matrix.of (catalystAction US UT m))ᴴ) =
      encodedCatalystAction US UT m t * flaggedEncode m t X *
        (encodedCatalystAction US UT m t)ᴴ := by
  have he : flaggedEncode (S := S) (T := T) m t = flaggedEncoder m t := by
    funext Z; exact (flaggedEncoder_eq m t Z).symm
  rw [he]
  unfold catalystAction
  rw [diagonal_matrix_typed]
  unfold flaggedEncoder encodedCatalystAction
  exact flagChannel_covariance (fun j => sectorEncoder (S := S) (T := T) m j (t j))
    (fun j => Matrix.of (sectorAction US UT m j))
    (fun j => encodedSectorAction US UT m j (t j))
    (by intro j Z; simpa only [sectorEncoder_eq] using sectorEncode_covariance US UT m j (t j) Z) X

set_option maxHeartbeats 200000 in
theorem flaggedDecode_covariance (US : Mat S) (UT : Mat T)
    (m : ℕ) (t : Anchors m)
    (Y : Rect (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t)) :
    flaggedDecode m t (encodedCatalystAction US UT m t * Y *
      (encodedCatalystAction US UT m t)ᴴ) =
      Matrix.of (catalystAction US UT m) * flaggedDecode m t Y *
        (Matrix.of (catalystAction US UT m))ᴴ := by
  have he : flaggedDecode (S := S) (T := T) m t = flaggedDecoder m t := by
    funext Z; exact (flaggedDecoder_eq m t Z).symm
  rw [he]
  unfold catalystAction
  rw [diagonal_matrix_typed]
  unfold flaggedDecoder encodedCatalystAction
  exact flagChannel_covariance (fun j => sectorDecoder (S := S) (T := T) m j (t j))
    (fun j => encodedSectorAction US UT m j (t j))
    (fun j => Matrix.of (sectorAction US UT m j))
    (by intro j Z; exact sectorDecode_covariance US UT m j (t j) Z) Y

end C126PhysicalTransportedCovariance
