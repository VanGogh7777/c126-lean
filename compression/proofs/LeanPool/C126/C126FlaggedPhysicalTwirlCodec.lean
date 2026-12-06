module

public import LeanPool.C126.C126AllInputPhysicalTwirlCodec

@[expose] public section


/-!
# Actual cyclic flag pinching followed by the finite-sector codec

The global maps below extract each literal saved cyclic flag block, use the
canonical physical-sector encoder/decoder, and reassemble with the source's
saved `diagonal` function. They erase cross-flag coherences by construction.
Their composition is derived from the all-input physical-sector theorem;
no unpinched global averaging identity is asserted.
-/
noncomputable section
namespace C126FlaggedPhysicalTwirlCodec
open C126YoungProduct C126PhysicalFourierUnits C126SectorPermutationRepresentation
open C126MatrixUnitCommutantCodec C126FiniteBlockCodec C126FinitePermutationTwirl
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {S T : Type} [Fintype S] [Fintype T]

abbrev units (m : ℕ) (j : Fin (m+1)) :=
  fun alpha : C126YoungProduct.Label j.val (m-j.val) =>
    physicalFourier (S := S) (T := T) m j (productRep alpha)

theorem units_laws (m : ℕ) (j : Fin (m+1)) :
    MatrixUnits C126YoungProduct.Multiplicity (units (S := S) (T := T) m j) :=
  sector_physicalFourier_matrixUnits m j

abbrev RetainedIndex (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha) :=
  Canonical.retainedIndex (units (S := S) (T := T) m j) (units_laws (S := S) (T := T) m j) t

abbrev EncodedSector (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha) :=
  Enc (RetainedIndex (S := S) (T := T) m j t)

abbrev columns (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha) :=
  Canonical.rangeFrame (units (S := S) (T := T) m j) (units_laws (S := S) (T := T) m j) t

/-- The literal accepted encoder after the canonical physical change of basis. -/
def sectorEncode (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha)
    (X : Matrix (Sector S T m j) (Sector S T m j) ℂ) :
    Matrix (EncodedSector (S := S) (T := T) m j t)
      (EncodedSector (S := S) (T := T) m j t) ℂ :=
  encode (RetainedIndex (S := S) (T := T) m j t) Multiplicity
    (coordinates (units (S := S) (T := T) m j) t (columns (S := S) (T := T) m j t) X)

/-- The literal accepted decoder followed by reversing the same physical basis. -/
def sectorDecode (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha)
    (Y : Matrix (EncodedSector (S := S) (T := T) m j t)
      (EncodedSector (S := S) (T := T) m j t) ℂ) :
    Matrix (Sector S T m j) (Sector S T m j) ℂ :=
  synthesis (units (S := S) (T := T) m j) t (columns (S := S) (T := T) m j t) *
    decode (RetainedIndex (S := S) (T := T) m j t) Multiplicity Y *
      (synthesis (units (S := S) (T := T) m j) t (columns (S := S) (T := T) m j t))ᴴ

theorem sectorDecode_sectorEncode (m : ℕ) (j : Fin (m+1))
    (t : ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha)
    (X : Matrix (Sector S T m j) (Sector S T m j) ℂ) :
    sectorDecode m j t (sectorEncode m j t X) = sectorPermutationTwirl m j X := by
  ext x y
  exact congrArg (fun Z => Z (PUnit.unit,x) (PUnit.unit,y))
    (sectorPermutationTwirl_joint_eq_codec m j
      (fun x y : PUnit × Sector S T m j => X x.2 y.2) t)

abbrev Anchors (m : ℕ) :=
  ∀ j : Fin (m+1), ∀ alpha : C126YoungProduct.Label j.val (m-j.val), Multiplicity alpha

abbrev Encoded (m : ℕ) (t : Anchors m) :=
  (j : Fin (m+1)) × EncodedSector (S := S) (T := T) m j (t j)

/-- Pinch the source's actual cyclic flag, retaining its full diagonal blocks. -/
def flagPinch (m : ℕ) (X : Matrix (Cat S T m) (Cat S T m) ℂ) :
    Matrix (Cat S T m) (Cat S T m) ℂ :=
  diagonal (fun j => (fun x y => X ⟨j,x⟩ ⟨j,y⟩))

/-- The assembled encoder explicitly pinches the cyclic flag. -/
def flaggedEncode (m : ℕ) (t : Anchors m)
    (X : Matrix (Cat S T m) (Cat S T m) ℂ) :
    Matrix (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t) ℂ :=
  diagonal (fun j => sectorEncode m j (t j) ((fun x y => X ⟨j,x⟩ ⟨j,y⟩)))

/-- The assembled decoder restores each physical cyclic sector separately. -/
def flaggedDecode (m : ℕ) (t : Anchors m)
    (Y : Matrix (Encoded (S := S) (T := T) m t) (Encoded (S := S) (T := T) m t) ℂ) :
    Matrix (Cat S T m) (Cat S T m) ℂ :=
  diagonal (fun j => sectorDecode m j (t j) ((fun x y => Y ⟨j,x⟩ ⟨j,y⟩)))

/-- Independent finite-sector averaging after explicit cyclic-flag pinching. -/
def flaggedTwirl (m : ℕ) (X : Matrix (Cat S T m) (Cat S T m) ℂ) :
    Matrix (Cat S T m) (Cat S T m) ℂ :=
  diagonal (fun j => sectorPermutationTwirl m j ((fun x y => X ⟨j,x⟩ ⟨j,y⟩)))

/-- Source P18 / manuscript eq:flaggedtwirl on every complex operator of the
actual cyclic direct sum; no cross-flag or state premise is required. -/
theorem flaggedDecode_flaggedEncode (m : ℕ) (t : Anchors m)
    (X : Matrix (Cat S T m) (Cat S T m) ℂ) :
    flaggedDecode m t (flaggedEncode m t X) = flaggedTwirl m X := by
  unfold flaggedDecode flaggedEncode flaggedTwirl
  congr 1
  funext j
  have hb : (fun x y => diagonal (fun j => sectorEncode m j (t j)
      (fun x y => X ⟨j,x⟩ ⟨j,y⟩)) ⟨j,x⟩ ⟨j,y⟩) =
      sectorEncode m j (t j) (fun x y => X ⟨j,x⟩ ⟨j,y⟩) := by
    funext x y
    simp [diagonal]
  rw [hb]
  exact sectorDecode_sectorEncode (S := S) (T := T) m j (t j)
    (fun x y => X ⟨j,x⟩ ⟨j,y⟩)

/-- Explicit factorization through flag pinching, as opposed to a twirl of a
naive global direct-sum permutation representation. -/
theorem flaggedTwirl_flagPinch (m : ℕ)
    (X : Matrix (Cat S T m) (Cat S T m) ℂ) :
    flaggedTwirl m (flagPinch m X) = flaggedTwirl m X := by
  unfold flaggedTwirl flagPinch
  congr 1
  funext j
  have hb : (fun x y => diagonal (fun j => fun x y => X ⟨j,x⟩ ⟨j,y⟩)
      ⟨j,x⟩ ⟨j,y⟩) = (fun x y => X ⟨j,x⟩ ⟨j,y⟩) := by
    funext x y
    simp [diagonal]
  rw [hb]

/-- The same all-input global identity holds on every outside-reference matrix
coefficient, so in particular on every arbitrary finite reference extension. -/
theorem amplified_flaggedDecode_flaggedEncode {R : Type} (m : ℕ) (t : Anchors m)
    (X : Matrix (R × Cat S T m) (R × Cat S T m) ℂ) :
    amplify (flaggedDecode m t) (amplify (flaggedEncode m t) X) =
      amplify (flaggedTwirl m) X := by
  ext x y
  exact congrArg (fun Z => Z x.2 y.2)
    (flaggedDecode_flaggedEncode m t (fun h k => X (x.1,h) (y.1,k)))

end C126FlaggedPhysicalTwirlCodec
