module

public import LeanPool.C126.C126PhysicalTransportedCovariance

@[expose] public section


/-! The encoded physical collective action is a genuine unitary action;
it is derived by restriction to the same actual Fourier projector ranges. -/
noncomputable section
set_option maxHeartbeats 400000
namespace C126PhysicalRetainedAction
open C126PhysicalTransportedCovariance C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126FiniteBlockCodec C126MatrixUnitCommutantCodec C126YoungProduct
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization C126TypedCyclicActualCovariance
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

/-- Invariance of the actual orthonormal range follows from projector commutation. -/
theorem restrict_intertwines {H K : Type} [Fintype H] [Fintype K] [DecidableEq K]
    (C : Rect H K) (hC : Cᴴ*C=1) (U : Rect H H)
    (hU : U*(C*Cᴴ)=(C*Cᴴ)*U) : U*C=C*(Cᴴ*U*C) := by
  calc
    U*C = U*C*(Cᴴ*C) := by rw [hC]; simp
    _ = U*(C*Cᴴ)*C := by simp only [Matrix.mul_assoc]
    _ = C*(Cᴴ*U*C) := by rw [hU]; simp only [Matrix.mul_assoc]

theorem restrict_mul {H K : Type} [Fintype H] [Fintype K] [DecidableEq K]
    (C : Rect H K) (hC : Cᴴ*C=1) (U V : Rect H H)
    (hV : V*(C*Cᴴ)=(C*Cᴴ)*V) :
    Cᴴ*(U*V)*C=(Cᴴ*U*C)*(Cᴴ*V*C) := by
  calc
    _ = Cᴴ*U*(V*C) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [restrict_intertwines C hC V hV]; simp only [Matrix.mul_assoc]

theorem restrict_unitary {H K : Type} [Fintype H] [Fintype K]
    [DecidableEq H] [DecidableEq K] (C : Rect H K) (hC : Cᴴ*C=1)
    (U : Rect H H) (hU : Uᴴ*U=1 ∧ U*Uᴴ=1)
    (hcomm : U*(C*Cᴴ)=(C*Cᴴ)*U) :
    (Cᴴ*U*C)ᴴ*(Cᴴ*U*C)=1 ∧ (Cᴴ*U*C)*(Cᴴ*U*C)ᴴ=1 := by
  have ha : Uᴴ*(C*Cᴴ)=(C*Cᴴ)*Uᴴ := by
    have h := congrArg Matrix.conjTranspose hcomm
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h.symm
  have hh : (Cᴴ*U*C)ᴴ=Cᴴ*Uᴴ*C := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  constructor
  · rw [hh, ← restrict_mul C hC Uᴴ U hcomm, hU.1, Matrix.mul_one, hC]
  · rw [hh, ← restrict_mul C hC U Uᴴ ha, hU.2, Matrix.mul_one, hC]

variable {S T : Type} [Fintype S] [Fintype T]

theorem retainedAction_multiplication (US VS : Mat S) (UT VT : Mat T)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (a : C126YoungProduct.Label j.val (m-j.val)) :
    retainedAction (rawMul US VS) (rawMul UT VT) m j t a =
      retainedAction US UT m j t a * retainedAction VS VT m j t a := by
  unfold retainedAction anchorCoefficient
  rw [sectorAction_rawMul, matrix_rawMul]
  apply restrict_mul
  · exact Canonical.rangeFrame_isometry _ (units_laws (S := S) (T := T) m j) t a
  · rw [Canonical.rangeFrame_range]
    exact collective_fourier_commutes VS VT m j a (t a) (t a)

theorem retainedAction_identity (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (a : C126YoungProduct.Label j.val (m-j.val)) :
    retainedAction (rawOne S) (rawOne T) m j t a = 1 := by
  have h : sectorAction (rawOne S) (rawOne T) m j = rawOne (Sector S T m j) := by
    unfold sectorAction atom
    rw [power_rawOne, power_rawOne]
    exact tensor_rawOne
  unfold retainedAction anchorCoefficient
  rw [h, matrix_rawOne, Matrix.mul_one]
  exact Canonical.rangeFrame_isometry _ (units_laws (S := S) (T := T) m j) t a

theorem retainedAction_unitary [DecidableEq S] [DecidableEq T]
    (US : Mat S) (UT : Mat T) (hS : UnitaryAt US) (hT : UnitaryAt UT)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (a : C126YoungProduct.Label j.val (m-j.val)) :
    (retainedAction US UT m j t a)ᴴ * retainedAction US UT m j t a = 1 ∧
      retainedAction US UT m j t a * (retainedAction US UT m j t a)ᴴ = 1 := by
  unfold retainedAction anchorCoefficient
  apply restrict_unitary
  · exact Canonical.rangeFrame_isometry _ (units_laws (S := S) (T := T) m j) t a
  · exact (actual_actions_unitary US UT hS hT m).1 j
  · rw [Canonical.rangeFrame_range]
    exact collective_fourier_commutes US UT m j a (t a) (t a)

/-- Block sums preserve the full two-sided unitary law, including empty blocks. -/
theorem blockDiagonal_unitary {J : Type} [Fintype J] [DecidableEq J]
    {B : J → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (U : ∀ j, Rect (B j) (B j))
    (hU : ∀ j, (U j)ᴴ*U j=1 ∧ U j*(U j)ᴴ=1) :
    (Matrix.blockDiagonal' U)ᴴ*Matrix.blockDiagonal' U=1 ∧
      Matrix.blockDiagonal' U*(Matrix.blockDiagonal' U)ᴴ=1 := by
  constructor
  · rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have h : (fun j => (U j)ᴴ*U j) = (fun j => (1 : Rect (B j) (B j))) := funext fun j => (hU j).1
    rw [h]
    exact Matrix.blockDiagonal'_one
  · rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have h : (fun j => U j*(U j)ᴴ) = (fun j => (1 : Rect (B j) (B j))) := funext fun j => (hU j).2
    rw [h]
    exact Matrix.blockDiagonal'_one

theorem encodedSectorAction_multiplication (US VS : Mat S) (UT VT : Mat T)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    encodedSectorAction (rawMul US VS) (rawMul UT VT) m j t =
      encodedSectorAction US UT m j t * encodedSectorAction VS VT m j t := by
  letI : DecidableEq (C126YoungProduct.Label j.val (m-j.val)) := fun a b => Classical.propDecidable (a=b)
  unfold encodedSectorAction encRep
  rw [← Matrix.blockDiagonal'_mul]
  apply congrArg Matrix.blockDiagonal'
  funext a
  exact retainedAction_multiplication US VS UT VT m j t a

theorem encodedCatalystAction_multiplication (US VS : Mat S) (UT VT : Mat T)
    (m : ℕ) (t : Anchors m) :
    encodedCatalystAction (rawMul US VS) (rawMul UT VT) m t =
      encodedCatalystAction US UT m t * encodedCatalystAction VS VT m t := by
  unfold encodedCatalystAction
  rw [← Matrix.blockDiagonal'_mul]
  apply congrArg Matrix.blockDiagonal'
  funext j
  exact encodedSectorAction_multiplication US VS UT VT m j (t j)

theorem encodedSectorAction_identity (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    encodedSectorAction (rawOne S) (rawOne T) m j t = 1 := by
  letI : DecidableEq (C126YoungProduct.Label j.val (m-j.val)) := fun a b => Classical.propDecidable (a=b)
  unfold encodedSectorAction encRep
  have h : retainedAction (rawOne S) (rawOne T) m j t = (fun a => (1 : Rect (RetainedIndex m j t a) (RetainedIndex m j t a))) :=
    funext (retainedAction_identity m j t)
  rw [h]
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases hab : a=b
  · subst b; simp [Matrix.blockDiagonal'_apply, Matrix.one_apply, Sigma.mk.inj_iff]
  · have hn : (⟨a,x⟩ : Enc (RetainedIndex (S := S) (T := T) m j t)) ≠ ⟨b,y⟩ := by
      intro he; exact hab (congrArg Sigma.fst he)
    simp [Matrix.blockDiagonal'_apply, hab, Matrix.one_apply, hn]

theorem encodedCatalystAction_identity (m : ℕ) (t : Anchors m) :
    encodedCatalystAction (rawOne S) (rawOne T) m t = 1 := by
  unfold encodedCatalystAction
  have h : (fun j => encodedSectorAction (rawOne S) (rawOne T) m j (t j)) =
      (fun j => (1 : Rect (EncodedSector (S := S) (T := T) m j (t j)) (EncodedSector (S := S) (T := T) m j (t j)))) :=
    funext (fun j => encodedSectorAction_identity m j (t j))
  rw [h]
  exact Matrix.blockDiagonal'_one

theorem encodedSectorAction_unitary [DecidableEq S] [DecidableEq T]
    (US : Mat S) (UT : Mat T) (hS : UnitaryAt US) (hT : UnitaryAt UT)
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    (encodedSectorAction US UT m j t)ᴴ*encodedSectorAction US UT m j t=1 ∧
      encodedSectorAction US UT m j t*(encodedSectorAction US UT m j t)ᴴ=1 := by
  letI : DecidableEq (C126YoungProduct.Label j.val (m-j.val)) := fun a b => Classical.propDecidable (a=b)
  have h := blockDiagonal_unitary (retainedAction US UT m j t)
    (retainedAction_unitary US UT hS hT m j t)
  constructor
  · ext x y
    by_cases he : x=y <;> simpa [encodedSectorAction, encRep, Matrix.one_apply, he] using congrArg (fun Z => Z x y) h.1
  · ext x y
    by_cases he : x=y <;> simpa [encodedSectorAction, encRep, Matrix.one_apply, he] using congrArg (fun Z => Z x y) h.2

theorem encodedCatalystAction_unitary [DecidableEq S] [DecidableEq T]
    (US : Mat S) (UT : Mat T) (hS : UnitaryAt US) (hT : UnitaryAt UT)
    (m : ℕ) (t : Anchors m) :
    (encodedCatalystAction US UT m t)ᴴ*encodedCatalystAction US UT m t=1 ∧
      encodedCatalystAction US UT m t*(encodedCatalystAction US UT m t)ᴴ=1 := by
  apply blockDiagonal_unitary
  intro j
  exact encodedSectorAction_unitary US UT hS hT m j (t j)

end C126PhysicalRetainedAction
