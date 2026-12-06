module

public import LeanPool.C126.C126CompressedPhysicalCovariance
public import LeanPool.C126.C126HaarOrbitDataDraft

@[expose] public section


/-! Continuity of the SAME physical retained Fourier-range action.  The fixed
anchor columns compress the actual continuous tensor action; finite block sums
then give an ordinary continuous unitary representation on the actual retained
Hilbert index. No continuity of the desired retained action is assumed. -/
noncomputable section
namespace C126ContinuousRetainedRep
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance C126FlaggedPhysicalTwirlCodec
open C126PhysicalTransportedCovariance C126PhysicalRetainedAction
open C126MatrixUnitCommutantCodec C126FiniteBlockCodec C126YoungProduct
open C126HaarOrbitDataDraft
open scoped Matrix
attribute [local instance] Classical.propDecidable

variable {G S T : Type} [TopologicalSpace G] [Fintype S] [Fintype T]

theorem retainedAction_continuous (US : G → Mat S) (UT : G → Mat T)
    (hS : Continuous US) (hT : Continuous UT) (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a)
    (a : C126YoungProduct.Label j.val (m-j.val)) :
    Continuous (fun g => retainedAction (US g) (UT g) m j t a) := by
  have hs : Continuous (fun g => sectorAction (US g) (UT g) m j) :=
    continuous_tensor _ _ (continuous_power US hS j.val)
      (continuous_power UT hT (m-j.val))
  have hm : Continuous (fun g => Matrix.of (sectorAction (US g) (UT g) m j)) :=
    hs.matrixOf
  change Continuous (fun g => (columns (S := S) (T := T) m j t a)ᴴ *
    Matrix.of (sectorAction (US g) (UT g) m j) * columns m j t a)
  exact (continuous_const.matrix_mul hm).matrix_mul continuous_const

theorem encodedSectorAction_continuous (US : G → Mat S) (UT : G → Mat T)
    (hS : Continuous US) (hT : Continuous UT) (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), Multiplicity a) :
    Continuous (fun g => encodedSectorAction (US g) (UT g) m j t) := by
  letI : DecidableEq (C126YoungProduct.Label j.val (m-j.val)) :=
    fun a b => Classical.propDecidable (a=b)
  unfold encodedSectorAction encRep
  apply Continuous.matrix_blockDiagonal'
  exact continuous_pi (fun a => retainedAction_continuous US UT hS hT m j t a)

theorem encodedCatalystAction_continuous (US : G → Mat S) (UT : G → Mat T)
    (hS : Continuous US) (hT : Continuous UT) (m : ℕ) (t : Anchors m) :
    Continuous (fun g => encodedCatalystAction (US g) (UT g) m t) := by
  change Continuous (fun g => Matrix.blockDiagonal'
    (fun j => encodedSectorAction (US g) (UT g) m j (t j)))
  exact (continuous_pi (fun j => encodedSectorAction_continuous US UT hS hT m j (t j))).matrix_blockDiagonal'

variable [Group G] [DecidableEq S] [DecidableEq T]

/-- The ordinary representation on the SAME actual retained index. -/
def retainedRep (U : Rep G S) (V : Rep G T) (m : ℕ) (t : Anchors m) :
    Rep G (Encoded (S := S) (T := T) m t) where
  matrix g := encodedCatalystAction (Matrix.of.symm (U.matrix g))
    (Matrix.of.symm (V.matrix g)) m t
  one := by
    rw [U.one, V.one]
    have hS : Matrix.of.symm (1 : Rect S S) =
        @rawOne S (fun a b => Classical.propDecidable (a=b)) := by
      funext x y
      by_cases h : x=y <;> simp [rawOne, Matrix.one_apply, h]
    have hT : Matrix.of.symm (1 : Rect T T) =
        @rawOne T (fun a b => Classical.propDecidable (a=b)) := by
      funext x y
      by_cases h : x=y <;> simp [rawOne, Matrix.one_apply, h]
    rw [hS, hT]
    exact encodedCatalystAction_identity (S := S) (T := T) m t
  mul g h := by
    rw [U.mul, V.mul]
    exact encodedCatalystAction_multiplication _ _ _ _ m t
  unitary g := encodedCatalystAction_unitary _ _ (U.unitary g) (V.unitary g) m t
  continuous := encodedCatalystAction_continuous _ _ U.continuous V.continuous m t

theorem retainedRep_matrix (U : Rep G S) (V : Rep G T) (m : ℕ) (t : Anchors m) (g : G) :
    (retainedRep U V m t).matrix g = encodedCatalystAction
      (Matrix.of.symm (U.matrix g)) (Matrix.of.symm (V.matrix g)) m t := rfl

end C126ContinuousRetainedRep
