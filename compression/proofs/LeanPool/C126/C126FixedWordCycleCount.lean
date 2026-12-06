module

public import LeanPool.C126.C126PhysicalProjectorDimension

@[expose] public section


/-! Fixed functions for the actual inverse-site convention, counted without an
assumed trace or character formula. -/
noncomputable section
namespace C126FixedWordCycleCount
open C126PhysicalProjectorDimension
attribute [local instance] Classical.propDecidable

/-- Inverse-precomposition fixed functions and cycle-constant functions agree. -/
def inverseFixedEquiv {I A : Type} (p : Equiv.Perm I) :
    {w : I → A // (fun i => w (p.symm i)) = w} ≃ InvariantWords A p where
  toFun w := ⟨w.val, fun i => by
    have h := congrFun w.property (p i)
    simpa only [Equiv.symm_apply_apply] using h.symm⟩
  invFun w := ⟨w.val, by
    funext i
    have h := w.property (p.symm i)
    simpa only [Equiv.apply_symm_apply] using h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {I A : Type} [Fintype I] [Fintype A] (p : Equiv.Perm I) :
    Fintype (InvariantWords A p) := by
  unfold InvariantWords
  infer_instance

/-- One free symbol on each permutation cycle, including fixed sites. -/
theorem invariantWords_card {I A : Type} [Fintype I] [Fintype A]
    (p : Equiv.Perm I) :
    Fintype.card (InvariantWords A p) = (Fintype.card A)^cycleCount p := by
  rw [Fintype.card_congr (invariantWordsEquiv p), Fintype.card_fun]
  rfl

/-- Literal fixed-function count used by the simultaneous-word Burnside route. -/
theorem inverseFixed_card {I A : Type} [Fintype I] [Fintype A]
    (p : Equiv.Perm I) :
    Fintype.card {w : I → A // (fun i => w (p.symm i)) = w} =
      (Fintype.card A)^cycleCount p := by
  rw [Fintype.card_congr (inverseFixedEquiv p), invariantWords_card]

end C126FixedWordCycleCount
