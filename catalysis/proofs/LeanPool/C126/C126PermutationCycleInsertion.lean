module

public import LeanPool.C126.C126FixedWordCycleCount
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section


noncomputable section
namespace C126CycleContentFactorization
open C126PhysicalProjectorDimension C126FixedWordCycleCount
open Equiv
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Relabelling sites preserves literal invariant words. -/
def invariantWordsRelabel {I J A : Type} (e : I ≃ J) (p : Perm I) :
    InvariantWords A (Equiv.permCongr e p) ≃ InvariantWords A p where
  toFun w := ⟨fun i => w.val (e i), fun i => by
    simpa [Equiv.permCongr_def] using w.property (e i)⟩
  invFun w := ⟨fun j => w.val (e.symm j), fun j => by
    simpa [Equiv.permCongr_def] using w.property (e.symm j)⟩
  left_inv w := by apply Subtype.ext; funext j; simp
  right_inv w := by apply Subtype.ext; funext i; simp

theorem cycleCount_relabel {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (p : Perm I) : cycleCount (Equiv.permCongr e p) = cycleCount p := by
  apply Nat.pow_right_injective (a := 2) (by omega)
  have h := Fintype.card_congr (invariantWordsRelabel (A := Fin 2) e p)
  simpa only [invariantWords_card, Fintype.card_fin] using h

/-- A new fixed site supplies exactly one independent word symbol. -/
def invariantWordsOptionFixed {I A : Type} (p : Perm I) :
    InvariantWords A p.optionCongr ≃ A × InvariantWords A p where
  toFun w := (w.val none, ⟨fun i => w.val (some i), fun i => by
    simpa using w.property (some i)⟩)
  invFun v := ⟨fun j => j.elim v.1 v.2.val, fun j => by
    cases j with
    | none => rfl
    | some i => simpa using v.2.property i⟩
  left_inv w := by apply Subtype.ext; funext j; cases j <;> rfl
  right_inv v := by cases v; rfl

theorem cycleCount_optionFixed {I : Type} [Fintype I] (p : Perm I) :
    cycleCount p.optionCongr = cycleCount p + 1 := by
  apply Nat.pow_right_injective (a := 2) (by omega)
  have h := Fintype.card_congr (invariantWordsOptionFixed (A := Fin 2) p)
  simpa only [invariantWords_card, Fintype.card_prod, Fintype.card_fin,
    pow_succ, Nat.mul_comm] using h

/-- Inserting a fresh site immediately before `a` in its cycle does not create
a cycle: the fresh site's word value is forced to equal the value at `a`. -/
def invariantWordsOptionInsert {I A : Type} [DecidableEq I] (p : Perm I) (a : I) :
    InvariantWords A (swap none (some a) * p.optionCongr) ≃ InvariantWords A p where
  toFun w := ⟨fun i => w.val (some i), fun i => by
    have hn : w.val (some a) = w.val none := by
      simpa using w.property none
    have hi := w.property (some i)
    by_cases h : p i = a
    · simpa [Equiv.Perm.mul_apply, h, ← hn] using hi
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h] using hi⟩
  invFun v := ⟨fun j => j.elim (v.val a) v.val, fun j => by
    cases j with
    | none => simp
    | some i =>
        by_cases h : p i = a
        · simpa [Equiv.Perm.mul_apply, h] using v.property i
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h] using v.property i⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    cases j with
    | none => simpa using w.property none
    | some i => rfl
  right_inv v := rfl

theorem cycleCount_optionInsert {I : Type} [Fintype I] [DecidableEq I]
    (p : Perm I) (a : I) :
    cycleCount (swap none (some a) * p.optionCongr) = cycleCount p := by
  apply Nat.pow_right_injective (a := 2) (by omega)
  have h := Fintype.card_congr (invariantWordsOptionInsert (A := Fin 2) p a)
  simpa only [invariantWords_card, Fintype.card_fin] using h

def invariantWordsInverse {I A : Type} (p : Perm I) :
    InvariantWords A p⁻¹ ≃ InvariantWords A p where
  toFun w := ⟨w.val, fun i => by
    have h := w.property (p i)
    simpa using h.symm⟩
  invFun w := ⟨w.val, fun i => by
    have h := w.property (p⁻¹ i)
    simpa using h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cycleCount_inv {I : Type} [Fintype I] (p : Perm I) :
    cycleCount p⁻¹ = cycleCount p := by
  apply Nat.pow_right_injective (a := 2) (by omega)
  have h := Fintype.card_congr (invariantWordsInverse (A := Fin 2) p)
  simpa only [invariantWords_card, Fintype.card_fin] using h

theorem cycleCount_optionInsertRight {I : Type} [Fintype I] [DecidableEq I]
    (p : Perm I) (a : I) :
    cycleCount (p.optionCongr * swap none (some a)) = cycleCount p := by
  have hinv : (p.optionCongr * swap none (some a))⁻¹ =
      swap none (some a) * (p⁻¹).optionCongr := by
    rw [mul_inv_rev, Equiv.swap_inv]
    rfl
  rw [← cycleCount_inv (p.optionCongr * swap none (some a)), hinv,
    cycleCount_optionInsert, cycleCount_inv]

/-- Right insertion coordinates for all finite permutations. -/
def optionRightInsertion {I : Type} [DecidableEq I] :
    Option I × Perm I ≃ Perm (Option I) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)).trans
    (Equiv.Perm.decomposeOption.symm.trans (Equiv.inv _))

theorem optionRightInsertion_apply {I : Type} [DecidableEq I]
    (j : Option I) (p : Perm I) :
    optionRightInsertion (j, p) = p.optionCongr * swap none j := by
  change (swap none j * (p⁻¹).optionCongr)⁻¹ = _
  rw [mul_inv_rev, Equiv.swap_inv]
  rfl

end C126CycleContentFactorization
