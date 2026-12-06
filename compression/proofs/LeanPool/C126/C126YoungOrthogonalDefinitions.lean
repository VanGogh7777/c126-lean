module

public import Mathlib

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# Concrete definitions for the source P3 convention

This file is supplied as UNCOMPILED definition source. There is no Lean/Lake
compiler in the delivery environment. It contains no axioms, `sorry`, or theorem
claims. The mathematical proofs of its intended declarations are supplied in
YOUNG_P3_COMPLETE_PROOF.md and the exact declaration targets are listed in
YOUNG_DECLARATION_TARGETS.md. This is not an accepted Lean extension.

Positions are zero-based `(row,column)` pairs. A tableau maps a label to its
cell. Matrices have output tableau as row and input tableau as column.
-/

noncomputable section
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

/-- `U` is the result of swapping the two labels in `T`. It is required to be
a genuine standard tableau by the types of U and T; an illegal swap has no U. -/
def SwapRel {n : ℕ} {lam : Shape n} (i : Adj n)
    (U T : Tableau lam) : Prop :=
  U.val = (adjPerm i).trans T.val

/-- Literal P3: output tableau U is the row, input tableau T the column. -/
def generator {n : ℕ} (lam : Shape n) (i : Adj n) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  fun U T =>
    (if U = T then ((gap T i : ℤ) : ℂ)⁻¹ else 0) +
    (if SwapRel i U T then (offDiagonal (gap T i) : ℂ) else 0)

/-- A total adjacent-transposition function. The out-of-range value is 1;
the bubble-sort proof shows that no such value is used in a nonempty step. -/
def adjNat (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : i + 1 < n then
    Equiv.swap ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩ ⟨i+1,h⟩
  else 1

def generatorNat {n : ℕ} (lam : Shape n) (i : ℕ) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  if h : i + 1 < n then
    generator lam ⟨⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩, h⟩
  else 1

def evalWord (n : ℕ) (w : List ℕ) : Equiv.Perm (Fin n) :=
  (w.map (adjNat n)).prod

def evalMatrixWord {n : ℕ} (lam : Shape n) (w : List ℕ) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  (w.map (generatorNat lam)).prod

def ValidWord (n : ℕ) (w : List ℕ) : Prop :=
  ∀ i ∈ w, i + 1 < n

/-- Explicit relation closure; its equivalence with equality of permutation
words is proved by the coset normal forms in the companion certificate. -/
inductive CoxeterEq (n : ℕ) : List ℕ → List ℕ → Prop
  | refl (w) : CoxeterEq n w w
  | symm {u v} : CoxeterEq n u v → CoxeterEq n v u
  | trans {u v w} : CoxeterEq n u v → CoxeterEq n v w → CoxeterEq n u w
  | context (p q) {u v} :
      CoxeterEq n u v → CoxeterEq n (p ++ u ++ q) (p ++ v ++ q)
  | involution (i) (hi : i + 1 < n) : CoxeterEq n [i,i] []
  | distant (i k) (hi : i + 1 < n) (hk : k + 1 < n)
      (hfar : i + 1 < k ∨ k + 1 < i) : CoxeterEq n [i,k] [k,i]
  | braid (i) (hi : i + 2 < n) : CoxeterEq n [i,i+1,i] [i+1,i,i+1]

/-- Right-multiply by adjacent swaps to move the entry k to position k.
The maintained invariant is that all entries greater than k already occupy
their own positions. It forces the initial position p of k to satisfy p ≤ k. -/
def bubbleSortStep {n : ℕ}
    (st : Equiv.Perm (Fin n) × List ℕ) (k : Fin n) :
    Equiv.Perm (Fin n) × List ℕ :=
  let p := (st.1.symm k).val
  let is := List.range' p (k.val - p)
  (is.foldl (fun g i => g * adjNat n i) st.1, st.2 ++ is)

/-- Bubble sorting produces `g * evalWord applied = 1`, so reverse the
recorded involutions to obtain a word evaluating to g, rather than g⁻¹. -/
def bubbleWord {n : ℕ} (g : Equiv.Perm (Fin n)) : List ℕ :=
  (((List.finRange n).reverse.foldl bubbleSortStep (g, [])).2).reverse

/-- A completely specified finite matrix for every permutation. The theorem
that this is a representation is a conclusion proved in the companion text. -/
def youngRep {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  evalMatrixWord lam (bubbleWord g)

/-- Zero-based Jucys–Murphy sum: the smallest label gives an empty sum. -/
def jucys {n : ℕ} (lam : Shape n) (k : Fin n) :
    Matrix (Tableau lam) (Tableau lam) ℂ :=
  ∑ r : Fin n, if r < k then youngRep lam (Equiv.swap r k) else 0

end C126YoungOrthogonal
