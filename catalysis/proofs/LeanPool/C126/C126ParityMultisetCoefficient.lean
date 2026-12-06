module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section


open scoped BigOperators Classical
open Finset

namespace C126ParityMultisetCoefficient

variable (I : Type*) [Fintype I] [DecidableEq I]

abbrev EvenMultiset (P : I → Prop) (n : ℕ) :=
  {t : Sym I n // ∀ i : I, ¬ P i → 2 ∣ Multiset.count i t.val}

noncomputable def antidiagSymEquiv (n : ℕ) :
    (Finset.univ.finsuppAntidiag n : Finset (I →₀ ℕ)) ≃ Sym I n :=
  (Equiv.subtypeEquivRight (fun f => by
    simp only [Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true]
    rfl)).trans
    (Sym.equivNatSum I n).symm

@[simp] theorem antidiagSymEquiv_count (n : ℕ)
    (f : (Finset.univ.finsuppAntidiag n : Finset (I →₀ ℕ))) (i : I) :
    Multiset.count i (antidiagSymEquiv I n f).val = f.val i := by
  change Multiset.count i ((Sym.equivNatSum I n).symm _ : Multiset I) = _
  simp

noncomputable def allowedAntidiagEquiv (P : I → Prop) (n : ℕ) :
    ((Finset.univ.finsuppAntidiag n : Finset (I →₀ ℕ)).filter
      (fun f => ∀ i : I, ¬ P i → 2 ∣ f i)) ≃ EvenMultiset I P n := by
  classical
  let e := antidiagSymEquiv I n
  refine {
    toFun := fun f => ⟨e ⟨f.val, (Finset.mem_filter.mp f.prop).1⟩, ?_⟩
    invFun := fun t => ⟨(e.symm t.val).val, Finset.mem_filter.mpr ⟨(e.symm t.val).prop, ?_⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i hi
    change 2 ∣ Multiset.count i
      (antidiagSymEquiv I n ⟨f.val, (Finset.mem_filter.mp f.prop).1⟩).val
    rw [antidiagSymEquiv_count]
    exact (Finset.mem_filter.mp f.prop).2 i hi
  · intro i hi
    have h := t.prop i hi
    have hc := antidiagSymEquiv_count I n (e.symm t.val) i
    rw [show antidiagSymEquiv I n (e.symm t.val) = t.val from e.apply_symm_apply _] at hc
    exact hc ▸ h
  · intro f
    apply Subtype.ext
    change (e.symm (e ⟨f.val, (Finset.mem_filter.mp f.prop).1⟩)).val = f.val
    exact congrArg (fun z : (Finset.univ.finsuppAntidiag n : Finset (I →₀ ℕ)) => z.val)
      (e.symm_apply_apply ⟨f.val, (Finset.mem_filter.mp f.prop).1⟩)
  · intro t
    apply Subtype.ext
    change e (e.symm t.val) = t.val
    exact e.apply_symm_apply t.val

/-- The one-color generating factor: unrestricted on `P`, and even multiplicity otherwise. -/
noncomputable def colorFactor (P : I → Prop) (i : I) : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk (fun n => if ¬ P i → 2 ∣ n then 1 else 0)

/-- Exact coefficient counting; no dimension estimate is supplied as a premise. -/
theorem coeff_product_eq_card (P : I → Prop) (n : ℕ) :
    PowerSeries.coeff n (∏ i : I, colorFactor I P i) =
      (Nat.card (EvenMultiset I P n) : ℤ) := by
  classical
  rw [PowerSeries.coeff_prod]
  simp only [colorFactor, PowerSeries.coeff_mk, Finset.prod_boole,
    Finset.mem_univ, forall_const]
  rw [Finset.sum_boole]
  have h := Nat.card_congr (allowedAntidiagEquiv I P n)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact congrArg Nat.cast h


end C126ParityMultisetCoefficient
