module

public import LeanPool.C126.C126ParityMultisetCoefficient

@[expose] public section


open scoped BigOperators Classical
open Finset

namespace C126ParityMultisetCoefficient

noncomputable def sourceFPS (a b : ℕ) : PowerSeries ℤ :=
  (PowerSeries.invOneSubPow ℤ a).val *
    PowerSeries.expand 2 (by decide) (PowerSeries.invOneSubPow ℤ b).val

theorem invOneSubPow_val_eq_geometric_pow (m : ℕ) :
    (PowerSeries.invOneSubPow ℤ m).val = (PowerSeries.mk (1 : ℕ → ℤ)) ^ m := by
  rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow]
  rfl

theorem sourceFPS_add (a b c d : ℕ) :
    sourceFPS (a + c) (b + d) = sourceFPS a b * sourceFPS c d := by
  simp only [sourceFPS, PowerSeries.invOneSubPow_add, Units.val_mul, map_mul]
  ring

variable (I : Type*) [Fintype I] [DecidableEq I]

theorem colorFactor_eq_ite (P : I → Prop) (i : I) :
    colorFactor I P i =
      if P i then PowerSeries.mk (1 : ℕ → ℤ)
      else PowerSeries.expand 2 (by decide) (PowerSeries.mk (1 : ℕ → ℤ)) := by
  classical
  ext n
  by_cases hp : P i
  · simp [colorFactor, hp]
  · simp [colorFactor, hp, PowerSeries.coeff_expand]

theorem product_eq_sourceFPS (P : I → Prop) :
    (∏ i : I, colorFactor I P i) =
      sourceFPS (Nat.card {i : I // P i}) (Nat.card {i : I // ¬ P i}) := by
  classical
  simp_rw [colorFactor_eq_ite]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, sourceFPS, invOneSubPow_val_eq_geometric_pow, map_pow]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem coeff_sourceFPS_eq_card (P : I → Prop) (n : ℕ) :
    PowerSeries.coeff n
      (sourceFPS (Nat.card {i : I // P i}) (Nat.card {i : I // ¬ P i})) =
      (Nat.card (EvenMultiset I P n) : ℤ) := by
  rw [← product_eq_sourceFPS I P]
  exact coeff_product_eq_card I P n


end C126ParityMultisetCoefficient
