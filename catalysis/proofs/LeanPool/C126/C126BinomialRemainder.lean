module

public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open Asymptotics Filter
namespace C126BinomialRemainder

theorem pow_isBigO_pow {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ => (n : ℝ)^a) =O[atTop] (fun n => (n : ℝ)^b) := by
  refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨1, ?_⟩)
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ n) _),
    one_mul] using pow_le_pow_right₀ hn' hab

theorem ascFactorial_isBigO (k : ℕ) :
    (fun n : ℕ => (n.ascFactorial k : ℝ)) =O[atTop] (fun n => (n : ℝ)^k) := by
  refine IsBigO.of_bound (k.factorial : ℝ) (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ n.ascFactorial k),
    abs_of_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ n) _), Nat.cast_pow, Nat.cast_mul] using
      (show (n.ascFactorial k : ℝ) ≤ (k.factorial : ℝ) * (n : ℝ)^k by
        exact_mod_cast Nat.ascFactorial_le_factorial_mul_pow n k)

/-- A finite rising factorial has a remainder one whole degree below its monic term. -/
theorem ascFactorial_remainder (k : ℕ) :
    (fun n : ℕ => (n.ascFactorial k : ℝ) - (n : ℝ)^k)
      =O[atTop] (fun n => (n : ℝ)^(k-1)) := by
  induction k with
  | zero => simpa using (isBigO_zero (fun n : ℕ => (n:ℝ)^0) atTop :
      (fun _ : ℕ => (0:ℝ)) =O[atTop] (fun n => (n:ℝ)^0))
  | succ k ih =>
    cases k with
    | zero => simpa [Nat.ascFactorial_succ] using
        (isBigO_zero (fun n : ℕ => (n:ℝ)^0) atTop :
          (fun _ : ℕ => (0:ℝ)) =O[atTop] (fun n => (n:ℝ)^0))
    | succ k =>
      have h₁ := ih.mul (isBigO_refl (fun n : ℕ => (n:ℝ)) atTop)
      have h₂ := (ascFactorial_isBigO (k+1)).const_mul_left ((k+1:ℕ):ℝ)
      have h := h₁.add (by simpa [pow_succ] using h₂)
      convert h using 1 <;> ext n <;>
        simp only [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.add_sub_cancel, Nat.succ_eq_add_one, pow_succ] <;> ring

/-- The source's shifted positive-pole coefficient has its exact leading constant. -/
theorem choose_remainder (k : ℕ) :
    (fun n : ℕ => ((n+k-1).choose k : ℝ) - (n:ℝ)^k / k.factorial)
      =O[atTop] (fun n => (n:ℝ)^(k-1)) := by
  have h := (ascFactorial_remainder k).const_mul_left (k.factorial : ℝ)⁻¹
  apply h.congr_left
  intro n
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have he : (n.ascFactorial k : ℝ) = (k.factorial : ℝ) * ((n+k-1).choose k : ℝ) := by
    exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose' n k
  rw [he]
  field_simp
  <;> ring

theorem choose_isBigO (k : ℕ) :
    (fun n : ℕ => ((n+k-1).choose k : ℝ)) =O[atTop] (fun n => (n:ℝ)^k) := by
  have h := (ascFactorial_isBigO k).const_mul_left (k.factorial : ℝ)⁻¹
  apply h.congr_left
  intro n
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have he : (n.ascFactorial k : ℝ) = (k.factorial : ℝ) * ((n+k-1).choose k : ℝ) := by
    exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose' n k
  rw [he]
  field_simp

end C126BinomialRemainder
