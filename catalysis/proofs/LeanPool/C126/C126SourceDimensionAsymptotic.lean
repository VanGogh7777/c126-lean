module

public import LeanPool.C126.C126MixedPoleRemainder
public import LeanPool.C126.C126ParitySourceSeries

@[expose] public section


noncomputable section
open Asymptotics Filter PowerSeries
namespace C126SourceDimensionAsymptotic
open C126MixedPoleRemainder C126ParityMultisetCoefficient

theorem map_invOneSubPow (r : ℕ) :
    map (Int.castRingHom ℝ) (invOneSubPow ℤ r).val = G r := by
  cases r with
  | zero => simp [G, invOneSubPow_zero]
  | succ r =>
    ext n
    simp [G, invOneSubPow_val_succ_eq_mk_add_choose]

theorem expand_G_one : expand 2 (by decide) (G 1) = G 1 * H 1 := by
  let Q : PowerSeries ℝ := 1-X^2
  let D := expand 2 (by decide) (G 1)
  have hD : Q * D = 1 := by
    have h := congrArg (expand 2 (by decide) : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (G_lower 0)
    simpa [Q, D, map_mul, map_sub, expand_X] using h
  have hGH : Q * (G 1 * H 1) = 1 := by
    calc
      _ = ((1-X)*G 1)*((1+X)*H 1) := by dsimp [Q]; ring
      _ = 1 := by rw [show G 1 = G (0+1) by rfl, G_lower, show H 1 = H (0+1) by rfl, H_lower]; simp
  change D = G 1 * H 1
  calc
    D = D * 1 := by ring
    _ = D * (Q*(G 1 * H 1)) := by rw [hGH]
    _ = (Q*D) * (G 1 * H 1) := by ring
    _ = G 1 * H 1 := by rw [hD]; ring

theorem expand_G (s : ℕ) : expand 2 (by decide) (G s) = G s * H s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [G_add s 1, map_mul, ih, expand_G_one, H_add s 1]
    ring

/-- The literal integer source series, mapped to reals, has the two source poles. -/
theorem source_mixed (a b : ℕ) :
    map (Int.castRingHom ℝ) (sourceFPS a b) = F (a+b) b := by
  simp only [sourceFPS, map_mul, map_expand, map_invOneSubPow, expand_G]
  rw [F, G_add]
  ring

theorem source_coefficient_eq (a b n : ℕ) :
    ((coeff (n-1) (sourceFPS a b) : ℤ) : ℝ) = seq (a+b) b n := by
  change (Int.castRingHom ℝ) (coeff (n-1) (sourceFPS a b)) = _
  rw [← coeff_map (Int.castRingHom ℝ), source_mixed]
  rfl

/-- Exactly the source's leading dimension constant and one-lower-power error,
including the B=0 case. No asymptotic-equivalence-only weakening is used. -/
theorem source_dimension_remainder (a b : ℕ) (ha : 2 ≤ a) :
    (fun n : ℕ => ((coeff (n-1) (sourceFPS a b) : ℤ) : ℝ) -
      (n:ℝ)^(a+b-1) / ((2:ℝ)^b * (a+b-1).factorial))
      =O[atTop] (fun n => (n:ℝ)^(a+b-2)) := by
  simpa only [source_coefficient_eq] using coefficient_remainder (a+b) b (by omega)

theorem source_dimension_uniform_bound (a b : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ‖((coeff (n-1) (sourceFPS a b) : ℤ) : ℝ) -
        (n:ℝ)^(a+b-1) / ((2:ℝ)^b * (a+b-1).factorial)‖ ≤
          C * (n:ℝ)^(a+b-2) := by
  rcases (source_dimension_remainder a b ha).exists_pos with ⟨C, hC, h⟩
  rcases eventually_atTop.mp h.bound with ⟨N₀, hN₀⟩
  refine ⟨C, hC, N₀, fun n hn => ?_⟩
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^(a+b-2))] using hN₀ n hn

end C126SourceDimensionAsymptotic
