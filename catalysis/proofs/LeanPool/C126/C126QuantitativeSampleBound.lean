module

public import LeanPool.C126.C126OrbitComparisonRate
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Source's exact sample-size prescription and a uniform small-delta
polynomial estimate, with constants fixed before delta. -/
noncomputable section
namespace C126QuantitativeSampleBound
open C126OrbitComparisonRate

def tolerance (lam δ : ℝ) : ℝ := min (1/4) (min (lam/2) (δ/3))
def samples (K lam δ : ℝ) : ℕ := ⌊(K / tolerance lam δ)^2⌋₊ + 1

theorem samples_pos (K lam δ : ℝ) : 0 < samples K lam δ := Nat.succ_pos _
theorem sample_threshold (K lam δ : ℝ) :
 (K / tolerance lam δ)^2 < (samples K lam δ : ℝ) :=
 floor_sample_threshold K (tolerance lam δ)

theorem samples_upper (K lam δ : ℝ) :
 (samples K lam δ : ℝ) ≤ (K/tolerance lam δ)^2+1 := by
 unfold samples
 push_cast
 nlinarith [Nat.floor_le (sq_nonneg (K/tolerance lam δ))]

/-- In the small-delta regime the positivity exactifier uses eta=delta/3. -/
theorem tolerance_eq (lam δ : ℝ) (hδ : δ ≤ 3/4) (hlam : δ ≤ 3*lam/2) :
 tolerance lam δ = δ/3 := by
 unfold tolerance
 rw [min_eq_right (by linarith : δ/3 ≤ lam/2),min_eq_right (by linarith : δ/3 ≤ 1/4)]

/-- The explicit chosen sample count grows at most quadratically in inverse
correlation tolerance. The constant depends on K and not on delta. -/
theorem samples_quadratic (K lam δ : ℝ) (hδ : 0 < δ)
 (hsmall : δ ≤ min (3/4) (3*lam/2)) :
 (samples K lam δ : ℝ)*δ^2 ≤ 9*K^2+1 := by
 have hd1 : δ ≤ 1 := (le_min_iff.mp hsmall).1.trans (by norm_num)
 have ht := tolerance_eq lam δ (le_min_iff.mp hsmall).1 (le_min_iff.mp hsmall).2
 have h := mul_le_mul_of_nonneg_right (samples_upper K lam δ) (sq_nonneg δ)
 rw [ht] at h
 have he : ((K/(δ/3))^2+1)*δ^2 = 9*K^2+δ^2 := by
   field_simp
   <;> ring
 rw [he] at h
 nlinarith [sq_nonneg δ]

/-- This is the explicit O(delta^(-2p)) estimate for any actual dimension
bounded by the source binomial. It introduces no dimension assumption into
the final protocol theorem, which derives that bound on its actual type. -/
theorem binomial_polynomial_bound (K lam δ : ℝ) (hδ : 0 < δ)
 (hsmall : δ ≤ min (3/4) (3*lam/2)) (p : ℕ) :
 ((Nat.choose (samples K lam δ-1+p) p : ℕ) : ℝ) * δ^(2*p) ≤
   (9*K^2+1)^p := by
 have hn : 1 ≤ samples K lam δ := samples_pos K lam δ
 have hb := Nat.choose_add_le_add_one_pow (samples K lam δ-1) p
 have he : samples K lam δ-1+1 = samples K lam δ := by omega
 rw [he] at hb
 have hbR : ((samples K lam δ-1+p).choose p : ℝ) ≤ (samples K lam δ : ℝ)^p := by
   exact_mod_cast hb
 calc
  _ ≤ (samples K lam δ : ℝ)^p * δ^(2*p) :=
    mul_le_mul_of_nonneg_right hbR (by positivity)
  _ = ((samples K lam δ : ℝ)*δ^2)^p := by rw [mul_pow,pow_mul]
  _ ≤ (9*K^2+1)^p := pow_le_pow_left₀ (by positivity)
    (samples_quadratic K lam δ hδ hsmall) p

end C126QuantitativeSampleBound
