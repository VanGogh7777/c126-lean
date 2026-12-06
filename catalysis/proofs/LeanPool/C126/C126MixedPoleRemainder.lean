module

public import LeanPool.C126.C126BinomialRemainder
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section


noncomputable section
open Asymptotics Filter PowerSeries
namespace C126MixedPoleRemainder
open C126BinomialRemainder

def G (r : ℕ) : PowerSeries ℝ := (invOneSubPow ℝ r).val
def H (s : ℕ) : PowerSeries ℝ := rescale (-1) (G s)
def F (r s : ℕ) : PowerSeries ℝ := G r * H s
def seq (r s n : ℕ) : ℝ := coeff (n-1) (F r s)

@[simp] theorem G_zero : G 0 = 1 := rfl
@[simp] theorem H_zero : H 0 = 1 := by simp [H]
theorem G_add (r s : ℕ) : G (r+s) = G r * G s := by
  simp [G, invOneSubPow_add]
theorem H_add (r s : ℕ) : H (r+s) = H r * H s := by
  simp [H, G_add]
theorem G_lower (r : ℕ) : (1-X) * G (r+1) = G r := by
  simpa [G] using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℝ r 1
theorem H_lower (s : ℕ) : (1+X) * H (s+1) = H s := by
  have h := congrArg (rescale (-1:ℝ)) (G_lower s)
  simpa [map_mul, map_sub, rescale_neg_one_X, H] using h

/-- The elementary two-pole recursion. -/
theorem F_rec (r s : ℕ) :
    F (r+1) (s+1) = C (1/2:ℝ) * (F (r+1) s + F r (s+1)) := by
  have h : F (r+1) s + F r (s+1) = 2 * F (r+1) (s+1) := by
    unfold F
    rw [← H_lower s, ← G_lower r]
    ring
  rw [h]
  have hc : C (1/2:ℝ) * 2 = (1 : PowerSeries ℝ) := by
    rw [show (2:PowerSeries ℝ) = C (2:ℝ) from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  rw [← mul_assoc, hc, one_mul]

theorem seq_rec (r s n : ℕ) :
    seq (r+1) (s+1) n = (1/2:ℝ) * (seq (r+1) s n + seq r (s+1) n) := by
  simp [seq, F_rec, coeff_C_mul]

theorem G_coeff (r n : ℕ) (hn : 1 ≤ n) :
    coeff (n-1) (G (r+1)) = ((n+r-1).choose r : ℝ) := by
  simp only [G, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
  congr 2
  omega

theorem seq_r_zero_bound (r k : ℕ) (hr : r ≤ k+1) :
    seq r 0 =O[atTop] (fun n => (n:ℝ)^k) := by
  cases r with
  | zero =>
    apply (isBigO_zero (fun n : ℕ => (n:ℝ)^k) atTop).congr'
      (eventually_atTop.mpr ⟨2, ?_⟩) Filter.EventuallyEq.rfl
    intro n hn
    simp [seq, F, coeff_one, show n-1 ≠ 0 by omega]
  | succ r =>
    apply ((choose_isBigO r).trans (pow_isBigO_pow (by omega : r ≤ k))).congr'
      (eventually_atTop.mpr ⟨1, ?_⟩) Filter.EventuallyEq.rfl
    intro n hn
    simp [seq, F, G_coeff r n hn]

theorem seq_zero_s_bound (s k : ℕ) (hs : s ≤ k+1) :
    seq 0 s =O[atTop] (fun n => (n:ℝ)^k) := by
  have h := seq_r_zero_bound s k hs
  apply IsBigO.of_bound' (g := seq s 0) ?_ |>.trans h
  exact Filter.Eventually.of_forall (fun n => by
    simp [seq, F, H, norm_mul])

/-- Each pole contributes at most its own order minus one to coefficient growth. -/
theorem seq_bound (r s k : ℕ) (hr : r ≤ k+1) (hs : s ≤ k+1) :
    seq r s =O[atTop] (fun n => (n:ℝ)^k) := by
  revert r s
  intro r
  induction r with
  | zero => intro s hr hs; exact seq_zero_s_bound s k hs
  | succ r ihr =>
    intro s
    induction s with
    | zero => intro hr hs; exact seq_r_zero_bound (r+1) k hr
    | succ s ihs =>
      intro hr hs
      have h := (ihs hr (by omega)).add (ihr (s+1) (by omega) hs)
      exact (h.const_mul_left (1/2:ℝ)).congr_left (fun n => (seq_rec r s n).symm)

/-- The complete lower-order contribution of the negative pole and all
subleading positive-pole terms is one power smaller. -/
theorem positive_pole_remainder (r s : ℕ) (hrs : s+2 ≤ r) :
    (fun n => seq r s n - (1/2:ℝ)^s * seq r 0 n)
      =O[atTop] (fun n => (n:ℝ)^(r-2)) := by
  induction s with
  | zero => simpa using isBigO_zero (fun n : ℕ => (n:ℝ)^(r-2)) atTop
  | succ s ih =>
    have hr : 1 ≤ r := by omega
    have h₁ := ih (by omega)
    have h₂ := seq_bound (r-1) (s+1) (r-2) (by omega) (by omega)
    have h := (h₁.add h₂).const_mul_left (1/2:ℝ)
    apply h.congr_left
    intro n
    have he := seq_rec (r-1) s n
    rw [Nat.sub_add_cancel hr] at he
    rw [he, pow_succ]
    ring

/-- Exact leading constant with the source's one-lower-power remainder. -/
theorem coefficient_remainder (r s : ℕ) (hrs : s+2 ≤ r) :
    (fun n => seq r s n - (n:ℝ)^(r-1) / ((2:ℝ)^s * (r-1).factorial))
      =O[atTop] (fun n => (n:ℝ)^(r-2)) := by
  have hr : 1 ≤ r := by omega
  have h₁ := positive_pole_remainder r s hrs
  have h₂ := (choose_remainder (r-1)).const_mul_left ((1/2:ℝ)^s)
  have h₂' : (fun n => (1/2:ℝ)^s *
      (seq r 0 n - (n:ℝ)^(r-1)/(r-1).factorial))
      =O[atTop] (fun n => (n:ℝ)^(r-2)) := by
    apply h₂.congr'
      (eventually_atTop.mpr ⟨1, ?_⟩)
      (Filter.Eventually.of_forall (fun n => by congr 2 <;> omega))
    intro n hn
    simp only [seq, F, H_zero, mul_one]
    rw [show G r = G ((r-1)+1) by rw [Nat.sub_add_cancel hr], G_coeff (r-1) n hn]
  have h := h₁.add h₂'
  apply h.congr_left
  intro n
  rw [one_div, inv_pow]
  ring

end C126MixedPoleRemainder
