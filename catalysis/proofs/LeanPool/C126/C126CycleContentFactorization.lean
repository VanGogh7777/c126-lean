module

public import LeanPool.C126.C126PermutationCycleInsertion
public import LeanPool.C126.C126PhysicalTensorDimension
public import LeanPool.C126.C126JucysDiagonal

@[expose] public section


noncomputable section
namespace C126CycleContentFactorization
open C126PhysicalProjectorDimension C126YoungOrthogonal
open Equiv
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Extend a permutation by fixing the last label. -/
def liftLast {n : ℕ} (p : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Equiv.permCongr finSuccEquivLast.symm p.optionCongr

theorem liftLast_mul {n : ℕ} (p q : Perm (Fin n)) :
    liftLast (p*q) = liftLast p * liftLast q := by
  rw [liftLast, liftLast, liftLast, ← Equiv.permCongr_mul]
  congr 1
  apply Equiv.ext
  intro i
  cases i <;> rfl

theorem liftLast_one (n : ℕ) : liftLast (1 : Perm (Fin n)) = 1 := by
  apply Equiv.ext
  intro i
  simp [liftLast, Equiv.permCongr_apply]

theorem permCongr_swap {I J : Type} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (a b : I) :
    Equiv.permCongr e (swap a b) = swap (e a) (e b) := by
  apply Equiv.ext
  intro j
  simp [Equiv.permCongr_apply, Equiv.swap_apply_def, ← e.symm_apply_eq]
  split_ifs <;> simp_all

theorem liftLast_swap {n : ℕ} (a b : Fin n) :
    liftLast (swap a b) = swap a.castSucc b.castSucc := by
  rw [liftLast, Equiv.optionCongr_swap, permCongr_swap]
  simp

/-- Coordinates insert the final label on the right of the lifted permutation. -/
def lastRightInsertion (n : ℕ) :
    Option (Fin n) × Perm (Fin n) ≃ Perm (Fin (n+1)) :=
  optionRightInsertion.trans (Equiv.permCongr finSuccEquivLast.symm)

theorem lastRightInsertion_apply {n : ℕ} (a : Option (Fin n)) (p : Perm (Fin n)) :
    lastRightInsertion n (a,p) =
      liftLast p * swap (Fin.last n) (finSuccEquivLast.symm a) := by
  simp only [lastRightInsertion, Equiv.trans_apply, optionRightInsertion_apply,
    Equiv.permCongr_mul, permCongr_swap, finSuccEquivLast_symm_none, liftLast]

theorem cycleCount_lastRightInsertion_none {n : ℕ} (p : Perm (Fin n)) :
    cycleCount (lastRightInsertion n (none,p)) = cycleCount p + 1 := by
  simp only [lastRightInsertion, Equiv.trans_apply, optionRightInsertion_apply]
  rw [cycleCount_relabel]
  simpa only [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one] using cycleCount_optionFixed p

theorem cycleCount_lastRightInsertion_some {n : ℕ} (a : Fin n) (p : Perm (Fin n)) :
    cycleCount (lastRightInsertion n (some a,p)) = cycleCount p := by
  simp only [lastRightInsertion, Equiv.trans_apply, optionRightInsertion_apply]
  rw [cycleCount_relabel, cycleCount_optionInsertRight]

def cycleSum {n : ℕ} {B : Type} [Fintype B]
    (rho : Perm (Fin n) → Matrix B B ℂ) (d : ℂ) : Matrix B B ℂ :=
  ∑ p : Perm (Fin n), d ^ cycleCount p • rho p

def jucysSum {n : ℕ} {B : Type} [Fintype B]
    (rho : Perm (Fin n) → Matrix B B ℂ) (i : Fin n) : Matrix B B ℂ :=
  ∑ r : Fin n, if r < i then rho (swap r i) else 0

theorem cycleSum_succ {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (rho : Perm (Fin (n+1)) → Matrix B B ℂ)
    (hmul : ∀ p q, rho (p*q) = rho p * rho q) (_hone : rho 1 = 1) (d : ℂ) :
    cycleSum rho d = cycleSum (fun p => rho (liftLast p)) d *
      (d • 1 + ∑ a : Fin n, rho (swap a.castSucc (Fin.last n))) := by
  unfold cycleSum
  rw [← (lastRightInsertion n).sum_comp
    (fun p => d ^ cycleCount p • rho p), Fintype.sum_prod_type]
  rw [Fintype.sum_option]
  simp only [cycleCount_lastRightInsertion_none, cycleCount_lastRightInsertion_some]
  simp only [lastRightInsertion_apply, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some,
    Equiv.swap_self, ← Equiv.Perm.one_def, mul_one, Equiv.swap_comm (Fin.last n), hmul]
  simp only [Matrix.mul_add, Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, pow_succ, mul_smul]
  rw [Finset.sum_comm, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [smul_smul, smul_smul, mul_comm]

theorem jucysSum_liftLast {n : ℕ} {B : Type} [Fintype B]
    (rho : Perm (Fin (n+1)) → Matrix B B ℂ) (i : Fin n) :
    jucysSum (fun p => rho (liftLast p)) i = jucysSum rho i.castSucc := by
  rw [jucysSum, jucysSum, Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, liftLast_swap]
  have hlast : ¬ Fin.last n < i.castSucc := by
    exact not_lt_of_ge (Fin.le_last _)
  simp [hlast]

theorem jucysSum_last {n : ℕ} {B : Type} [Fintype B]
    (rho : Perm (Fin (n+1)) → Matrix B B ℂ) :
    jucysSum rho (Fin.last n) = ∑ a : Fin n, rho (swap a.castSucc (Fin.last n)) := by
  rw [jucysSum, Fin.sum_univ_castSucc]
  simp

theorem cycleCount_finZero (p : Perm (Fin 0)) : cycleCount p = 0 := by
  unfold cycleCount
  exact Fintype.card_eq_zero

/-- The cycle-weighted group-algebra element factors into the ordered literal
Jucys sums in every finite-dimensional matrix representation. -/
theorem representation_cycle_factorization (n : ℕ) {B : Type} [Fintype B] [DecidableEq B]
    (rho : Perm (Fin n) → Matrix B B ℂ)
    (hmul : ∀ p q, rho (p*q) = rho p * rho q) (hone : rho 1 = 1) (d : ℂ) :
    cycleSum rho d =
      (List.ofFn (fun i : Fin n => d • (1 : Matrix B B ℂ) + jucysSum rho i)).prod := by
  induction n with
  | zero => simp [cycleSum, cycleCount_finZero, hone]
  | succ n ih =>
      rw [cycleSum_succ rho hmul hone d]
      have hm : ∀ p q : Perm (Fin n),
          rho (liftLast (p*q)) = rho (liftLast p) * rho (liftLast q) := by
        intro p q
        rw [liftLast_mul, hmul]
      have ho : rho (liftLast (1 : Perm (Fin n))) = 1 := by
        rw [liftLast_one, hone]
      rw [ih (fun p => rho (liftLast p)) hm ho]
      rw [List.ofFn_succ', List.prod_concat, jucysSum_last]
      congr 1
      congr 1
      apply congrArg List.ofFn
      funext i
      rw [jucysSum_liftLast]

/-- Exact cycle/content factorization for the accepted Young representation. -/
theorem young_cycle_factorization (k : ℕ) (lam : Shape k) (d : ℂ) :
    (∑ p : Perm (Fin k), d ^ cycleCount p • youngRep lam p) =
      ((List.finRange k).map (fun i =>
        d • (1 : Matrix (Tableau lam) (Tableau lam) ℂ) + jucys lam i)).prod := by
  simpa only [cycleSum, jucysSum, jucys, List.ofFn_eq_map] using
    representation_cycle_factorization k (youngRep lam) (youngRep_mul lam) (youngRep_one lam) d

end C126CycleContentFactorization
