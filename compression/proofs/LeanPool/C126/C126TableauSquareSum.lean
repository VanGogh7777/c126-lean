module

public import LeanPool.C126.C126ShapeEndpoints
public import LeanPool.C126.C126TableauBranching
public import LeanPool.C126.C126CommonCoverCount
public import LeanPool.C126.C126C12Scalar

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# C126 CORE DRE7: finite-sum square count

UNCOMPILED source. Scientific parent C126-review-007 / CORE DRE6.
This module uses the concrete raw-shape, branching, and common-neighbour
proofs delivered in the same DRE7. It does not promote declaration targets
to accepted facts. If one of those source modules is incomplete, this
module is downstream source only, not an unconditional C9 certificate.

No representation-theoretic counting theorem is used. The only algebra is
finite-sum exchange, the actual tableau recursion, and actual common covers.
-/

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private abbrev c9Count {n : ℕ} (lam : Shape n) : ℕ :=
  Fintype.card (Tableau lam)

private def c9CoverWeight {n : ℕ} (lam : Shape n) (mu : Shape (n + 1)) : ℕ :=
  if Covers lam mu then 1 else 0

/-- Convert two incidence indicators to the literal finite common-neighbour
count. This is a finite sum of ones, not a graph or counting premise. -/
private theorem c9_pair_sum_eq_filter_card {α : Type*} [Fintype α]
    (p q : α → Prop) :
    (∑ a : α, (if p a then 1 else 0) * (if q a then 1 else 0)) =
      (Finset.univ.filter (fun a => p a ∧ q a)).card := by
  classical
  calc
    (∑ a : α, (if p a then 1 else 0) * (if q a then 1 else 0)) =
        ∑ a : α, if p a ∧ q a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]
    _ = (Finset.univ.filter (fun a => p a ∧ q a)).card := by
      rw [← Finset.sum_filter]
      simp

/-- C2 with multiplication by the 0/1 incidence coefficient. -/
private theorem c9_count_recursion {n : ℕ} (mu : Shape (n + 1)) :
    c9Count mu = ∑ lam : Shape n, c9CoverWeight lam mu * c9Count lam := by
  classical
  calc
    c9Count mu = ∑ lam : Shape n,
        if Covers lam mu then c9Count lam else 0 := tableau_card_recursion mu
    _ = ∑ lam : Shape n, c9CoverWeight lam mu * c9Count lam := by
      apply Finset.sum_congr rfl
      intro lam _
      by_cases h : Covers lam mu <;> simp [c9CoverWeight, h]

/-- The proved positive-rank common-neighbour count in finite-sum form. -/
private theorem c9_common_weight {n : ℕ} (lam mu : Shape (n + 1)) :
    (∑ nu : Shape (n + 2), c9CoverWeight lam nu * c9CoverWeight mu nu) =
      (∑ kap : Shape n, c9CoverWeight kap lam * c9CoverWeight kap mu) +
        (if lam = mu then 1 else 0) := by
  classical
  calc
    (∑ nu : Shape (n + 2), c9CoverWeight lam nu * c9CoverWeight mu nu) =
        (Finset.univ.filter (fun nu : Shape (n + 2) =>
          Covers lam nu ∧ Covers mu nu)).card := by
      exact c9_pair_sum_eq_filter_card (Covers lam) (Covers mu)
    _ = (Finset.univ.filter (fun kap : Shape n =>
          Covers kap lam ∧ Covers kap mu)).card +
          (if lam = mu then 1 else 0) := common_cover_card lam mu
    _ = (∑ kap : Shape n, c9CoverWeight kap lam * c9CoverWeight kap mu) +
          (if lam = mu then 1 else 0) := by
      congr 1
      exact (c9_pair_sum_eq_filter_card
        (fun kap : Shape n => Covers kap lam) (fun kap => Covers kap mu)).symm

/-- C7 in incidence notation. The rank-zero case uses the actual shape
endpoint count; no predecessor at a truncated negative rank is introduced. -/
private theorem c9_upper_weighted (n : ℕ) :
    ∀ lam : Shape n,
      (∑ mu : Shape (n + 1), c9CoverWeight lam mu * c9Count mu) =
        (n + 1) * c9Count lam := by
  classical
  induction n with
  | zero =>
      intro lam
      have hlam : c9Count lam = 1 :=
        tableau_card_one_of_le_one (n := 0) (by omega) lam
      have hterm : ∀ mu : Shape 1, c9CoverWeight lam mu * c9Count mu = 1 := by
        intro mu
        have hmu : c9Count mu = 1 :=
          tableau_card_one_of_le_one (n := 1) (by omega) mu
        simp [c9CoverWeight, covers_zero_one lam mu, hmu]
      calc
        (∑ mu : Shape (0 + 1), c9CoverWeight lam mu * c9Count mu) =
            ∑ _mu : Shape 1, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro mu _
          exact hterm mu
        _ = Fintype.card (Shape 1) := by simp
        _ = 1 := shape_one_card
        _ = (0 + 1) * c9Count lam := by simp [hlam]
  | succ n ih =>
      intro lam
      change (∑ nu : Shape (n + 2), c9CoverWeight lam nu * c9Count nu) =
        (n + 2) * c9Count lam
      calc
        (∑ nu : Shape (n + 2), c9CoverWeight lam nu * c9Count nu) =
            ∑ nu : Shape (n + 2), c9CoverWeight lam nu *
              (∑ mu : Shape (n + 1), c9CoverWeight mu nu * c9Count mu) := by
          apply Finset.sum_congr rfl
          intro nu _
          rw [c9_count_recursion nu]
        _ = ∑ mu : Shape (n + 1),
              (∑ nu : Shape (n + 2), c9CoverWeight lam nu * c9CoverWeight mu nu) *
                c9Count mu := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = ∑ mu : Shape (n + 1),
              ((∑ kap : Shape n, c9CoverWeight kap lam * c9CoverWeight kap mu) +
                (if lam = mu then 1 else 0)) * c9Count mu := by
          apply Finset.sum_congr rfl
          intro mu _
          rw [c9_common_weight lam mu]
        _ = (∑ mu : Shape (n + 1),
              (∑ kap : Shape n, c9CoverWeight kap lam * c9CoverWeight kap mu) *
                c9Count mu) +
              ∑ mu : Shape (n + 1), (if lam = mu then 1 else 0) * c9Count mu := by
          simp only [add_mul, Finset.sum_add_distrib]
        _ = (∑ kap : Shape n, c9CoverWeight kap lam *
              (∑ mu : Shape (n + 1), c9CoverWeight kap mu * c9Count mu)) +
              c9Count lam := by
          congr 1
          · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
          · simp only [ite_mul, one_mul, zero_mul]
            simp
        _ = (∑ kap : Shape n, c9CoverWeight kap lam *
              ((n + 1) * c9Count kap)) + c9Count lam := by
          congr 1
          apply Finset.sum_congr rfl
          intro kap _
          rw [ih kap]
        _ = (n + 1) * (∑ kap : Shape n, c9CoverWeight kap lam * c9Count kap) +
              c9Count lam := by
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro kap _
          ring
        _ = (n + 1) * c9Count lam + c9Count lam := by
          rw [← c9_count_recursion lam]
        _ = (n + 2) * c9Count lam := by ring

/-- C7, with the literal conditional summands of the source request. -/
theorem upper_tableau_sum {n : ℕ} (lam : Shape n) :
    (∑ mu : Shape (n + 1),
      if Covers lam mu then Fintype.card (Tableau mu) else 0) =
      (n + 1) * Fintype.card (Tableau lam) := by
  classical
  simpa only [c9CoverWeight, ite_mul, one_mul, zero_mul] using c9_upper_weighted n lam

/-- Exchange the two adjacent-rank finite sums, then apply C7. -/
theorem tableau_square_sum_succ (n : ℕ) :
    (∑ mu : Shape (n + 1), (Fintype.card (Tableau mu)) ^ 2) =
      (n + 1) * (∑ lam : Shape n, (Fintype.card (Tableau lam)) ^ 2) := by
  classical
  calc
    (∑ mu : Shape (n + 1), (Fintype.card (Tableau mu)) ^ 2) =
        ∑ mu : Shape (n + 1), c9Count mu *
          (∑ lam : Shape n, c9CoverWeight lam mu * c9Count lam) := by
      apply Finset.sum_congr rfl
      intro mu _
      rw [← c9_count_recursion mu, pow_two]
    _ = ∑ lam : Shape n, c9Count lam *
          (∑ mu : Shape (n + 1), c9CoverWeight lam mu * c9Count mu) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro lam _
      apply Finset.sum_congr rfl
      intro mu _
      ring
    _ = ∑ lam : Shape n, c9Count lam * ((n + 1) * c9Count lam) := by
      apply Finset.sum_congr rfl
      intro lam _
      rw [c9_upper_weighted n lam]
    _ = (n + 1) * (∑ lam : Shape n, (Fintype.card (Tableau lam)) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro lam _
      ring

/-- The empty shape contributes one, and there is exactly one empty shape. -/
theorem tableau_square_sum_zero :
    (∑ lam : Shape 0, (Fintype.card (Tableau lam)) ^ 2) = 1 := by
  classical
  calc
    (∑ lam : Shape 0, (Fintype.card (Tableau lam)) ^ 2) =
        ∑ _lam : Shape 0, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro lam _
      rw [tableau_card_one_of_le_one (n := 0) (by omega) lam]
      norm_num
    _ = Fintype.card (Shape 0) := by simp
    _ = 1 := shape_zero_card

/-- C6/C9: the universal actual-tableau square count. -/
theorem tableau_square_sum (n : ℕ) :
    (∑ lam : Shape n, (Fintype.card (Tableau lam)) ^ 2) = n.factorial := by
  induction n with
  | zero => simpa using tableau_square_sum_zero
  | succ n ih =>
      calc
        (∑ lam : Shape (n + 1), (Fintype.card (Tableau lam)) ^ 2) =
            (n + 1) * (∑ lam : Shape n, (Fintype.card (Tableau lam)) ^ 2) :=
          tableau_square_sum_succ n
        _ = (n + 1) * n.factorial := by rw [ih]
        _ = (n + 1).factorial := (Nat.factorial_succ n).symm

abbrev CoefficientIndex (n : ℕ) :=
  Σ lam : Shape n, Tableau lam × Tableau lam

/-- The actual dependent coefficient index has the permutation-group size. -/
theorem coefficientIndex_card (n : ℕ) :
    Fintype.card (CoefficientIndex n) =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  calc
    Fintype.card (CoefficientIndex n) =
        ∑ lam : Shape n, Fintype.card (Tableau lam × Tableau lam) :=
      Fintype.card_sigma
    _ = ∑ lam : Shape n, (Fintype.card (Tableau lam)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro lam _
      rw [Fintype.card_prod, pow_two]
    _ = n.factorial := tableau_square_sum n
    _ = Fintype.card (Equiv.Perm (Fin n)) := by simp [Fintype.card_perm]

end C126YoungOrthogonal

-- UNEXECUTED: these requests must be run only in the owner's pinned environment.
