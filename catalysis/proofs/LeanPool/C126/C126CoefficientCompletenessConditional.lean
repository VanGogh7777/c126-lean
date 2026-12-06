module

public import LeanPool.C126.C126TableauSquareSum
public import LeanPool.C126.C126YoungRepLaw
public import LeanPool.C126.C126YoungProductSectorAdjoint

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# Minimal C9-to-completeness consequence, conditional on actual C15/C16

UNCOMPILED source for CORE DRE7, parent C126-review-007.
The two coefficient orthogonality propositions below are NOT proved here.
Every exported completeness conclusion explicitly takes those propositions
as arguments and has a name ending `_of_orthogonality`.

The matrices are the literal source B and C: the coefficient is D(g)[a,b],
the analysis coefficient is (card Tableau / card Group) * star(D(g)[a,b]).
No inverse, transpose, dimension cutoff, or physical-occurrence premise is
introduced. No MatrixUnits, twirl, retained dimension, or protocol conclusion
is asserted by this module.
-/

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- The still-unproved actual C15 input; this definition is not a theorem. -/
def SameCoefficientOrthogonality (n : ℕ) : Prop :=
  ∀ (lam : Shape n) (a b c d : Tableau lam),
    (∑ g : Equiv.Perm (Fin n),
      star (youngRep lam g a b) * youngRep lam g c d) =
      if a = c ∧ b = d then
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ) /
          (Fintype.card (Tableau lam) : ℂ)
      else 0

/-- The still-unproved actual C16 input; this definition is not a theorem. -/
def CrossCoefficientOrthogonality (n : ℕ) : Prop :=
  ∀ (lam mu : Shape n), lam ≠ mu →
    ∀ (a b : Tableau lam) (c d : Tableau mu),
      (∑ g : Equiv.Perm (Fin n),
        star (youngRep lam g a b) * youngRep mu g c d) = 0

def coefficientSynthesis (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (CoefficientIndex n) ℂ :=
  fun g q => youngRep q.1 g q.2.1 q.2.2

def coefficientAnalysis (n : ℕ) :
    Matrix (CoefficientIndex n) (Equiv.Perm (Fin n)) ℂ :=
  fun q g =>
    ((Fintype.card (Tableau q.1) : ℂ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) *
      star (youngRep q.1 g q.2.1 q.2.2)

private theorem c9_group_card_ne_zero (n : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  exact_mod_cast (ne_of_gt hpos)

private theorem c9_tableau_card_ne_zero {n : ℕ} (lam : Shape n) :
    (Fintype.card (Tableau lam) : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (tableau_card_pos lam))

/-- Conditional C18: entrywise use of the actual same- and cross-shape inputs. -/
theorem coefficientAnalysis_mul_synthesis_of_orthogonality (n : ℕ)
    (hSame : SameCoefficientOrthogonality n)
    (hOther : CrossCoefficientOrthogonality n) :
    coefficientAnalysis n * coefficientSynthesis n = 1 := by
  classical
  ext q r
  rcases q with ⟨lam, a, b⟩
  rcases r with ⟨mu, c, d⟩
  simp only [Matrix.mul_apply, coefficientAnalysis, coefficientSynthesis]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  by_cases hshape : lam = mu
  · subst mu
    rw [hSame lam a b c d]
    by_cases hab : a = c ∧ b = d
    · rw [if_pos hab]
      rcases hab with ⟨rfl, rfl⟩
      have hN := c9_group_card_ne_zero n
      have hf := c9_tableau_card_ne_zero lam
      have hweight :
          ((Fintype.card (Tableau lam) : ℂ) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) *
          ((Fintype.card (Equiv.Perm (Fin n)) : ℂ) /
            (Fintype.card (Tableau lam) : ℂ)) = 1 := by
        field_simp [hN, hf] <;> ring
      simpa using hweight
    · rw [if_neg hab, mul_zero]
      have hindex : (⟨lam, (a, b)⟩ : CoefficientIndex n) ≠ ⟨lam, (c, d)⟩ := by
        intro heq
        have hpair : (a, b) = (c, d) :=
          sigma_mk_injective (β := fun nu : Shape n => Tableau nu × Tableau nu)
            (i := lam) heq
        exact hab ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
      simp [Matrix.one_apply, hindex]
  · rw [hOther lam mu hshape a b c d, mul_zero]
    have hindex : (⟨lam, (a, b)⟩ : CoefficientIndex n) ≠ ⟨mu, (c, d)⟩ := by
      intro heq
      exact hshape (congrArg Sigma.fst heq)
    simp [Matrix.one_apply, hindex]

/-- Conditional C19: this is the literal pinned rectangular inverse bridge,
with m = CoefficientIndex n and n = Perm (Fin n), in that order. -/
theorem coefficientSynthesis_mul_analysis_of_orthogonality (n : ℕ)
    (hSame : SameCoefficientOrthogonality n)
    (hOther : CrossCoefficientOrthogonality n) :
    coefficientSynthesis n * coefficientAnalysis n = 1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_card_eq
    (CoefficientIndex n) (Equiv.Perm (Fin n)) ℂ
    (coefficientIndex_card n)).mp
      (coefficientAnalysis_mul_synthesis_of_orthogonality n hSame hOther)

/-- Merely expand a matrix entry into the actual dependent finite sums. -/
private theorem c9_coefficient_kernel_entry (n : ℕ)
    (h g : Equiv.Perm (Fin n)) :
    (coefficientSynthesis n * coefficientAnalysis n) h g =
      ∑ lam : Shape n,
        ((Fintype.card (Tableau lam) : ℂ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) *
          (∑ a : Tableau lam, ∑ b : Tableau lam,
            youngRep lam h a b * star (youngRep lam g a b)) := by
  classical
  simp only [Matrix.mul_apply, coefficientSynthesis, coefficientAnalysis,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro lam _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Conditional C20, the literal (h,g) coefficient of B*C = 1. -/
theorem youngRep_kernel_of_orthogonality (n : ℕ)
    (hSame : SameCoefficientOrthogonality n)
    (hOther : CrossCoefficientOrthogonality n)
    (h g : Equiv.Perm (Fin n)) :
    (∑ lam : Shape n,
      ((Fintype.card (Tableau lam) : ℂ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) *
      (∑ a : Tableau lam, ∑ b : Tableau lam,
        youngRep lam h a b * star (youngRep lam g a b))) =
      if h = g then 1 else 0 := by
  classical
  rw [← c9_coefficient_kernel_entry n h g,
    coefficientSynthesis_mul_analysis_of_orthogonality n hSame hOther]
  simp [Matrix.one_apply]

/-- Conditional C22. Identity coefficients collapse the double tableau sum;
nonzero group cardinal then clears exactly the source normalization. -/
theorem youngRep_complete_of_orthogonality (n : ℕ)
    (hSame : SameCoefficientOrthogonality n)
    (hOther : CrossCoefficientOrthogonality n)
    (g : Equiv.Perm (Fin n)) :
    (∑ lam : Shape n,
      (Fintype.card (Tableau lam) : ℂ) *
        (∑ a : Tableau lam, star (youngRep lam g a a))) =
      if g = 1 then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 := by
  classical
  have hdiag (lam : Shape n) :
      (∑ a : Tableau lam, ∑ b : Tableau lam,
        youngRep lam (1 : Equiv.Perm (Fin n)) a b * star (youngRep lam g a b)) =
        ∑ a : Tableau lam, star (youngRep lam g a a) := by
    rw [youngRep_one]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp
  have hk := youngRep_kernel_of_orthogonality n hSame hOther 1 g
  simp_rw [hdiag] at hk
  have ht :
      (∑ lam : Shape n,
        ((Fintype.card (Tableau lam) : ℂ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) *
          (∑ a : Tableau lam, star (youngRep lam g a a))) =
        if g = 1 then 1 else 0 := by
    simpa only [eq_comm] using hk
  have hN := c9_group_card_ne_zero n
  calc
    (∑ lam : Shape n,
      (Fintype.card (Tableau lam) : ℂ) *
        (∑ a : Tableau lam, star (youngRep lam g a a))) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
          (∑ lam : Shape n,
            ((Fintype.card (Tableau lam) : ℂ) /
              (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) *
              (∑ a : Tableau lam, star (youngRep lam g a a))) := by
      calc
        _ = ∑ lam : Shape n,
            (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
              (((Fintype.card (Tableau lam) : ℂ) /
                (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) *
                (∑ a : Tableau lam, star (youngRep lam g a a))) := by
          apply Finset.sum_congr rfl
          intro lam _
          field_simp [hN] <;> ring
        _ = _ := (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
          (if g = 1 then 1 else 0) := by rw [ht]
    _ = if g = 1 then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 := by
      split_ifs <;> simp

end C126YoungOrthogonal

namespace C126YoungProduct
open C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Finite Fubini for one actual product label, without any orthogonality input. -/
private theorem c9_product_diagonal_sum {k l : ℕ} (alpha : Label k l)
    (g : Group k l) :
    (∑ a : Multiplicity alpha, star (productRep alpha g a a)) =
      (∑ a : Tableau alpha.1, star (youngRep alpha.1 g.1 a a)) *
      (∑ b : Tableau alpha.2, star (youngRep alpha.2 g.2 b b)) := by
  classical
  calc
    (∑ a : Multiplicity alpha, star (productRep alpha g a a)) =
        ∑ a : Tableau alpha.1, ∑ b : Tableau alpha.2,
          star (youngRep alpha.1 g.1 a a) * star (youngRep alpha.2 g.2 b b) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [productRep, star_mul]
      exact mul_comm _ _
    _ = _ := (Fintype.sum_mul_sum
      (fun a : Tableau alpha.1 => star (youngRep alpha.1 g.1 a a))
      (fun b : Tableau alpha.2 => star (youngRep alpha.2 g.2 b b))).symm

/-- Finite Fubini for every actual product label, with literal product cardinality. -/
private theorem c9_product_trace_sum {k l : ℕ} (g : Group k l) :
    (∑ alpha : Label k l,
      (Fintype.card (Multiplicity alpha) : ℂ) *
        (∑ a : Multiplicity alpha, star (productRep alpha g a a))) =
      (∑ lam : Shape k, (Fintype.card (Tableau lam) : ℂ) *
        (∑ a : Tableau lam, star (youngRep lam g.1 a a))) *
      (∑ mu : Shape l, (Fintype.card (Tableau mu) : ℂ) *
        (∑ b : Tableau mu, star (youngRep mu g.2 b b))) := by
  classical
  let A : Shape k → ℂ := fun lam => (Fintype.card (Tableau lam) : ℂ) *
    (∑ a : Tableau lam, star (youngRep lam g.1 a a))
  let B : Shape l → ℂ := fun mu => (Fintype.card (Tableau mu) : ℂ) *
    (∑ b : Tableau mu, star (youngRep mu g.2 b b))
  calc
    (∑ alpha : Label k l,
      (Fintype.card (Multiplicity alpha) : ℂ) *
        (∑ a : Multiplicity alpha, star (productRep alpha g a a))) =
        ∑ lam : Shape k, ∑ mu : Shape l, A lam * B mu := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro lam _
      apply Finset.sum_congr rfl
      intro mu _
      rw [c9_product_diagonal_sum]
      simp only [Multiplicity, Fintype.card_prod, Nat.cast_mul]
      dsimp [A, B]
      ring
    _ = (∑ lam : Shape k, A lam) * (∑ mu : Shape l, B mu) :=
      (Fintype.sum_mul_sum A B).symm

/-- Conditional C28 for the accepted productRep, with every shape pair retained.
The four inputs are exactly the two still-unproved coefficient identities for
each factor. There is no restriction on k or l, including zero and one. -/
theorem productRep_complete_of_orthogonality {k l : ℕ}
    (hSameK : SameCoefficientOrthogonality k)
    (hOtherK : CrossCoefficientOrthogonality k)
    (hSameL : SameCoefficientOrthogonality l)
    (hOtherL : CrossCoefficientOrthogonality l)
    (g : Group k l) :
    (∑ alpha : Label k l,
      (Fintype.card (Multiplicity alpha) : ℂ) *
        (∑ a : Multiplicity alpha, star (productRep alpha g a a))) =
      if g = 1 then (Fintype.card (Group k l) : ℂ) else 0 := by
  classical
  rw [c9_product_trace_sum,
    youngRep_complete_of_orthogonality k hSameK hOtherK g.1,
    youngRep_complete_of_orthogonality l hSameL hOtherL g.2]
  by_cases hg : g = (1 : Group k l)
  · subst g
    simp [Group, Fintype.card_prod, Nat.cast_mul]
  · by_cases hk : g.1 = 1
    · have hl : g.2 ≠ 1 := by
        intro hl
        exact hg (Prod.ext hk hl)
      simp [hk, hl, hg]
    · simp [hk, hg]

end C126YoungProduct

-- UNEXECUTED. These are audits of CONDITIONAL theorems, not proofs of C15/C16.
