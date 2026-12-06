module

public import LeanPool.C126.C126YoungRepAdjoint
public import LeanPool.C126.C126C12Scalar
public import LeanPool.C126.C126C11ContentIntertwiner

@[expose] public section


/-! Source C13--C16: the actual single-factor Young coefficient average,
its literal rectangular orientation, and coefficient orthogonality.
No completeness, coefficient-index counting, or abstract Schur assumption. -/
noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

def coefficientRectangularUnit {A B : Type*} [Fintype A] [Fintype B]
    (b : A) (d : B) : Matrix B A ℂ :=
  Matrix.of (fun x y => if x = d ∧ y = b then 1 else 0)

def youngCoefficientAverage {n : ℕ} (lam mu : Shape n)
    (b : Tableau lam) (d : Tableau mu) : Matrix (Tableau mu) (Tableau lam) ℂ :=
  ∑ g : Equiv.Perm (Fin n),
    youngRep mu g * coefficientRectangularUnit b d * (youngRep lam g)ᴴ

theorem youngCoefficientAverage_apply {n : ℕ} (lam mu : Shape n)
    (a b : Tableau lam) (c d : Tableau mu) :
    youngCoefficientAverage lam mu b d c a =
      ∑ g : Equiv.Perm (Fin n), star (youngRep lam g a b) * youngRep mu g c d := by
  classical
  simp only [youngCoefficientAverage, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  have hinner (j : Tableau lam) :
      (∑ x : Tableau mu,
        if j = b ∧ x = d then youngRep mu g c x else 0) =
      if j = b then youngRep mu g c d else 0 := by
    by_cases hj : j = b
    · simp [hj]
    · simp [hj]
  simp [coefficientRectangularUnit, Matrix.mul_apply, Matrix.conjTranspose_apply,
    and_comm, hinner, mul_comm]

theorem youngCoefficientAverage_intertwines {n : ℕ} (lam mu : Shape n)
    (b : Tableau lam) (d : Tableau mu) (h : Equiv.Perm (Fin n)) :
    youngRep mu h * youngCoefficientAverage lam mu b d =
      youngCoefficientAverage lam mu b d * youngRep lam h := by
  classical
  let E : Matrix (Tableau mu) (Tableau lam) ℂ := coefficientRectangularUnit b d
  have hreindex :
      (∑ g : Equiv.Perm (Fin n), youngRep mu (h * g) * E * youngRep lam g⁻¹) =
      (∑ g : Equiv.Perm (Fin n), youngRep mu g * E * youngRep lam (g⁻¹ * h)) := by
    have hs := (Equiv.sum_comp (Equiv.mulLeft h)
      (fun g : Equiv.Perm (Fin n) => youngRep mu g * E * youngRep lam (g⁻¹ * h)))
    calc
      (∑ g : Equiv.Perm (Fin n), youngRep mu (h * g) * E * youngRep lam g⁻¹) =
          ∑ g : Equiv.Perm (Fin n), youngRep mu (h * g) * E *
            youngRep lam ((h * g)⁻¹ * h) := by
              apply Finset.sum_congr rfl
              intro g _
              simp [mul_inv_rev, mul_assoc]
      _ = ∑ g : Equiv.Perm (Fin n), youngRep mu g * E * youngRep lam (g⁻¹ * h) := by
              have he (g : Equiv.Perm (Fin n)) : (Equiv.mulLeft h) g = h * g := rfl
              simpa only [he] using hs
  calc
    youngRep mu h * youngCoefficientAverage lam mu b d =
        ∑ g : Equiv.Perm (Fin n), youngRep mu (h * g) * E * youngRep lam g⁻¹ := by
            simp only [youngCoefficientAverage, Matrix.mul_sum]
            apply Finset.sum_congr rfl
            intro g _
            dsimp [E]
            simp only [youngRep_mul, youngRep_adjoint, Matrix.mul_assoc]
    _ = ∑ g : Equiv.Perm (Fin n), youngRep mu g * E * youngRep lam (g⁻¹ * h) := hreindex
    _ = youngCoefficientAverage lam mu b d * youngRep lam h := by
          simp only [youngCoefficientAverage, Matrix.sum_mul]
          apply Finset.sum_congr rfl
          intro g _
          dsimp [E]
          simp only [youngRep_mul, youngRep_adjoint, Matrix.mul_assoc]

theorem youngCoefficientAverage_trace {n : ℕ} (lam : Shape n) (b d : Tableau lam) :
    Matrix.trace (youngCoefficientAverage lam lam b d) =
      if b = d then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 := by
  classical
  calc
    Matrix.trace (youngCoefficientAverage lam lam b d) =
        ∑ i : Tableau lam, ∑ g : Equiv.Perm (Fin n),
          star (youngRep lam g i b) * youngRep lam g i d := by
            simp only [Matrix.trace, Matrix.diag_apply, youngCoefficientAverage_apply]
    _ = ∑ g : Equiv.Perm (Fin n), ∑ i : Tableau lam,
          star (youngRep lam g i b) * youngRep lam g i d := Finset.sum_comm
    _ = ∑ g : Equiv.Perm (Fin n),
          ((youngRep lam g)ᴴ * youngRep lam g) b d := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = if b = d then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 := by
          simp only [(youngRep_unitary lam _).1]
          by_cases hbd : b = d <;> simp [Matrix.one_apply, hbd]

/-- C13 has the unique scalar fixed by its actual trace; positivity is proved
for the concrete tableaux, including the empty and singleton ranks. -/
theorem youngCoefficientAverage_scalar {n : ℕ} (lam : Shape n) (b d : Tableau lam) :
    youngCoefficientAverage lam lam b d =
      (if b = d then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) /
        (Fintype.card (Tableau lam) : ℂ) else 0) •
          (1 : Matrix (Tableau lam) (Tableau lam) ℂ) := by
  classical
  obtain ⟨z, hz, _⟩ := sameShape_intertwiner_scalar_unique lam
    (youngCoefficientAverage lam lam b d) (youngCoefficientAverage_intertwines lam lam b d)
  have hdim : (Fintype.card (Tableau lam) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (tableau_card_pos lam))
  have htrace : (Fintype.card (Tableau lam) : ℂ) * z =
      if b = d then (Fintype.card (Equiv.Perm (Fin n)) : ℂ) else 0 := by
    calc
      (Fintype.card (Tableau lam) : ℂ) * z =
          Matrix.trace (z • (1 : Matrix (Tableau lam) (Tableau lam) ℂ)) := by
            simp [Matrix.trace, smul_eq_mul]
      _ = Matrix.trace (youngCoefficientAverage lam lam b d) := congrArg Matrix.trace hz.symm
      _ = _ := youngCoefficientAverage_trace lam b d
  have hzval : z = if b = d then
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) / (Fintype.card (Tableau lam) : ℂ) else 0 := by
    by_cases hbd : b = d
    · simp only [hbd, ↓reduceIte] at htrace ⊢
      apply (eq_div_iff hdim).2
      simpa only [mul_comm] using htrace
    · simp only [hbd, ↓reduceIte] at htrace ⊢
      exact (mul_eq_zero.mp htrace).resolve_left hdim
  exact hz.trans (congrArg (fun w : ℂ => w • (1 : Matrix (Tableau lam) (Tableau lam) ℂ)) hzval)

/-- Exact source C15, retaining the accepted complex coefficient orientation. -/
theorem youngRep_orthogonality_same {n : ℕ} (lam : Shape n)
    (a b c d : Tableau lam) :
    (∑ g : Equiv.Perm (Fin n), star (youngRep lam g a b) * youngRep lam g c d) =
      if a = c ∧ b = d then
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ) / (Fintype.card (Tableau lam) : ℂ)
      else 0 := by
  classical
  have he := congrArg (fun M : Matrix (Tableau lam) (Tableau lam) ℂ => M c a)
    (youngCoefficientAverage_scalar lam b d)
  rw [youngCoefficientAverage_apply] at he
  by_cases hac : a = c <;> by_cases hbd : b = d <;>
    simpa [Matrix.one_apply, hac, hbd, eq_comm] using he

/-- Exact source C16: unlike tableau types stay rectangular throughout. -/
theorem youngRep_orthogonality_other {n : ℕ} (lam mu : Shape n)
    (hne : lam ≠ mu) (a b : Tableau lam) (c d : Tableau mu) :
    (∑ g : Equiv.Perm (Fin n), star (youngRep lam g a b) * youngRep mu g c d) = 0 := by
  have hz : youngCoefficientAverage lam mu b d = 0 :=
    crossShape_intertwiner_zero mu lam (Ne.symm hne)
      (youngCoefficientAverage lam mu b d) (youngCoefficientAverage_intertwines lam mu b d)
  have he := congrArg (fun M : Matrix (Tableau mu) (Tableau lam) ℂ => M c a) hz
  simpa only [youngCoefficientAverage_apply, Matrix.zero_apply] using he

end C126YoungOrthogonal
