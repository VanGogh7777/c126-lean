module

public import LeanPool.C126.C126JucysDiagonal
public import LeanPool.C126.C126ContentPathSeparation

@[expose] public section


noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- The actual rectangular Young intertwiner also intertwines the literal
Jucys sums. No irreducibility or nonemptiness premise is used. -/
theorem youngRep_intertwines_jucys {n : ℕ} (lam mu : Shape n)
    (X : Matrix (Tableau lam) (Tableau mu) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n), youngRep lam g * X = X * youngRep mu g)
    (k : Fin n) : jucys lam k * X = X * jucys mu k := by
  classical
  simp only [jucys, Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hlt : r < k
  · simpa [hlt] using hX (Equiv.swap r k)
  · simp [hlt]

/-- Source Y20/C11: every rectangular coefficient obeys the exact content
eigenvalue constraint. -/
theorem intertwiner_content_coefficient {n : ℕ} (lam mu : Shape n)
    (X : Matrix (Tableau lam) (Tableau mu) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n), youngRep lam g * X = X * youngRep mu g)
    (T : Tableau lam) (U : Tableau mu) (k : Fin n) :
    ((content T k : ℂ) - (content U k : ℂ)) * X T U = 0 := by
  have h := congrArg (fun M : Matrix (Tableau lam) (Tableau mu) ℂ => M T U)
    (youngRep_intertwines_jucys lam mu X hX k)
  rw [jucys_diagonal lam k, jucys_diagonal mu k] at h
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  calc
    ((content T k : ℂ) - (content U k : ℂ)) * X T U =
        (content T k : ℂ) * X T U - X T U * (content U k : ℂ) := by ring
    _ = 0 := sub_eq_zero.mpr h

/-- The source's cross-shape half of the rectangular C12 dichotomy. -/
theorem crossShape_intertwiner_zero {n : ℕ} (lam mu : Shape n) (hne : lam ≠ mu)
    (X : Matrix (Tableau lam) (Tableau mu) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n), youngRep lam g * X = X * youngRep mu g) :
    X = 0 := by
  classical
  ext T U
  obtain ⟨k, hc⟩ := contentPath_ne_of_shape_ne lam mu hne T U
  have hcast : (content T k : ℂ) - (content U k : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hc)
  have hz := intertwiner_content_coefficient lam mu X hX T U k
  exact (mul_eq_zero.mp hz).resolve_left hcast

/-- On one shape the same literal content path forces every intertwiner to be
diagonal. Scalarity requires the separate legal-swap connectivity argument. -/
theorem sameShape_intertwiner_diagonal {n : ℕ} (lam : Shape n)
    (X : Matrix (Tableau lam) (Tableau lam) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n), youngRep lam g * X = X * youngRep lam g) :
    X = Matrix.diagonal (fun T : Tableau lam => X T T) := by
  classical
  ext T U
  by_cases heq : T = U
  · subst U
    simp
  · have hpath : ∃ k : Fin n, content T k ≠ content U k := by
      by_contra h
      push Not at h
      exact heq (contentPath_injective lam (funext h))
    obtain ⟨k, hc⟩ := hpath
    have hcast : (content T k : ℂ) - (content U k : ℂ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hc)
    have hz := intertwiner_content_coefficient lam lam X hX T U k
    have hxu : X T U = 0 := (mul_eq_zero.mp hz).resolve_left hcast
    simp [heq, hxu]

end C126YoungOrthogonal
