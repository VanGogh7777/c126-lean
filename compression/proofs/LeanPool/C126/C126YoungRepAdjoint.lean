module

public import LeanPool.C126.C126YoungRepLaw
public import LeanPool.C126.C126YoungGeneratorAdjoint

@[expose] public section


/-! Literal Y14 adjoint and inverse orientation for the Young matrices. -/
noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

private theorem generatorNat_adjoint {n : ℕ} (lam : Shape n) (i : ℕ)
    (hi : i + 1 < n) :
    (generatorNat lam i)ᴴ = generatorNat lam i := by
  simp [generatorNat, hi, generator_adjoint]

private theorem adjNat_inv_self (n i : ℕ) (hi : i + 1 < n) :
    (adjNat n i)⁻¹ = adjNat n i := by
  simp [adjNat, hi]

theorem evalMatrixWord_adjoint_reverse {n : ℕ} (lam : Shape n)
    (w : List ℕ) (hw : ValidWord n w) :
    (evalMatrixWord lam w)ᴴ = evalMatrixWord lam w.reverse := by
  unfold evalMatrixWord
  rw [Matrix.conjTranspose_list_prod]
  have hm :
      (w.map (generatorNat lam)).map Matrix.conjTranspose =
        w.map (generatorNat lam) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact generatorNat_adjoint lam i (hw i hi)
  rw [hm]
  simp only [List.map_reverse]

theorem evalWord_reverse_inv (n : ℕ) (w : List ℕ)
    (hw : ValidWord n w) :
    evalWord n w.reverse = (evalWord n w)⁻¹ := by
  have hm :
      (w.map (adjNat n)).map (fun g => g⁻¹) = w.map (adjNat n) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact adjNat_inv_self n i (hw i hi)
  calc
    evalWord n w.reverse = (w.map (adjNat n)).reverse.prod := by
      simp [evalWord, List.map_reverse]
    _ = ((w.map (adjNat n)).map (fun g => g⁻¹)).reverse.prod := by rw [hm]
    _ = ((w.map (adjNat n)).prod)⁻¹ :=
      (List.prod_inv_reverse (w.map (adjNat n))).symm
    _ = (evalWord n w)⁻¹ := rfl

theorem youngRep_adjoint {n : ℕ} (lam : Shape n)
    (g : Equiv.Perm (Fin n)) :
    (youngRep lam g)ᴴ = youngRep lam g⁻¹ := by
  let w := bubbleWord g
  have hw : ValidWord n w := bubbleWord_valid g
  have hwrev : ValidWord n w.reverse := by
    intro i hi
    exact hw i (by simpa using hi)
  have heval : evalWord n w.reverse = g⁻¹ := by
    rw [evalWord_reverse_inv n w hw, show evalWord n w = g from bubbleWord_eval g]
  calc
    (youngRep lam g)ᴴ = (evalMatrixWord lam w)ᴴ := by rfl
    _ = evalMatrixWord lam w.reverse := evalMatrixWord_adjoint_reverse lam w hw
    _ = youngRep lam (evalWord n w.reverse) :=
      (youngRep_word lam w.reverse hwrev).symm
    _ = youngRep lam g⁻¹ := congrArg (youngRep lam) heval

theorem youngRep_unitary {n : ℕ} (lam : Shape n)
    (g : Equiv.Perm (Fin n)) :
    (youngRep lam g)ᴴ * youngRep lam g = 1 ∧
      youngRep lam g * (youngRep lam g)ᴴ = 1 := by
  constructor
  · rw [youngRep_adjoint, ← youngRep_mul]
    simp [youngRep_one]
  · rw [youngRep_adjoint, ← youngRep_mul]
    simp [youngRep_one]

theorem youngRep_coeff_adjoint {n : ℕ} (lam : Shape n)
    (g : Equiv.Perm (Fin n)) (U T : Tableau lam) :
    star (youngRep lam g U T) = youngRep lam g⁻¹ T U := by
  have h := congrArg (fun M : Matrix (Tableau lam) (Tableau lam) ℂ => M T U)
    (youngRep_adjoint lam g)
  simpa [Matrix.conjTranspose_apply] using h

end C126YoungOrthogonal
