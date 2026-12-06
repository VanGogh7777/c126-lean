module

public import LeanPool.C126.C126C11ContentIntertwiner
public import LeanPool.C126.C126YoungGeneratorGap

@[expose] public section


noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- The actual P3 coefficient on a genuine legal edge is nonzero. -/
theorem legal_edge_offDiagonal_ne_zero {n : ℕ} {lam : Shape n}
    (i : Adj n) (T U : Tableau lam) (h : SwapRel i U T) :
    (offDiagonal (gap T i) : ℂ) ≠ 0 := by
  have hgap : (1 : ℤ) < |gap T i| := (exists_swap_iff T i).1 ⟨U, h⟩
  have habs : (1 : ℝ) < |(gap T i : ℝ)| := by exact_mod_cast hgap
  have hsq : (1 : ℝ) < (gap T i : ℝ) ^ 2 :=
    (one_lt_sq_iff_one_lt_abs _).2 habs
  have hinv : ((gap T i : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  have hrad : 0 < 1 - ((gap T i : ℝ)⁻¹) ^ 2 := by
    rw [inv_pow]
    linarith
  have hpos : 0 < offDiagonal (gap T i) := Real.sqrt_pos.2 hrad
  exact_mod_cast ne_of_gt hpos

/-- The same-shape diagonal entries of a full actual Young intertwiner agree
across every legal adjacent-swap edge. -/
theorem intertwiner_diagonal_equal_of_legal_edge {n : ℕ} (lam : Shape n)
    (X : Matrix (Tableau lam) (Tableau lam) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n), youngRep lam g * X = X * youngRep lam g)
    (i : Adj n) (T U : Tableau lam) (h : SwapRel i U T) :
    X T T = X U U := by
  classical
  have hdiag := sameShape_intertwiner_diagonal lam X hX
  have hc := congrArg (fun M : Matrix (Tableau lam) (Tableau lam) ℂ => M U T)
    (hX (adjPerm i))
  rw [youngRep_adjacent, hdiag] at hc
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
  have hUT : U ≠ T := swapRel_ne i h
  have hgen : generator lam i U T = (offDiagonal (gap T i) : ℂ) := by
    simp [generator, hUT, h]
  rw [hgen] at hc
  have hn := legal_edge_offDiagonal_ne_zero i T U h
  exact mul_left_cancel₀ hn (by simpa only [mul_comm] using hc)

/-- Literal legal-swap reachability, with no added irreducibility premise. -/
def LegalPath {n : ℕ} {lam : Shape n} (T U : Tableau lam) : Prop :=
  Relation.ReflTransGen (fun A B : Tableau lam => ∃ i : Adj n, SwapRel i B A) T U

/-- The coefficient consequence along any finite legal-swap path. -/
theorem intertwiner_diagonal_equal_of_legal_path {n : ℕ} (lam : Shape n)
    (X : Matrix (Tableau lam) (Tableau lam) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n), youngRep lam g * X = X * youngRep lam g)
    (T U : Tableau lam) (hpath : LegalPath T U) : X T T = X U U := by
  unfold LegalPath at hpath
  refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
  · rfl
  · intro A B hAB _ ih
    obtain ⟨i, hi⟩ := hAB
    exact (intertwiner_diagonal_equal_of_legal_edge lam X hX i A B hi).trans ih

/-- Developmental C12 interface: source-faithful scalarity once the *actual*
legal-swap graph is proved connected. This theorem does not assert that
connectivity has been proved. Its empty-tableau branch is vacuous. -/
theorem sameShape_intertwiner_scalar_of_legal_connected {n : ℕ} (lam : Shape n)
    (hconnected : ∀ T U : Tableau lam, LegalPath T U)
    (X : Matrix (Tableau lam) (Tableau lam) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n), youngRep lam g * X = X * youngRep lam g) :
    ∃ z : ℂ, X = z • (1 : Matrix (Tableau lam) (Tableau lam) ℂ) := by
  classical
  by_cases hne : Nonempty (Tableau lam)
  · let T0 : Tableau lam := Classical.choice hne
    refine ⟨X T0 T0, ?_⟩
    have hdiag := sameShape_intertwiner_diagonal lam X hX
    ext T U
    rw [hdiag]
    by_cases hTU : T = U
    · subst U
      have hv := intertwiner_diagonal_equal_of_legal_path lam X hX T T0
        (hconnected T T0)
      simpa using hv
    · simp [hTU]
  · refine ⟨0, ?_⟩
    ext T U
    exact False.elim (hne ⟨T⟩)

end C126YoungOrthogonal
