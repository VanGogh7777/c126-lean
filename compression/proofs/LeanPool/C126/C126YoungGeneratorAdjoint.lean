module

public import LeanPool.C126.C126YoungOrthogonalDefinitions

@[expose] public section


noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- The literal P3 adjacent-generator matrix is self-adjoint. -/
theorem generator_adjoint {n : ℕ} (lam : Shape n) (i : Adj n) :
    (generator lam i)ᴴ = generator lam i := by
  classical
  have hswap (U T : Tableau lam) (h : SwapRel i U T) : SwapRel i T U := by
    unfold SwapRel at h ⊢
    apply Equiv.ext
    intro k
    have hh := congrArg (fun e : Fin n ≃ Cell lam => e (adjPerm i k)) h
    simpa [adjPerm, Equiv.trans_apply] using hh.symm
  have hgap (U T : Tableau lam) (h : SwapRel i U T) :
      gap U i = -gap T i := by
    have hnext := congrArg (fun e : Fin n ≃ Cell lam => e (next i)) h
    have hcur := congrArg (fun e : Fin n ≃ Cell lam => e i.val) h
    have hn : U.val (next i) = T.val i.val := by
      simpa [SwapRel, adjPerm, Equiv.trans_apply] using hnext
    have hc : U.val i.val = T.val (next i) := by
      simpa [SwapRel, adjPerm, Equiv.trans_apply] using hcur
    unfold gap content
    rw [hn, hc]
    ring
  have hoff (a : ℤ) : offDiagonal (-a) = offDiagonal a := by
    simp [offDiagonal]
  ext U T
  change star (generator lam i T U) = generator lam i U T
  by_cases hEq : U = T
  · subst T
    simp only [generator, ite_true, star_add, star_inv, star_intCast]
    split_ifs <;> simp
  · have hEq' : T ≠ U := Ne.symm hEq
    by_cases hs : SwapRel i U T
    · have hs' : SwapRel i T U := hswap U T hs
      have hg := hgap U T hs
      simp [generator, hEq, hEq', hs, hs', hg, hoff]
    · have hs' : ¬ SwapRel i T U := by
        intro h
        exact hs (hswap T U h)
      simp [generator, hEq, hEq', hs, hs']

end C126YoungOrthogonal

#check @C126YoungOrthogonal.generator_adjoint
