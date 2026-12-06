module

public import LeanPool.C126.C126ValidWordIff
public import LeanPool.C126.C126YoungGeneratorBraid

@[expose] public section


/-! The literal bubble-word matrices form the Y13 representation. -/
noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

theorem youngRep_word {n : ℕ} (lam : Shape n) (w : List ℕ)
    (hw : ValidWord n w) :
    youngRep lam (evalWord n w) = evalMatrixWord lam w := by
  have hrel : CoxeterEq n w (bubbleWord (evalWord n w)) :=
    coxeterEq_bubbleWord hw
  exact (evalMatrixWord_coxeter lam hrel).symm

theorem youngRep_one {n : ℕ} (lam : Shape n) :
    youngRep lam (1 : Equiv.Perm (Fin n)) = 1 := by
  have hw : ValidWord n ([] : List ℕ) := by
    intro i hi
    simp at hi
  have h := youngRep_word lam [] hw
  simpa [evalWord_nil, evalMatrixWord] using h

theorem youngRep_mul {n : ℕ} (lam : Shape n)
    (g h : Equiv.Perm (Fin n)) :
    youngRep lam (g * h) = youngRep lam g * youngRep lam h := by
  let u := bubbleWord g
  let v := bubbleWord h
  have hu : ValidWord n u := bubbleWord_valid g
  have hv : ValidWord n v := bubbleWord_valid h
  have huv : ValidWord n (u ++ v) := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hu i hi
    · exact hv i hi
  have heval : evalWord n (u ++ v) = g * h := by
    rw [evalWord_append]
    change evalWord n (bubbleWord g) * evalWord n (bubbleWord h) = g * h
    rw [bubbleWord_eval, bubbleWord_eval]
  calc
    youngRep lam (g * h) = youngRep lam (evalWord n (u ++ v)) :=
      congrArg (youngRep lam) heval.symm
    _ = evalMatrixWord lam (u ++ v) := youngRep_word lam (u ++ v) huv
    _ = evalMatrixWord lam u * evalMatrixWord lam v := evalMatrixWord_append lam u v
    _ = youngRep lam g * youngRep lam h := rfl

theorem youngRep_adjacent {n : ℕ} (lam : Shape n) (i : Adj n) :
    youngRep lam (adjPerm i) = generator lam i := by
  have hw : ValidWord n [i.val.val] := by
    intro j hj
    have hj' : j = i.val.val := by simpa using hj
    simpa [hj'] using i.property
  have h := youngRep_word lam [i.val.val] hw
  have hp : evalWord n [i.val.val] = adjPerm i := by
    simp [evalWord_cons, evalWord_nil, adjNat, adjPerm, next, i.property]
  have hm : evalMatrixWord lam [i.val.val] = generator lam i := by
    simp [evalMatrixWord, generatorNat, i.property]
  rw [hp, hm] at h
  exact h

end C126YoungOrthogonal
