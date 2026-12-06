module

public import LeanPool.C126.C126CoxeterSound

@[expose] public section


/-! Valid-word Coxeter presentation for the literal adjacent-swap evaluator. -/
namespace C126YoungOrthogonal

theorem evalWord_eq_iff_coxeter {n : ℕ} (u v : List ℕ)
    (hu : ValidWord n u) (hv : ValidWord n v) :
    evalWord n u = evalWord n v ↔ CoxeterEq n u v := by
  constructor
  · intro he
    exact bounded_complete_of_sound n (coxeterEq_eval_sound n)
      n le_rfl u v hu hv he
  · intro h
    exact coxeterEq_eval_sound n n le_rfl u v h

end C126YoungOrthogonal
