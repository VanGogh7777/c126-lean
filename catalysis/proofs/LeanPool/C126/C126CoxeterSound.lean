module

public import LeanPool.C126.C126CosetDescent

@[expose] public section


/-! Coxeter relation soundness in one fixed ambient finite permutation type. -/
namespace C126YoungOrthogonal

private theorem fin_ne_of_val_ne {n : ℕ} (i j : Fin n) (h : i.val ≠ j.val) : i ≠ j := by
  intro e
  exact h (congrArg Fin.val e)

theorem adjNat_distant (N i k : ℕ) (hi : i + 1 < N) (hk : k + 1 < N)
    (hfar : i + 1 < k ∨ k + 1 < i) :
    adjNat N i * adjNat N k = adjNat N k * adjNat N i := by
  let a : Fin N := ⟨i, by omega⟩
  let b : Fin N := ⟨i + 1, hi⟩
  let c : Fin N := ⟨k, by omega⟩
  let d : Fin N := ⟨k + 1, hk⟩
  have hdistinct : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    constructor
    · constructor
      · exact fin_ne_of_val_ne a b (by dsimp [a, b]; omega)
      constructor
      · exact fin_ne_of_val_ne a c (by dsimp [a, c]; omega)
      · exact fin_ne_of_val_ne a d (by dsimp [a, d]; omega)
    constructor
    · constructor
      · exact fin_ne_of_val_ne b c (by dsimp [b, c]; omega)
      · exact fin_ne_of_val_ne b d (by dsimp [b, d]; omega)
    · exact ⟨fin_ne_of_val_ne c d (by dsimp [c, d]; omega), by simp⟩
  have hc := (Equiv.Perm.disjoint_swap_swap hdistinct).commute.eq
  simpa [adjNat, hi, hk, a, b, c, d] using hc

theorem adjNat_braid (N i : ℕ) (hi : i + 2 < N) :
    adjNat N i * adjNat N (i+1) * adjNat N i =
      adjNat N (i+1) * adjNat N i * adjNat N (i+1) := by
  let a : Fin N := ⟨i, by omega⟩
  let b : Fin N := ⟨i+1, by omega⟩
  let c : Fin N := ⟨i+2, hi⟩
  have hca : c ≠ a := fin_ne_of_val_ne c a (by dsimp [c,a]; omega)
  have hcb : c ≠ b := fin_ne_of_val_ne c b (by dsimp [c,b]; omega)
  have hab : a ≠ b := fin_ne_of_val_ne a b (by dsimp [a,b]; omega)
  have hac : a ≠ c := fin_ne_of_val_ne a c (by dsimp [a,c]; omega)
  have hl : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
    simpa [Equiv.swap_comm b a, Equiv.swap_comm c b] using
      (Equiv.swap_mul_swap_mul_swap (x := c) (y := b) (z := a) hcb hca)
  have hr : Equiv.swap b c * Equiv.swap a b * Equiv.swap b c = Equiv.swap c a := by
    exact Equiv.swap_mul_swap_mul_swap (x := a) (y := b) (z := c) hab hac
  simpa [adjNat, show i + 1 < N by omega, hi, a, b, c] using
    hl.trans (by simpa [Equiv.swap_comm a c] using hr.symm)

theorem coxeterEq_eval_sound (N : ℕ) :
    ∀ m, m ≤ N → ∀ u v : List ℕ,
      CoxeterEq m u v → evalWord N u = evalWord N v := by
  intro m hm u v h
  induction h with
  | refl w => rfl
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  | context p q h ih => simpa only [evalWord_append, ih]
  | involution i hi =>
      simpa only [evalWord_cons, evalWord_nil, mul_one] using adjNat_self_mul N i
  | distant i k hi hk hfar =>
      simpa only [evalWord_cons, evalWord_nil, mul_one] using
        adjNat_distant N i k (by omega) (by omega) hfar
  | braid i hi =>
      simpa only [evalWord_cons, evalWord_nil, mul_one, mul_assoc] using
        adjNat_braid N i (by omega)

theorem coxeterEq_bubbleWord {n : ℕ} {w : List ℕ} (hw : ValidWord n w) :
    CoxeterEq n w (bubbleWord (evalWord n w)) := by
  apply bounded_complete_of_sound n (coxeterEq_eval_sound n) n le_rfl w
    (bubbleWord (evalWord n w)) hw (bubbleWord_valid _)
  exact (bubbleWord_eval _).symm

end C126YoungOrthogonal
