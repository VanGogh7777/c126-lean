module

public import LeanPool.C126.C126ValidWordPresentation

@[expose] public section


/-! The source Y11 table induces a concrete right-coset normal form for every
valid adjacent-generator word.  This is one half of the n! presentation bound;
the uniqueness/descent of the representative still requires proof. -/

namespace C126YoungOrthogonal

def SmallWord (n : ℕ) (w : List ℕ) : Prop :=
  ∀ i ∈ w, i + 2 < n

theorem topWord_last_empty (n : ℕ) (hn : 0 < n) :
    topWord n (n - 1) = [] := by
  simp [topWord]

theorem validWord_coset_normal_form (n : ℕ) (hn : 0 < n) (w : List ℕ)
    (hw : ValidWord n w) :
    ∃ (h : List ℕ) (k : ℕ), SmallWord n h ∧ k < n ∧
      CoxeterEq n w (h ++ topWord n k) := by
  induction w using List.reverseRecOn with
  | nil =>
      refine ⟨[], n - 1, ?_, by omega, ?_⟩
      · intro i hi; simp at hi
      · simpa [topWord_last_empty n hn] using CoxeterEq.refl ([] : List ℕ)
  | append_singleton w i ih =>
      have hw' : ValidWord n w := by
        intro j hj
        exact hw j (by simp [hj])
      have hi : i + 1 < n := hw i (by simp)
      obtain ⟨h, k, hh, hk, hrel⟩ := ih hw'
      have happ : CoxeterEq n (w ++ [i]) ((h ++ topWord n k) ++ [i]) :=
        coxeterEq_append_right hrel [i]
      by_cases hfar : i + 1 < k
      · refine ⟨h ++ [i], k, ?_, hk, CoxeterEq.trans happ ?_⟩
        · intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · exact hh j hj
          · simp only [List.mem_singleton] at hj
            subst j
            omega
        · simpa [List.append_assoc] using
            (CoxeterEq.context h ([] : List ℕ)
              (topWord_rmul_far n k i hk hfar))
      · by_cases hprev : i + 1 = k
        · refine ⟨h, k - 1, hh, by omega, CoxeterEq.trans happ ?_⟩
          have hkpos : 0 < k := by omega
          have hieq : i = k - 1 := by omega
          have hrel' : CoxeterEq n (topWord n k ++ [i]) (topWord n (k - 1)) := by
            simpa only [hieq] using topWord_rmul_prev n k hkpos hk
          simpa [List.append_assoc] using
            (CoxeterEq.context h ([] : List ℕ) hrel')
        · by_cases hsame : i = k
          · refine ⟨h, k + 1, hh, by omega, CoxeterEq.trans happ ?_⟩
            have hrel' : CoxeterEq n (topWord n k ++ [i]) (topWord n (k + 1)) := by
              simpa only [hsame] using topWord_rmul_same n k (by omega)
            simpa [List.append_assoc] using
              (CoxeterEq.context h ([] : List ℕ) hrel')
          · refine ⟨h ++ [i - 1], k, ?_, hk, CoxeterEq.trans happ ?_⟩
            · intro j hj
              rcases List.mem_append.mp hj with hj | hj
              · exact hh j hj
              · simp only [List.mem_singleton] at hj
                subst j
                omega
            · have hki : k < i := by omega
              simpa [List.append_assoc] using
                (CoxeterEq.context h ([] : List ℕ)
                  (topWord_rmul_high n k i hki hi))


end C126YoungOrthogonal
