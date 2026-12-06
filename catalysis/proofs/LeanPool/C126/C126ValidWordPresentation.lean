module

public import LeanPool.C126.C126YoungBubbleWord

@[expose] public section


/-! Central word-inverse cancellation needed by the source's type-A presentation
argument.  This does not assume the missing Coxeter completeness theorem. -/

namespace C126YoungOrthogonal

theorem coxeterEq_append_right {n : ℕ} {u v : List ℕ}
    (h : CoxeterEq n u v) (q : List ℕ) :
    CoxeterEq n (u ++ q) (v ++ q) := by
  simpa using (CoxeterEq.context ([] : List ℕ) q h)

theorem coxeterEq_append_left {n : ℕ} {u v : List ℕ}
    (p : List ℕ) (h : CoxeterEq n u v) :
    CoxeterEq n (p ++ u) (p ++ v) := by
  simpa using (CoxeterEq.context p ([] : List ℕ) h)

theorem coxeterEq_word_reverse_right {n : ℕ} (w : List ℕ)
    (hw : ValidWord n w) : CoxeterEq n (w ++ w.reverse) [] := by
  induction w with
  | nil => simpa using CoxeterEq.refl ([] : List ℕ)
  | cons i t ih =>
      have hi : i + 1 < n := hw i (by simp)
      have ht : ValidWord n t := by
        intro j hj
        exact hw j (by simp [hj])
      have hmiddle := CoxeterEq.context [i] [i] (ih ht)
      have hlast : CoxeterEq n ([i] ++ ([] : List ℕ) ++ [i]) [] := by
        simpa using CoxeterEq.involution i hi
      have hfirst : CoxeterEq n ((i :: t) ++ (i :: t).reverse)
          ([i] ++ ([] : List ℕ) ++ [i]) := by
        simpa [List.reverse_cons, List.append_assoc] using hmiddle
      exact CoxeterEq.trans hfirst hlast

theorem coxeterEq_word_reverse_left {n : ℕ} (w : List ℕ)
    (hw : ValidWord n w) : CoxeterEq n (w.reverse ++ w) [] := by
  have hr : ValidWord n w.reverse := by
    intro i hi
    exact hw i (by simpa using hi)
  simpa using coxeterEq_word_reverse_right w.reverse hr

theorem coxeterEq_cancel_word_reverse {n : ℕ} (p w q : List ℕ)
    (hw : ValidWord n w) :
    CoxeterEq n (p ++ w ++ w.reverse ++ q) (p ++ q) := by
  simpa [List.append_assoc] using
    (CoxeterEq.context p q (coxeterEq_word_reverse_right w hw))

theorem coxeterEq_cancel_reverse_word {n : ℕ} (p w q : List ℕ)
    (hw : ValidWord n w) :
    CoxeterEq n (p ++ w.reverse ++ w ++ q) (p ++ q) := by
  simpa [List.append_assoc] using
    (CoxeterEq.context p q (coxeterEq_word_reverse_left w hw))

/-- Zero-based source Y11 right-coset representative `s_(n-2) ... s_k`. -/
def topWord (n k : ℕ) : List ℕ := (List.range' k (n - 1 - k)).reverse

theorem topWord_step (n k : ℕ) (hk : k + 1 < n) :
    topWord n k = topWord n (k + 1) ++ [k] := by
  have hlen : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
  unfold topWord
  rw [hlen, List.range'_succ]
  simp [List.reverse_cons]

theorem topWord_rmul_same (n k : ℕ) (hk : k + 1 < n) :
    CoxeterEq n (topWord n k ++ [k]) (topWord n (k + 1)) := by
  rw [topWord_step n k hk]
  have h := CoxeterEq.context (topWord n (k + 1)) ([] : List ℕ)
    (CoxeterEq.involution k hk)
  simpa [List.append_assoc] using h

theorem topWord_rmul_prev (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    CoxeterEq n (topWord n k ++ [k - 1]) (topWord n (k - 1)) := by
  have hstep : topWord n (k - 1) = topWord n k ++ [k - 1] := by
    have hkpred : k - 1 + 1 = k := by omega
    have hh : k - 1 + 1 < n := by omega
    simpa only [hkpred] using topWord_step n (k - 1) hh
  rw [hstep]
  exact CoxeterEq.refl _

theorem coxeterEq_commute_word {n : ℕ} (w : List ℕ) (i : ℕ)
    (hw : ValidWord n w) (hi : i + 1 < n)
    (hfar : ∀ j ∈ w, j + 1 < i ∨ i + 1 < j) :
    CoxeterEq n (w ++ [i]) ([i] ++ w) := by
  induction w with
  | nil => simpa using CoxeterEq.refl [i]
  | cons j t ih =>
      have hj : j + 1 < n := hw j (by simp)
      have ht : ValidWord n t := by
        intro x hx
        exact hw x (by simp [hx])
      have htf : ∀ x ∈ t, x + 1 < i ∨ i + 1 < x := by
        intro x hx
        exact hfar x (by simp [hx])
      have h1 : CoxeterEq n ((j :: t) ++ [i]) (j :: i :: t) := by
        simpa [List.append_assoc] using
          (CoxeterEq.context [j] ([] : List ℕ) (ih ht htf))
      have h2 : CoxeterEq n (j :: i :: t) (i :: j :: t) := by
        simpa [List.append_assoc] using
          (CoxeterEq.context ([] : List ℕ) t
            (CoxeterEq.distant j i hj hi (hfar j (by simp))))
      exact CoxeterEq.trans h1 h2

theorem topWord_valid (n k : ℕ) : ValidWord n (topWord n k) := by
  intro i hi
  have hmem : i ∈ List.range' k (n - 1 - k) := by
    simpa [topWord] using hi
  rcases List.mem_range'.mp hmem with ⟨j, hj, rfl⟩
  omega

theorem topWord_lower (n k i : ℕ) (hi : i ∈ topWord n k) : k ≤ i := by
  have hmem : i ∈ List.range' k (n - 1 - k) := by
    simpa [topWord] using hi
  exact List.left_le_of_mem_range' hmem

theorem topWord_rmul_far (n k i : ℕ) (hk : k < n) (hik : i + 1 < k) :
    CoxeterEq n (topWord n k ++ [i]) ([i] ++ topWord n k) := by
  apply coxeterEq_commute_word (topWord n k) i (topWord_valid n k) (by omega)
  intro j hj
  right
  have hkj := topWord_lower n k j hj
  omega

theorem topWord_rmul_next (n k : ℕ) (hk : k + 2 < n) :
    CoxeterEq n (topWord n k ++ [k + 1]) ([k] ++ topWord n k) := by
  have h₀ : topWord n k = topWord n (k + 1) ++ [k] :=
    topWord_step n k (by omega)
  have h₁ : topWord n (k + 1) = topWord n (k + 2) ++ [k + 1] :=
    by simpa [Nat.add_assoc] using topWord_step n (k + 1) (by omega)
  have hb : CoxeterEq n
      (topWord n (k + 2) ++ [k + 1, k, k + 1])
      (topWord n (k + 2) ++ [k, k + 1, k]) := by
    simpa [List.append_assoc] using
      (CoxeterEq.context (topWord n (k + 2)) ([] : List ℕ)
        (CoxeterEq.symm (CoxeterEq.braid k hk)))
  have hc : CoxeterEq n
      (topWord n (k + 2) ++ [k, k + 1, k])
      ([k] ++ topWord n (k + 2) ++ [k + 1, k]) := by
    simpa [List.append_assoc] using
      (CoxeterEq.context ([] : List ℕ) [k + 1, k]
        (topWord_rmul_far n (k + 2) k (by omega) (by omega)))
  have hlhs : topWord n k ++ [k + 1] =
      topWord n (k + 2) ++ [k + 1, k, k + 1] := by
    simp [h₀, h₁, List.append_assoc]
  have hrhs : [k] ++ topWord n k =
      [k] ++ topWord n (k + 2) ++ [k + 1, k] := by
    simp [h₀, h₁, List.append_assoc]
  rw [hlhs, hrhs]
  exact CoxeterEq.trans hb hc

/-- The difficult fourth line of the source's Y11 right-coset table. -/
theorem topWord_rmul_high (n k i : ℕ) (hki : k < i) (hin : i + 1 < n) :
    CoxeterEq n (topWord n k ++ [i]) ([i - 1] ++ topWord n k) := by
  by_cases hnext : i = k + 1
  · subst i
    simpa [Nat.add_sub_cancel] using topWord_rmul_next n k (by omega)
  · have hstep : topWord n k = topWord n (k + 1) ++ [k] :=
      topWord_step n k (by omega)
    have hfar : CoxeterEq n (topWord n (k + 1) ++ [k, i])
        (topWord n (k + 1) ++ [i, k]) := by
      simpa [List.append_assoc] using
        (CoxeterEq.context (topWord n (k + 1)) ([] : List ℕ)
          (CoxeterEq.distant k i (by omega) hin (Or.inl (by omega))))
    have hrec : CoxeterEq n (topWord n (k + 1) ++ [i])
        ([i - 1] ++ topWord n (k + 1)) :=
      topWord_rmul_high n (k + 1) i (by omega) hin
    have hrec' : CoxeterEq n (topWord n (k + 1) ++ [i, k])
        ([i - 1] ++ topWord n (k + 1) ++ [k]) := by
      simpa [List.append_assoc] using
        (CoxeterEq.context ([] : List ℕ) [k] hrec)
    have hlhs : topWord n k ++ [i] = topWord n (k + 1) ++ [k, i] := by
      simp [hstep, List.append_assoc]
    have hrhs : [i - 1] ++ topWord n k =
        [i - 1] ++ topWord n (k + 1) ++ [k] := by
      simp [hstep, List.append_assoc]
    rw [hlhs, hrhs]
    exact CoxeterEq.trans hfar hrec'
termination_by i - k


end C126YoungOrthogonal
