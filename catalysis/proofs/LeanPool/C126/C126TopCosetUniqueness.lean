module

public import LeanPool.C126.C126ValidWordCosetNormalForm

@[expose] public section


/-! The top coset is determined by the preimage of the top position in one
fixed ambient permutation type. This is the missing uniqueness half of Y11.
No Coxeter completeness or Young representation law is assumed. -/

namespace C126YoungOrthogonal

theorem topWord_eval_start {N m k : ℕ} (hm : m ≤ N) (h0 : 0 < m) (hk : k < m) :
    evalWord N (topWord m k) ⟨k, by omega⟩ = ⟨m - 1, by omega⟩ := by
  have hsum : k + (m - 1 - k) = m - 1 := by omega
  have hend : evalWord N (List.range' k (m - 1 - k)) ⟨m - 1, by omega⟩ =
      ⟨k, by omega⟩ := by
    convert range_eval_end k (m - 1 - k) (by omega : k + (m - 1 - k) < N) using 1
    apply congrArg (evalWord N (List.range' k (m - 1 - k)))
    apply Fin.ext
    exact hsum.symm
  have hinv : (evalWord N (List.range' k (m - 1 - k)))⁻¹ ⟨k, by omega⟩ =
      ⟨m - 1, by omega⟩ := by
    apply (evalWord N (List.range' k (m - 1 - k))).injective
    simpa using hend.symm
  simpa [topWord, evalWord_reverse] using hinv

theorem adjNat_fixes_top {N m i : ℕ} (hm : m ≤ N) (h0 : 0 < m)
    (hi : i + 2 < m) :
    adjNat N i ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
  unfold adjNat
  split
  · apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have hv : m - 1 = i := by
        simpa only [Fin.val_mk] using congrArg Fin.val he
      omega
    · intro he
      have hv : m - 1 = i + 1 := by
        simpa only [Fin.val_mk] using congrArg Fin.val he
      omega
  · rfl

theorem smallWord_eval_fixes_top {N m : ℕ} (hm : m ≤ N) (h0 : 0 < m)
    (h : List ℕ) (hh : SmallWord m h) :
    evalWord N h ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
  induction h with
  | nil => simp
  | cons i t ih =>
      have hi : i + 2 < m := hh i (by simp)
      have ht : SmallWord m t := by
        intro j hj
        exact hh j (by simp [hj])
      simp only [evalWord_cons, Equiv.Perm.mul_apply]
      rw [ih ht]
      exact adjNat_fixes_top hm h0 hi

theorem coset_eval_start {N m k : ℕ} (hm : m ≤ N) (h0 : 0 < m) (hk : k < m)
    (h : List ℕ) (hh : SmallWord m h) :
    evalWord N (h ++ topWord m k) ⟨k, by omega⟩ = ⟨m - 1, by omega⟩ := by
  rw [evalWord_append, Equiv.Perm.mul_apply, topWord_eval_start hm h0 hk]
  exact smallWord_eval_fixes_top hm h0 h hh

theorem topCoset_unique {N m k₁ k₂ : ℕ} (hm : m ≤ N) (h0 : 0 < m)
    (hk₁ : k₁ < m) (hk₂ : k₂ < m)
    (h₁ h₂ : List ℕ) (hh₁ : SmallWord m h₁) (hh₂ : SmallWord m h₂)
    (he : evalWord N (h₁ ++ topWord m k₁) =
      evalWord N (h₂ ++ topWord m k₂)) : k₁ = k₂ := by
  have e₁ := coset_eval_start hm h0 hk₁ h₁ hh₁
  have e₂ := coset_eval_start hm h0 hk₂ h₂ hh₂
  have hv : (⟨k₁, by omega⟩ : Fin N) = ⟨k₂, by omega⟩ := by
    apply (evalWord N (h₂ ++ topWord m k₂)).injective
    calc
      evalWord N (h₂ ++ topWord m k₂) ⟨k₁, by omega⟩ =
          evalWord N (h₁ ++ topWord m k₁) ⟨k₁, by omega⟩ := by rw [he]
      _ = ⟨m - 1, by omega⟩ := e₁
      _ = evalWord N (h₂ ++ topWord m k₂) ⟨k₂, by omega⟩ := e₂.symm
  exact congrArg Fin.val hv

end C126YoungOrthogonal
