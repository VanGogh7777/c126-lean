module

public import LeanPool.C126.C126TopCosetUniqueness

@[expose] public section


/-! Descent facts in one fixed ambient permutation type. -/
namespace C126YoungOrthogonal

theorem smallWord_valid_lower {m : ℕ} {h : List ℕ}
    (hh : SmallWord m h) : ValidWord (m - 1) h := by
  intro i hi
  have := hh i hi
  omega

theorem coset_eval_prefix_eq {N m k : ℕ} (hm : m ≤ N) (h0 : 0 < m)
    (hk : k < m) (h₁ h₂ : List ℕ)
    (he : evalWord N (h₁ ++ topWord m k) =
      evalWord N (h₂ ++ topWord m k)) :
    evalWord N h₁ = evalWord N h₂ := by
  rw [evalWord_append, evalWord_append] at he
  exact mul_right_cancel he

theorem coxeterEq_mono {n m : ℕ} (hn : n ≤ m)
    {u v : List ℕ} (h : CoxeterEq n u v) : CoxeterEq m u v := by
  induction h with
  | refl w => exact CoxeterEq.refl w
  | symm h ih => exact CoxeterEq.symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact CoxeterEq.trans ih₁ ih₂
  | context p q h ih => exact CoxeterEq.context p q ih
  | involution i hi => exact CoxeterEq.involution i (by omega)
  | distant i k hi hk hfar => exact CoxeterEq.distant i k (by omega) (by omega) hfar
  | braid i hi => exact CoxeterEq.braid i (by omega)


/-- The coset normal form and fixed-ambient uniqueness reduce full presentation
completeness to permutation soundness of the Coxeter generators. -/
theorem bounded_complete_of_sound (N : ℕ)
    (hsound : ∀ m, m ≤ N → ∀ u v : List ℕ,
      CoxeterEq m u v → evalWord N u = evalWord N v) :
    ∀ m, m ≤ N → ∀ u v : List ℕ,
      ValidWord m u → ValidWord m v →
      evalWord N u = evalWord N v → CoxeterEq m u v := by
  intro m
  induction m with
  | zero =>
      intro hm u v hu hv he
      have hu0 : u = [] := by
        cases u with
        | nil => rfl
        | cons i t =>
            have hi := hu i (by simp)
            omega
      have hv0 : v = [] := by
        cases v with
        | nil => rfl
        | cons i t =>
            have hi := hv i (by simp)
            omega
      subst u
      subst v
      exact CoxeterEq.refl []
  | succ m ih =>
      intro hm u v hu hv he
      obtain ⟨h₁,k₁,hh₁,hk₁,hr₁⟩ :=
        validWord_coset_normal_form (m+1) (by omega) u hu
      obtain ⟨h₂,k₂,hh₂,hk₂,hr₂⟩ :=
        validWord_coset_normal_form (m+1) (by omega) v hv
      have hen₁ := hsound (m+1) hm u (h₁ ++ topWord (m+1) k₁) hr₁
      have hen₂ := hsound (m+1) hm v (h₂ ++ topWord (m+1) k₂) hr₂
      have hcoset : evalWord N (h₁ ++ topWord (m+1) k₁) =
          evalWord N (h₂ ++ topWord (m+1) k₂) := by
        exact hen₁.symm.trans (he.trans hen₂)
      have hk : k₁ = k₂ :=
        topCoset_unique hm (by omega) hk₁ hk₂ h₁ h₂ hh₁ hh₂ hcoset
      subst k₂
      have hprefix : evalWord N h₁ = evalWord N h₂ :=
        coset_eval_prefix_eq hm (by omega) hk₁ h₁ h₂ hcoset
      have hrel0 : CoxeterEq m h₁ h₂ :=
        ih (by omega) h₁ h₂ (smallWord_valid_lower hh₁)
          (smallWord_valid_lower hh₂) hprefix
      have hrel : CoxeterEq (m+1)
          (h₁ ++ topWord (m+1) k₁) (h₂ ++ topWord (m+1) k₁) := by
        simpa using CoxeterEq.context ([] : List ℕ) (topWord (m+1) k₁)
          (coxeterEq_mono (by omega : m ≤ m+1) hrel0)
      exact CoxeterEq.trans hr₁ (CoxeterEq.trans hrel (CoxeterEq.symm hr₂))

end C126YoungOrthogonal
