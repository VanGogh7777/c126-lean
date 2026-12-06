module

public import LeanPool.C126.C126YoungRepLaw

@[expose] public section


noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

private lemma swapRel_content_next {n : ℕ} {lam : Shape n}
    (i : Adj n) (U T : Tableau lam) (h : SwapRel i U T) :
    content U (next i) = content T i.val := by
  have hnext := congrArg (fun e : Fin n ≃ Cell lam => e (next i)) h
  have hn : U.val (next i) = T.val i.val := by
    simpa [SwapRel, adjPerm, Equiv.trans_apply] using hnext
  simp [content, hn]

private lemma content_gap_cast {n : ℕ} {lam : Shape n}
    (i : Adj n) (T : Tableau lam) :
    (gap T i : ℂ) = (content T (next i) : ℂ) - (content T i.val : ℂ) := by
  simp [gap, Int.cast_sub]

/-- Literal P3 affine relation, retaining illegal swaps. -/
theorem young_generator_content_affine {n : ℕ} (lam : Shape n) (i : Adj n) :
    generator lam i * Matrix.diagonal (fun T : Tableau lam => (content T i.val : ℂ)) + 1 =
      Matrix.diagonal (fun T : Tableau lam => (content T (next i) : ℂ)) *
        generator lam i := by
  classical
  ext U T
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hEq : U = T
  · subst U
    have hs : ¬ SwapRel i T T := by
      intro h
      exact (swapRel_ne i h) rfl
    have hg : (gap T i : ℂ) ≠ 0 := by
      exact_mod_cast gap_ne_zero T i
    simp only [Matrix.one_apply, generator, ite_true, if_neg hs, add_zero]
    field_simp [hg]
    rw [content_gap_cast i T]
    ring
  · have hOne : (1 : Matrix (Tableau lam) (Tableau lam) ℂ) U T = 0 := by
      simp [Matrix.one_apply, hEq]
    rw [hOne, add_zero]
    by_cases hs : SwapRel i U T
    · have hc := swapRel_content_next i U T hs
      simp only [generator, if_neg hEq, zero_add, if_pos hs, hc]
      ring
    · simp [generator, hEq, hs]

theorem young_generator_content_conjugate {n : ℕ} (lam : Shape n) (i : Adj n) :
    generator lam i *
        Matrix.diagonal (fun T : Tableau lam => (content T i.val : ℂ)) *
        generator lam i + generator lam i =
      Matrix.diagonal (fun T : Tableau lam => (content T (next i) : ℂ)) := by
  have h := young_generator_content_affine lam i
  calc
    generator lam i *
        Matrix.diagonal (fun T : Tableau lam => (content T i.val : ℂ)) *
        generator lam i + generator lam i =
      (generator lam i *
          Matrix.diagonal (fun T : Tableau lam => (content T i.val : ℂ)) + 1) *
        generator lam i := by simp [add_mul]
    _ = (Matrix.diagonal (fun T : Tableau lam => (content T (next i) : ℂ)) *
        generator lam i) * generator lam i := by rw [h]
    _ = Matrix.diagonal (fun T : Tableau lam => (content T (next i) : ℂ)) := by
      rw [mul_assoc, generator_sq, mul_one]

private theorem jucys_filter {n : ℕ} (lam : Shape n) (k : Fin n) :
    jucys lam k =
      (Finset.univ.filter (fun r : Fin n => r < k)).sum
        (fun r => youngRep lam (Equiv.swap r k)) := by
  classical
  simp [jucys, Finset.sum_filter]

private theorem jucys_index_set_next {n : ℕ} (i : Adj n) :
    Finset.univ.filter (fun r : Fin n => r < next i) =
      insert i.val (Finset.univ.filter (fun r : Fin n => r < i.val)) := by
  classical
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  change (r.val < i.val.val + 1) ↔
    (r.val = i.val.val ∨ r.val < i.val.val)
  omega

private theorem adj_conj_swap {n : ℕ} (i : Adj n) (r : Fin n)
    (hr : r < i.val) :
    adjPerm i * Equiv.swap r i.val * adjPerm i =
      Equiv.swap r (next i) := by
  have hrne : r ≠ i.val := ne_of_lt hr
  have hrnext : r ≠ next i := ne_of_lt (lt_trans hr (by
    change i.val.val < i.val.val + 1
    omega))
  simpa only [adjPerm, Equiv.swap_comm] using
    (Equiv.swap_mul_swap_mul_swap
      (x := r) (y := i.val) (z := next i) hrne hrnext)

/-- Source Y16, with the literal finite transposition sum and P3 matrices. -/
theorem jucys_recurrence {n : ℕ} (lam : Shape n) (i : Adj n) :
    jucys lam (next i) =
      generator lam i * jucys lam i.val * generator lam i + generator lam i := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r < i.val)
  have hnot : i.val ∉ s := by simp [s]
  have hconj (r : Fin n) (hr : r ∈ s) :
      generator lam i * youngRep lam (Equiv.swap r i.val) * generator lam i =
        youngRep lam (Equiv.swap r (next i)) := by
    have hri : r < i.val := (Finset.mem_filter.mp hr).2
    rw [← youngRep_adjacent, ← youngRep_mul, ← youngRep_mul,
      adj_conj_swap i r hri]
  calc
    jucys lam (next i) =
        youngRep lam (Equiv.swap i.val (next i)) +
          s.sum (fun r => youngRep lam (Equiv.swap r (next i))) := by
      rw [jucys_filter, jucys_index_set_next, Finset.sum_insert hnot]
    _ = generator lam i +
          s.sum (fun r => generator lam i * youngRep lam (Equiv.swap r i.val) *
            generator lam i) := by
      change youngRep lam (adjPerm i) +
          s.sum (fun r => youngRep lam (Equiv.swap r (next i))) = _
      rw [youngRep_adjacent]
      congr 1
      exact Finset.sum_congr rfl (fun r hr => (hconj r hr).symm)
    _ = generator lam i * jucys lam i.val * generator lam i + generator lam i := by
      rw [jucys_filter]
      simp only [s, Finset.mul_sum, Finset.sum_mul]
      abel

private theorem content_zero_label {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (k : Fin n) (hk : k.val = 0) : content T k = 0 := by
  let z : Fin n := ⟨0, by omega⟩
  have hz0 : z.val = 0 := rfl
  let x : Cell lam := T.val k
  have hz : (z, z) ∈ lam.val := by
    exact lam.property.2 x.val x.property (z, z) (by change z ≤ x.val.1; omega)
      (by change z ≤ x.val.2; omega)
  let origin : Cell lam := ⟨(z, z), hz⟩
  have hle : T.val.symm origin ≤ k := by
    simpa [x] using T.property origin x
      (by change z ≤ x.val.1; omega) (by change z ≤ x.val.2; omega)
  have heq : T.val.symm origin = k := by
    apply Fin.ext
    have hlev := hle
    change (T.val.symm origin).val ≤ k.val at hlev
    omega
  have hx : T.val k = origin := by
    simpa using (congrArg T.val heq).symm
  simp [content, hx, origin, z]

private theorem jucys_zero_label {n : ℕ} (lam : Shape n)
    (k : Fin n) (hk : k.val = 0) : jucys lam k = 0 := by
  classical
  simp [jucys, Fin.lt_iff_val_lt_val, hk]

/-- Source C11/Y18 for the literal Young representation, no irreducibility assumed. -/
theorem jucys_diagonal {n : ℕ} (lam : Shape n) (k : Fin n) :
    jucys lam k = Matrix.diagonal (fun T : Tableau lam => (content T k : ℂ)) := by
  have hind (m : ℕ) : ∀ k : Fin n, k.val = m →
      jucys lam k = Matrix.diagonal (fun T : Tableau lam => (content T k : ℂ)) := by
    induction m with
    | zero =>
        intro k hk
        rw [jucys_zero_label lam k hk]
        have hz : (fun T : Tableau lam => (content T k : ℂ)) = 0 := by
          funext T
          simp [content_zero_label T k hk]
        rw [hz]
        simp
    | succ m ih =>
        intro k hk
        have hmn : m + 1 < n := by omega
        let i : Adj n := ⟨⟨m, by omega⟩, by simpa using hmn⟩
        have hi : i.val.val = m := rfl
        have hknext : k = next i := by
          apply Fin.ext
          simpa [next, i] using hk
        rw [hknext]
        calc
          jucys lam (next i) =
              generator lam i * jucys lam i.val * generator lam i +
                generator lam i := jucys_recurrence lam i
          _ = generator lam i *
                Matrix.diagonal (fun T : Tableau lam => (content T i.val : ℂ)) *
                generator lam i + generator lam i := by rw [ih i.val hi]
          _ = Matrix.diagonal (fun T : Tableau lam => (content T (next i) : ℂ)) :=
                young_generator_content_conjugate lam i
  exact hind k.val k rfl

#print axioms C126YoungOrthogonal.jucys_filter
#print axioms C126YoungOrthogonal.jucys_index_set_next
#print axioms C126YoungOrthogonal.adj_conj_swap
#print axioms C126YoungOrthogonal.content_zero_label
#print axioms C126YoungOrthogonal.jucys_zero_label
end C126YoungOrthogonal
