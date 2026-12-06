module

public import LeanPool.C126.C126YoungOrthogonalDefinitions

@[expose] public section


/-!
# Correctness of the literal deterministic bubble word

Source: imported C126 CORE DRE5 `YOUNG_P3_COMPLETE_PROOF.md`, section 4,
algorithm and Y12. The saved `bubbleSortStep` and `bubbleWord` definitions
are unchanged. The maintained fixed-suffix invariant forces the preimage of
the current label to lie at or below that label. The ascending adjacent-swap
interval moves that label into position and leaves the larger labels fixed.
Bookkeeping and involution reversal recover the input permutation, including
ambient sizes zero and one. This proves valid adjacent-word surjectivity,
not the converse Coxeter presentation or the Young representation laws.
-/

noncomputable section
namespace C126YoungOrthogonal
attribute [local instance] Classical.propDecidable

@[simp] theorem evalWord_nil (n : ℕ) : evalWord n [] = 1 := by simp [evalWord]
@[simp] theorem evalWord_cons (n i : ℕ) (w : List ℕ) :
    evalWord n (i :: w) = adjNat n i * evalWord n w := by simp [evalWord]
@[simp] theorem evalWord_append (n : ℕ) (u v : List ℕ) :
    evalWord n (u ++ v) = evalWord n u * evalWord n v := by simp [evalWord]

theorem adjNat_self_mul (n i : ℕ) : adjNat n i * adjNat n i = 1 := by
  unfold adjNat
  split <;> simp

theorem evalWord_reverse (n : ℕ) (w : List ℕ) :
    evalWord n w.reverse = (evalWord n w)⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons, evalWord_append, evalWord_cons, evalWord_nil, mul_one, ih,
      mul_inv_rev]
    have hi : (adjNat n i)⁻¹ = adjNat n i := (inv_eq_iff_mul_eq_one).2 (adjNat_self_mul n i)
    rw [hi]

theorem foldl_adjNat (n : ℕ) (w : List ℕ) (g : Equiv.Perm (Fin n)) :
    w.foldl (fun a i => a * adjNat n i) g = g * evalWord n w := by
  induction w generalizing g with
  | nil => simp
  | cons i w ih => simp only [List.foldl_cons, ih, evalWord_cons, mul_assoc]

theorem step_valid {n : ℕ} (st : Equiv.Perm (Fin n) × List ℕ) (k : Fin n)
    (hs : ValidWord n st.2) : ValidWord n (bubbleSortStep st k).2 := by
  intro i hi
  simp only [bubbleSortStep, List.mem_append] at hi
  rcases hi with hi | hi
  · exact hs i hi
  · have h := List.mem_range'.mp hi
    omega

theorem fold_valid {n : ℕ} (ks : List (Fin n))
    (st : Equiv.Perm (Fin n) × List ℕ) (hs : ValidWord n st.2) :
    ValidWord n (ks.foldl bubbleSortStep st).2 := by
  induction ks generalizing st with
  | nil => exact hs
  | cons k ks ih => exact ih _ (step_valid st k hs)

theorem bubbleWord_valid {n : ℕ} (g : Equiv.Perm (Fin n)) :
    ValidWord n (bubbleWord g) := by
  intro i hi
  apply fold_valid (List.finRange n).reverse (g, []) (by simp [ValidWord]) i
  simpa [bubbleWord] using hi

-- The ascending swap interval carries its right endpoint to its left endpoint.
theorem range_eval_end {n : ℕ} (p m : ℕ) (h : p + m < n) :
    evalWord n (List.range' p m) ⟨p+m,h⟩ = ⟨p,by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat]
    simp only [Nat.one_mul, evalWord_append, evalWord_cons, evalWord_nil, mul_one,
      Equiv.Perm.mul_apply]
    have ha : adjNat n (p+m) ⟨p+(m+1),h⟩ = ⟨p+m,by omega⟩ := by
      simp only [adjNat, dite_eq_left (by omega : p+m+1<n)]
      convert Equiv.swap_apply_right (⟨p+m,by omega⟩ : Fin n) ⟨p+m+1,by omega⟩ using 1
    rw [ha]
    exact ih (by omega)

theorem range_eval_above {n : ℕ} (p m : ℕ) (x : Fin n) (hx : p+m < x.val) :
    evalWord n (List.range' p m) x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat]
    simp only [Nat.one_mul, evalWord_append, evalWord_cons, evalWord_nil, mul_one,
      Equiv.Perm.mul_apply]
    have hix : p+m+1 < x.val := by omega
    have ha : adjNat n (p+m) x = x := by
      unfold adjNat
      split
      · apply Equiv.swap_apply_of_ne_of_ne <;> intro he
        · have hv : x.val = p+m := congrArg Fin.val he
          omega
        · have hv : x.val = p+m+1 := congrArg Fin.val he
          omega
      · rfl
    rw [ha]
    exact ih (by omega)

/-- All positions at or above the next boundary have already been sorted. -/
def FixesFrom {n : ℕ} (g : Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  ∀ x : Fin n, m ≤ x.val → g x = x

theorem step_fixesFrom {n : ℕ} (st : Equiv.Perm (Fin n) × List ℕ) (k : Fin n)
    (hs : FixesFrom st.1 (k.val+1)) :
    FixesFrom (bubbleSortStep st k).1 k.val := by
  let p := (st.1.symm k).val
  have hp : p ≤ k.val := by
    by_contra hh
    have hf := hs (st.1.symm k) (by omega)
    have he : st.1.symm k = k := hf.symm.trans (st.1.apply_symm_apply k)
    have hev := congrArg Fin.val he
    omega
  have hsum : p + (k.val-p) = k.val := by omega
  have hend : evalWord n (List.range' p (k.val-p)) k = st.1.symm k := by
    convert range_eval_end p (k.val-p) (by omega : p+(k.val-p)<n) using 1
    · apply congrArg (evalWord n (List.range' p (k.val-p)))
      apply Fin.ext
      exact hsum.symm
  intro x hx
  change (List.range' p (k.val-p)).foldl (fun g i => g * adjNat n i) st.1 x = x
  rw [foldl_adjNat, Equiv.Perm.mul_apply]
  rcases eq_or_lt_of_le hx with he | he
  · have hxk : x = k := Fin.ext he.symm
    rw [hxk, hend, Equiv.apply_symm_apply]
  · rw [range_eval_above p (k.val-p) x (by omega)]
    exact hs x (by omega)

/-- Bookkeeping uses right multiplication in the saved algorithm. -/
theorem step_accounting {n : ℕ} (st : Equiv.Perm (Fin n) × List ℕ)
    (g : Equiv.Perm (Fin n)) (k : Fin n) (hs : st.1 = g * evalWord n st.2) :
    (bubbleSortStep st k).1 = g * evalWord n (bubbleSortStep st k).2 := by
  simp only [bubbleSortStep, foldl_adjNat, evalWord_append]
  rw [hs, mul_assoc]

theorem fold_accounting {n : ℕ} (ks : List (Fin n))
    (st : Equiv.Perm (Fin n) × List ℕ) (g : Equiv.Perm (Fin n))
    (hs : st.1 = g * evalWord n st.2) :
    (ks.foldl bubbleSortStep st).1 = g * evalWord n (ks.foldl bubbleSortStep st).2 := by
  induction ks generalizing st with
  | nil => exact hs
  | cons k ks ih => exact ih _ (step_accounting st g k hs)

/-- The first m indices, embedded in the fixed ambient permutation type. -/
def lowerIndices (n m : ℕ) (h : m ≤ n) : List (Fin n) :=
  (List.finRange m).map (fun i => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n))

theorem lowerIndices_succ (n m : ℕ) (h : m+1 ≤ n) :
    lowerIndices n (m+1) h = lowerIndices n m (by omega) ++ [⟨m,by omega⟩] := by
  simp only [lowerIndices, List.finRange_succ_last, List.map_append, List.map_map,
    List.map_singleton]
  rfl

/-- Descending processing turns a fixed suffix starting at m into the identity. -/
theorem fold_lower_fixes {n : ℕ} (m : ℕ) (h : m ≤ n)
    (st : Equiv.Perm (Fin n) × List ℕ) (hs : FixesFrom st.1 m) :
    FixesFrom ((lowerIndices n m h).reverse.foldl bubbleSortStep st).1 0 := by
  induction m generalizing st with
  | zero => simpa [lowerIndices] using hs
  | succ m ih =>
    rw [lowerIndices_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ih (by omega) _ (step_fixesFrom st ⟨m,by omega⟩ hs)

theorem bubbleWord_eval {n : ℕ} (g : Equiv.Perm (Fin n)) :
    evalWord n (bubbleWord g) = g := by
  let st := (List.finRange n).reverse.foldl bubbleSortStep (g, [])
  have hl : lowerIndices n n le_rfl = List.finRange n := by
    simp only [lowerIndices]
    have hf : (fun i : Fin n => (⟨i.val,lt_of_lt_of_le i.isLt le_rfl⟩ : Fin n)) = id := rfl
    rw [hf, List.map_id]
  have hfix : FixesFrom st.1 0 := by
    have hh := fold_lower_fixes n le_rfl (g, []) (by
      intro x hx
      omega)
    simpa [st,hl] using hh
  have hst : st.1 = 1 := by
    apply Equiv.ext
    intro x
    exact hfix x (Nat.zero_le _)
  have ha : st.1 = g * evalWord n st.2 :=
    fold_accounting (List.finRange n).reverse (g, []) g (by simp)
  change evalWord n st.2.reverse = g
  rw [evalWord_reverse]
  have he : g * evalWord n st.2 = 1 := ha.symm.trans hst
  exact mul_eq_one_iff_inv_eq'.mp he

end C126YoungOrthogonal
