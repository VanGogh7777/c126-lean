module

public import LeanPool.C126.C126YoungGeneratorAdjoint

@[expose] public section


/-!
# Literal Young-generator gap and swap facts

This module proves elementary facts from the actual finite lower-ideal shape
and standard-tableau definitions in the DRE5 P3 convention. No representation
law or coefficient orthogonality is assumed.
-/
noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

lemma label_le_of_cell_le {n : ℕ} {lam : Shape n} (T : Tableau lam)
    {j k : Fin n}
    (hr : (T.val j).val.1 ≤ (T.val k).val.1)
    (hc : (T.val j).val.2 ≤ (T.val k).val.2) : j ≤ k := by
  simpa using T.property (T.val j) (T.val k) hr hc

lemma current_ne_next {n : ℕ} (i : Adj n) : i.val ≠ next i := by
  intro h
  have := congrArg Fin.val h
  simp [next] at this

/-- A legal adjacent-label swap reverses the content difference. -/
theorem swapRel_gap_neg {n : ℕ} {lam : Shape n}
    (i : Adj n) (U T : Tableau lam) (h : SwapRel i U T) :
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

/-- Adjacent-label swap is a symmetric relation on genuine standard tableaux. -/
theorem swapRel_symm {n : ℕ} {lam : Shape n}
    (i : Adj n) (U T : Tableau lam) (h : SwapRel i U T) :
    SwapRel i T U := by
  unfold SwapRel at h ⊢
  apply Equiv.ext
  intro k
  have hh := congrArg (fun e : Fin n ≃ Cell lam => e (adjPerm i k)) h
  simpa [adjPerm, Equiv.trans_apply] using hh.symm

lemma swapRel_unique {n : ℕ} {lam : Shape n} (i : Adj n)
    {U V T : Tableau lam} (hU : SwapRel i U T) (hV : SwapRel i V T) : U = V := by
  apply Subtype.ext
  exact hU.trans hV.symm

lemma swapRel_ne {n : ℕ} {lam : Shape n} (i : Adj n)
    {U T : Tableau lam} (h : SwapRel i U T) : U ≠ T := by
  intro hUT
  subst U
  have hh := congrArg (fun e : Fin n ≃ Cell lam => e i.val) h
  have he : T.val i.val = T.val (next i) := by
    simpa [SwapRel, adjPerm, Equiv.trans_apply] using hh
  exact current_ne_next i (T.val.injective he)

/-- Distinct increasing labels of equal content increase in both coordinates. -/
lemma row_col_lt_of_content_eq {n : ℕ} {lam : Shape n} (T : Tableau lam)
    (j k : Fin n) (hjk : j < k) (hcontent : content T j = content T k) :
    (T.val j).val.1 < (T.val k).val.1 ∧ (T.val j).val.2 < (T.val k).val.2 := by
  let x : Cell lam := T.val j
  let y : Cell lam := T.val k
  have heq : (x.val.2.val : ℤ) - (x.val.1.val : ℤ) =
      (y.val.2.val : ℤ) - (y.val.1.val : ℤ) := hcontent
  have hxy : x ≠ y := fun h => (ne_of_lt hjk) (T.val.injective h)
  have hr : x.val.1 ≤ y.val.1 := by
    by_contra h
    have hyr : y.val.1 ≤ x.val.1 := le_of_lt (lt_of_not_ge h)
    have hyc : y.val.2 ≤ x.val.2 := by
      change y.val.2.val ≤ x.val.2.val
      have hrr : y.val.1.val ≤ x.val.1.val := hyr
      omega
    exact (not_le_of_gt hjk) (label_le_of_cell_le T (j := k) (k := j) hyr hyc)
  have hrs : x.val.1 < y.val.1 := by
    by_contra h
    have hre : x.val.1 = y.val.1 := le_antisymm hr (le_of_not_gt h)
    have hce : x.val.2 = y.val.2 := by
      apply Fin.ext
      have hrr := congrArg Fin.val hre
      omega
    exact hxy (Subtype.ext (Prod.ext hre hce))
  refine ⟨hrs,?_⟩
  change x.val.2.val < y.val.2.val
  have hrr : x.val.1.val < y.val.1.val := hrs
  omega

/-- The denominator in every literal Young adjacent-generator diagonal is nonzero. -/
theorem gap_ne_zero {n : ℕ} {lam : Shape n} (T : Tableau lam) (i : Adj n) :
    gap T i ≠ 0 := by
  intro hg
  let x : Cell lam := T.val i.val
  let y : Cell lam := T.val (next i)
  have hnext : i.val < next i := by
    change i.val.val < i.val.val + 1
    omega
  change content T (next i) - content T i.val = 0 at hg
  obtain ⟨hrs,hcs⟩ := row_col_lt_of_content_eq T i.val (next i) hnext (sub_eq_zero.mp hg).symm
  have hr : x.val.1 ≤ y.val.1 := hrs.le
  have hc : x.val.2 ≤ y.val.2 := hcs.le
  let zval : Fin n × Fin n := (x.val.1, y.val.2)
  have hz : zval ∈ lam.val :=
    lam.property.2 y.val y.property zval hr le_rfl
  let z : Cell lam := ⟨zval, hz⟩
  have hxz : T.val.symm x ≤ T.val.symm z :=
    T.property x z le_rfl hc
  have hzy : T.val.symm z ≤ T.val.symm y :=
    T.property z y hr le_rfl
  have hxzi : i.val ≤ T.val.symm z := by simpa [x] using hxz
  have hzyi : T.val.symm z ≤ next i := by simpa [y] using hzy
  have hzx : T.val.symm z ≠ i.val := by
    intro h
    have hh := congrArg T.val h
    have hzx : z = x := by simpa [x] using hh
    have hh := congrArg (fun c : Cell lam => c.val.2.val) hzx
    change y.val.2.val = x.val.2.val at hh
    have : x.val.2.val < y.val.2.val := hcs
    omega
  have hzy : T.val.symm z ≠ next i := by
    intro h
    have hh := congrArg T.val h
    have hzy : z = y := by simpa [y] using hh
    have hh := congrArg (fun c : Cell lam => c.val.1.val) hzy
    change x.val.1.val = y.val.1.val at hh
    have : x.val.1.val < y.val.1.val := hrs
    omega
  have hvx : (T.val.symm z).val ≠ i.val.val := fun h => hzx (Fin.ext h)
  have hvy : (T.val.symm z).val ≠ (next i).val := fun h => hzy (Fin.ext h)
  change i.val.val ≤ (T.val.symm z).val at hxzi
  change (T.val.symm z).val ≤ (next i).val at hzyi
  simp only [next] at hzyi hvy
  omega

/-- Integer nonzero gaps are at least one in absolute value. -/
theorem one_le_abs_gap {n : ℕ} {lam : Shape n} (T : Tableau lam) (i : Adj n) :
    (1 : ℤ) ≤ |gap T i| := by
  exact Int.one_le_abs (gap_ne_zero T i)

theorem offDiagonal_neg (a : ℤ) : offDiagonal (-a) = offDiagonal a := by
  simp [offDiagonal]

/-- No cell has a label strictly between two consecutive labels. -/
lemma cell_eq_endpoint_of_between {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (i : Adj n) (z : Cell lam)
    (hr₁ : (T.val i.val).val.1 ≤ z.val.1)
    (hc₁ : (T.val i.val).val.2 ≤ z.val.2)
    (hr₂ : z.val.1 ≤ (T.val (next i)).val.1)
    (hc₂ : z.val.2 ≤ (T.val (next i)).val.2) :
    z = T.val i.val ∨ z = T.val (next i) := by
  have hj := T.property (T.val i.val) z hr₁ hc₁
  have hk := T.property z (T.val (next i)) hr₂ hc₂
  simp only [Equiv.symm_apply_apply] at hj hk
  have hh : T.val.symm z = i.val ∨ T.val.symm z = next i := by
    have hjv : i.val.val ≤ (T.val.symm z).val := hj
    have hkv : (T.val.symm z).val ≤ i.val.val + 1 := hk
    by_cases h : (T.val.symm z).val = i.val.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change (T.val.symm z).val = i.val.val + 1; omega))
  rcases hh with hh | hh
  · left; simpa using congrArg T.val hh
  · right; simpa using congrArg T.val hh

/-- Comparable consecutive cells differ by exactly one grid edge. -/
lemma abs_gap_eq_one_of_comparable {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (i : Adj n)
    (hr : (T.val i.val).val.1 ≤ (T.val (next i)).val.1)
    (hc : (T.val i.val).val.2 ≤ (T.val (next i)).val.2) :
    |gap T i| = (1 : ℤ) := by
  let x := T.val i.val
  let y := T.val (next i)
  have hyc : y.val.2.val < n := y.val.2.isLt
  have hyr : y.val.1.val < n := y.val.1.isLt
  have hrc : x.val.1.val ≤ y.val.1.val := hr
  have hcc : x.val.2.val ≤ y.val.2.val := hc
  have hcol : y.val.2.val ≤ x.val.2.val + 1 := by
    by_contra h
    let zval : Fin n × Fin n := (x.val.1, ⟨x.val.2.val+1, by omega⟩)
    have hz : zval ∈ lam.val :=
      lam.property.2 y.val y.property zval hr (by change x.val.2.val+1 ≤ y.val.2.val; omega)
    let z : Cell lam := ⟨zval,hz⟩
    have hh := cell_eq_endpoint_of_between T i z le_rfl
      (by change x.val.2.val ≤ x.val.2.val+1; omega) hr
      (by change x.val.2.val+1 ≤ y.val.2.val; omega)
    rcases hh with hh | hh
    · have hh := congrArg (fun c : Cell lam => c.val.2.val) hh
      change x.val.2.val+1 = x.val.2.val at hh
      omega
    · have hh := congrArg (fun c : Cell lam => c.val.2.val) hh
      change x.val.2.val+1 = y.val.2.val at hh
      omega
  have hrow : y.val.1.val ≤ x.val.1.val + 1 := by
    by_contra h
    let zval : Fin n × Fin n := (⟨x.val.1.val+1, by omega⟩, x.val.2)
    have hz : zval ∈ lam.val :=
      lam.property.2 y.val y.property zval (by change x.val.1.val+1 ≤ y.val.1.val; omega) hc
    let z : Cell lam := ⟨zval,hz⟩
    have hh := cell_eq_endpoint_of_between T i z
      (by change x.val.1.val ≤ x.val.1.val+1; omega) le_rfl
      (by change x.val.1.val+1 ≤ y.val.1.val; omega) hc
    rcases hh with hh | hh
    · have hh := congrArg (fun c : Cell lam => c.val.1.val) hh
      change x.val.1.val+1 = x.val.1.val at hh
      omega
    · have hh := congrArg (fun c : Cell lam => c.val.1.val) hh
      change x.val.1.val+1 = y.val.1.val at hh
      omega
  have hnotboth : x.val.1.val = y.val.1.val ∨ x.val.2.val = y.val.2.val := by
    by_contra h
    push Not at h
    let zval : Fin n × Fin n := (x.val.1, y.val.2)
    have hz : zval ∈ lam.val := lam.property.2 y.val y.property zval hr le_rfl
    let z : Cell lam := ⟨zval,hz⟩
    have hh := cell_eq_endpoint_of_between T i z le_rfl hc hr le_rfl
    rcases hh with hh | hh
    · have hh := congrArg (fun c : Cell lam => c.val.2.val) hh
      change y.val.2.val = x.val.2.val at hh
      exact h.2 hh.symm
    · have hh := congrArg (fun c : Cell lam => c.val.1.val) hh
      change x.val.1.val = y.val.1.val at hh
      exact h.1 hh
  have hgap := gap_ne_zero T i
  change (y.val.2.val : ℤ) - (y.val.1.val : ℤ) -
    ((x.val.2.val : ℤ) - (x.val.1.val : ℤ)) ≠ 0 at hgap
  change |(y.val.2.val : ℤ) - (y.val.1.val : ℤ) -
    ((x.val.2.val : ℤ) - (x.val.1.val : ℤ))| = 1
  rcases hnotboth with h | h
  · rw [abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_nonpos (by omega)]
    omega

lemma swap_adjacent_le {n : ℕ} (i : Adj n) {a b : Fin n}
    (hab : a ≤ b) (hbad : ¬ (a = i.val ∧ b = next i)) :
    adjPerm i a ≤ adjPerm i b := by
  have habv : a.val ≤ b.val := hab
  have hne := current_ne_next i
  by_cases ha : a = i.val <;> by_cases han : a = next i <;>
    by_cases hb : b = i.val <;> by_cases hbn : b = next i <;>
    simp_all [adjPerm, Equiv.swap_apply_def] <;>
    simp only [Fin.ext_iff, Fin.le_iff_val_le_val, next] at * <;> omega

/-- The only possible swap obstruction is comparability of the two cells. -/
lemma exists_swap_iff_incomparable {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (i : Adj n) :
    (∃ U : Tableau lam, SwapRel i U T) ↔
      ¬ ((T.val i.val).val.1 ≤ (T.val (next i)).val.1 ∧
         (T.val i.val).val.2 ≤ (T.val (next i)).val.2) := by
  constructor
  · rintro ⟨U,hU⟩ ⟨hr,hc⟩
    have hn := congrArg (fun e : Fin n ≃ Cell lam => e (next i)) hU
    have hj := congrArg (fun e : Fin n ≃ Cell lam => e i.val) hU
    have hn : U.val (next i) = T.val i.val := by
      simpa [SwapRel, adjPerm, Equiv.trans_apply] using hn
    have hj : U.val i.val = T.val (next i) := by
      simpa [SwapRel, adjPerm, Equiv.trans_apply] using hj
    have hr' : (U.val (next i)).val.1 ≤ (U.val i.val).val.1 := by rw [hn,hj]; exact hr
    have hc' : (U.val (next i)).val.2 ≤ (U.val i.val).val.2 := by rw [hn,hj]; exact hc
    have hh := label_le_of_cell_le U hr' hc'
    change i.val.val+1 ≤ i.val.val at hh
    omega
  · intro hcomp
    let e := (adjPerm i).trans T.val
    have he : IsTableau lam e := by
      intro x y hr hc
      change (adjPerm i).symm (T.val.symm x) ≤ (adjPerm i).symm (T.val.symm y)
      rw [show (adjPerm i).symm = adjPerm i by simp [adjPerm]]
      apply swap_adjacent_le i (T.property x y hr hc)
      rintro ⟨hx,hy⟩
      have hx' : x = T.val i.val := by simpa using congrArg T.val hx
      have hy' : y = T.val (next i) := by simpa using congrArg T.val hy
      subst x; subst y
      exact hcomp ⟨hr,hc⟩
    exact ⟨⟨e,he⟩,rfl⟩

/-- Source Y4: an adjacent-label swap is standard exactly for absolute gap > 1. -/
theorem exists_swap_iff {n : ℕ} {lam : Shape n} (T : Tableau lam) (i : Adj n) :
    (∃ U : Tableau lam, SwapRel i U T) ↔ (1 : ℤ) < |gap T i| := by
  rw [exists_swap_iff_incomparable]
  constructor
  · intro hcomp
    have hreverse : ¬ ((T.val (next i)).val.1 ≤ (T.val i.val).val.1 ∧
        (T.val (next i)).val.2 ≤ (T.val i.val).val.2) := by
      rintro ⟨hr,hc⟩
      have hh := label_le_of_cell_le T hr hc
      change i.val.val+1 ≤ i.val.val at hh
      omega
    change ¬ (_ ≤ _ ∧ _ ≤ _) at hcomp
    have hgap : gap T i =
        (((T.val (next i)).val.2.val : ℤ) - ((T.val (next i)).val.1.val : ℤ)) -
        (((T.val i.val).val.2.val : ℤ) - ((T.val i.val).val.1.val : ℤ)) := rfl
    rw [hgap]
    by_cases hr : (T.val i.val).val.1 ≤ (T.val (next i)).val.1
    · have hc : (T.val (next i)).val.2 < (T.val i.val).val.2 := by
        exact lt_of_not_ge (fun hc => hcomp ⟨hr,hc⟩)
      have hr' : (T.val i.val).val.1 < (T.val (next i)).val.1 := by
        exact lt_of_not_ge (fun hr' => hreverse ⟨hr',hc.le⟩)
      have hrv : (T.val i.val).val.1.val < (T.val (next i)).val.1.val := hr'
      have hcv : (T.val (next i)).val.2.val < (T.val i.val).val.2.val := hc
      rw [abs_of_nonpos (by omega)]
      omega
    · have hr' : (T.val (next i)).val.1 < (T.val i.val).val.1 := lt_of_not_ge hr
      have hc : (T.val i.val).val.2 < (T.val (next i)).val.2 := by
        exact lt_of_not_ge (fun hc' => hreverse ⟨hr'.le,hc'⟩)
      have hrv : (T.val (next i)).val.1.val < (T.val i.val).val.1.val := hr'
      have hcv : (T.val i.val).val.2.val < (T.val (next i)).val.2.val := hc
      rw [abs_of_nonneg (by omega)]
      omega
  · intro h ⟨hr,hc⟩
    rw [abs_gap_eq_one_of_comparable T i hr hc] at h
    omega

/-- The source's real square-root coefficient has the required exact square. -/
theorem offDiagonal_sq (a : ℤ) (ha : (1 : ℤ) ≤ |a|) :
    (offDiagonal a) ^ 2 = 1 - ((a : ℝ)⁻¹) ^ 2 := by
  have har : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast ha
  have hsq : (1 : ℝ) ≤ (a : ℝ) ^ 2 := (one_le_sq_iff_one_le_abs _).2 har
  have hinv : ((a : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
  have hn : 0 ≤ 1 - ((a : ℝ)⁻¹) ^ 2 := by rw [inv_pow]; linarith
  exact Real.sq_sqrt hn

lemma gap_eq_one_or_neg_one_of_abs_eq_one {a : ℤ} (ha : |a| = 1) :
    a = 1 ∨ a = -1 := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h] at ha
    right; omega
  · rw [abs_of_nonneg h] at ha
    left; omega

lemma mul_generator_apply {n : ℕ} (lam : Shape n) (i : Adj n)
    (A : Matrix (Tableau lam) (Tableau lam) ℂ) (U T : Tableau lam) :
    (A * generator lam i) U T =
      A U T * ((gap T i : ℤ) : ℂ)⁻¹ +
      ∑ V : Tableau lam,
        if SwapRel i V T then A U V * (offDiagonal (gap T i) : ℂ) else 0 := by
  classical
  simp [Matrix.mul_apply, generator, mul_add, Finset.sum_add_distrib, mul_ite]

/-- Source Y7: the literal adjacent Young-generator matrix is an involution.
The proof uses only the actual columns supported on one or two tableaux. -/
theorem generator_sq {n : ℕ} (lam : Shape n) (i : Adj n) :
    generator lam i * generator lam i = 1 := by
  classical
  ext U T
  rw [mul_generator_apply]
  by_cases hs : ∃ R : Tableau lam, SwapRel i R T
  · obtain ⟨R, hR⟩ := hs
    have hRT : R ≠ T := swapRel_ne i hR
    have hT (V : Tableau lam) : SwapRel i V T ↔ V = R := by
      constructor
      · intro hV; exact swapRel_unique i hV hR
      · intro hV; subst V; exact hR
    have hR' := swapRel_symm i R T hR
    have hRrel (V : Tableau lam) : SwapRel i V R ↔ V = T := by
      constructor
      · intro hV; exact swapRel_unique i hV hR'
      · intro hV; subst V; exact hR'
    have hsum : (∑ V : Tableau lam,
        if SwapRel i V T then generator lam i U V * (offDiagonal (gap T i) : ℂ)
        else 0) = generator lam i U R * (offDiagonal (gap T i) : ℂ) := by
      simp only [hT]
      simp
    rw [hsum]
    have hg : gap R i = -gap T i := swapRel_gap_neg i R T hR
    have hsq : (offDiagonal (gap T i) : ℂ) ^ 2 =
        1 - (((gap T i : ℤ) : ℂ)⁻¹) ^ 2 := by
      have hh := congrArg Complex.ofReal (offDiagonal_sq (gap T i) (one_le_abs_gap T i))
      simpa only [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_inv, Complex.ofReal_intCast] using hh
    by_cases hUT : U = T
    · subst U
      simp only [generator, hT, hRrel, hRT, Ne.symm hRT, ite_true, ite_false,
        zero_add, add_zero, Matrix.one_apply_eq]
      calc
        (((gap T i : ℤ) : ℂ)⁻¹) * (((gap T i : ℤ) : ℂ)⁻¹) +
            (offDiagonal (gap R i) : ℂ) * (offDiagonal (gap T i) : ℂ) =
            (((gap T i : ℤ) : ℂ)⁻¹)^2 + (offDiagonal (gap T i) : ℂ)^2 := by
              rw [hg, offDiagonal_neg]
              ring
        _ = 1 := by rw [hsq]; ring
    · by_cases hUR : U = R
      · subst U
        simp [generator, hT, hRrel, hRT, Ne.symm hRT, hg, offDiagonal_neg,
          Matrix.one_apply]
        ring
      · simp [generator, hT, hRrel, hUT, hUR, Matrix.one_apply]
  · have hrels (V : Tableau lam) : ¬ SwapRel i V T := by
      intro hV; exact hs ⟨V,hV⟩
    have habs : |gap T i| = (1 : ℤ) := by
      have hnot : ¬ (1 : ℤ) < |gap T i| := fun h => hs ((exists_swap_iff T i).2 h)
      have hlow := one_le_abs_gap T i
      omega
    have hgap := gap_eq_one_or_neg_one_of_abs_eq_one habs
    simp only [hrels, ite_false, Finset.sum_const_zero, add_zero]
    rcases hgap with hg | hg <;> by_cases hUT : U = T <;>
      simp [generator, hrels, hg, hUT, Matrix.one_apply]

end C126YoungOrthogonal
