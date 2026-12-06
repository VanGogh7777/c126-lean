module

public import LeanPool.C126.C126JucysDiagonal
public import LeanPool.C126.C126PhysicalTensorDimension

@[expose] public section


noncomputable section
namespace C126IndividualContentProducts
open C126YoungOrthogonal C126PhysicalTensorDimension
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Cell content of the existing literal lower-ideal shape. -/
def cellContent {k : ℕ} {lam : Shape k} (x : Cell lam) : ℤ :=
  (x.val.2.val : ℤ) - (x.val.1.val : ℤ)

/-- Content polynomial on the actual cells; no dimension is defined by this product. -/
def contentProduct {k : ℕ} (lam : Shape k) (d : ℂ) : ℂ :=
  ∏ x : Cell lam, (d + (cellContent x : ℂ))

theorem tableau_content_product {k : ℕ} (lam : Shape k) (d : ℂ) (T : Tableau lam) :
    (∏ i : Fin k, (d + (content T i : ℂ))) = contentProduct lam d := by
  exact Equiv.prod_comp T.val (fun x : Cell lam => d + (cellContent x : ℂ))

private theorem diagonal_list_prod {I : Type} [Fintype I] [DecidableEq I]
    (L : List (I → ℂ)) :
    (L.map Matrix.diagonal).prod = Matrix.diagonal (fun i => (L.map (fun f => f i)).prod) := by
  induction L with
  | nil => simp
  | cons f fs ih => simp [ih, Matrix.diagonal_mul_diagonal]

/-- The exact scalar content polynomial furnished by the accepted Jucys diagonalization. -/
theorem jucys_content_product {k : ℕ} (lam : Shape k) (d : ℂ) :
    ((List.finRange k).map (fun i => d • (1 : Matrix (Tableau lam) (Tableau lam) ℂ) +
      jucys lam i)).prod = contentProduct lam d • 1 := by
  have hd (i : Fin k) :
      d • (1 : Matrix (Tableau lam) (Tableau lam) ℂ) + jucys lam i =
        Matrix.diagonal (fun T => d + (content T i : ℂ)) := by
    rw [jucys_diagonal]
    ext U T
    by_cases h : U = T <;> simp [h]
  simp_rw [hd]
  rw [show (List.map (fun i : Fin k => Matrix.diagonal (fun T : Tableau lam => d + (content T i : ℂ))) (List.finRange k)).prod =
      Matrix.diagonal (fun T => ((List.finRange k).map (fun i => d + (content T i : ℂ))).prod) from by
    simpa only [List.map_map, Function.comp_def] using
      diagonal_list_prod ((List.finRange k).map (fun i => fun T : Tableau lam => d + (content T i : ℂ)))]
  ext U T
  by_cases h : U = T
  · subst T
    simp only [Matrix.diagonal_apply_eq,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
    simpa only [List.finRange, List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
      tableau_content_product lam d U
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Exactly the source's allowed row support, stated on literal physical shape cells. -/
def RowsAllowed {k : ℕ} (lam : Shape k) (d : ℕ) : Prop :=
  ∀ x : Cell lam, x.val.1.val < d

/-- Number of rows of the existing shape, via its accepted YoungDiagram transport. -/
def rowCount {k : ℕ} (lam : Shape k) : ℕ := (cornerDiagram lam).colLen 0

theorem rowsAllowed_iff_rowCount_le {k : ℕ} (lam : Shape k) (d : ℕ) :
    RowsAllowed lam d ↔ rowCount lam ≤ d := by
  constructor
  · intro h
    by_contra hn
    have hd : d < (cornerDiagram lam).colLen 0 := Nat.lt_of_not_ge hn
    have hm : (d, 0) ∈ rawShape lam :=
      (YoungDiagram.mem_iff_lt_colLen (μ := cornerDiagram lam)).2 hd
    have hx := h (cellOfRaw lam (d, 0) hm)
    change d < d at hx
    omega
  · intro h x
    have hm : cellCoords x.val ∈ rawShape lam :=
      (cellCoords_mem_rawShape_iff lam x.val).2 x.property
    have hz : (x.val.1.val, 0) ∈ rawShape lam :=
      rawShape_downClosed lam hm ⟨le_rfl, Nat.zero_le _⟩
    have hx : x.val.1.val < (cornerDiagram lam).colLen 0 :=
      (YoungDiagram.mem_iff_lt_colLen (μ := cornerDiagram lam)).1 hz
    exact lt_of_lt_of_le hx h

/-- A forbidden row supplies the actual first-column zero-content factor. -/
theorem contentProduct_eq_zero_of_not_rowsAllowed {k : ℕ} (lam : Shape k) (d : ℕ)
    (h : ¬ RowsAllowed lam d) : contentProduct lam (d : ℂ) = 0 := by
  classical
  obtain ⟨x, hx⟩ := not_forall.mp h
  have hr : d ≤ x.val.1.val := Nat.le_of_not_gt hx
  have hd : d < k := lt_of_le_of_lt hr x.val.1.isLt
  let z : Cell lam := ⟨(⟨d, hd⟩, ⟨0, by omega⟩),
    lam.property.2 x.val x.property (⟨d, hd⟩, ⟨0, by omega⟩) hr (by change 0 ≤ x.val.2.val; omega)⟩
  unfold contentProduct
  apply Finset.prod_eq_zero (Finset.mem_univ z)
  simp [cellContent, z]

/-- Each allowed cell contributes a strictly positive integer at a physical alphabet size. -/
theorem allowed_content_factor_pos {k : ℕ} (lam : Shape k) (d : ℕ)
    (h : RowsAllowed lam d) (x : Cell lam) : 0 < (d : ℝ) + (cellContent x : ℝ) := by
  have hx := h x
  have hi : (0 : ℤ) < (d : ℤ) + cellContent x := by
    dsimp [cellContent]
    omega
  exact_mod_cast hi

/-- The cell product is positive on every allowed shape, including the empty shape. -/
theorem allowed_content_product_pos {k : ℕ} (lam : Shape k) (d : ℕ)
    (h : RowsAllowed lam d) :
    0 < ∏ x : Cell lam, ((d : ℝ) + (cellContent x : ℝ)) := by
  apply Finset.prod_pos
  intro x _
  exact allowed_content_factor_pos lam d h x

theorem contentProduct_ofNat_eq_real {k : ℕ} (lam : Shape k) (d : ℕ) :
    contentProduct lam (d : ℂ) =
      ((∏ x : Cell lam, ((d : ℝ) + (cellContent x : ℝ)) : ℝ) : ℂ) := by
  simp [contentProduct]

theorem contentProduct_ne_zero_of_rowsAllowed {k : ℕ} (lam : Shape k) (d : ℕ)
    (h : RowsAllowed lam d) : contentProduct lam (d : ℂ) ≠ 0 := by
  rw [contentProduct_ofNat_eq_real]
  exact_mod_cast (ne_of_gt (allowed_content_product_pos lam d h))

/-- Exact row-support criterion for the literal content product; the physical-rank join
is supplied separately by the cycle-content factorization. -/
theorem contentProduct_eq_zero_iff {k : ℕ} (lam : Shape k) (d : ℕ) :
    contentProduct lam (d : ℂ) = 0 ↔ ¬ RowsAllowed lam d := by
  constructor
  · intro hz h
    exact contentProduct_ne_zero_of_rowsAllowed lam d h hz
  · exact contentProduct_eq_zero_of_not_rowsAllowed lam d

/-- Real orthogonal Young matrices have equal characters at inverse permutations. -/
theorem young_trace_inv {k : ℕ} (lam : Shape k) (p : Equiv.Perm (Fin k)) :
    Matrix.trace (youngRep lam p⁻¹) = Matrix.trace (youngRep lam p) := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro T _
  exact (youngRep_coeff_adjoint lam p T T).symm.trans
    (C126YoungProduct.youngRep_real lam p T T)

/-- This isolates the genuine remaining group-algebra bridge. The q is the accepted
actual physical Fourier-range cardinality throughout; no dimension premise is assumed. -/
theorem q_content_formula_of_cycle_factorization {k : ℕ} (A : Type) [Fintype A]
    (lam : Shape k)
    (hcycle : (∑ p : Equiv.Perm (Fin k), (Fintype.card A : ℂ) ^
        C126PhysicalProjectorDimension.cycleCount p • youngRep lam p) =
      ((List.finRange k).map (fun i => (Fintype.card A : ℂ) •
        (1 : Matrix (Tableau lam) (Tableau lam) ℂ) + jucys lam i)).prod) :
    (q A k lam : ℂ) =
      ((Fintype.card (Tableau lam) : ℂ) / (Fintype.card (Equiv.Perm (Fin k)) : ℂ)) *
        contentProduct lam (Fintype.card A : ℂ) := by
  have ht := congrArg Matrix.trace hcycle
  rw [jucys_content_product] at ht
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one] at ht
  rw [q_character_formula]
  simp_rw [young_trace_inv]
  calc
    _ = (Fintype.card (Equiv.Perm (Fin k)) : ℂ)⁻¹ *
        (∑ p : Equiv.Perm (Fin k), (Fintype.card A : ℂ) ^
          C126PhysicalProjectorDimension.cycleCount p * Matrix.trace (youngRep lam p)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [ht]; ring

end C126IndividualContentProducts
