module

public import LeanPool.C126.C126YoungGeneratorDistant

@[expose] public section


/-!
# Literal adjacent braid and Coxeter word soundness for the source P3 generators

Source: imported C126 CORE DRE5 `YOUNG_P3_COMPLETE_PROOF.md`, Y5 and Y3.3.
The proof first establishes distinct contents of three consecutive labels,
checks all six formal orders exactly, and maps a nonstandard order to zero.
Zero-root entry/exit lemmas justify this map under the actual generator.
No representation law, generic Fourier premise or external coefficient
orthogonality theorem is assumed. This file is one focused private checkpoint;
youngRep and physical Fourier completeness are separate objectives.
-/

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Source Y5: the contents at labels separated by exactly two are distinct.
The two different grid-intermediate cells would otherwise both bear the unique
intermediate label. -/
theorem content_ne_of_two_step {n : ℕ} {lam : Shape n} (T : Tableau lam)
    (j k : Fin n) (hjk : j.val + 2 = k.val) : content T j ≠ content T k := by
  intro hg
  let x : Cell lam := T.val j
  let y : Cell lam := T.val k
  have hjlt : j < k := by
    change j.val < k.val
    omega
  obtain ⟨hrs,hcs⟩ := row_col_lt_of_content_eq T j k hjlt hg
  have hr : x.val.1 ≤ y.val.1 := hrs.le
  have hc : x.val.2 ≤ y.val.2 := hcs.le
  let zval : Fin n × Fin n := (x.val.1,y.val.2)
  let wval : Fin n × Fin n := (y.val.1,x.val.2)
  have hz : zval ∈ lam.val := lam.property.2 y.val y.property zval hr le_rfl
  have hw : wval ∈ lam.val := lam.property.2 y.val y.property wval le_rfl hc
  let z : Cell lam := ⟨zval,hz⟩
  let w : Cell lam := ⟨wval,hw⟩
  have hzlo : j ≤ T.val.symm z := by
    simpa [x] using T.property x z le_rfl hc
  have hzhi : T.val.symm z ≤ k := by
    simpa [y] using T.property z y hr le_rfl
  have hwlo : j ≤ T.val.symm w := by
    simpa [x] using T.property x w hr le_rfl
  have hwhi : T.val.symm w ≤ k := by
    simpa [y] using T.property w y le_rfl hc
  have hzx : T.val.symm z ≠ j := by
    intro h
    have hh := congrArg (fun c : Cell lam => c.val.2.val) (congrArg T.val h)
    simp only [Equiv.apply_symm_apply] at hh
    have hrv : x.val.2.val < y.val.2.val := hcs
    change y.val.2.val = (T.val j).val.2.val at hh
    change x.val.2.val < y.val.2.val at hrv
    change y.val.2.val = x.val.2.val at hh
    omega
  have hzy : T.val.symm z ≠ k := by
    intro h
    have hh := congrArg (fun c : Cell lam => c.val.1.val) (congrArg T.val h)
    simp only [Equiv.apply_symm_apply] at hh
    have hrv : x.val.1.val < y.val.1.val := hrs
    change x.val.1.val = y.val.1.val at hh
    omega
  have hwx : T.val.symm w ≠ j := by
    intro h
    have hh := congrArg (fun c : Cell lam => c.val.1.val) (congrArg T.val h)
    simp only [Equiv.apply_symm_apply] at hh
    have hrv : x.val.1.val < y.val.1.val := hrs
    change y.val.1.val = x.val.1.val at hh
    omega
  have hwy : T.val.symm w ≠ k := by
    intro h
    have hh := congrArg (fun c : Cell lam => c.val.2.val) (congrArg T.val h)
    simp only [Equiv.apply_symm_apply] at hh
    have hrv : x.val.2.val < y.val.2.val := hcs
    change x.val.2.val = y.val.2.val at hh
    omega
  have hzj : (T.val.symm z).val ≠ j.val := fun h => hzx (Fin.ext h)
  have hzk : (T.val.symm z).val ≠ k.val := fun h => hzy (Fin.ext h)
  have hwj : (T.val.symm w).val ≠ j.val := fun h => hwx (Fin.ext h)
  have hwk : (T.val.symm w).val ≠ k.val := fun h => hwy (Fin.ext h)
  have hzeq : T.val.symm z = T.val.symm w := by
    apply Fin.ext
    have h₀ : j.val ≤ (T.val.symm z).val := hzlo
    have h₁ : (T.val.symm z).val ≤ k.val := hzhi
    have h₂ : j.val ≤ (T.val.symm w).val := hwlo
    have h₃ : (T.val.symm w).val ≤ k.val := hwhi
    omega
  have hzw : z = w := T.val.symm.injective hzeq
  have hh := congrArg (fun c : Cell lam => c.val.1.val) hzw
  change x.val.1.val = y.val.1.val at hh
  have hrv : x.val.1.val < y.val.1.val := hrs
  omega

/-- Exact middle-denominator condition in source Y3.3. -/
theorem two_step_gap_ne_zero {n : ℕ} {lam : Shape n} (T : Tableau lam)
    (j k : Fin n) (hjk : j.val + 2 = k.val) : content T k - content T j ≠ 0 := by
  exact sub_ne_zero.mpr (content_ne_of_two_step T j k hjk).symm

end C126YoungOrthogonal


noncomputable section
namespace C126YoungOrthogonal
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix

/-- Formal order xyz,yxz,xzy,zxy,yzx,zyx, swapping the first two positions. -/
def braidSixS (A B C qa qb qc : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ![![A,qa,0,0,0,0], ![qa,-A,0,0,0,0], ![0,0,C,qc,0,0],
    ![0,0,qc,-C,0,0], ![0,0,0,0,B,qb], ![0,0,0,0,qb,-B]]

/-- Formal order xyz,yxz,xzy,zxy,yzx,zyx, swapping the last two positions. -/
def braidSixT (A B C qa qb qc : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ![![B,0,qb,0,0,0], ![0,C,0,0,qc,0], ![qb,0,-B,0,0,0],
    ![0,0,0,A,0,qa], ![0,qc,0,0,-C,0], ![0,0,0,qa,0,-A]]

/-- The complete source Y3.3 six-order algebra. No nonzero root assumptions:
all zero-root boundary cases are included. This is a formal matrix calculation,
not yet the restriction theorem for the actual standard-tableau generators. -/
theorem braidSix_relation (A B C qa qb qc : ℂ)
    (hqa : qa ^ 2 = 1 - A ^ 2) (hqb : qb ^ 2 = 1 - B ^ 2)
    (hqc : qc ^ 2 = 1 - C ^ 2) (hab : A * B = C * (A + B)) :
    braidSixS A B C qa qb qc * braidSixT A B C qa qb qc * braidSixS A B C qa qb qc =
      braidSixT A B C qa qb qc * braidSixS A B C qa qb qc * braidSixT A B C qa qb qc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;>
    norm_num [braidSixS,braidSixT] <;>
    ring_nf <;>
    (try simp only [hqa,hqb,hqc]) <;>
    first
    | ring1
    | linear_combination qa * hab
    | linear_combination -qa * hab
    | linear_combination qb * hab
    | linear_combination -qb * hab
    | linear_combination qc * hab
    | linear_combination -qc * hab
    | linear_combination (A-B)*hab
    | linear_combination -(A-B)*hab
    | linear_combination (A+C)*hab
    | linear_combination -(A+C)*hab
    | linear_combination (B+C)*hab
    | linear_combination -(B+C)*hab

/-- The reciprocal identity Y9 uses exactly a,b,a+b≠0. -/
theorem braid_inverse_identity (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a+b ≠ 0) : a⁻¹ * b⁻¹ = (a+b)⁻¹ * (a⁻¹+b⁻¹) := by
  field_simp
  ring

/-- Exact square-root specialization for every nonzero integral triple a,b,a+b.
No positivity of any root is required. -/
theorem braidSix_integral (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a+b ≠ 0) :
    let S := braidSixS (a:ℂ)⁻¹ (b:ℂ)⁻¹ ((a+b:ℤ):ℂ)⁻¹
      (offDiagonal a) (offDiagonal b) (offDiagonal (a+b))
    let T := braidSixT (a:ℂ)⁻¹ (b:ℂ)⁻¹ ((a+b:ℤ):ℂ)⁻¹
      (offDiagonal a) (offDiagonal b) (offDiagonal (a+b))
    S*T*S = T*S*T := by
  have hsquare (z : ℤ) (hz : z ≠ 0) :
      (offDiagonal z : ℂ)^2 = 1-((z:ℂ)⁻¹)^2 := by
    have h := congrArg Complex.ofReal (offDiagonal_sq z (Int.one_le_abs hz))
    simpa only [Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_inv,Complex.ofReal_intCast] using h
  apply braidSix_relation
  · exact hsquare a ha
  · exact hsquare b hb
  · exact hsquare (a+b) hc
  · have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb
    have hc' : (a:ℂ)+(b:ℂ) ≠ 0 := by exact_mod_cast hc
    simpa only [Int.cast_add] using braid_inverse_identity (a:ℂ) (b:ℂ) ha' hb' hc'

/-- Source Y5, in the exact neighboring-generator indices needed by Y10. -/
theorem adjacent_gap_sum_ne_zero {n : ℕ} {lam : Shape n} (T : Tableau lam)
    (i k : Adj n) (hik : i.val.val + 1 = k.val.val) : gap T i + gap T k ≠ 0 := by
  have hnext : next i = k.val := Fin.ext hik
  have htwo : i.val.val+2 = (next k).val := by simp only [next]; omega
  have h := two_step_gap_ne_zero T i.val (next k) htwo
  have hsum : gap T i + gap T k = content T (next k) - content T i.val := by
    unfold gap
    rw [hnext]
    ring
  rwa [hsum]

/-- For every actual standard tableau the source's six formal orders satisfy
braid, including roots equal to zero. The embedding of these formal columns
into actual standard-tableau columns remains a separate restriction step. -/
theorem braidSix_tableau {n : ℕ} {lam : Shape n} (T : Tableau lam)
    (i k : Adj n) (hik : i.val.val + 1 = k.val.val) :
    let a := gap T i
    let b := gap T k
    let S := braidSixS (a:ℂ)⁻¹ (b:ℂ)⁻¹ ((a+b:ℤ):ℂ)⁻¹
      (offDiagonal a) (offDiagonal b) (offDiagonal (a+b))
    let R := braidSixT (a:ℂ)⁻¹ (b:ℂ)⁻¹ ((a+b:ℤ):ℂ)⁻¹
      (offDiagonal a) (offDiagonal b) (offDiagonal (a+b))
    S*R*S = R*S*R :=
  braidSix_integral (gap T i) (gap T k) (gap_ne_zero T i) (gap_ne_zero T k)
    (adjacent_gap_sum_ne_zero T i k hik)

end C126YoungOrthogonal



noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

abbrev RawTableau {n : ℕ} (lam : Shape n) := Fin n ≃ Cell lam

def rawContent {n : ℕ} {lam : Shape n} (e : RawTableau lam) (j : Fin n) : ℤ :=
  ((e j).val.2.val : ℤ) - ((e j).val.1.val : ℤ)

def rawGap {n : ℕ} {lam : Shape n} (e : RawTableau lam) (i : Adj n) : ℤ :=
  rawContent e (next i) - rawContent e i.val

def rawSwap {n : ℕ} {lam : Shape n} (i : Adj n) (e : RawTableau lam) : RawTableau lam :=
  (adjPerm i).trans e

def rawVector {n : ℕ} {lam : Shape n} (e : RawTableau lam) : Tableau lam → ℂ :=
  fun U => if U.val = e then 1 else 0

lemma rawSwap_involutive {n : ℕ} {lam : Shape n} (i : Adj n) (e : RawTableau lam) :
    rawSwap i (rawSwap i e) = e := by
  apply Equiv.ext
  intro a
  simp [rawSwap,adjPerm,Equiv.trans_apply]

lemma rawGap_swap {n : ℕ} {lam : Shape n} (i : Adj n) (e : RawTableau lam) :
    rawGap (rawSwap i e) i = -rawGap e i := by
  simp [rawGap,rawContent,rawSwap,Equiv.trans_apply,adjPerm]

/-- Every edge exiting the standard-tableau subspace has zero source root. -/
theorem offDiagonal_eq_zero_of_no_swap {n : ℕ} {lam : Shape n}
    (T : Tableau lam) (i : Adj n) (hno : ¬∃ U : Tableau lam, SwapRel i U T) :
    offDiagonal (gap T i) = 0 := by
  have hnot : ¬ (1 : ℤ) < |gap T i| := fun h => hno ((exists_swap_iff T i).2 h)
  have hlow := one_le_abs_gap T i
  have heq : |gap T i| = (1 : ℤ) := by omega
  rcases gap_eq_one_or_neg_one_of_abs_eq_one heq with h | h <;>
    simp [h,offDiagonal]

/-- A standard raw tableau whose adjacent swap fails standardness has zero root. -/
theorem raw_offDiagonal_eq_zero_of_exit {n : ℕ} {lam : Shape n}
    (e : RawTableau lam) (i : Adj n) (he : IsTableau lam e)
    (hexit : ¬IsTableau lam (rawSwap i e)) : offDiagonal (rawGap e i) = 0 := by
  let T : Tableau lam := ⟨e,he⟩
  apply offDiagonal_eq_zero_of_no_swap T i
  rintro ⟨U,hU⟩
  change U.val = rawSwap i e at hU
  exact hexit (hU ▸ U.property)

/-- The opposite direction across a standard/nonstandard edge also has zero root. -/
theorem raw_offDiagonal_eq_zero_of_entry {n : ℕ} {lam : Shape n}
    (e : RawTableau lam) (i : Adj n) (he : ¬IsTableau lam e)
    (hentry : IsTableau lam (rawSwap i e)) : offDiagonal (rawGap e i) = 0 := by
  have h := raw_offDiagonal_eq_zero_of_exit (rawSwap i e) i hentry
    (by simpa only [rawSwap_involutive] using he)
  simpa only [rawGap_swap,offDiagonal_neg] using h

/-- Literal generator action on a formal raw order, with a nonstandard order
represented by the zero vector. This proves the restriction step for a single
adjacent edge without ever treating a nonstandard order as an actual tableau. -/
theorem generator_mulVec_rawVector {n : ℕ} {lam : Shape n}
    (e : RawTableau lam) (i : Adj n) :
    (generator lam i).mulVec (rawVector e) =
      ((rawGap e i : ℤ) : ℂ)⁻¹ • rawVector e +
        (offDiagonal (rawGap e i) : ℂ) • rawVector (rawSwap i e) := by
  classical
  ext U
  by_cases he : IsTableau lam e
  · let R : Tableau lam := ⟨e,he⟩
    have hval (V : Tableau lam) : V.val = e ↔ V = R := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; subst V; rfl
    have hsum : (generator lam i).mulVec (rawVector e) U = generator lam i U R := by
      simp [Matrix.mulVec,dotProduct,rawVector,hval]
    rw [hsum]
    change generator lam i U R = _
    have hgap : rawGap e i = gap R i := rfl
    have hswap : U.val = rawSwap i e ↔ SwapRel i U R := Iff.rfl
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,rawVector,hval,hswap,hgap]
    simp [generator,mul_ite]
  · have hval (V : Tableau lam) : V.val ≠ e := by
      intro h
      exact he (h ▸ V.property)
    have hzero : rawVector e = 0 := by ext V; simp [rawVector,hval V]
    rw [hzero,Matrix.mulVec_zero,smul_zero,zero_add]
    by_cases hU : U.val = rawSwap i e
    · have hstd : IsTableau lam (rawSwap i e) := hU ▸ U.property
      have hroot := raw_offDiagonal_eq_zero_of_entry e i he hstd
      simp [rawVector,hroot]
    · simp [rawVector,hU]

end C126YoungOrthogonal


noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

lemma adjPerm_braid_apply {n : ℕ} (i k : Adj n)
    (hik : i.val.val+1 = k.val.val) (a : Fin n) :
    adjPerm i (adjPerm k (adjPerm i a)) = adjPerm k (adjPerm i (adjPerm k a)) := by
  have hnext : next i = k.val := Fin.ext hik
  have h₀ : i.val ≠ k.val := by intro h; have := congrArg Fin.val h; omega
  have h₁ : k.val ≠ next k := current_ne_next k
  have h₂ : i.val ≠ next k := by
    intro h
    have hh := congrArg Fin.val h
    simp only [next] at hh
    omega
  by_cases ha : a = i.val
  · subst a; simp [adjPerm,Equiv.swap_apply_def,hnext,h₀,h₀.symm,h₁,h₁.symm,h₂,h₂.symm]
  · by_cases hb : a = k.val
    · subst a; simp [adjPerm,Equiv.swap_apply_def,hnext,h₀,h₀.symm,h₁,h₁.symm,h₂,h₂.symm]
    · by_cases hc : a = next k
      · subst a; simp [adjPerm,Equiv.swap_apply_def,hnext,h₀,h₀.symm,h₁,h₁.symm,h₂,h₂.symm]
      · simp [adjPerm,hnext,Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne hb hc]

lemma rawSwap_braid {n : ℕ} {lam : Shape n} (i k : Adj n)
    (hik : i.val.val+1 = k.val.val) (e : RawTableau lam) :
    rawSwap i (rawSwap k (rawSwap i e)) = rawSwap k (rawSwap i (rawSwap k e)) := by
  apply Equiv.ext
  intro a
  simp only [rawSwap,Equiv.trans_apply]
  rw [adjPerm_braid_apply i k hik]

def braidOrders {n : ℕ} {lam : Shape n} (e : RawTableau lam) (i k : Adj n) :
    Fin 6 → RawTableau lam :=
  ![e,rawSwap i e,rawSwap k e,rawSwap i (rawSwap k e),
    rawSwap k (rawSwap i e),rawSwap i (rawSwap k (rawSwap i e))]

def braidSOrder : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
def braidTOrder : Fin 6 → Fin 6 := ![2,4,0,5,1,3]

lemma braidOrders_swapS {n : ℕ} {lam : Shape n} (e : RawTableau lam)
    (i k : Adj n) (p : Fin 6) :
    rawSwap i (braidOrders e i k p) = braidOrders e i k (braidSOrder p) := by
  fin_cases p <;> simp [braidOrders,braidSOrder,rawSwap_involutive]

lemma braidOrders_swapT {n : ℕ} {lam : Shape n} (e : RawTableau lam)
    (i k : Adj n) (hik : i.val.val+1 = k.val.val) (p : Fin 6) :
    rawSwap k (braidOrders e i k p) = braidOrders e i k (braidTOrder p) := by
  fin_cases p <;> simp [braidOrders,braidTOrder,rawSwap_involutive,
    rawSwap_braid i k hik]

lemma braidOrders_gapS {n : ℕ} {lam : Shape n} (e : RawTableau lam)
    (i k : Adj n) (hik : i.val.val+1 = k.val.val) (p : Fin 6) :
    rawGap (braidOrders e i k p) i =
      ![rawGap e i,-rawGap e i,rawGap e i+rawGap e k,
        -(rawGap e i+rawGap e k),rawGap e k,-rawGap e k] p := by
  have hnext : next i = k.val := Fin.ext hik
  have h₀ : i.val ≠ k.val := by intro h; have := congrArg Fin.val h; omega
  have h₁ : k.val ≠ next k := current_ne_next k
  have h₂ : i.val ≠ next k := by
    intro h
    have hh := congrArg Fin.val h
    simp only [next] at hh
    omega
  fin_cases p <;>
    simp [braidOrders,rawGap,rawContent,rawSwap,Equiv.trans_apply,adjPerm,Equiv.swap_apply_def,hnext,
      h₀,h₀.symm,h₁,h₁.symm,h₂,h₂.symm] <;> ring

lemma braidOrders_gapT {n : ℕ} {lam : Shape n} (e : RawTableau lam)
    (i k : Adj n) (hik : i.val.val+1 = k.val.val) (p : Fin 6) :
    rawGap (braidOrders e i k p) k =
      ![rawGap e k,rawGap e i+rawGap e k,-rawGap e k,
        rawGap e i,-(rawGap e i+rawGap e k),-rawGap e i] p := by
  have hnext : next i = k.val := Fin.ext hik
  have h₀ : i.val ≠ k.val := by intro h; have := congrArg Fin.val h; omega
  have h₁ : k.val ≠ next k := current_ne_next k
  have h₂ : i.val ≠ next k := by
    intro h
    have hh := congrArg Fin.val h
    simp only [next] at hh
    omega
  fin_cases p <;>
    simp [braidOrders,rawGap,rawContent,rawSwap,Equiv.trans_apply,adjPerm,Equiv.swap_apply_def,hnext,
      h₀,h₀.symm,h₁,h₁.symm,h₂,h₂.symm] <;> ring

/-- Map each formal order to its actual basis column, or to zero when nonstandard. -/
def braidColumns {n : ℕ} {lam : Shape n} (e : RawTableau lam) (i k : Adj n) :
    Matrix (Tableau lam) (Fin 6) ℂ := fun U p => rawVector (braidOrders e i k p) U

lemma offDiagonal_neg_sub (a b : ℤ) : offDiagonal (-a-b) = offDiagonal (a+b) := by
  rw [show -a-b = -(a+b) by ring,offDiagonal_neg]

lemma complex_neg_sub_inv (a b : ℂ) : (-a-b)⁻¹ = -(a+b)⁻¹ := by
  rw [show -a-b = -(a+b) by ring,neg_inv]

lemma braidColumns_intertwineS {n : ℕ} {lam : Shape n} (e : RawTableau lam)
    (i k : Adj n) (hik : i.val.val+1 = k.val.val) :
    generator lam i * braidColumns e i k =
      braidColumns e i k * braidSixS
        (rawGap e i : ℂ)⁻¹ (rawGap e k : ℂ)⁻¹ ((rawGap e i+rawGap e k:ℤ):ℂ)⁻¹
        (offDiagonal (rawGap e i)) (offDiagonal (rawGap e k))
        (offDiagonal (rawGap e i+rawGap e k)) := by
  ext U p
  have h := congrFun (generator_mulVec_rawVector (braidOrders e i k p) i) U
  change (generator lam i * braidColumns e i k) U p = _
  have hcol : (generator lam i * braidColumns e i k) U p =
      ((rawGap (braidOrders e i k p) i : ℤ):ℂ)⁻¹ * braidColumns e i k U p +
      (offDiagonal (rawGap (braidOrders e i k p) i) : ℂ) *
        braidColumns e i k U (braidSOrder p) := by
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,braidColumns,braidOrders_swapS] using h
  rw [hcol,braidOrders_gapS e i k hik]
  fin_cases p <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;>
    simp [braidSixS,braidSOrder,offDiagonal_neg] <;> ring_nf <;>
    simp only [offDiagonal_neg_sub,complex_neg_sub_inv] <;> ring

lemma braidColumns_intertwineT {n : ℕ} {lam : Shape n} (e : RawTableau lam)
    (i k : Adj n) (hik : i.val.val+1 = k.val.val) :
    generator lam k * braidColumns e i k =
      braidColumns e i k * braidSixT
        (rawGap e i : ℂ)⁻¹ (rawGap e k : ℂ)⁻¹ ((rawGap e i+rawGap e k:ℤ):ℂ)⁻¹
        (offDiagonal (rawGap e i)) (offDiagonal (rawGap e k))
        (offDiagonal (rawGap e i+rawGap e k)) := by
  ext U p
  have h := congrFun (generator_mulVec_rawVector (braidOrders e i k p) k) U
  have hcol : (generator lam k * braidColumns e i k) U p =
      ((rawGap (braidOrders e i k p) k : ℤ):ℂ)⁻¹ * braidColumns e i k U p +
      (offDiagonal (rawGap (braidOrders e i k p) k) : ℂ) *
        braidColumns e i k U (braidTOrder p) := by
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,braidColumns,braidOrders_swapT e i k hik] using h
  rw [hcol,braidOrders_gapT e i k hik]
  fin_cases p <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;>
    simp [braidSixT,braidTOrder,offDiagonal_neg] <;> ring_nf <;>
    simp only [offDiagonal_neg_sub,complex_neg_sub_inv] <;> ring

/-- Source Y10 for the literal imported P3 matrices. Nonstandard formal orders
map to zero; the proved zero-exit/entry lemmas justify every boundary case. -/
theorem generator_braid {n : ℕ} (lam : Shape n) (i k : Adj n)
    (hik : i.val.val+1 = k.val.val) :
    generator lam i * generator lam k * generator lam i =
      generator lam k * generator lam i * generator lam k := by
  classical
  ext U T
  let J := braidColumns T.val i k
  let S := braidSixS (gap T i : ℂ)⁻¹ (gap T k : ℂ)⁻¹ ((gap T i+gap T k:ℤ):ℂ)⁻¹
    (offDiagonal (gap T i)) (offDiagonal (gap T k))
    (offDiagonal (gap T i+gap T k))
  let R := braidSixT (gap T i : ℂ)⁻¹ (gap T k : ℂ)⁻¹ ((gap T i+gap T k:ℤ):ℂ)⁻¹
    (offDiagonal (gap T i)) (offDiagonal (gap T k))
    (offDiagonal (gap T i+gap T k))
  have hS : generator lam i * J = J*S := braidColumns_intertwineS T.val i k hik
  have hR : generator lam k * J = J*R := braidColumns_intertwineT T.val i k hik
  have hmul (A B : Matrix (Tableau lam) (Tableau lam) ℂ)
      (X Y : Matrix (Fin 6) (Fin 6) ℂ)
      (hA : A*J = J*X) (hB : B*J = J*Y) : (A*B)*J = J*(X*Y) := by
    rw [Matrix.mul_assoc,hB,←Matrix.mul_assoc,hA,Matrix.mul_assoc]
  have h₀ := hmul (generator lam i * generator lam k) (generator lam i) (S*R) S
    (hmul (generator lam i) (generator lam k) S R hS hR) hS
  have h₁ := hmul (generator lam k * generator lam i) (generator lam k) (R*S) R
    (hmul (generator lam k) (generator lam i) R S hR hS) hR
  have hformal : S*R*S = R*S*R := braidSix_tableau T i k hik
  have hjoined : (generator lam i * generator lam k * generator lam i)*J =
      (generator lam k * generator lam i * generator lam k)*J := by
    rw [h₀,h₁,hformal]
  have hcol := congrArg (fun M : Matrix (Tableau lam) (Fin 6) ℂ => M U 0) hjoined
  have hval (V : Tableau lam) : V.val = T.val ↔ V = T := by
    constructor
    · exact Subtype.ext
    · intro h; subst V; rfl
  simpa [J,Matrix.mul_apply,braidColumns,braidOrders,rawVector,hval] using hcol

end C126YoungOrthogonal

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

lemma generatorNat_sq {n : ℕ} (lam : Shape n) (i : ℕ) (hi : i + 1 < n) :
    generatorNat lam i * generatorNat lam i = 1 := by
  unfold generatorNat
  rw [dite_eq_left hi]
  exact generator_sq lam _

lemma generatorNat_distant {n : ℕ} (lam : Shape n) (i k : ℕ)
    (hi : i + 1 < n) (hk : k + 1 < n) (hfar : i + 1 < k ∨ k + 1 < i) :
    generatorNat lam i * generatorNat lam k = generatorNat lam k * generatorNat lam i := by
  unfold generatorNat
  rw [dite_eq_left hi,dite_eq_left hk]
  apply generator_distant
  exact hfar

lemma generatorNat_braid {n : ℕ} (lam : Shape n) (i : ℕ) (hi : i + 2 < n) :
    generatorNat lam i * generatorNat lam (i+1) * generatorNat lam i =
      generatorNat lam (i+1) * generatorNat lam i * generatorNat lam (i+1) := by
  have hi' : i + 1 < n := by omega
  have hk' : i + 1 + 1 < n := by omega
  unfold generatorNat
  rw [dite_eq_left hi',dite_eq_left hk']
  apply generator_braid
  rfl

lemma evalMatrixWord_append {n : ℕ} (lam : Shape n) (u v : List ℕ) :
    evalMatrixWord lam (u++v) = evalMatrixWord lam u * evalMatrixWord lam v := by
  simp [evalMatrixWord,List.map_append,List.prod_append]

/-- All explicitly generated Coxeter word relations preserve the actual P3
matrix products. This is the soundness direction only; the type-A permutation
presentation/completeness direction is a separate unproved target. -/
theorem evalMatrixWord_coxeter {n : ℕ} (lam : Shape n) {u v : List ℕ}
    (h : CoxeterEq n u v) : evalMatrixWord lam u = evalMatrixWord lam v := by
  induction h with
  | refl w => rfl
  | symm h ih => exact ih.symm
  | trans h₀ h₁ ih₀ ih₁ => exact ih₀.trans ih₁
  | context p q h ih => simp only [evalMatrixWord_append]; rw [ih]
  | involution i hi => simpa [evalMatrixWord] using generatorNat_sq lam i hi
  | distant i k hi hk hfar =>
      simpa [evalMatrixWord] using generatorNat_distant lam i k hi hk hfar
  | braid i hi =>
      simpa [evalMatrixWord,Matrix.mul_assoc] using generatorNat_braid lam i hi

end C126YoungOrthogonal
