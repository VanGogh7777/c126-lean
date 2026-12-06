module

public import LeanPool.C126.C126FlaggedPhysicalTwirlCodec

@[expose] public section


/-! Dimensions of the actual physical Fourier projector ranges.  The spectral
frame's choice of basis does not enter the cardinality calculation. -/
noncomputable section
namespace C126PhysicalProjectorDimension
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicPermutationSymmetry C126SectorPermutationRepresentation
open C126MatrixUnitCommutantCodec C126FlaggedPhysicalTwirlCodec
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Trace of an actual orthogonal range projector is its frame cardinality. -/
theorem frame_card_trace {H K : Type} [Fintype H] [Fintype K] [DecidableEq K]
    (C : Rect H K) (hC : Cᴴ * C = 1) :
    (Fintype.card K : ℂ) = Matrix.trace (C * Cᴴ) := by
  rw [Matrix.trace_mul_comm, hC, Matrix.trace_one]

/-- The codec retains precisely the rank of its actual anchor projector. -/
theorem retainedIndex_card_trace {J H : Type} [Fintype J] [Fintype H] [DecidableEq H]
    {M : J → Type} [∀ a, Fintype (M a)]
    (F : ∀ a, M a → M a → Rect H H) (hF : MatrixUnits M F)
    (t : ∀ a, M a) (a : J) :
    (Fintype.card (Canonical.retainedIndex F hF t a) : ℂ) =
      Matrix.trace (F a (t a) (t a)) := by
  rw [← Canonical.rangeFrame_range F hF t a]
  exact frame_card_trace _ (Canonical.rangeFrame_isometry F hF t a)

/-- All actual diagonal matrix units have the same trace, including zero ranges. -/
theorem diagonal_trace_eq {J H : Type} [Fintype J] [Fintype H]
    {M : J → Type} [∀ a, Fintype (M a)]
    (F : ∀ a, M a → M a → Rect H H) (hF : MatrixUnits M F)
    (a : J) (b c : M a) : Matrix.trace (F a b b) = Matrix.trace (F a c c) := by
  calc
    _ = Matrix.trace (F a b c * F a c b) := by rw [hF.mul_same]; simp
    _ = Matrix.trace (F a c b * F a b c) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [hF.mul_same]; simp

/-- Changing the chosen tableau anchor does not change the retained dimension. -/
theorem retainedIndex_card_anchor_independent {J H : Type}
    [Fintype J] [Fintype H] [DecidableEq H]
    {M : J → Type} [∀ a, Fintype (M a)]
    (F : ∀ a, M a → M a → Rect H H) (hF : MatrixUnits M F)
    (t u : ∀ a, M a) (a : J) :
    Fintype.card (Canonical.retainedIndex F hF t a) =
      Fintype.card (Canonical.retainedIndex F hF u a) := by
  have h : (Fintype.card (Canonical.retainedIndex F hF t a) : ℂ) =
      (Fintype.card (Canonical.retainedIndex F hF u a) : ℂ) := by
    rw [retainedIndex_card_trace, retainedIndex_card_trace]
    exact diagonal_trace_eq F hF a (t a) (u a)
  exact_mod_cast h

/-- Cycles include fixed points; for an empty site type the quotient is empty. -/
abbrev Cycles {I : Type} (p : Equiv.Perm I) := Quotient (Equiv.Perm.SameCycle.setoid p)

instance {I : Type} [Fintype I] (p : Equiv.Perm I) : Fintype (Cycles p) :=
  Fintype.ofFinite _

def cycleCount {I : Type} [Fintype I] (p : Equiv.Perm I) : ℕ := Fintype.card (Cycles p)

/-- A word fixed by a site permutation is constant on each of its cycles. -/
def InvariantWords {I : Type} (A : Type) (p : Equiv.Perm I) :=
  {w : I → A // ∀ i, w (p i) = w i}

private theorem invariant_pow {I A : Type} (p : Equiv.Perm I)
    (w : InvariantWords A p) (n : ℕ) (i : I) : w.val ((p^n) i) = w.val i := by
  induction n with
  | zero => rfl
  | succ n hn => simpa only [pow_succ', Equiv.Perm.mul_apply, w.property] using hn

theorem invariant_sameCycle {I A : Type} [Fintype I]
    (p : Equiv.Perm I) (w : InvariantWords A p) {i j : I}
    (h : p.SameCycle i j) : w.val i = w.val j := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  exact (invariant_pow p w n i).symm

/-- Independent choices of a symbol on every cycle give exactly the fixed words. -/
def invariantWordsEquiv {I A : Type} [Fintype I] (p : Equiv.Perm I) :
    InvariantWords A p ≃ (Cycles p → A) where
  toFun w := Quotient.lift w.val (fun _ _ h => invariant_sameCycle p w h)
  invFun f := ⟨fun i => f (Quotient.mk _ i), fun i =>
    congrArg f (Quotient.sound (show p.SameCycle (p i) i from ⟨-1, by simp⟩))⟩
  left_inv w := by apply Subtype.ext; rfl
  right_inv f := by funext q; exact Quotient.inductionOn q (fun _ => rfl)

/-- The actual tensor-basis convention uses the inverse site map. Its fixed words
are exactly the words constant on cycles of the original permutation. -/
def siteFixedWordsEquiv (A : Type) (k : ℕ) (p : Equiv.Perm (Fin k)) :
    {x : Basis A k // sitePermutation A k p x = x} ≃ InvariantWords A p where
  toFun x := ⟨wordsEquiv A k x.val, by
    intro i
    have h := congrArg (fun y => wordsEquiv A k y (p i)) x.property
    simpa only [words_sitePermutation, Equiv.symm_apply_apply] using h.symm⟩
  invFun w := ⟨(wordsEquiv A k).symm w.val, by
    apply (wordsEquiv A k).injective
    funext i
    rw [words_sitePermutation]
    simp only [Equiv.apply_symm_apply]
    have h := w.property (p.symm i)
    simpa only [Equiv.apply_symm_apply] using h.symm⟩
  left_inv x := by apply Subtype.ext; exact (wordsEquiv A k).symm_apply_apply x.val
  right_inv w := by apply Subtype.ext; exact (wordsEquiv A k).apply_symm_apply w.val

/-- Trace of the literal physical permutation matrix counts its fixed basis words. -/
theorem permutation_trace {H : Type} [Fintype H] (p : Equiv.Perm H) :
    Matrix.trace (permutation p) = (Fintype.card {x : H // p x = x} : ℂ) := by
  classical
  simp only [Matrix.trace, Matrix.diag, permutation, inclusion, Equiv.coe_toEmbedding]
  simp [Fintype.card_subtype, eq_comm]

/-- The physical tensor-word permutation trace, proved by actual fixed words. -/
theorem sitePermutation_trace (A : Type) [Fintype A] (k : ℕ)
    (p : Equiv.Perm (Fin k)) :
    Matrix.trace (permutation (sitePermutation A k p)) =
      (Fintype.card A : ℂ) ^ cycleCount p := by
  rw [permutation_trace]
  have hc := Fintype.card_congr ((siteFixedWordsEquiv A k p).trans (invariantWordsEquiv p))
  rw [hc, Fintype.card_fun, Nat.cast_pow]
  rfl

/-- The actual saved sector has independent source and target fixed words. -/
def sectorFixedEquiv {S T : Type} (m : ℕ) (j : Fin (m+1)) (g : SectorGroup m j) :
    {x : Sector S T m j // sectorPermutation S T m j g.1 g.2 x = x} ≃
      {x : Basis S j.val // sitePermutation S j.val g.1 x = x} ×
      {x : Basis T (m-j.val) // sitePermutation T (m-j.val) g.2 x = x} where
  toFun x := (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2, congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val,x.2.val), Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- No character/trace formula is assumed: this follows from the actual word map. -/
theorem physicalP_trace {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1)) (g : SectorGroup m j) :
    Matrix.trace (physicalP S T m j g) =
      (Fintype.card S : ℂ)^cycleCount g.1 * (Fintype.card T : ℂ)^cycleCount g.2 := by
  rw [physicalP, permutation_trace]
  have hc := Fintype.card_congr (sectorFixedEquiv (S := S) (T := T) m j g)
  have hc' : (Fintype.card {x : Sector S T m j // sectorPermutation S T m j g.1 g.2 x = x} : ℂ) =
      (Fintype.card ({x : Basis S j.val // sitePermutation S j.val g.1 x = x} ×
      {x : Basis T (m-j.val) // sitePermutation T (m-j.val) g.2 x = x}) : ℂ) := by
    exact_mod_cast hc
  calc
    _ = (Fintype.card ({x : Basis S j.val // sitePermutation S j.val g.1 x = x} ×
      {x : Basis T (m-j.val) // sitePermutation T (m-j.val) g.2 x = x}) : ℂ) := by
      convert hc' using 1 <;> congr!
    _ = _ := by
      rw [Fintype.card_prod, Nat.cast_mul]
      congr 1
      · have h := Fintype.card_congr ((siteFixedWordsEquiv S j.val g.1).trans (invariantWordsEquiv g.1))
        rw [h, Fintype.card_fun, Nat.cast_pow]; rfl
      · have h := Fintype.card_congr ((siteFixedWordsEquiv T (m-j.val) g.2).trans (invariantWordsEquiv g.2))
        rw [h, Fintype.card_fun, Nat.cast_pow]; rfl

end C126PhysicalProjectorDimension
