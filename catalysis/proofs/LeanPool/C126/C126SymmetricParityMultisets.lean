module

public import LeanPool.C126.C126SymmetricContingencyDimension

@[expose] public section


noncomputable section
namespace C126SymmetricParityMultisets
open C126SymmetricContingencyDimension C126SymmetricWordOrbits
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev EvenUnordered (n : ℕ) (A : Type*) :=
  {t : Sym (Sym2 A) n // ∀ e : Sym2 A, ¬e.IsDiag → 2 ∣ Multiset.count e t.val}

def orbitWeight {A : Type*} (e : Sym2 A) : ℕ := if e.IsDiag then 1 else 2

theorem sym2_fiber_card {A : Type*} [Fintype A] (e : Sym2 A) :
    Fintype.card {ab : A × A // s(ab.1,ab.2) = e} = orbitWeight e := by
  rw [← Nat.card_eq_fintype_card]
  change (Sym2.mk.uncurry ⁻¹' {e}).ncard = _
  exact Sym2.ncard_mk_fiber e

theorem count_swap {n : ℕ} {A : Type*} (s : SymmetricContingency n A) (a b : A) :
    Multiset.count (a,b) s.val.val = Multiset.count (b,a) s.val.val := by
  have he := congrArg (fun u : Sym (A × A) n => Multiset.count (a,b) u.val) s.property
  change Multiset.count (a,b) (s.val.val.map Prod.swap) = _ at he
  have hc := Multiset.count_map_eq_count' Prod.swap s.val.val (Equiv.prodComm A A).injective (b,a)
  change Multiset.count (a,b) (s.val.val.map Prod.swap) = Multiset.count (b,a) s.val.val at hc
  exact (hc.symm.trans he).symm

def toEvenUnordered {n : ℕ} {A : Type*} (s : SymmetricContingency n A) :
    EvenUnordered n A :=
  ⟨unorderedBag s.val, by
    intro e he
    obtain ⟨⟨a,b⟩,rfl⟩ := Quot.exists_rep e
    have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using he
    change 2 ∣ Multiset.count s(a,b) (s.val.val.map _)
    rw [unordered_count, ite_eq_right hab, count_swap s a b]
    exact ⟨Multiset.count (b,a) s.val.val, by omega⟩⟩

theorem toEvenUnordered_injective {n : ℕ} {A : Type*} :
    Function.Injective (toEvenUnordered (n := n) (A := A)) := by
  intro s t h
  apply Subtype.ext
  exact unorderedBag_injective_symmetric s.val t.val s.property t.property
    (congrArg Subtype.val h)

def orderedCount {n : ℕ} {A : Type*} (t : EvenUnordered n A) (ab : A × A) : ℕ :=
  Multiset.count s(ab.1,ab.2) t.val.val / orbitWeight s(ab.1,ab.2)

theorem orderedCount_swap {n : ℕ} {A : Type*} (t : EvenUnordered n A) (ab : A × A) :
    orderedCount t ab.swap = orderedCount t ab := by
  simp only [orderedCount, Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap]

theorem orderedCount_sum {n : ℕ} {A : Type*} [Fintype A] (t : EvenUnordered n A) :
    (∑ ab : A × A, orderedCount t ab) = n := by
  classical
  calc
    _ = ∑ e : Sym2 A, ∑ ab : {ab : A × A // s(ab.1,ab.2) = e},
        orderedCount t ab.val := (Fintype.sum_fiberwise (fun ab : A × A => s(ab.1,ab.2)) _).symm
    _ = ∑ e : Sym2 A, Multiset.count e t.val.val := by
      apply Finset.sum_congr rfl
      intro e _
      have hconst (ab : {ab : A × A // s(ab.1,ab.2) = e}) :
          orderedCount t ab.val = Multiset.count e t.val.val / orbitWeight e := by
        simp only [orderedCount, ab.property]
      simp_rw [hconst]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sym2_fiber_card]
      by_cases he : e.IsDiag
      · simp [orbitWeight, he]
      · have hd := t.property e he
        simpa [orbitWeight, he] using Nat.mul_div_cancel' hd
    _ = n := ((Sym.equivNatSumOfFintype (Sym2 A) n) t.val).property

def orderedSym {n : ℕ} {A : Type*} [Fintype A] (t : EvenUnordered n A) : Sym (A × A) n :=
  (Sym.equivNatSumOfFintype (A × A) n).symm ⟨orderedCount t, orderedCount_sum t⟩

theorem orderedSym_count {n : ℕ} {A : Type*} [Fintype A] (t : EvenUnordered n A) (ab : A × A) :
    Multiset.count ab (orderedSym t).val = orderedCount t ab := by
  have he := congrArg (fun f : {f : A × A → ℕ // ∑ ab, f ab = n} => f.val ab)
    ((Sym.equivNatSumOfFintype (A × A) n).apply_symm_apply
      ⟨orderedCount t, orderedCount_sum t⟩)
  exact he

theorem orderedSym_symmetric {n : ℕ} {A : Type*} [Fintype A] (t : EvenUnordered n A) :
    (orderedSym t).map Prod.swap = orderedSym t := by
  apply Sym.ext
  apply Multiset.ext.mpr
  rintro ⟨a,b⟩
  change Multiset.count (a,b) ((orderedSym t).val.map Prod.swap) = _
  have hc := Multiset.count_map_eq_count' Prod.swap (orderedSym t).val
    (Equiv.prodComm A A).injective (b,a)
  change Multiset.count (a,b) ((orderedSym t).val.map Prod.swap) =
    Multiset.count (b,a) (orderedSym t).val at hc
  rw [hc, orderedSym_count]
  change orderedCount t (b,a) = Multiset.count (a,b) (orderedSym t).val
  rw [orderedSym_count]
  exact orderedCount_swap t (a,b)

theorem orderedSym_unorderedBag {n : ℕ} {A : Type*} [Fintype A] (t : EvenUnordered n A) :
    unorderedBag (orderedSym t) = t.val := by
  apply Sym.ext
  apply Multiset.ext.mpr
  intro e
  obtain ⟨⟨a,b⟩,rfl⟩ := Quot.exists_rep e
  change Multiset.count s(a,b) ((orderedSym t).val.map _) = Multiset.count s(a,b) t.val.val
  rw [unordered_count, orderedSym_count, orderedSym_count]
  by_cases hab : a = b
  · subst b
    simp [orderedCount, orbitWeight]
  · have hd := t.property s(a,b) (by simpa only [Sym2.mk_isDiag_iff] using hab)
    have hs := orderedCount_swap t (a,b)
    simp only [ite_eq_right hab]
    rw [← hs]
    simp only [orderedCount, orbitWeight, Sym2.mk_isDiag_iff, Prod.fst_swap, Prod.snd_swap,
      Sym2.eq_swap, ite_eq_right hab]
    omega

theorem toEvenUnordered_surjective {n : ℕ} {A : Type*} [Fintype A] :
    Function.Surjective (toEvenUnordered (n := n) (A := A)) := by
  intro t
  refine ⟨⟨orderedSym t, orderedSym_symmetric t⟩, ?_⟩
  apply Subtype.ext
  exact orderedSym_unorderedBag t

/-- Independent loop counts and balanced edge counts are exact coordinates
for symmetric contingency matrices. -/
def symmetricParityEquiv {n : ℕ} {A : Type*} [Fintype A] :
    SymmetricContingency n A ≃ EvenUnordered n A :=
  Equiv.ofBijective toEvenUnordered ⟨toEvenUnordered_injective, toEvenUnordered_surjective⟩

end C126SymmetricParityMultisets
