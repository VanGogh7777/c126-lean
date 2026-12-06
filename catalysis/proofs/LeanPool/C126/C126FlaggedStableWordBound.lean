module

public import LeanPool.C126.C126StableWordBound

@[expose] public section


noncomputable section
namespace C126FlaggedStableWordBound
open C126StableWordBound
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def extractLeft {A B : Type*} (s : Multiset (A ⊕ B)) : Multiset A :=
  s.filterMap (fun x => match x with | .inl a => some a | .inr _ => none)

def extractRight {A B : Type*} (s : Multiset (A ⊕ B)) : Multiset B :=
  s.filterMap (fun x => match x with | .inl _ => none | .inr b => some b)

theorem filterMap_none {A B : Type*} (s : Multiset A) :
    s.filterMap (fun _ => (none : Option B)) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => simpa using ih

theorem extractLeft_disjSum {A B : Type*} (s : Multiset A) (t : Multiset B) :
    extractLeft (s.disjSum t) = s := by
  simp only [extractLeft, Multiset.disjSum, Multiset.filterMap_add, Multiset.filterMap_map,
    Function.comp_def]
  rw [Multiset.filterMap_some, filterMap_none, add_zero]

theorem extractRight_disjSum {A B : Type*} (s : Multiset A) (t : Multiset B) :
    extractRight (s.disjSum t) = t := by
  simp only [extractRight, Multiset.disjSum, Multiset.filterMap_add, Multiset.filterMap_map,
    Function.comp_def]
  rw [Multiset.filterMap_some, filterMap_none, zero_add]

abbrev FlagStable (m : ℕ) (A B : Type*) [Fintype A] [Fintype B] :=
  Σ j : Fin (m+1), StableWordOrbit j.val A × StableWordOrbit (m-j.val) B

def flagUnordered {m : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (q : FlagStable m A B) : Sym (Sym2 A ⊕ Sym2 B) m :=
  ⟨(stableUnordered q.2.1).val.disjSum (stableUnordered q.2.2).val, by
    rw [Multiset.card_disjSum, (stableUnordered q.2.1).property,
      (stableUnordered q.2.2).property]
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ q.1.isLt)⟩

theorem flagUnordered_injective {m : ℕ} {A B : Type*} [Fintype A] [Fintype B] :
    Function.Injective (flagUnordered (m := m) (A := A) (B := B)) := by
  rintro ⟨j,s,t⟩ ⟨k,u,v⟩ h
  have hl := congrArg (fun z : Sym (Sym2 A ⊕ Sym2 B) m => extractLeft z.val) h
  have hr := congrArg (fun z : Sym (Sym2 A ⊕ Sym2 B) m => extractRight z.val) h
  change extractLeft ((stableUnordered s).val.disjSum (stableUnordered t).val) =
    extractLeft ((stableUnordered u).val.disjSum (stableUnordered v).val) at hl
  change extractRight ((stableUnordered s).val.disjSum (stableUnordered t).val) =
    extractRight ((stableUnordered u).val.disjSum (stableUnordered v).val) at hr
  rw [extractLeft_disjSum, extractLeft_disjSum] at hl
  rw [extractRight_disjSum, extractRight_disjSum] at hr
  have hj : j = k := Fin.ext <| by
    simpa only [(stableUnordered s).property, (stableUnordered u).property] using
      congrArg Multiset.card hl
  subst k
  have hs : s = u := stableUnordered_injective (Sym.ext hl)
  have ht : t = v := stableUnordered_injective (Sym.ext hr)
  subst u
  subst v
  rfl

/-- The complete sum over physical flags has the exact desired polynomial
degree; the flag index is encoded by the left multiset's cardinality. -/
theorem flagged_card_le (m : ℕ) (A B : Type*) [Fintype A] [Fintype B] :
    (∑ j : Fin (m+1), Fintype.card (StableWordOrbit j.val A) *
      Fintype.card (StableWordOrbit (m-j.val) B)) ≤
      Nat.choose (Fintype.card (Sym2 A) + Fintype.card (Sym2 B) + m - 1) m := by
  calc
    _ = Fintype.card (FlagStable m A B) := by simp only [FlagStable, Fintype.card_sigma, Fintype.card_prod]
    _ ≤ Fintype.card (Sym (Sym2 A ⊕ Sym2 B) m) :=
      Fintype.card_le_of_injective flagUnordered flagUnordered_injective
    _ = _ := by rw [Sym.card_sym_eq_choose, Fintype.card_sum]

theorem sym2_card (A : Type*) [Fintype A] :
    Fintype.card (Sym2 A) = Fintype.card A + Nat.choose (Fintype.card A) 2 := by
  rw [Sym2.card, Nat.choose_succ_succ]
  simp

/-- In source notation, A=d+e, B=choose(d,2)+choose(e,2), p=A+B-1. -/
theorem flagged_card_le_source (m : ℕ) (A B : Type*) [Fintype A] [Fintype B]
    (hpos : 0 < Fintype.card A + Fintype.card B) :
    (∑ j : Fin (m+1), Fintype.card (StableWordOrbit j.val A) *
      Fintype.card (StableWordOrbit (m-j.val) B)) ≤
      Nat.choose (m + (Fintype.card A + Fintype.card B +
        (Fintype.card A).choose 2 + (Fintype.card B).choose 2 - 1))
        (Fintype.card A + Fintype.card B +
        (Fintype.card A).choose 2 + (Fintype.card B).choose 2 - 1) := by
  have h := flagged_card_le m A B
  rw [sym2_card, sym2_card] at h
  have htop : Fintype.card A + (Fintype.card A).choose 2 +
      (Fintype.card B + (Fintype.card B).choose 2) + m - 1 =
      m + (Fintype.card A + Fintype.card B +
        (Fintype.card A).choose 2 + (Fintype.card B).choose 2 - 1) := by omega
  rw [htop] at h
  exact h.trans_eq Nat.choose_symm_add

end C126FlaggedStableWordBound
