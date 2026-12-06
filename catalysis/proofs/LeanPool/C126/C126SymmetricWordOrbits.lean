module

public import LeanPool.C126.C126TwistedBurnside
public import Mathlib

@[expose] public section


/-! Coordinate permutation orbits of symmetric ordered-pair words inject
into multisets of unordered pairs. This gives the sharp polynomial degree
without assuming a Littlewood identity or Schur-module dimension. -/
noncomputable section
namespace C126SymmetricWordOrbits
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev Word (n : ℕ) (A : Type*) := Fin n → A

instance wordAction (n : ℕ) (A : Type*) : MulAction (Equiv.Perm (Fin n)) (Word n A) where
  smul p f := fun i => f (p⁻¹ i)
  one_smul f := by funext i; change f ((1 : Equiv.Perm (Fin n))⁻¹ i) = f i; rfl
  mul_smul p q f := by
    funext i
    change f ((p * q)⁻¹ i) = f (q⁻¹ (p⁻¹ i))
    simp

theorem smul_apply {n : ℕ} {A : Type*} (p : Equiv.Perm (Fin n)) (f : Word n A)
    (i : Fin n) : (p • f) i = f (p⁻¹ i) := rfl

def bag {n : ℕ} {A : Type*} (f : Word n A) : Sym A n :=
  ⟨Finset.univ.val.map f, by simp⟩

theorem bag_count {n : ℕ} {A : Type*} [Fintype A] (f : Word n A) (a : A) :
    Multiset.count a (bag f).val = Fintype.card {i : Fin n // f i = a} := by
  classical
  change Multiset.count a (Finset.univ.val.map f) = _
  rw [Multiset.count_map]
  change (Finset.univ.filter (fun i => a = f i)).card = _
  simp only [Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

theorem bag_smul {n : ℕ} {A : Type*} [Fintype A] (p : Equiv.Perm (Fin n))
    (f : Word n A) : bag (p • f) = bag f := by
  classical
  apply Sym.ext
  apply Multiset.ext.mpr
  intro a
  change Multiset.count a (bag (p • f)).val = Multiset.count a (bag f).val
  rw [bag_count, bag_count]
  apply Fintype.card_congr
  exact p.symm.subtypeEquiv (by intro i; rfl)

theorem bag_eq_iff_orbit {n : ℕ} {A : Type*} [Fintype A] (f g : Word n A) :
    bag f = bag g ↔ MulAction.orbitRel (Equiv.Perm (Fin n)) (Word n A) f g := by
  classical
  constructor
  · intro h
    have hc (a : A) : Fintype.card {i : Fin n // f i = a} =
        Fintype.card {i : Fin n // g i = a} := by
      simpa only [bag_count] using congrArg (fun s : Sym A n => Multiset.count a s.val) h
    let e : Fin n ≃ Fin n := Equiv.ofFiberEquiv (fun a => Fintype.equivOfCardEq (hc a))
    have he (i : Fin n) : g (e i) = f i := Equiv.ofFiberEquiv_map _ i
    exact ⟨e.symm, by funext i; simpa [smul_apply] using (he i)⟩
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact bag_smul p g

def swapWord {n : ℕ} {A : Type*} (f : Word n (A × A)) : Word n (A × A) :=
  fun i => (f i).swap

theorem swapWord_equivariant {n : ℕ} {A : Type*} (p : Equiv.Perm (Fin n))
    (f : Word n (A × A)) : swapWord (p • f) = p • swapWord f := rfl

def unorderedBag {n : ℕ} {A : Type*} (s : Sym (A × A) n) : Sym (Sym2 A) n :=
  s.map (fun a => s(a.1, a.2))

theorem unordered_count {A : Type*} (s : Multiset (A × A)) (a b : A) :
    Multiset.count s(a,b) (s.map (fun c => s(c.1,c.2))) =
      if a = b then Multiset.count (a,b) s
      else Multiset.count (a,b) s + Multiset.count (b,a) s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons c s ih =>
    rcases c with ⟨c,d⟩
    by_cases hab : a = b
    · subst b
      rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
      simp [Sym2.eq_iff, Prod.ext_iff, eq_comm, and_comm]
    · by_cases hca : c = a <;> by_cases hcb : c = b <;>
        by_cases hda : d = a <;> by_cases hdb : d = b <;>
        simp_all [Multiset.count_cons, Sym2.eq_iff, Prod.ext_iff, eq_comm] <;> omega

/-- On transpose-invariant multisets, forgetting pair orientation is
injective; off-diagonal counts appear twice. -/
theorem unorderedBag_injective_symmetric {n : ℕ} {A : Type*}
    (s t : Sym (A × A) n)
    (hs : s.map Prod.swap = s) (ht : t.map Prod.swap = t)
    (h : unorderedBag s = unorderedBag t) : s = t := by
  classical
  apply Sym.ext
  apply Multiset.ext.mpr
  rintro ⟨a,b⟩
  change Multiset.count (a,b) s.val = Multiset.count (a,b) t.val
  have hsc : Multiset.count (a,b) s.val = Multiset.count (b,a) s.val := by
    have he := congrArg (fun u : Sym (A × A) n => Multiset.count (a,b) u.val) hs
    change Multiset.count (a,b) (s.val.map Prod.swap) = Multiset.count (a,b) s.val at he
    have hc := Multiset.count_map_eq_count' Prod.swap s.val (Equiv.prodComm A A).injective (b,a)
    change Multiset.count (a,b) (s.val.map Prod.swap) = Multiset.count (b,a) s.val at hc
    exact (hc.symm.trans he).symm
  have htc : Multiset.count (a,b) t.val = Multiset.count (b,a) t.val := by
    have he := congrArg (fun u : Sym (A × A) n => Multiset.count (a,b) u.val) ht
    change Multiset.count (a,b) (t.val.map Prod.swap) = Multiset.count (a,b) t.val at he
    have hc := Multiset.count_map_eq_count' Prod.swap t.val (Equiv.prodComm A A).injective (b,a)
    change Multiset.count (a,b) (t.val.map Prod.swap) = Multiset.count (b,a) t.val at hc
    exact (hc.symm.trans he).symm
  have he := congrArg (fun u : Sym (Sym2 A) n => Multiset.count s(a,b) u.val) h
  change Multiset.count s(a,b) (s.val.map _) = Multiset.count s(a,b) (t.val.map _) at he
  rw [unordered_count, unordered_count] at he
  split_ifs at he with hab
  · exact he
  · omega

end C126SymmetricWordOrbits
