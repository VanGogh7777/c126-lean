module

public import LeanPool.C126.C126StableWordBound

@[expose] public section


/-! An exact all-size symmetric-contingency interpretation of the ACTUAL
retained dimension. This avoids individual Schur/Weyl label formulas. -/
noncomputable section
namespace C126SymmetricContingencyDimension
open C126StableWordBound C126SymmetricWordOrbits C126TwistedBurnside
attribute [local instance] Classical.propDecidable

theorem bag_surjective {n : ℕ} {A : Type*} :
    Function.Surjective (bag (n := n) (A := A)) := by
  intro s
  let v : List.Vector A n := ⟨s.val.toList, by simpa using s.property⟩
  refine ⟨v.get, ?_⟩
  apply Sym.ext
  have hv := congrArg List.Vector.toList (List.Vector.ofFn_get v)
  rw [List.Vector.toList_ofFn] at hv
  change Finset.univ.val.map v.get = s.val
  calc
    _ = (List.ofFn v.get : Multiset A) := by simp
    _ = (v.toList : Multiset A) := congrArg (fun l : List A => (l : Multiset A)) hv
    _ = s.val := by simpa [v, List.Vector.toList] using Multiset.coe_toList s.val

abbrev SymmetricContingency (n : ℕ) (A : Type*) :=
  {s : Sym (A × A) n // s.map Prod.swap = s}

def stableContingency {n : ℕ} {A : Type*} [Fintype A]
    (q : StableWordOrbit n A) : SymmetricContingency n A :=
  ⟨bag q.val.out, stable_bag_symmetric q⟩

theorem stableContingency_injective {n : ℕ} {A : Type*} [Fintype A] :
    Function.Injective (stableContingency (n := n) (A := A)) := by
  intro q r h
  apply stableUnordered_injective
  exact congrArg (fun s : SymmetricContingency n A => unorderedBag s.val) h

theorem stableContingency_surjective {n : ℕ} {A : Type*} [Fintype A] :
    Function.Surjective (stableContingency (n := n) (A := A)) := by
  intro s
  obtain ⟨f,hf⟩ := bag_surjective s.val
  let q : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Word n (A × A)) :=
    Quotient.mk'' f
  have hout : bag q.out = bag f := by
    have hr : MulAction.orbitRel (Equiv.Perm (Fin n)) (Word n (A × A)) q.out f :=
      Quotient.exact (Quotient.out_eq' q)
    exact (bag_eq_iff_orbit q.out f).mpr hr
  have hsym : bag (swapWord q.out) = bag q.out := by
    rw [bag_swapWord, hout, hf]
    exact s.property
  have hr := (bag_eq_iff_orbit (swapWord q.out) q.out).mp hsym
  let qstable : StableWordOrbit n A := ⟨q, by
    obtain ⟨p,hp⟩ := hr
    exact ⟨⟨p,hp⟩⟩⟩
  refine ⟨qstable, ?_⟩
  apply Subtype.ext
  exact hout.trans hf

/-- Every transpose-invariant nonnegative contingency multiset occurs as an
actual coordinate-word orbit, and each occurs exactly once. -/
def stableContingencyEquiv {n : ℕ} {A : Type*} [Fintype A] :
    StableWordOrbit n A ≃ SymmetricContingency n A :=
  Equiv.ofBijective stableContingency
    ⟨stableContingency_injective, stableContingency_surjective⟩

theorem stableWord_card_symmetricContingency {n : ℕ} {A : Type*} [Fintype A] :
    Fintype.card (StableWordOrbit n A) = Fintype.card (SymmetricContingency n A) :=
  Fintype.card_congr stableContingencyEquiv

end C126SymmetricContingencyDimension
