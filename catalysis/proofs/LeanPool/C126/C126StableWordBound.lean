module

public import LeanPool.C126.C126SymmetricWordOrbits

@[expose] public section


set_option maxHeartbeats 800000

noncomputable section
namespace C126StableWordBound
open C126SymmetricWordOrbits C126TwistedBurnside
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev StableWordOrbit (n : ℕ) (A : Type*) [Fintype A] :=
  StableOrbit (G := Equiv.Perm (Fin n)) (swapWord (n := n) (A := A))

theorem bag_swapWord {n : ℕ} {A : Type*} (f : Word n (A × A)) :
    bag (swapWord f) = (bag f).map Prod.swap := by
  apply Sym.ext
  simp only [bag, swapWord, Sym.map, Multiset.map_map]
  rfl

theorem stable_bag_symmetric {n : ℕ} {A : Type*} [Fintype A]
    (q : StableWordOrbit n A) :
    (bag q.val.out).map Prod.swap = bag q.val.out := by
  obtain ⟨p,hp⟩ := q.property.some
  rw [← bag_swapWord, ← hp]
  exact bag_smul p q.val.out

def stableUnordered {n : ℕ} {A : Type*} [Fintype A]
    (q : StableWordOrbit n A) : Sym (Sym2 A) n := unorderedBag (bag q.val.out)

theorem stableUnordered_injective {n : ℕ} {A : Type*} [Fintype A] :
    Function.Injective (stableUnordered (n := n) (A := A)) := by
  intro q r h
  have he : bag q.val.out = bag r.val.out :=
    unorderedBag_injective_symmetric _ _
      (stable_bag_symmetric q) (stable_bag_symmetric r) h
  have hr := (bag_eq_iff_orbit q.val.out r.val.out).mp he
  have hq : (Quotient.mk'' q.val.out : MulAction.orbitRel.Quotient
      (Equiv.Perm (Fin n)) (Word n (A × A))) = Quotient.mk'' r.val.out :=
    Quotient.sound hr
  apply Subtype.ext
  simpa only [Quotient.out_eq'] using hq

/-- The source's polynomial exponent is obtained by a direct injection into
unordered-pair multisets; no dimension inequality is an assumption. -/
theorem stableWord_card_le {n : ℕ} {A : Type*} [Fintype A] :
    Fintype.card (StableWordOrbit n A) ≤
      Nat.choose (Fintype.card (Sym2 A) + n - 1) n := by
  calc
    _ ≤ Fintype.card (Sym (Sym2 A) n) :=
      Fintype.card_le_of_injective stableUnordered stableUnordered_injective
    _ = _ := Sym.card_sym_eq_choose n

def squareWordEquiv {n : ℕ} {A : Type*} [Fintype A] :
    (Σ f : Word n (A × A), Transport (G := Equiv.Perm (Fin n)) swapWord f) ≃
      (Σ p : Equiv.Perm (Fin n), {w : Word n A // (p * p) • w = w}) where
  toFun z := ⟨z.2.val, ⟨fun i => (z.1 i).1, by
    funext i
    have h1 := congrArg (fun f : Word n (A × A) => (f (z.2.val⁻¹ i)).1) z.2.property
    have h2 := congrArg (fun f : Word n (A × A) => (f i).2) z.2.property
    change (z.1 ((z.2.val * z.2.val)⁻¹ i)).1 = (z.1 i).1
    simpa only [C126SymmetricWordOrbits.smul_apply, swapWord, Prod.fst_swap, Prod.snd_swap,
      mul_inv_rev, Equiv.Perm.mul_apply] using h1.trans h2⟩⟩
  invFun z := ⟨(fun i => (z.2.val i, (z.1 • z.2.val) i)), ⟨z.1, by
    funext i
    apply Prod.ext
    · rfl
    · have hi := congrArg (fun w : Word n A => w i) z.2.property
      simpa only [C126SymmetricWordOrbits.smul_apply, swapWord, Prod.snd_swap, mul_inv_rev,
        Equiv.Perm.mul_apply] using hi⟩⟩
  left_inv := by
    rintro ⟨f,⟨p,hp⟩⟩
    have hf : (fun i => ((f i).1, (p • (fun i => (f i).1)) i)) = f := by
      funext i
      apply Prod.ext
      · rfl
      · exact congrArg (fun f : Word n (A × A) => (f i).1) hp
    apply Sigma.ext hf
    apply (Subtype.heq_iff_coe_eq (fun g => by simp only [hf])).mpr
    rfl
  right_inv := by rintro ⟨p,⟨w,hw⟩⟩; rfl

/-- Actual square-fixed tensor words count the transpose-stable pair orbits. -/
theorem stableWord_square_average {n : ℕ} {A : Type*} [Fintype A] :
    (∑ p : Equiv.Perm (Fin n),
      Fintype.card {w : Word n A // (p * p) • w = w}) =
      Fintype.card (StableWordOrbit n A) * Fintype.card (Equiv.Perm (Fin n)) := by
  calc
    _ = Fintype.card (Σ p : Equiv.Perm (Fin n),
        {w : Word n A // (p * p) • w = w}) := (Fintype.card_sigma).symm
    _ = Fintype.card (Σ f : Word n (A × A),
        Transport (G := Equiv.Perm (Fin n)) swapWord f) :=
      (Fintype.card_congr (squareWordEquiv (n := n) (A := A))).symm
    _ = ∑ f : Word n (A × A),
        Fintype.card (Transport (G := Equiv.Perm (Fin n)) swapWord f) := Fintype.card_sigma
    _ = _ := by
      convert twisted_burnside (G := Equiv.Perm (Fin n)) (X := Word n (A × A))
        (swapWord (n := n) (A := A)) (swapWord_equivariant (n := n) (A := A)) using 1
      apply Finset.sum_congr rfl
      intro f _
      apply congrArg (fun inst : Fintype (Transport (G := Equiv.Perm (Fin n)) swapWord f) =>
        @Fintype.card _ inst)
      exact Subsingleton.elim _ _

end C126StableWordBound
