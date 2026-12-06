module

public import LeanPool.C126.C126TableauConnectivity
public import LeanPool.C126.C126TableauNonempty

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# Exact C12 scalar conclusions and endpoint dimensions

CORE DRE6, parent C126-review-006. Candidate proof source: UNCOMPILED.
The imported connectivity/nonemptiness modules are supplied in this same
delivery; they are new proof candidates, not accepted upstream dependencies.
The existing C126 definitions and conditional C12 theorem are unchanged.
-/

noncomputable section
namespace C126YoungOrthogonal
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- At zero or one label, two tableau equivalences necessarily agree. -/
theorem tableau_subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1)
    (lam : Shape n) : Subsingleton (Tableau lam) := by
  classical
  refine ⟨?_⟩
  intro T U
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have hidx : U.val.symm (T.val i) = i := by
    apply Fin.ext
    have hi : i.val < n := i.isLt
    have hj : (U.val.symm (T.val i)).val < n :=
      (U.val.symm (T.val i)).isLt
    omega
  calc
    T.val i = U.val (U.val.symm (T.val i)) :=
      (U.val.apply_symm_apply (T.val i)).symm
    _ = U.val i := congrArg U.val hidx

/-- Nonemptiness and endpoint subsingletonity give dimension exactly one. -/
theorem tableau_card_one_of_le_one {n : ℕ} (hn : n ≤ 1)
    (lam : Shape n) : Fintype.card (Tableau lam) = 1 := by
  classical
  letI : Subsingleton (Tableau lam) := tableau_subsingleton_of_le_one hn lam
  letI : Unique (Tableau lam) :=
    { default := Classical.choice (tableau_nonempty lam)
      uniq := fun _ => Subsingleton.elim _ _ }
  exact Fintype.card_unique

/-- Apply the accepted C12 bridge to the newly proved actual connectivity. -/
theorem sameShape_intertwiner_scalar {n : ℕ} (lam : Shape n)
    (X : Matrix (Tableau lam) (Tableau lam) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n),
      youngRep lam g * X = X * youngRep lam g) :
    ∃ z : ℂ, X = z • (1 : Matrix (Tableau lam) (Tableau lam) ℂ) := by
  exact sameShape_intertwiner_scalar_of_legal_connected lam
    (swapGraph_connected lam) X hX

/-- Evaluate on one concrete existing tableau to make the scalar unique. -/
theorem sameShape_intertwiner_scalar_unique {n : ℕ} (lam : Shape n)
    (X : Matrix (Tableau lam) (Tableau lam) ℂ)
    (hX : ∀ g : Equiv.Perm (Fin n),
      youngRep lam g * X = X * youngRep lam g) :
    ∃! z : ℂ, X = z • (1 : Matrix (Tableau lam) (Tableau lam) ℂ) := by
  classical
  obtain ⟨z, hz⟩ := sameShape_intertwiner_scalar lam X hX
  let T0 : Tableau lam := Classical.choice (tableau_nonempty lam)
  refine ⟨z, hz, ?_⟩
  intro w hw
  have heq : w • (1 : Matrix (Tableau lam) (Tableau lam) ℂ) = z • 1 :=
    hw.symm.trans hz
  have hd := congrArg
    (fun A : Matrix (Tableau lam) (Tableau lam) ℂ => A T0 T0) heq
  simpa using hd


end C126YoungOrthogonal
