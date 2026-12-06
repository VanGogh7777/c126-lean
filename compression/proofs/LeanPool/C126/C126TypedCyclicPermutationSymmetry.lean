module

public import LeanPool.C126.C126TypedCyclicActualCovariance

@[expose] public section


/-!
# Actual typed cyclic permutation symmetry

The site action is transported explicitly from Fin k → A to the accepted
recursive Basis A k, so the theorem concerns the actual saved typed sources.
No Schur-Weyl decomposition or mixed-block premise occurs below.
The expectation E is arbitrary complex-linear: equal pointwise integrands are
sent to equal entries, covering the existing continuous-law realization.

Private focused source. Acceptance requires its saved compile and axiom audit;
canonical adoption and scientific review belong to the supervisor.
-/
noncomputable section
namespace C126TypedCyclicPermutationSymmetry
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicActualCovariance
open scoped BigOperators Matrix Kronecker
attribute [local instance] Classical.propDecidable

/-- Literal words in the accepted nested-pair tensor basis. -/
def wordsEquiv (A : Type) : (k : ℕ) → Basis A k ≃ (Fin k → A) :=
  Nat.rec (motive := fun k => Basis A k ≃ (Fin k → A))
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => PUnit.unit
      left_inv := fun x => PUnit.casesOn (motive := fun y => PUnit.unit = y) x rfl
      right_inv := fun _ => funext (fun i => Fin.elim0 i) }
    (fun k ih =>
      (Equiv.prodCongr (Equiv.refl A) ih).trans
        (Fin.consEquiv (fun _ : Fin (k + 1) => A)))

theorem power_eq_product {A : Type} (X : Mat A) (k : ℕ) (x y : Basis A k) :
    power X k x y = ∏ i : Fin k, X (wordsEquiv A k x i) (wordsEquiv A k y i) := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    change X a b * power X k x y = ∏ i : Fin (k+1),
      X (Fin.cons (α := fun _ : Fin (k+1) => A) a (wordsEquiv A k x) i) (Fin.cons (α := fun _ : Fin (k+1) => A) b (wordsEquiv A k y) i)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ih]

/-- Genuine permutation of the accepted recursive tensor basis. -/
def sitePermutation (A : Type) (k : ℕ) (p : Equiv.Perm (Fin k)) :
    Equiv.Perm (Basis A k) :=
  (wordsEquiv A k).trans
    ((Equiv.arrowCongr p (Equiv.refl A)).trans (wordsEquiv A k).symm)

theorem words_sitePermutation {A : Type} (k : ℕ) (p : Equiv.Perm (Fin k))
    (x : Basis A k) (i : Fin k) :
    wordsEquiv A k (sitePermutation A k p x) i = wordsEquiv A k x (p.symm i) := by
  simp [sitePermutation, Equiv.arrowCongr]

theorem power_sitePermutation {A : Type} (X : Mat A) (k : ℕ)
    (p : Equiv.Perm (Fin k)) (x y : Basis A k) :
    power X k (sitePermutation A k p x) (sitePermutation A k p y) = power X k x y := by
  rw [power_eq_product, power_eq_product]
  simp_rw [words_sitePermutation]
  exact Equiv.prod_comp p.symm (fun i => X (wordsEquiv A k x i) (wordsEquiv A k y i))

theorem power_relabel_sitePermutation {A : Type} (X : Mat A) (k : ℕ)
    (p : Equiv.Perm (Fin k)) : relabel (sitePermutation A k p) (power X k) = power X k := by
  funext x y
  have h := power_sitePermutation X k p
    ((sitePermutation A k p).symm x) ((sitePermutation A k p).symm y)
  simpa only [Equiv.apply_symm_apply, relabel] using h.symm

/-- Independent source- and stored-target-factor permutations in one real branch. -/
def sectorPermutation (S T : Type) (m : ℕ) (j : Fin (m+1))
    (p : Equiv.Perm (Fin j.val)) (q : Equiv.Perm (Fin (m-j.val))) :
    Equiv.Perm (Sector S T m j) :=
  Equiv.prodCongr (sitePermutation S j.val p) (sitePermutation T (m-j.val) q)

theorem atom_sitePermutation {S T : Type} (rho : Mat S) (theta : Mat T)
    (m : ℕ) (j : Fin (m+1))
    (p : Equiv.Perm (Fin j.val)) (q : Equiv.Perm (Fin (m-j.val)))
    (x y : Sector S T m j) :
    atom rho theta m j (sectorPermutation S T m j p q x)
      (sectorPermutation S T m j p q y) = atom rho theta m j x y := by
  change power rho j.val (sitePermutation S j.val p x.1)
      (sitePermutation S j.val p y.1) *
    power theta (m-j.val) (sitePermutation T (m-j.val) q x.2)
      (sitePermutation T (m-j.val) q y.2) = _
  rw [power_sitePermutation, power_sitePermutation]
  rfl

/-- Actual catalyst block symmetry; E need not be a finite law. -/
theorem catBlock_sitePermutation {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (j : Fin (m+1))
    (p : Equiv.Perm (Fin j.val)) (q : Equiv.Perm (Fin (m-j.val)))
    (x y : Sector S T m j) :
    catBlock E rho theta m j (sectorPermutation S T m j p q x)
      (sectorPermutation S T m j p q y) = catBlock E rho theta m j x y := by
  change E (fun z => atom rho (theta z) m j
    (sectorPermutation S T m j p q x) (sectorPermutation S T m j p q y)) = _
  simp_rw [atom_sitePermutation]
  rfl

/-- Every emitted-target matrix block is invariant, including t ≠ u. -/
theorem jointBlock_sitePermutation {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (j : Fin (m+1))
    (p : Equiv.Perm (Fin j.val)) (q : Equiv.Perm (Fin (m-j.val)))
    (t u : T) (x y : Sector S T m j) :
    jointBlock E rho theta m j (t,sectorPermutation S T m j p q x)
      (u,sectorPermutation S T m j p q y) = jointBlock E rho theta m j (t,x) (u,y) := by
  change E (fun z => theta z t u * atom rho (theta z) m j
    (sectorPermutation S T m j p q x) (sectorPermutation S T m j p q y)) = _
  simp_rw [atom_sitePermutation]
  rfl

/-- This is the exact full permutation-commutant premise needed from §2 before
one may invoke the separate physical Schur-Weyl representation theorem. -/
theorem jointBlock_reference_commutes {Q S T : Type} [Fintype S] [Fintype T]
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (rho : Mat S) (theta : Q → Mat T)
    (m : ℕ) (j : Fin (m+1))
    (p : Equiv.Perm (Fin j.val)) (q : Equiv.Perm (Fin (m-j.val))) (t u : T) :
    permutation (sectorPermutation S T m j p q) *
        Matrix.of (fun x y => jointBlock E rho theta m j (t,x) (u,y)) =
      Matrix.of (fun x y => jointBlock E rho theta m j (t,x) (u,y)) *
        permutation (sectorPermutation S T m j p q) := by
  apply permutation_intertwines
  funext x y
  have h := jointBlock_sitePermutation E rho theta m j p q t u
    ((sectorPermutation S T m j p q).symm x) ((sectorPermutation S T m j p q).symm y)
  simpa only [Equiv.apply_symm_apply, relabel] using h.symm

/-- The literal normalized actual output retains the same joint symmetry. -/
theorem omega_sector_sitePermutation {Q S T : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (j : Fin (m+1))
    (p : Equiv.Perm (Fin j.val)) (q : Equiv.Perm (Fin (m-j.val)))
    (t u : T) (x y : Sector S T m j) :
    omega E rho theta m (t,⟨j,sectorPermutation S T m j p q x⟩)
      (u,⟨j,sectorPermutation S T m j p q y⟩) =
      omega E rho theta m (t,⟨j,x⟩) (u,⟨j,y⟩) := by
  classical
  simpa only [omega, jointDiagonal, dite_true] using congrArg
    (fun z : ℂ => (((m+1 : ℕ) : ℂ)⁻¹) * z)
    (jointBlock_sitePermutation E rho theta m j p q t u x y)

/-- Same fact for the actual accepted cyclic channel applied to its real input.
The sole source-to-joint-law premise is the accepted upstream n-copy law. -/
theorem actualCyclicMap_output_sector_sitePermutation {Q S T : Type}
    (E : (Q → ℂ) →ₗ[ℂ] ℂ) (hE : E (fun _ => 1) = 1)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ)
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : F (power rho (m+1)) = mix E (fun q => power (theta q) (m+1)))
    (j : Fin (m+1)) (p : Equiv.Perm (Fin j.val))
    (q : Equiv.Perm (Fin (m-j.val))) (t u : T) (x y : Sector S T m j) :
    actualCyclicMap m F (tensor rho (tau E rho theta m))
      (t,⟨j,sectorPermutation S T m j p q x⟩)
      (u,⟨j,sectorPermutation S T m j p q y⟩) =
    actualCyclicMap m F (tensor rho (tau E rho theta m))
      (t,⟨j,x⟩) (u,⟨j,y⟩) := by
  simp only [actualCyclicMap_output E hE rho theta m F hF]
  exact omega_sector_sitePermutation E rho theta m j p q t u x y

end C126TypedCyclicPermutationSymmetry
