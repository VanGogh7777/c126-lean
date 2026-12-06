module

public import LeanPool.C126.C126TypedCyclicPermutationSymmetry

@[expose] public section


/-! Actual finite sector site-permutation representation on saved typed cyclic indices. -/
noncomputable section
namespace C126SectorPermutationRepresentation
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicPermutationSymmetry
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

abbrev SectorGroup (m : ℕ) (j : Fin (m+1)) :=
  Equiv.Perm (Fin j.val) × Equiv.Perm (Fin (m-j.val))

/-- The imported certificate's actual word-permutation operator on a saved cyclic sector. -/
def physicalP (S T : Type) (m : ℕ) (j : Fin (m+1))
    (g : SectorGroup m j) : Matrix (Sector S T m j) (Sector S T m j) ℂ :=
  permutation (sectorPermutation S T m j g.1 g.2)

/-- The saved tensor-word action respects the physical order of site permutations. -/
theorem sitePermutation_mul (A : Type) (k : ℕ)
    (p q : Equiv.Perm (Fin k)) :
    sitePermutation A k (p * q) = sitePermutation A k p * sitePermutation A k q := by
  ext x
  apply (wordsEquiv A k).injective
  funext i
  simp only [Equiv.Perm.mul_apply, words_sitePermutation]
  have h : (p * q).symm i = q.symm (p.symm i) := by
    change (p * q)⁻¹ i = q⁻¹ (p⁻¹ i)
    simpa only [Equiv.Perm.mul_apply] using
      congrArg (fun r : Equiv.Perm (Fin k) => r i) (mul_inv_rev p q)
  rw [h]

/-- The actual independent source/target sector action is a group action. -/
theorem sectorPermutation_mul (S T : Type) (m : ℕ) (j : Fin (m+1))
    (g h : SectorGroup m j) :
    sectorPermutation S T m j (g * h).1 (g * h).2 =
      sectorPermutation S T m j g.1 g.2 * sectorPermutation S T m j h.1 h.2 := by
  apply Equiv.ext
  rintro ⟨xs,xt⟩
  change (sitePermutation S j.val (g.1 * h.1) xs,
      sitePermutation T (m-j.val) (g.2 * h.2) xt) =
    (sitePermutation S j.val g.1 (sitePermutation S j.val h.1 xs),
      sitePermutation T (m-j.val) g.2 (sitePermutation T (m-j.val) h.2 xt))
  rw [sitePermutation_mul, sitePermutation_mul]
  rfl

theorem sitePermutation_one (A : Type) (k : ℕ) :
    sitePermutation A k 1 = 1 := by
  apply Equiv.ext
  intro x
  apply (wordsEquiv A k).injective
  funext i
  simp only [words_sitePermutation]
  change (wordsEquiv A k) x ((1 : Equiv.Perm (Fin k))⁻¹ i) = (wordsEquiv A k) x i
  simp

theorem sectorPermutation_one (S T : Type) (m : ℕ) (j : Fin (m+1)) :
    sectorPermutation S T m j 1 1 = 1 := by
  apply Equiv.ext
  rintro ⟨xs,xt⟩
  change (sitePermutation S j.val 1 xs,
      sitePermutation T (m-j.val) 1 xt) = (xs,xt)
  rw [sitePermutation_one, sitePermutation_one]
  rfl

private theorem permutation_one {A : Type} :
    permutation (1 : Equiv.Perm A) = (1 : Matrix A A ℂ) := by
  classical
  ext x y
  simp [permutation, inclusion, Matrix.one_apply] <;> rfl

private theorem permutation_adjoint {A : Type} (e : Equiv.Perm A) :
    (permutation e)ᴴ = permutation e.symm := by
  classical
  ext x y
  simp [permutation, inclusion, Matrix.conjTranspose_apply, ← e.symm_apply_eq, eq_comm]

private theorem permutation_mul_perm {A : Type} [Fintype A]
    (e f : Equiv.Perm A) :
    permutation e * permutation f = permutation (e * f) := by
  classical
  rw [permutation_mul]
  ext x y
  simp [permutation, inclusion, Matrix.submatrix_apply, Equiv.Perm.mul_apply,
    ← e.symm_apply_eq]

/-- The source-native sector matrices multiply as the actual permutation group. -/
theorem physicalP_mul {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1)) (g h : SectorGroup m j) :
    physicalP S T m j (g * h) = physicalP S T m j g * physicalP S T m j h := by
  classical
  unfold physicalP
  rw [permutation_mul_perm, ← sectorPermutation_mul]

theorem physicalP_one {S T : Type} (m : ℕ) (j : Fin (m+1)) :
    physicalP S T m j 1 = 1 := by
  classical
  unfold physicalP
  change permutation (sectorPermutation S T m j 1 1) = 1
  rw [sectorPermutation_one]
  ext x y
  simp [permutation, inclusion, Matrix.one_apply] <;>
    (by_cases h : x = y <;> simp [h])

theorem physicalP_adjoint_isometry {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1)) (g : SectorGroup m j) :
    (physicalP S T m j g)ᴴ * physicalP S T m j g = 1 := by
  classical
  exact permutation_isometry (sectorPermutation S T m j g.1 g.2)

theorem physicalP_isometry_adjoint {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1)) (g : SectorGroup m j) :
    physicalP S T m j g * (physicalP S T m j g)ᴴ = 1 := by
  classical
  unfold physicalP
  rw [permutation_adjoint, permutation_mul_perm]
  change permutation ((sectorPermutation S T m j g.1 g.2) *
    (sectorPermutation S T m j g.1 g.2)⁻¹) = 1
  simp [permutation_one]
  ext x y
  by_cases h : x = y <;> simp [Matrix.one_apply, h]

/-- Conjugate transpose is the inverse group element for the actual sector operator. -/
theorem physicalP_adjoint_inverse {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1)) (g : SectorGroup m j) :
    (physicalP S T m j g)ᴴ = physicalP S T m j g⁻¹ := by
  classical
  have hmul : physicalP S T m j g * physicalP S T m j g⁻¹ = 1 := by
    rw [← physicalP_mul, mul_inv_cancel]
    exact physicalP_one m j
  calc
    (physicalP S T m j g)ᴴ = (physicalP S T m j g)ᴴ * 1 := by rw [Matrix.mul_one]
    _ = (physicalP S T m j g)ᴴ *
        (physicalP S T m j g * physicalP S T m j g⁻¹) := by rw [hmul]
    _ = ((physicalP S T m j g)ᴴ * physicalP S T m j g) *
        physicalP S T m j g⁻¹ := by rw [Matrix.mul_assoc]
    _ = physicalP S T m j g⁻¹ := by rw [physicalP_adjoint_isometry, Matrix.one_mul]

end C126SectorPermutationRepresentation
