module

public import LeanPool.C126.C126ActualFiniteSampleExactSeed

@[expose] public section

/-! The literal smallest eigenvalue of a target density. The finite spectrum
is nonempty by trace one, without a dimension >=2 or simple-spectrum premise. -/
noncomputable section
namespace C126TargetMinimumEigenvalue
open Matrix C126TypedCyclicPhysicalRealization C126QuantumJordanMixture C126SharpDensityPerturbation
open scoped ComplexOrder
attribute [local instance] Classical.propDecidable
variable {T : Type} [Fintype T]

theorem density_index_nonempty (σ : Matrix T T ℂ) (hσ : Density σ) : Nonempty T := by
 classical
 cases isEmpty_or_nonempty T with
 | inl hempty =>
   letI := hempty
   have htr0 : Matrix.trace σ = 0 := by simp [Matrix.trace]
   exact False.elim (one_ne_zero (hσ.2.symm.trans htr0))
 | inr hnon => exact hnon

def eigenvalueSet (σ : Matrix T T ℂ) (hσ : Density σ) : Finset ℝ :=
 Finset.univ.image hσ.1.isHermitian.eigenvalues

theorem eigenvalueSet_nonempty (σ : Matrix T T ℂ) (hσ : Density σ) :
 (eigenvalueSet σ hσ).Nonempty := by
 letI := density_index_nonempty σ hσ
 exact Finset.image_nonempty.mpr Finset.univ_nonempty

/-- Minimum of the actual Hermitian spectral list, with duplicate eigenvalues
removed only by taking its finite image. No chosen conservative margin enters. -/
def minimumEigenvalue (σ : Matrix T T ℂ) (hσ : Density σ) : ℝ :=
 (eigenvalueSet σ hσ).min' (eigenvalueSet_nonempty σ hσ)

theorem minimumEigenvalue_mem (σ : Matrix T T ℂ) (hσ : Density σ) :
 minimumEigenvalue σ hσ ∈ eigenvalueSet σ hσ :=
 Finset.min'_mem _ _

theorem minimumEigenvalue_le (σ : Matrix T T ℂ) (hσ : Density σ) (i : T) :
 minimumEigenvalue σ hσ ≤ hσ.1.isHermitian.eigenvalues i :=
 Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)

theorem minimumEigenvalue_isLeast_spectrum (σ : Matrix T T ℂ) (hσ : Density σ) :
 IsLeast (spectrum ℝ σ) (minimumEigenvalue σ hσ) := by
 classical
 rw [hσ.1.isHermitian.spectrum_real_eq_range_eigenvalues]
 constructor
 · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (minimumEigenvalue_mem σ hσ)
   exact ⟨i,hi⟩
 · rintro _ ⟨i,rfl⟩
   exact minimumEigenvalue_le σ hσ i

theorem minimumEigenvalue_pos (σ : Matrix T T ℂ) (hσ : Density σ)
 (hp : σ.PosDef) : 0 < minimumEigenvalue σ hσ := by
 obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (minimumEigenvalue_mem σ hσ)
 rw [← hi]
 exact hp.eigenvalues_pos i

theorem subtract_minimumEigenvalue_posSemidef (σ : Matrix T T ℂ) (hσ : Density σ) :
 (σ-minimumEigenvalue σ hσ • (1 : Matrix T T ℂ)).PosSemidef := by
 classical
 have hs := spectralMap_posSemidef_of_eigenvalues hσ.1.isHermitian
   (fun x => x-minimumEigenvalue σ hσ)
   (fun i => sub_nonneg.mpr (minimumEigenvalue_le σ hσ i))
 have heq : spectralMap hσ.1.isHermitian (fun x => x-minimumEigenvalue σ hσ) =
     σ-minimumEigenvalue σ hσ • (1 : Matrix T T ℂ) := by
   calc
    _ = spectralMap hσ.1.isHermitian id -
        spectralMap hσ.1.isHermitian (fun _ => minimumEigenvalue σ hσ) :=
      spectralMap_sub hσ.1.isHermitian id (fun _ => minimumEigenvalue σ hσ)
    _ = _ := by rw [spectralMap_id,spectralMap_const]
 rwa [heq] at hs

/-- In particular this definition remains literal in the fully degenerate case. -/
theorem minimumEigenvalue_eq_of_constant_spectrum (σ : Matrix T T ℂ)
 (hσ : Density σ) (c : ℝ) (hc : ∀ i, hσ.1.isHermitian.eigenvalues i=c) :
 minimumEigenvalue σ hσ = c := by
 obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (minimumEigenvalue_mem σ hσ)
 exact hi.symm.trans (hc i)

/-- Dimension one is included rather than discarded by a traceless-space shortcut. -/
theorem minimumEigenvalue_eq_one_of_card_one (σ : Matrix T T ℂ)
 (hσ : Density σ) (hcard : Fintype.card T=1) : minimumEigenvalue σ hσ=1 := by
 classical
 have hsum : (∑ i, hσ.1.isHermitian.eigenvalues i) = (1 : ℝ) := by
   have ht := congrArg Complex.re hσ.1.isHermitian.trace_eq_sum_eigenvalues
   simpa [hσ.2] using ht.symm
 apply minimumEigenvalue_eq_of_constant_spectrum σ hσ 1
 intro i
 have hsingleton : (Finset.univ : Finset T) = {i} := by
   apply Finset.eq_singleton_iff_unique_mem.mpr
   refine ⟨Finset.mem_univ i,?_⟩
   intro j _
   exact (Fintype.card_eq_one_iff.mp hcard).choose_spec j |>.trans
     ((Fintype.card_eq_one_iff.mp hcard).choose_spec i).symm
 simpa [hsingleton] using hsum

end C126TargetMinimumEigenvalue
