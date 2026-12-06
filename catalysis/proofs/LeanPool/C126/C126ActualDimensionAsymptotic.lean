module

public import LeanPool.C126.C126SourceDimensionAsymptotic
public import LeanPool.C126.C126AmbientExactCoefficientDimension

@[expose] public section


/-! The source's precise leading asymptotic for the accepted physical retained
Hilbert space, uniformly in all its spectral-range anchor choices. -/
noncomputable section
open Asymptotics Filter PowerSeries
namespace C126ActualDimensionAsymptotic
open C126SourceDimensionAsymptotic C126ParityMultisetCoefficient
open C126FlaggedPhysicalTwirlCodec C126ActualCompressedFiniteIndexLift

def edgeCount (d e : ℕ) : ℕ := d.choose 2 + e.choose 2
def exponent (d e : ℕ) : ℕ := d+e+edgeCount d e-1

theorem encoded_card_real {S T : Type} [Fintype S] [Fintype T]
    (n : ℕ) (t : Anchors (n-1)) :
    (Fintype.card (Encoded (S:=S) (T:=T) (n-1) t) : ℝ) =
      ((coeff (n-1) (sourceFPS (Fintype.card S+Fintype.card T)
        (edgeCount (Fintype.card S) (Fintype.card T))) : ℤ) : ℝ) := by
  exact_mod_cast C126ActualCoefficientDimension.encoded_card_coefficient (S:=S) (T:=T) (n-1) t

/-- The actual accepted D_n, including all cyclic flags, has the exact leading
constant and an O(n^(p-1)) error. This holds for every sequence of anchors. -/
theorem encoded_dimension_remainder {S T : Type} [Fintype S] [Fintype T]
    (hA : 2 ≤ Fintype.card S+Fintype.card T) (t : ∀ n, Anchors (n-1)) :
    (fun n : ℕ => (Fintype.card (Encoded (S:=S) (T:=T) (n-1) (t n)) : ℝ) -
      (n:ℝ)^(exponent (Fintype.card S) (Fintype.card T)) /
        ((2:ℝ)^(edgeCount (Fintype.card S) (Fintype.card T)) *
          (exponent (Fintype.card S) (Fintype.card T)).factorial))
      =O[atTop] (fun n => (n:ℝ)^(exponent (Fintype.card S) (Fintype.card T)-1)) := by
  simpa only [encoded_card_real, exponent, Nat.sub_sub] using
    source_dimension_remainder (Fintype.card S+Fintype.card T)
      (edgeCount (Fintype.card S) (Fintype.card T)) hA

/-- Uniform error constants apply to every anchor at every sufficiently large n. -/
theorem encoded_dimension_uniform_bound {S T : Type} [Fintype S] [Fintype T]
    (hA : 2 ≤ Fintype.card S+Fintype.card T) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t : Anchors (n-1),
      ‖(Fintype.card (Encoded (S:=S) (T:=T) (n-1) t) : ℝ) -
        (n:ℝ)^(exponent (Fintype.card S) (Fintype.card T)) /
          ((2:ℝ)^(edgeCount (Fintype.card S) (Fintype.card T)) *
            (exponent (Fintype.card S) (Fintype.card T)).factorial)‖ ≤
      C * (n:ℝ)^(exponent (Fintype.card S) (Fintype.card T)-1) := by
  rcases source_dimension_uniform_bound (Fintype.card S+Fintype.card T)
      (edgeCount (Fintype.card S) (Fintype.card T)) hA with ⟨C,hC,N₀,h⟩
  refine ⟨C,hC,N₀,fun n hn t => ?_⟩
  simpa only [encoded_card_real, exponent, Nat.sub_sub] using h n hn

section Ambient
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [Fintype T]
variable (K : Subgroup G) [K.FiniteIndex] [CompactSpace K]
local instance quotientFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex

theorem ambient_card_real (d n : ℕ) (t : Anchors (n-1)) :
    (Fintype.card (Ambient K (T:=T) (d:=d) (n-1) t) : ℝ) =
      (Fintype.card (G ⧸ K) : ℝ) *
        ((coeff (n-1) (sourceFPS (d+Fintype.card T)
          (edgeCount d (Fintype.card T))) : ℤ) : ℝ) := by
  exact_mod_cast C126AmbientExactCoefficientDimension.ambient_card_coefficient K (d:=d) (T:=T) (n-1) t

/-- The same finite-index ambient catalyst has leading dimension r/(2^B p!). -/
theorem ambient_dimension_remainder (d : ℕ) (hA : 2 ≤ d+Fintype.card T)
    (t : ∀ n, Anchors (n-1)) :
    (fun n : ℕ => (Fintype.card (Ambient K (T:=T) (d:=d) (n-1) (t n)) : ℝ) -
      (Fintype.card (G ⧸ K) : ℝ) * (n:ℝ)^(exponent d (Fintype.card T)) /
        ((2:ℝ)^(edgeCount d (Fintype.card T)) * (exponent d (Fintype.card T)).factorial))
      =O[atTop] (fun n => (n:ℝ)^(exponent d (Fintype.card T)-1)) := by
  have h := (source_dimension_remainder (d+Fintype.card T)
    (edgeCount d (Fintype.card T)) hA).const_mul_left (Fintype.card (G ⧸ K) : ℝ)
  apply h.congr
  · intro n
    rw [ambient_card_real]
    simp only [exponent]
    ring
  · intro n
    simp only [exponent, Nat.sub_sub]

/-- The physical witness may choose its own n and anchors: the asymptotic
error constants are uniform across those choices. -/
theorem ambient_dimension_uniform_bound (d : ℕ) (hA : 2 ≤ d+Fintype.card T) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t : Anchors (n-1),
      ‖(Fintype.card (Ambient K (T:=T) (d:=d) (n-1) t) : ℝ) -
        (Fintype.card (G ⧸ K) : ℝ) * (n:ℝ)^(exponent d (Fintype.card T)) /
          ((2:ℝ)^(edgeCount d (Fintype.card T)) * (exponent d (Fintype.card T)).factorial)‖ ≤
        C * (n:ℝ)^(exponent d (Fintype.card T)-1) := by
  rcases source_dimension_uniform_bound (d+Fintype.card T)
      (edgeCount d (Fintype.card T)) hA with ⟨C,hC,N₀,h⟩
  have hq : (0:ℝ) < Fintype.card (G ⧸ K) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (G ⧸ K))
  refine ⟨(Fintype.card (G ⧸ K) : ℝ)*C, mul_pos hq hC, N₀, fun n hn t => ?_⟩
  rw [ambient_card_real]
  simp only [exponent, Nat.sub_sub]
  rw [show (Fintype.card (G ⧸ K) : ℝ) *
      ((coeff (n-1) (sourceFPS (d+Fintype.card T) (edgeCount d (Fintype.card T))) : ℤ) : ℝ) -
      (Fintype.card (G ⧸ K) : ℝ) * (n:ℝ)^(d+Fintype.card T+edgeCount d (Fintype.card T)-1) /
        ((2:ℝ)^(edgeCount d (Fintype.card T)) *
          (d+Fintype.card T+edgeCount d (Fintype.card T)-1).factorial) =
      (Fintype.card (G ⧸ K) : ℝ) *
        (((coeff (n-1) (sourceFPS (d+Fintype.card T) (edgeCount d (Fintype.card T))) : ℤ) : ℝ) -
          (n:ℝ)^(d+Fintype.card T+edgeCount d (Fintype.card T)-1) /
            ((2:ℝ)^(edgeCount d (Fintype.card T)) *
              (d+Fintype.card T+edgeCount d (Fintype.card T)-1).factorial)) by ring,
    norm_mul, Real.norm_of_nonneg hq.le]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h n hn) hq.le
end Ambient
end C126ActualDimensionAsymptotic
