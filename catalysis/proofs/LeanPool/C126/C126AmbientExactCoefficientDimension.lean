module

public import LeanPool.C126.C126ActualCompressedFiniteIndexLift
public import LeanPool.C126.C126ActualCoefficientDimension

@[expose] public section

/-! Literal coefficient formula for the SAME physical compressed/ambient
catalyst type appearing in the final quantitative protocol theorem. -/
noncomputable section
namespace C126AmbientExactCoefficientDimension
open C126ActualCompressedFiniteIndexLift C126ActualCoefficientDimension
open C126FlaggedPhysicalTwirlCodec C126ParityMultisetCoefficient
attribute [local instance] Classical.propDecidable

variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [CompactSpace G] [T2Space G] [Fintype T]
variable (K : Subgroup G) [K.FiniteIndex] [CompactSpace K]
local instance quotientFintype : Fintype (G ⧸ K) := K.fintypeQuotientOfFiniteIndex

/-- Exact rD_n, with D_n the literal coefficient of
(1-X)^(-(d+e)) (1-X^2)^(-(choose(d,2)+choose(e,2))). -/
theorem ambient_card_coefficient {d : ℕ} (m : ℕ) (t : Anchors m) :
 (Fintype.card (Ambient K (T := T) (d := d) m t) : ℤ) =
 (Fintype.card (G ⧸ K) : ℤ) * PowerSeries.coeff m
   (sourceFPS (d+Fintype.card T) (d.choose 2+(Fintype.card T).choose 2)) := by
 rw [dimension_eq,Nat.cast_mul,encoded_card_coefficient]
 simp only [Fintype.card_fin]

/-- Source n-copy notation, with every cyclic flag and finite coset retained. -/
theorem ambient_card_coefficient_n {d : ℕ} (n : ℕ) (hn : 1 ≤ n) (t : Anchors (n-1)) :
 (Fintype.card (Ambient K (T := T) (d := d) (n-1) t) : ℤ) =
 (Fintype.card (G ⧸ K) : ℤ) * PowerSeries.coeff (n-1)
   (sourceFPS (d+Fintype.card T) (d.choose 2+(Fintype.card T).choose 2)) :=
 ambient_card_coefficient K (n-1) t

end C126AmbientExactCoefficientDimension
