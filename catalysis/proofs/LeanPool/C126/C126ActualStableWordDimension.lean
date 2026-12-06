module

public import LeanPool.C126.C126ActualRetainedDimension
public import LeanPool.C126.C126FixedWordCycleCount
public import LeanPool.C126.C126FlaggedStableWordBound

@[expose] public section


/-! Numeric binding of actual physical retained dimensions to the finite
transpose-stable word-orbit count. No desired dimension identity is assumed. -/
noncomputable section
namespace C126ActualStableWordDimension
open C126ActualRetainedDimension C126FixedWordCycleCount
open C126PhysicalProjectorDimension C126FlaggedPhysicalTwirlCodec
open C126StableWordBound C126SymmetricWordOrbits
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The normalized actual square-cycle sum is an integer counting stable
simultaneous-word orbits, by the derived twisted Burnside identity. -/
theorem squareCycleAverage_eq_stableWord_card (A : Type) [Fintype A] (k : ℕ) :
    squareCycleAverage (Fintype.card A) k =
      (Fintype.card (StableWordOrbit k A) : ℂ) := by
  have hf (p : Equiv.Perm (Fin k)) :
      Fintype.card {w : Word k A // (p*p) • w = w} =
        (Fintype.card A)^cycleCount (p*p) := by
    change Fintype.card {w : Fin k → A // (fun i => w ((p*p).symm i)) = w} = _
    convert inverseFixed_card (I := Fin k) (A := A) (p*p) using 1 <;> congr!
  have hs := stableWord_square_average (n := k) (A := A)
  simp_rw [hf] at hs
  have hc : (∑ p : Equiv.Perm (Fin k),
      (Fintype.card A : ℂ)^cycleCount (p*p)) =
      (Fintype.card (StableWordOrbit k A) : ℂ) *
        (Fintype.card (Equiv.Perm (Fin k)) : ℂ) := by
    exact_mod_cast hs
  have hn : (Fintype.card (Equiv.Perm (Fin k)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin k)) ≠ 0)
  rw [squareCycleAverage, hc]
  field_simp

/-- Exact actual sector dimension, as a natural-number product of proven finite
orbit counts. The represented source and target word spaces are unchanged. -/
theorem sector_card_stableWord {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (j : Fin (m+1))
    (t : ∀ a : C126YoungProduct.Label j.val (m-j.val), C126YoungProduct.Multiplicity a) :
    Fintype.card (EncodedSector (S := S) (T := T) m j t) =
      Fintype.card (StableWordOrbit j.val S) *
        Fintype.card (StableWordOrbit (m-j.val) T) := by
  have h := sector_card_factorization (S := S) (T := T) m j t
  rw [squareCycleAverage_eq_stableWord_card, squareCycleAverage_eq_stableWord_card] at h
  exact_mod_cast h

/-- Exact global dimension of the actual compressed catalyst, including its
literal cyclic-flag direct sum, in integer orbit-count form. -/
theorem encoded_card_stableWord {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) :
    Fintype.card (Encoded (S := S) (T := T) m t) =
      ∑ j : Fin (m+1), Fintype.card (StableWordOrbit j.val S) *
        Fintype.card (StableWordOrbit (m-j.val) T) := by
  change Fintype.card ((j : Fin (m+1)) × EncodedSector (S := S) (T := T) m j (t j)) = _
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact sector_card_stableWord m j (t j)

/-- The exponent in source §6: d+e+choose(d,2)+choose(e,2)-1. -/
def sourceExponent (S T : Type) [Fintype S] [Fintype T] : ℕ :=
  Fintype.card S + Fintype.card T + (Fintype.card S).choose 2 +
    (Fintype.card T).choose 2 - 1

/-- Source's sharp polynomial-degree bound, now for the actual accepted
physical compressed catalyst, with no desired dimension inequality premise. -/
theorem encoded_card_le_source {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) (hpos : 0 < Fintype.card S + Fintype.card T) :
    Fintype.card (Encoded (S := S) (T := T) m t) ≤
      Nat.choose (m + sourceExponent S T) (sourceExponent S T) := by
  rw [encoded_card_stableWord]
  exact C126FlaggedStableWordBound.flagged_card_le_source m S T hpos

/-- The same actual bound in the source's n-copy notation (m=n-1). -/
theorem encoded_card_le_source_n {S T : Type} [Fintype S] [Fintype T]
    (n : ℕ) (hn : 1 ≤ n) (t : Anchors (n-1))
    (hpos : 0 < Fintype.card S + Fintype.card T) :
    Fintype.card (Encoded (S := S) (T := T) (n-1) t) ≤
      Nat.choose (n + sourceExponent S T - 1) (sourceExponent S T) := by
  have h := encoded_card_le_source (S := S) (T := T) (n-1) t hpos
  have he : n-1+sourceExponent S T = n+sourceExponent S T-1 := by omega
  simpa only [he] using h

end C126ActualStableWordDimension
