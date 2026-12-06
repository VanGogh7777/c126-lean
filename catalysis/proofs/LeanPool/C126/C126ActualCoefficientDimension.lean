module

public import LeanPool.C126.C126ActualStableWordDimension
public import LeanPool.C126.C126SymmetricParityMultisets
public import LeanPool.C126.C126ParitySourceSeries

@[expose] public section


/-! Exact symmetric-contingency, parity-multiset and source formal-series
dimensions of the same physical retained catalyst. -/
noncomputable section
namespace C126ActualCoefficientDimension
open C126ActualStableWordDimension C126FlaggedPhysicalTwirlCodec
open C126StableWordBound C126SymmetricContingencyDimension C126SymmetricParityMultisets
open C126ParityMultisetCoefficient
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem stableWord_card_evenUnordered (A : Type) [Fintype A] (n : ℕ) :
    Fintype.card (StableWordOrbit n A) = Fintype.card (EvenUnordered n A) := by
  calc
    _ = Fintype.card (SymmetricContingency n A) := stableWord_card_symmetricContingency
    _ = _ := Fintype.card_congr symmetricParityEquiv

/-- Literal actual total dimension as a sum of symmetric nonnegative
contingency-matrix counts, including every cyclic flag. -/
theorem encoded_card_symmetricContingency {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) :
    Fintype.card (Encoded (S := S) (T := T) m t) =
      ∑ j : Fin (m+1), Fintype.card (SymmetricContingency j.val S) *
        Fintype.card (SymmetricContingency (m-j.val) T) := by
  rw [encoded_card_stableWord]
  simp_rw [stableWord_card_symmetricContingency]

/-- Exact independent loop/edge parity coordinates for the actual total
physical retained dimension. -/
theorem encoded_card_evenUnordered {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) :
    Fintype.card (Encoded (S := S) (T := T) m t) =
      ∑ j : Fin (m+1), Fintype.card (EvenUnordered j.val S) *
        Fintype.card (EvenUnordered (m-j.val) T) := by
  rw [encoded_card_stableWord]
  simp_rw [stableWord_card_evenUnordered]

/-- Every one-factor actual retained dimension is exactly the corresponding
source geometric-product coefficient. This does not assume Schur/Weyl or RSK. -/
theorem stableWord_card_coefficient (A : Type) [Fintype A] (n : ℕ) :
    (Fintype.card (StableWordOrbit n A) : ℤ) =
      PowerSeries.coeff n (sourceFPS (Fintype.card A) ((Fintype.card A).choose 2)) := by
  classical
  have hdiag : Nat.card {e : Sym2 A // e.IsDiag} = Fintype.card A := by
    rw [Nat.card_eq_fintype_card, Sym2.card_subtype_diag]
  have hoff : Nat.card {e : Sym2 A // ¬ e.IsDiag} = (Fintype.card A).choose 2 := by
    rw [Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag]
  have hc := coeff_sourceFPS_eq_card (Sym2 A) (fun e => e.IsDiag) n
  rw [hdiag, hoff] at hc
  have he : (Fintype.card (StableWordOrbit n A) : ℤ) = (Nat.card (EvenUnordered n A) : ℤ) := by
    rw [Nat.card_eq_fintype_card, stableWord_card_evenUnordered]
  exact he.trans hc.symm

/-- The source's EXACT all-size D_n coefficient, for the literal accepted
physical Encoded Hilbert space, with m=n-1. A=d+e and
B=choose(d,2)+choose(e,2); no desired dimension premise is supplied. -/
theorem encoded_card_coefficient {S T : Type} [Fintype S] [Fintype T]
    (m : ℕ) (t : Anchors m) :
    (Fintype.card (Encoded (S := S) (T := T) m t) : ℤ) =
      PowerSeries.coeff m (sourceFPS
        (Fintype.card S + Fintype.card T)
        ((Fintype.card S).choose 2 + (Fintype.card T).choose 2)) := by
  rw [encoded_card_stableWord, sourceFPS_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [stableWord_card_coefficient, stableWord_card_coefficient]

theorem encoded_card_coefficient_n {S T : Type} [Fintype S] [Fintype T]
    (n : ℕ) (hn : 1 ≤ n) (t : Anchors (n-1)) :
    (Fintype.card (Encoded (S := S) (T := T) (n-1) t) : ℤ) =
      PowerSeries.coeff (n-1) (sourceFPS
        (Fintype.card S + Fintype.card T)
        ((Fintype.card S).choose 2 + (Fintype.card T).choose 2)) :=
  encoded_card_coefficient (n-1) t

end C126ActualCoefficientDimension
