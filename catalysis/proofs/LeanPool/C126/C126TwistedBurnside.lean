module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.Card

@[expose] public section


/-! A finite equivariant map's trace on orbit classes. This is the twisted
form of Burnside needed for coordinate swap on tensor-word pairs. -/
noncomputable section
namespace C126TwistedBurnside
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (tau : X → X) (heq : ∀ (g : G) (x : X), tau (g • x) = g • tau x)

abbrev Transport (x : X) := {g : G // g • x = tau x}

def Stable (x : X) : Prop := Nonempty (Transport (G := G) tau x)

def transportStabilizerEquiv (x : X) (t : Transport (G := G) tau x) :
    MulAction.stabilizer G x ≃ Transport (G := G) tau x where
  toFun k := ⟨t.val * k.val, by
    have hk : k.val • x = x := k.property
    simpa only [mul_smul, hk] using t.property⟩
  invFun g := ⟨t.val⁻¹ * g.val, by
    change (t.val⁻¹ * g.val) • x = x
    rw [mul_smul, g.property]
    simpa only [inv_smul_smul] using
      congrArg (fun y => t.val⁻¹ • y) t.property.symm⟩
  left_inv k := by ext; simp
  right_inv g := by ext; simp

def transportOrbitEquiv (x : X) (h : G) :
    Transport (G := G) tau x ≃ Transport (G := G) tau (h • x) where
  toFun g := ⟨h * g.val * h⁻¹, by
    change (h * g.val * h⁻¹) • (h • x) = tau (h • x)
    rw [heq]
    simpa [mul_smul] using congrArg (fun y => h • y) g.property⟩
  invFun g := ⟨h⁻¹ * g.val * h, by
    change (h⁻¹ * g.val * h) • x = tau x
    have hg := congrArg (fun y => h⁻¹ • y) g.property
    simpa [mul_smul, heq] using hg⟩
  left_inv g := by ext; simp [mul_assoc]
  right_inv g := by ext; simp [mul_assoc]

include heq in
theorem transport_card_orbit (x y : X) (hy : y ∈ MulAction.orbit G x) :
    Fintype.card (Transport (G := G) tau y) = Fintype.card (Transport (G := G) tau x) := by
  obtain ⟨h, rfl⟩ := hy
  exact (Fintype.card_congr (transportOrbitEquiv tau heq x h)).symm

abbrev StableOrbit := {q : MulAction.orbitRel.Quotient G X // Stable (G := G) tau q.out}

include heq in
theorem twisted_burnside :
    (∑ x : X, Fintype.card (Transport (G := G) tau x)) =
      Fintype.card (StableOrbit (G := G) tau) * Fintype.card G := by
  classical
  let Q := MulAction.orbitRel.Quotient G X
  have hsum :
      (∑ x : X, Fintype.card (Transport (G := G) tau x)) =
        ∑ q : Q, ∑ x : MulAction.orbit G q.out, Fintype.card (Transport (G := G) tau x.val) := by
    calc
      _ = ∑ z : (Σ q : Q, MulAction.orbit G q.out),
          Fintype.card (Transport (G := G) tau z.2.val) := by
        exact (Fintype.sum_equiv (MulAction.selfEquivSigmaOrbits G X).symm _ _
          (fun _ => rfl)).symm
      _ = _ := Fintype.sum_sigma _
  rw [hsum]
  have hpiece (q : Q) :
      (∑ x : MulAction.orbit G q.out, Fintype.card (Transport (G := G) tau x.val)) =
        if Stable (G := G) tau q.out then Fintype.card G else 0 := by
    simp_rw [transport_card_orbit tau heq q.out _ (Subtype.property _)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h : Stable (G := G) tau q.out
    · rw [ite_eq_left h]
      obtain ⟨t⟩ := h
      rw [← Fintype.card_congr (transportStabilizerEquiv tau q.out t)]
      exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G q.out
    · rw [ite_eq_right h]
      have hzero : Fintype.card (Transport (G := G) tau q.out) = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun t => h ⟨t⟩⟩
      rw [hzero, mul_zero]
  simp_rw [hpiece]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact (Fintype.card_subtype _).symm

end C126TwistedBurnside
