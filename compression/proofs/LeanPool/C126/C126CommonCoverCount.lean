module

public import LeanPool.C126.C126YoungCornerCount

@[expose] public section


/-! Historical development note before the 2026-11-26 pinned build.

# Actual common-neighbour count, including the positive-rank diagonal

C126 CORE DRE7, scientific parent C126-review-007. UNCOMPILED.
For distinct shapes the common upper is their raw union and the common lower
is their raw intersection. Explicit rank proofs feed shapeOfRaw, so no Fin-grid
dimension is silently identified. The equal-shape case uses the concrete
corner row-shift bijection proved in C126YoungCornerCount.
-/

noncomputable section
namespace C126YoungOrthogonal
attribute [local instance] Classical.propDecidable

theorem corner_raw_union_downClosed {a b : ℕ} (lam : Shape a) (mu : Shape b) :
    RawDownClosed (rawShape lam ∪ rawShape mu) := by
  intro x y hx hyx
  rcases Finset.mem_union.mp hx with hl | hm
  · exact Finset.mem_union.mpr (Or.inl (rawShape_downClosed lam hl hyx))
  · exact Finset.mem_union.mpr (Or.inr (rawShape_downClosed mu hm hyx))

theorem corner_raw_inter_downClosed {a b : ℕ} (lam : Shape a) (mu : Shape b) :
    RawDownClosed (rawShape lam ∩ rawShape mu) := by
  intro x y hx hyx
  obtain ⟨hl, hm⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr
    ⟨rawShape_downClosed lam hl hyx, rawShape_downClosed mu hm hyx⟩

theorem unequal_shape_union_card_gt {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) : n + 1 < (rawShape lam ∪ rawShape mu).card := by
  by_contra h
  have hc : (rawShape lam ∪ rawShape mu).card ≤ n + 1 := by omega
  have hl : rawShape lam = rawShape lam ∪ rawShape mu :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by simpa only [rawShape_card] using hc)
  have hm : rawShape mu = rawShape lam ∪ rawShape mu :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by simpa only [rawShape_card] using hc)
  exact hne (rawShape_injective (n + 1) (hl.trans hm.symm))

theorem unequal_shape_inter_card_lt {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) : (rawShape lam ∩ rawShape mu).card < n + 1 := by
  by_contra h
  have hc : n + 1 ≤ (rawShape lam ∩ rawShape mu).card := by omega
  have hl : rawShape lam ∩ rawShape mu = rawShape lam :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by simpa only [rawShape_card] using hc)
  have hm : rawShape lam ∩ rawShape mu = rawShape mu :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by simpa only [rawShape_card] using hc)
  exact hne (rawShape_injective (n + 1) (hl.symm.trans hm))

/-- Any common upper must equal the union, which already has the full upper rank. -/
theorem commonUpper_raw_union {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (nu : Shape (n + 2))
    (hl : Covers lam nu) (hm : Covers mu nu) :
    rawShape nu = rawShape lam ∪ rawShape mu := by
  have hs : rawShape lam ∪ rawShape mu ⊆ rawShape nu := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hl hx
    · exact hm hx
  have hc := Finset.card_le_card hs
  rw [rawShape_card] at hc
  have hgt := unequal_shape_union_card_gt lam mu hne
  apply Eq.symm
  exact Finset.eq_of_subset_of_card_le hs (by rw [rawShape_card]; omega)

theorem commonUpper_inter_card {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (nu : Shape (n + 2))
    (hl : Covers lam nu) (hm : Covers mu nu) :
    (rawShape lam ∩ rawShape mu).card = n := by
  have h := Finset.card_union_add_card_inter (rawShape lam) (rawShape mu)
  rw [← commonUpper_raw_union lam mu hne nu hl hm] at h
  simp only [rawShape_card] at h
  omega

/-- Any common lower must equal the intersection, whose rank cannot exceed n. -/
theorem commonLower_raw_inter {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (kap : Shape n)
    (hl : Covers kap lam) (hm : Covers kap mu) :
    rawShape kap = rawShape lam ∩ rawShape mu := by
  have hs : rawShape kap ⊆ rawShape lam ∩ rawShape mu := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨hl hx, hm hx⟩
  have hlt := unequal_shape_inter_card_lt lam mu hne
  exact Finset.eq_of_subset_of_card_le hs (by rw [rawShape_card]; omega)

theorem commonLower_union_card {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (kap : Shape n)
    (hl : Covers kap lam) (hm : Covers kap mu) :
    (rawShape lam ∪ rawShape mu).card = n + 2 := by
  have h := Finset.card_union_add_card_inter (rawShape lam) (rawShape mu)
  rw [← commonLower_raw_inter lam mu hne kap hl hm] at h
  simp only [rawShape_card] at h
  omega

abbrev CommonUpperShapes {n : ℕ} (lam mu : Shape (n + 1)) :=
  {nu : Shape (n + 2) // Covers lam nu ∧ Covers mu nu}

abbrev CommonLowerShapes {n : ℕ} (lam mu : Shape (n + 1)) :=
  {kap : Shape n // Covers kap lam ∧ Covers kap mu}

/-- Restore the intersection to the smaller actual bounded grid. -/
def commonUpperToLower {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (nu : CommonUpperShapes lam mu) : CommonLowerShapes lam mu := by
  let kap : Shape n := shapeOfRaw n (rawShape lam ∩ rawShape mu)
    (commonUpper_inter_card lam mu hne nu.val nu.property.1 nu.property.2)
    (corner_raw_inter_downClosed lam mu)
  have hk : rawShape kap = rawShape lam ∩ rawShape mu := shapeOfRaw_spec _ _ _ _
  refine ⟨kap, ?_, ?_⟩
  · change rawShape kap ⊆ rawShape lam
    rw [hk]
    exact Finset.inter_subset_left
  · change rawShape kap ⊆ rawShape mu
    rw [hk]
    exact Finset.inter_subset_right

@[simp] theorem commonUpperToLower_raw {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (nu : CommonUpperShapes lam mu) :
    rawShape (commonUpperToLower lam mu hne nu).val = rawShape lam ∩ rawShape mu := by
  exact shapeOfRaw_spec n (rawShape lam ∩ rawShape mu)
    (commonUpper_inter_card lam mu hne nu.val nu.property.1 nu.property.2)
    (corner_raw_inter_downClosed lam mu)

/-- Restore the union to the larger actual bounded grid. -/
def commonLowerToUpper {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (kap : CommonLowerShapes lam mu) : CommonUpperShapes lam mu := by
  let nu : Shape (n + 2) := shapeOfRaw (n + 2) (rawShape lam ∪ rawShape mu)
    (commonLower_union_card lam mu hne kap.val kap.property.1 kap.property.2)
    (corner_raw_union_downClosed lam mu)
  have hn : rawShape nu = rawShape lam ∪ rawShape mu := shapeOfRaw_spec _ _ _ _
  refine ⟨nu, ?_, ?_⟩
  · change rawShape lam ⊆ rawShape nu
    rw [hn]
    exact Finset.subset_union_left
  · change rawShape mu ⊆ rawShape nu
    rw [hn]
    exact Finset.subset_union_right

@[simp] theorem commonLowerToUpper_raw {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) (kap : CommonLowerShapes lam mu) :
    rawShape (commonLowerToUpper lam mu hne kap).val = rawShape lam ∪ rawShape mu := by
  exact shapeOfRaw_spec (n + 2) (rawShape lam ∪ rawShape mu)
    (commonLower_union_card lam mu hne kap.val kap.property.1 kap.property.2)
    (corner_raw_union_downClosed lam mu)

/-- Union and intersection give inverse maps of actual common-neighbour types. -/
def unequalCommonCoverEquiv {n : ℕ} (lam mu : Shape (n + 1))
    (hne : lam ≠ mu) : CommonUpperShapes lam mu ≃ CommonLowerShapes lam mu where
  toFun := commonUpperToLower lam mu hne
  invFun := commonLowerToUpper lam mu hne
  left_inv nu := by
    apply Subtype.ext
    apply rawShape_injective (n + 2)
    rw [commonLowerToUpper_raw]
    exact (commonUpper_raw_union lam mu hne nu.val nu.property.1 nu.property.2).symm
  right_inv kap := by
    apply Subtype.ext
    apply rawShape_injective n
    rw [commonUpperToLower_raw]
    exact (commonLower_raw_inter lam mu hne kap.val kap.property.1 kap.property.2).symm

theorem common_cover_card {n : ℕ} (lam mu : Shape (n + 1)) :
    (Finset.univ.filter (fun nu : Shape (n + 2) =>
      Covers lam nu ∧ Covers mu nu)).card =
    (Finset.univ.filter (fun kap : Shape n =>
      Covers kap lam ∧ Covers kap mu)).card +
    (if lam = mu then 1 else 0) := by
  classical
  by_cases he : lam = mu
  · subst mu
    simpa using cover_self_card lam
  · have hc := Fintype.card_congr (unequalCommonCoverEquiv lam mu he)
    have hf :
        (Finset.univ.filter (fun nu : Shape (n + 2) =>
          Covers lam nu ∧ Covers mu nu)).card =
        (Finset.univ.filter (fun kap : Shape n =>
          Covers kap lam ∧ Covers kap mu)).card := by
      simpa only [Fintype.card_subtype] using hc
    simpa only [if_neg he, Nat.add_zero] using hf

end C126YoungOrthogonal

-- UNEXECUTED: these requests must run in the owner's pinned environment.
