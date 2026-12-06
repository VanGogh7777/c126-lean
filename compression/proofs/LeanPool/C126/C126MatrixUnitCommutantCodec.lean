module

public import LeanPool.C126.C126FiniteBlockCodec
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section


/-!
# Finite matrix-unit commutant codec, conditional algebraic bridge

A finite physical *-matrix-unit family resolving the identity supplies the
only algebraic representation certificate. The `Canonical` theorems construct
finite anchor-range bases from the nonzero spectral columns of each anchor
projector, then transport them using the matrix units. The intervening general
API also permits independently certified anchor-range orthonormal frames.

The resulting synthesis matrix is proved unitary. Commutation with every
matrix unit forces the accepted codec's exact mixedBlock form with its actual
multiplicity partial trace. Arbitrary complex outside-reference coefficients
and exact recovery through the constructed coordinate maps are covered.
No normal form, physical Schur transform, twirl identity or recovery identity
is an input premise of the `Canonical` theorems.

The all-size physical Fourier/Young family and its matrix-unit identities,
and a physical twirl = codec identity, are not asserted here. A common global
permutation action does not by itself supply separate flag matrix units;
the DRE4 requirement of flag pinching remains in force. The spectral basis is
an abstract finite choice, not the source certificate's lexicographic
Gram-Schmidt algorithm or an efficient implementation of it.
-/
noncomputable section
namespace C126MatrixUnitCommutantCodec
open C126TypedCyclicPhysicalRealization C126FiniteBlockCodec
open scoped BigOperators Matrix ComplexOrder Kronecker
attribute [local instance] Classical.propDecidable

variable {J H : Type} [Fintype J] [Fintype H]
variable (V M : J → Type) [∀ a, Fintype (V a)] [∀ a, Fintype (M a)]

/-- Concrete physical matrix units, without an assumed block representation. -/
structure MatrixUnits (F : ∀ a, M a → M a → Rect H H) : Prop where
  adjoint : ∀ a b c, (F a b c)ᴴ = F a c b
  mul_same : ∀ a b c d e,
    F a b c * F a d e = if c = d then F a b e else 0
  mul_other : ∀ a c (b d : M a) (e f : M c), a ≠ c →
    F a b d * F c e f = 0
  resolution : (∑ a, ∑ b, F a b b) = 1


namespace ProjectionBasis
variable [DecidableEq H]
variable (P : Rect H H) (hP : P.IsHermitian)

/-- Retain precisely the nonzero spectral columns of a finite orthogonal projector. -/
def Index := {i : H // hP.eigenvalues i ≠ 0}

instance instFintypeIndex : Fintype (Index P hP) := by unfold Index; infer_instance

/-- An actual finite orthonormal frame for the projector range. -/
def columns : Rect H (Index P hP) :=
  fun h i => hP.eigenvectorUnitary h i.val

theorem eigenvalue_zero_or_one (hPP : P * P = P) (i : H) :
    hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
  have hd := congrArg (Unitary.conjStarAlgAut ℂ (Rect H H) (star hP.eigenvectorUnitary)) hPP
  rw [map_mul, hP.conjStarAlgAut_star_eigenvectorUnitary] at hd
  have hi : (hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ) = (hP.eigenvalues i : ℂ) := by
    simpa only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply]
      using! congrArg (fun A : Rect H H => A i i) hd
  have hr : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by exact_mod_cast hi
  exact IsIdempotentElem.iff_eq_zero_or_one.mp hr

theorem columns_isometry : (columns P hP)ᴴ * columns P hP = 1 := by
  classical
  have hU : (hP.eigenvectorUnitary : Rect H H)ᴴ * hP.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self hP.eigenvectorUnitary
  ext i j
  change ((hP.eigenvectorUnitary : Rect H H)ᴴ * hP.eigenvectorUnitary) i.val j.val = _
  rw [hU]
  by_cases hij : i = j
  · subst j; simp
  · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    simp [Matrix.one_apply, hij, hv]

theorem columns_range (hPP : P * P = P) : columns P hP * (columns P hP)ᴴ = P := by
  classical
  conv_rhs => rw [hP.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_diagonal]
  ext h k
  simp only [columns, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Function.comp_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∑ j : {i : H // hP.eigenvalues i ≠ 0},
    (hP.eigenvectorUnitary : Rect H H) h j.val * star ((hP.eigenvectorUnitary : Rect H H) k j.val)) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => hP.eigenvalues i ≠ 0)) (by simp)
    (fun i => hP.eigenvectorUnitary h i * star (hP.eigenvectorUnitary k i))]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases eigenvalue_zero_or_one P hP hPP i with hi | hi <;> simp [hi]

end ProjectionBasis

variable {V M}
variable (F : ∀ a, M a → M a → Rect H H) (hF : MatrixUnits M F)
variable (t : ∀ a, M a) (C : ∀ a, Rect H (V a))
variable (hCiso : ∀ a, (C a)ᴴ * C a = 1)
variable (hCrange : ∀ a, C a * (C a)ᴴ = F a (t a) (t a))

/-- The transported columns from P6, constructed from physical matrix units. -/
def frame (a : J) (b : M a) : Rect H (V a) := F a b (t a) * C a

include hCiso hCrange in
theorem anchor_fixed (a : J) : F a (t a) (t a) * C a = C a := by
  rw [← hCrange, Matrix.mul_assoc, hCiso, Matrix.mul_one]

include hF hCiso hCrange in
theorem frame_inner_same (a : J) (b d : M a) :
    (frame F t C a b)ᴴ * frame F t C a d =
      if b = d then 1 else 0 := by
  simp only [frame, Matrix.conjTranspose_mul, hF.adjoint, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (F a (t a) b), hF.mul_same]
  split_ifs with h
  · rw [anchor_fixed F t C hCiso hCrange, hCiso]
  · simp

include hF in
theorem frame_inner_other (a c : J) (b : M a) (d : M c) (hac : a ≠ c) :
    (frame F t C a b)ᴴ * frame F t C c d = 0 := by
  simp only [frame, Matrix.conjTranspose_mul, hF.adjoint, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (F a (t a) b), hF.mul_other a c (t a) b d (t c) hac]
  simp

include hF hCrange in
theorem frame_projection (a : J) (b : M a) :
    frame F t C a b * (frame F t C a b)ᴴ = F a b b := by
  simp only [frame, Matrix.conjTranspose_mul, hF.adjoint]
  calc
    _ = F a b (t a) * (C a * (C a)ᴴ) * F a (t a) b := by
      simp only [Matrix.mul_assoc]
    _ = F a b b := by rw [hCrange, hF.mul_same, ite_eq_left rfl, hF.mul_same, ite_eq_left rfl]

include hF hCrange in
theorem frame_resolution :
    (∑ a, ∑ b, frame F t C a b * (frame F t C a b)ᴴ) = 1 := by
  simp_rw [frame_projection F hF t C hCrange]
  exact hF.resolution

/-- Columns indexed in exactly the accepted codec's `Old V M` order. -/
def synthesis : Rect H (Old V M) :=
  fun h x => frame F t C x.1 x.2.2 h x.2.1

include hF hCiso hCrange in
theorem synthesis_isometry :
    (synthesis F t C)ᴴ * synthesis F t C = 1 := by
  classical
  ext x y
  rcases x with ⟨a,v,b⟩
  rcases y with ⟨c,w,d⟩
  change ((frame F t C a b)ᴴ * frame F t C c d) v w = _
  by_cases hac : a = c
  · subst c
    rw [frame_inner_same F hF t C hCiso hCrange]
    by_cases hbd : b = d
    · subst d; simp [Matrix.one_apply, Sigma.mk.inj_iff, Prod.mk.injEq]
    · simp [hbd, Matrix.one_apply, Sigma.mk.inj_iff, Prod.mk.injEq]
  · rw [frame_inner_other F hF t C a c b d hac]
    have hn : (⟨a,(v,b)⟩ : Old V M) ≠ ⟨c,(w,d)⟩ := by
      intro he; exact hac (congrArg Sigma.fst he)
    simp [Matrix.one_apply, hn]

include hF hCrange in
theorem synthesis_coisometry :
    synthesis F t C * (synthesis F t C)ᴴ = 1 := by
  rw [← frame_resolution F hF t C hCrange]
  classical
  ext h k
  simp only [Matrix.mul_apply, synthesis, Matrix.conjTranspose_apply,
    Fintype.sum_sigma, Fintype.sum_prod_type, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

/-- The actual constructed unitary change of coordinates, not a block premise. -/
def coordinates (X : Rect H H) : Rect (Old V M) (Old V M) :=
  (synthesis F t C)ᴴ * X * synthesis F t C

theorem coordinates_apply (X : Rect H H) (a c : J)
    (v : V a) (w : V c) (b : M a) (d : M c) :
    coordinates F t C X ⟨a,(v,b)⟩ ⟨c,(w,d)⟩ =
      ((frame F t C a b)ᴴ * X * frame F t C c d) v w := rfl

/-- Actual anchor compression, with arbitrary retained off-diagonal entries. -/
def anchorCoefficient (X : Rect H H) (a : J) : Rect (V a) (V a) :=
  (C a)ᴴ * X * C a

include hF hCiso hCrange in
theorem commuting_frame_same (X : Rect H H)
    (hX : ∀ a b c, X * F a b c = F a b c * X)
    (a : J) (b d : M a) :
    (frame F t C a b)ᴴ * X * frame F t C a d =
      if b = d then anchorCoefficient C X a else 0 := by
  simp only [frame, Matrix.conjTranspose_mul, hF.adjoint]
  calc
    _ = (C a)ᴴ * (F a (t a) b * X) * F a d (t a) * C a := by
      simp only [Matrix.mul_assoc]
    _ = (C a)ᴴ * X * (F a (t a) b * F a d (t a)) * C a := by
      rw [← hX]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hF.mul_same]
      split_ifs with h
      · rw [Matrix.mul_assoc _ (F a (t a) (t a)), anchor_fixed F t C hCiso hCrange]
        rfl
      · simp

include hF in
theorem commuting_frame_other (X : Rect H H)
    (hX : ∀ a b c, X * F a b c = F a b c * X)
    (a c : J) (b : M a) (d : M c) (hac : a ≠ c) :
    (frame F t C a b)ᴴ * X * frame F t C c d = 0 := by
  simp only [frame, Matrix.conjTranspose_mul, hF.adjoint]
  calc
    _ = (C a)ᴴ * (F a (t a) b * X) * F c d (t c) * C c := by
      simp only [Matrix.mul_assoc]
    _ = (C a)ᴴ * X * (F a (t a) b * F c d (t c)) * C c := by
      rw [← hX]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hF.mul_other a c (t a) b d (t c) hac]; simp

include hF hCiso hCrange in
theorem coordinates_eq_oldRep (X : Rect H H)
    (hX : ∀ a b c, X * F a b c = F a b c * X) :
    coordinates F t C X = oldRep V M (anchorCoefficient C X) := by
  classical
  ext x y
  rcases x with ⟨a,v,b⟩
  rcases y with ⟨c,w,d⟩
  rw [coordinates_apply]
  by_cases hac : a = c
  · subst c
    rw [commuting_frame_same F hF t C hCiso hCrange X hX]
    by_cases hbd : b = d <;>
      simp [oldRep, Matrix.kronecker_apply, Matrix.one_apply, hbd]
  · rw [commuting_frame_other F hF t C X hX a c b d hac]
    exact (Matrix.blockDiagonal'_apply_ne
      (fun a => anchorCoefficient C X a ⊗ₖ (1 : Rect (M a) (M a))) (v,b) (w,d) hac).symm

/-- Literal retained multiplicity partial trace in the constructed coordinates. -/
def retained (X : Rect H H) (a : J) : Rect (V a) (V a) :=
  ∑ b : M a, (coordinates F t C X).submatrix
    (oldEmbedding V M a b) (oldEmbedding V M a b)

include hF hCiso hCrange in
theorem retained_eq_card_anchor (X : Rect H H)
    (hX : ∀ a b c, X * F a b c = F a b c * X) (a : J) :
    retained F t C X a = (Fintype.card (M a) : ℂ) • anchorCoefficient C X a := by
  have hb (b : M a) : (coordinates F t C X).submatrix
      (oldEmbedding V M a b) (oldEmbedding V M a b) = anchorCoefficient C X a := by
    ext v w
    change coordinates F t C X ⟨a,(v,b)⟩ ⟨a,(w,b)⟩ = _
    rw [coordinates_apply, commuting_frame_same F hF t C hCiso hCrange X hX, ite_eq_left rfl]
  simp only [retained, hb, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

include hF hCiso hCrange in
/-- Matrix-unit commutation implies the accepted normalized form. The retained
coefficient is derived by the actual partial trace, not supplied as a premise. -/
theorem coordinates_eq_mixedBlock [∀ a, Nonempty (M a)] (X : Rect H H)
    (hX : ∀ a b c, X * F a b c = F a b c * X) :
    coordinates F t C X = mixedBlock V M (retained F t C X) := by
  rw [coordinates_eq_oldRep F hF t C hCiso hCrange X hX]
  unfold mixedBlock
  congr 1
  funext a
  rw [retained_eq_card_anchor F hF t C hCiso hCrange X hX, smul_smul]
  have hc : (Fintype.card (M a) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (M a) ≠ 0)
  rw [inv_mul_cancel₀ hc, one_smul]

/-- Off-diagonal outside-reference coefficients are transported independently. -/
def jointCoordinates {R : Type} (X : Rect (R × H) (R × H)) :
    Rect (R × Old V M) (R × Old V M) :=
  fun x y => coordinates F t C (fun h k => X (x.1,h) (y.1,k)) x.2 y.2

include hF hCiso hCrange in
theorem jointCoordinates_eq_jointMixedBlock [∀ a, Nonempty (M a)]
    {R : Type} (X : Rect (R × H) (R × H))
    (hX : ∀ r s a b c,
      (Matrix.of fun h k => X (r,h) (s,k)) * F a b c =
        F a b c * (Matrix.of fun h k => X (r,h) (s,k))) :
    jointCoordinates F t C X = jointMixedBlock V M
      (fun r s => retained F t C (fun h k => X (r,h) (s,k))) := by
  ext x y
  exact congrFun (congrFun
    (coordinates_eq_mixedBlock F hF t C hCiso hCrange _ (hX x.1 y.1)) x.2) y.2

include hF hCiso hCrange in
/-- Actual codec recovery, using the previously accepted referencewise theorem. -/
theorem amplified_decode_encode_commutant [∀ a, Nonempty (M a)]
    {R : Type} (X : Rect (R × H) (R × H))
    (hX : ∀ r s a b c,
      (Matrix.of fun h k => X (r,h) (s,k)) * F a b c =
        F a b c * (Matrix.of fun h k => X (r,h) (s,k))) :
    amplify (decode V M) (amplify (encode V M) (jointCoordinates F t C X)) =
      jointCoordinates F t C X := by
  rw [jointCoordinates_eq_jointMixedBlock F hF t C hCiso hCrange X hX]
  exact amplified_decode_encode_jointMixedBlock V M _


/-- Undo the actual constructed unitary coordinates on every reference block. -/
def jointUncoordinates {R : Type} (Y : Rect (R × Old V M) (R × Old V M)) :
    Rect (R × H) (R × H) :=
  fun x y => (synthesis F t C * (Matrix.of fun a b => Y (x.1,a) (y.1,b)) *
    (synthesis F t C)ᴴ) x.2 y.2

include hF hCrange in
theorem jointUncoordinates_jointCoordinates {R : Type} (X : Rect (R × H) (R × H)) :
    jointUncoordinates F t C (jointCoordinates F t C X) = X := by
  have hU := synthesis_coisometry F hF t C hCrange
  ext x y
  change (synthesis F t C * ((synthesis F t C)ᴴ *
    (Matrix.of fun h k => X (x.1,h) (y.1,k)) * synthesis F t C) *
      (synthesis F t C)ᴴ) x.2 y.2 = _
  simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  rfl

include hF hCiso hCrange in
/-- Exact physical recovery after undoing the constructed coordinate map. -/
theorem physical_joint_recovery [∀ a, Nonempty (M a)]
    {R : Type} (X : Rect (R × H) (R × H))
    (hX : ∀ r s a b c,
      (Matrix.of fun h k => X (r,h) (s,k)) * F a b c =
        F a b c * (Matrix.of fun h k => X (r,h) (s,k))) :
    jointUncoordinates F t C
      (amplify (decode V M) (amplify (encode V M) (jointCoordinates F t C X))) = X := by
  rw [amplified_decode_encode_commutant F hF t C hCiso hCrange X hX]
  exact jointUncoordinates_jointCoordinates F hF t C hCrange X

namespace Canonical
variable [DecidableEq H]

include hF in
/-- The anchor is an orthogonal projector by the actual matrix-unit adjoint law. -/
theorem anchorHermitian (a : J) : (F a (t a) (t a)).IsHermitian :=
  hF.adjoint a (t a) (t a)

/-- A finite retained index derived from the actual anchor projector. Empty
ranges are allowed and contribute zero retained coordinates. -/
def retainedIndex (a : J) :=
  ProjectionBasis.Index (F a (t a) (t a)) (anchorHermitian F hF t a)

instance instFintypeRetainedIndex (a : J) : Fintype (retainedIndex F hF t a) := by
  unfold retainedIndex; infer_instance

/-- This frame is fixed by the matrix units and independent of the input X. -/
def rangeFrame (a : J) : Rect H (retainedIndex F hF t a) :=
  ProjectionBasis.columns (F a (t a) (t a)) (anchorHermitian F hF t a)

theorem rangeFrame_isometry (a : J) :
    (rangeFrame F hF t a)ᴴ * rangeFrame F hF t a = 1 :=
  ProjectionBasis.columns_isometry _ _

theorem rangeFrame_range (a : J) :
    rangeFrame F hF t a * (rangeFrame F hF t a)ᴴ = F a (t a) (t a) := by
  apply ProjectionBasis.columns_range
  rw [hF.mul_same, ite_eq_left rfl]

/-- A unitary synthesis matrix constructed from finite *-matrix units alone. -/
theorem synthesis_unitary :
    (synthesis F t (rangeFrame F hF t))ᴴ * synthesis F t (rangeFrame F hF t) = 1 ∧
    synthesis F t (rangeFrame F hF t) * (synthesis F t (rangeFrame F hF t))ᴴ = 1 := by
  constructor
  · exact synthesis_isometry F hF t _ (rangeFrame_isometry F hF t) (rangeFrame_range F hF t)
  · have hs := synthesis_coisometry F hF t _ (rangeFrame_range F hF t)
    ext h k
    by_cases he : h = k <;>
      simpa only [Matrix.one_apply, he, ite_true, ite_false] using congrArg (fun A : Rect H H => A h k) hs

/-- Fully constructed finite algebraic normal form: no basis, mixedBlock,
jointMixedBlock, physical twirl, or recovery equality is an input premise. -/
theorem coordinates_eq_mixedBlock (X : Rect H H)
    (hX : ∀ a b c, X * F a b c = F a b c * X) :
    coordinates F t (rangeFrame F hF t) X =
      mixedBlock (retainedIndex F hF t) M (retained F t (rangeFrame F hF t) X) := by
  haveI : ∀ a, Nonempty (M a) := fun a => ⟨t a⟩
  exact C126MatrixUnitCommutantCodec.coordinates_eq_mixedBlock F hF t _
    (rangeFrame_isometry F hF t) (rangeFrame_range F hF t) X hX

/-- Fully constructed referencewise finite algebraic normal form. -/
theorem jointCoordinates_eq_jointMixedBlock {R : Type}
    (X : Rect (R × H) (R × H))
    (hX : ∀ r s a b c,
      (Matrix.of fun h k => X (r,h) (s,k)) * F a b c =
        F a b c * (Matrix.of fun h k => X (r,h) (s,k))) :
    jointCoordinates F t (rangeFrame F hF t) X =
      jointMixedBlock (retainedIndex F hF t) M
        (fun r s => retained F t (rangeFrame F hF t) (fun h k => X (r,h) (s,k))) := by
  haveI : ∀ a, Nonempty (M a) := fun a => ⟨t a⟩
  exact C126MatrixUnitCommutantCodec.jointCoordinates_eq_jointMixedBlock F hF t _
    (rangeFrame_isometry F hF t) (rangeFrame_range F hF t) X hX

/-- The actual accepted codec recovers the original physical joint operator
through the explicitly constructed finite unitary coordinates. -/
theorem physical_joint_recovery {R : Type} (X : Rect (R × H) (R × H))
    (hX : ∀ r s a b c,
      (Matrix.of fun h k => X (r,h) (s,k)) * F a b c =
        F a b c * (Matrix.of fun h k => X (r,h) (s,k))) :
    jointUncoordinates F t (rangeFrame F hF t)
      (amplify (decode (retainedIndex F hF t) M)
        (amplify (encode (retainedIndex F hF t) M)
          (jointCoordinates F t (rangeFrame F hF t) X))) = X := by
  haveI : ∀ a, Nonempty (M a) := fun a => ⟨t a⟩
  exact C126MatrixUnitCommutantCodec.physical_joint_recovery F hF t _
    (rangeFrame_isometry F hF t) (rangeFrame_range F hF t) X hX

end Canonical
end C126MatrixUnitCommutantCodec



#check @C126MatrixUnitCommutantCodec.Canonical.synthesis_unitary
#check @C126MatrixUnitCommutantCodec.Canonical.coordinates_eq_mixedBlock
#check @C126MatrixUnitCommutantCodec.Canonical.jointCoordinates_eq_jointMixedBlock
#check @C126MatrixUnitCommutantCodec.Canonical.physical_joint_recovery
