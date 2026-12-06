module

public import LeanPool.C126.C126FinitePermutationTwirl

@[expose] public section


/-!
# All-input physical finite permutation twirl and the canonical codec

This is the finite permutation average inside one fixed cyclic flag sector.
It does not identify that map with the protocol's Haar G0 channel.
-/
noncomputable section
namespace C126FinitePermutationTwirl
open C126FiniteFourierMatrixUnits C126MatrixUnitCommutantCodec
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

variable {G J H : Type} [Group G] [Fintype G] [Fintype J] [Fintype H]
variable {M : J → Type} [∀ i, Fintype (M i)]

/-- Left multiplication on actual Fourier operators, derived by reindexing the
literal Fourier sum and the coefficient representation law. -/
theorem fourier_left (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) (hD : FourierFamily D)
    (g : G) (i : J) (a b : M i) :
    P g * fourier P D i a b = ∑ c : M i, D i g c a • fourier P D i c b := by
  classical
  unfold C126FiniteFourierMatrixUnits.fourier
  simp only [Matrix.mul_smul, Matrix.mul_sum]
  calc
    _ = ((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) •
        ∑ k : G, star (D i (g⁻¹ * k) a b) • P k := by
      congr 1
      simp only [Matrix.mul_smul, ← hP]
      apply Fintype.sum_equiv (Equiv.mulLeft g)
      intro k
      simp
    _ = ((Fintype.card (M i) : ℂ) / (Fintype.card G : ℂ)) •
        ∑ k : G, ∑ c : M i, (D i g c a * star (D i k c b)) • P k := by
      simp_rw [coefficient_inv_mul D hD i g _ a b, Finset.sum_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_left_comm]

/-- Consequently the constructed physical columns transform only in their
multiplicity index. The retained index and its cardinality are arbitrary. -/
theorem frame_left (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) (hD : FourierFamily D)
    {V : J → Type} [∀ i, Fintype (V i)]
    (t : ∀ i, M i) (C : ∀ i, Matrix H (V i) ℂ)
    (g : G) (i : J) (b : M i) :
    P g * frame (fourier P D) t C i b =
      ∑ c : M i, D i g c b • frame (fourier P D) t C i c := by
  simp only [frame, ← Matrix.mul_assoc, fourier_left P hP D hD,
    Matrix.sum_mul, Matrix.smul_mul]

/-- A unitary mixing of the multiplicity columns preserves the literal partial
trace coefficient, including every off-diagonal retained coordinate. -/
theorem column_partialTrace_unitary {A V : Type} [Fintype A] [Fintype V]
    (U : Matrix A A ℂ) (hU : U * Uᴴ = 1)
    (B : A → Matrix H V ℂ) (X : Matrix H H ℂ) :
    (∑ b : A, (∑ c : A, U c b • B c)ᴴ * X * (∑ d : A, U d b • B d)) =
      ∑ c : A, (B c)ᴴ * X * B c := by
  classical
  have hort (c d : A) : (∑ b : A, star (U c b) * U d b) =
      if c = d then (1 : ℂ) else 0 := by
    have he := congrArg (fun Z : Matrix A A ℂ => Z d c) hU
    by_cases hcd : c = d <;>
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        hcd, eq_comm, mul_comm] using he
  calc
    _ = ∑ b : A, ∑ c : A, ∑ d : A,
        (star (U c b) * U d b) • ((B c)ᴴ * X * B d) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Matrix.mul_sum]
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      apply Finset.sum_congr rfl
      intro d _
      rw [mul_comm]
    _ = ∑ c : A, ∑ d : A, (∑ b : A, star (U c b) * U d b) •
        ((B c)ᴴ * X * B d) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by simp_rw [hort]; simp

/-- The saved retained map is literally the sum of frame compressions. -/
theorem retained_eq_columns {V : J → Type} [∀ i, Fintype (V i)]
    (F : ∀ i, M i → M i → Matrix H H ℂ) (t : ∀ i, M i)
    (C : ∀ i, Matrix H (V i) ℂ) (X : Matrix H H ℂ) (i : J) :
    retained F t C X i = ∑ b : M i, (frame F t C i b)ᴴ * X * frame F t C i b := by
  classical
  unfold retained
  apply Finset.sum_congr rfl
  intro b _
  ext v w
  exact coordinates_apply F t C X i i v w b b

/-- The literal retained partial trace is invariant under conjugation by the
actual represented group, because only the multiplicity columns are mixed. -/
theorem retained_conjugate (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (hPadj : ∀ g, (P g)ᴴ = P g⁻¹)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) (hD : FourierFamily D)
    (hDU : ∀ i g, D i g * (D i g)ᴴ = 1)
    {V : J → Type} [∀ i, Fintype (V i)]
    (t : ∀ i, M i) (C : ∀ i, Matrix H (V i) ℂ)
    (X : Matrix H H ℂ) (g : G) (i : J) :
    retained (fourier P D) t C (P g * X * (P g)ᴴ) i =
      retained (fourier P D) t C X i := by
  rw [retained_eq_columns, retained_eq_columns]
  have ht (b : M i) :
      (frame (fourier P D) t C i b)ᴴ * (P g * X * (P g)ᴴ) *
          frame (fourier P D) t C i b =
        ((P g)ᴴ * frame (fourier P D) t C i b)ᴴ * X *
          ((P g)ᴴ * frame (fourier P D) t C i b) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  simp_rw [ht, hPadj, frame_left P hP D hD]
  exact column_partialTrace_unitary (D i g⁻¹) (hDU i g⁻¹)
    (frame (fourier P D) t C i) X

/-- Retained coefficients before and after the actual finite average agree. -/
theorem retained_average (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (hPadj : ∀ g, (P g)ᴴ = P g⁻¹)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) (hD : FourierFamily D)
    (hDU : ∀ i g, D i g * (D i g)ᴴ = 1)
    {V : J → Type} [∀ i, Fintype (V i)]
    (t : ∀ i, M i) (C : ∀ i, Matrix H (V i) ℂ)
    (X : Matrix H H ℂ) (i : J) :
    retained (fourier P D) t C (average P X) i =
      retained (fourier P D) t C X i := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  calc
    _ = (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
        retained (fourier P D) t C (P g * X * (P g)ᴴ) i := by
      simp only [retained_eq_columns, average, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [retained_conjugate P hP hPadj D hD hDU]
      simp only [Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Actual Fourier commutation for arbitrary represented averages. -/
theorem average_fourier_commutes (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (hiso : ∀ g, (P g)ᴴ * P g = 1)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ)
    (X : Matrix H H ℂ) (i : J) (a b : M i) :
    average P X * fourier P D i a b = fourier P D i a b * average P X := by
  unfold C126FiniteFourierMatrixUnits.fourier
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (star (D i g a b) • ·) (average_commutes P hP hiso X g)

/-- The accepted codec has this all-input partial-trace action, including
inputs with coherences between inequivalent blocks. -/
theorem decode_encode_coordinates {V : J → Type} [∀ i, Fintype (V i)]
    (F : ∀ i, M i → M i → Matrix H H ℂ) (t : ∀ i, M i)
    (C : ∀ i, Matrix H (V i) ℂ) (X : Matrix H H ℂ) :
    C126FiniteBlockCodec.decode V M
        (C126FiniteBlockCodec.encode V M (coordinates F t C X)) =
      C126FiniteBlockCodec.mixedBlock V M (retained F t C X) := by
  rw [C126FiniteBlockCodec.encode_action, C126FiniteBlockCodec.decode_block]
  rfl

/-- All-input finite-group twirl = decode after encode in the constructed
matrix-unit coordinates. The required frame is independent of the input. -/
theorem coordinates_average_eq_decode_encode (P : G → Matrix H H ℂ)
    (hP : ∀ g h, P (g * h) = P g * P h)
    (hiso : ∀ g, (P g)ᴴ * P g = 1)
    (hPadj : ∀ g, (P g)ᴴ = P g⁻¹)
    (D : ∀ i, G → Matrix (M i) (M i) ℂ) (hD : FourierFamily D)
    (hDU : ∀ i g, D i g * (D i g)ᴴ = 1)
    (hF : MatrixUnits M (fourier P D))
    {V : J → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (M i)]
    (t : ∀ i, M i) (C : ∀ i, Matrix H (V i) ℂ)
    (hCiso : ∀ i, (C i)ᴴ * C i = 1)
    (hCrange : ∀ i, C i * (C i)ᴴ = fourier P D i (t i) (t i))
    (X : Matrix H H ℂ) :
    coordinates (fourier P D) t C (average P X) =
      C126FiniteBlockCodec.decode V M
        (C126FiniteBlockCodec.encode V M (coordinates (fourier P D) t C X)) := by
  rw [coordinates_eq_mixedBlock (fourier P D) hF t C hCiso hCrange _
    (average_fourier_commutes P hP hiso D X), decode_encode_coordinates]
  congr 1
  funext i
  exact retained_average P hP hPadj D hD hDU t C X i

end C126FinitePermutationTwirl



namespace C126YoungProduct
open C126YoungOrthogonal C126PhysicalFourierUnits C126SectorPermutationRepresentation
open C126FinitePermutationTwirl C126MatrixUnitCommutantCodec C126FiniteBlockCodec
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

/-- Actual product coefficients are unitary, in the orientation needed for the
invariant multiplicity partial trace. -/
theorem productRep_coisometry {k l : ℕ} (alpha : Label k l) (g : Group k l) :
    productRep alpha g * (productRep alpha g)ᴴ = 1 := by
  classical
  have hadj : (productRep alpha g)ᴴ = productRep alpha g⁻¹ := by
    ext a b
    exact productRep_coeffAdjoint alpha g b a
  rw [hadj, ← productRep_mul, mul_inv_cancel]
  have h := productRep_one alpha
  ext a b
  by_cases hab : a = b <;>
    simpa [Matrix.one_apply, hab] using congrArg (fun Z => Z a b) h

variable {S T : Type} [Fintype S] [Fintype T]

/-- Exact source P11/P13 in the accepted canonical Schur coordinates, for every
complex input on the actual physical mixed sector. -/
theorem sectorPermutationTwirl_coordinates (m : ℕ) (j : Fin (m+1))
    (X : Matrix (Sector S T m j) (Sector S T m j) ℂ)
    (t : ∀ alpha : Label j.val (m-j.val), Multiplicity alpha) :
    let F := fun alpha : Label j.val (m-j.val) =>
      physicalFourier (S := S) (T := T) m j (productRep alpha)
    let hF := sector_physicalFourier_matrixUnits (S := S) (T := T) m j
    let C := Canonical.rangeFrame F hF t
    coordinates F t C (sectorPermutationTwirl m j X) =
      decode (Canonical.retainedIndex F hF t) Multiplicity
        (encode (Canonical.retainedIndex F hF t) Multiplicity (coordinates F t C X)) := by
  classical
  dsimp only
  letI : ∀ alpha : Label j.val (m-j.val), Nonempty (Multiplicity alpha) :=
    fun alpha => ⟨t alpha⟩
  apply coordinates_average_eq_decode_encode
    (physicalP S T m j) (physicalP_mul m j)
    (by
      intro g
      ext x y
      by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using
        congrArg (fun Z : Matrix (Sector S T m j) (Sector S T m j) ℂ => Z x y)
          (physicalP_adjoint_isometry (S := S) (T := T) m j g))
    (physicalP_adjoint_inverse m j)
    (fun alpha : Label j.val (m-j.val) => productRep alpha)
    (productRep_fourierFamily j.val (m-j.val))
    (by
      intro alpha g
      ext a b
      by_cases hab : a = b <;> simpa [Matrix.one_apply, hab] using
        congrArg (fun Z : Matrix (Multiplicity alpha) (Multiplicity alpha) ℂ => Z a b)
          (productRep_coisometry alpha g))
    (sector_physicalFourier_matrixUnits m j) t
    (Canonical.rangeFrame _ (sector_physicalFourier_matrixUnits m j) t)
    (Canonical.rangeFrame_isometry _ (sector_physicalFourier_matrixUnits m j) t)
    (Canonical.rangeFrame_range _ (sector_physicalFourier_matrixUnits m j) t) X

/-- The actual canonical codec, applied directly to every reference-extended
input, equals the physical finite twirl in coordinates. -/
theorem sectorPermutationTwirl_joint_coordinates {R : Type}
    (m : ℕ) (j : Fin (m+1))
    (X : Matrix (R × Sector S T m j) (R × Sector S T m j) ℂ)
    (t : ∀ alpha : Label j.val (m-j.val), Multiplicity alpha) :
    let F := fun alpha : Label j.val (m-j.val) =>
      physicalFourier (S := S) (T := T) m j (productRep alpha)
    let hF := sector_physicalFourier_matrixUnits (S := S) (T := T) m j
    let C := Canonical.rangeFrame F hF t
    amplify (decode (Canonical.retainedIndex F hF t) Multiplicity)
      (amplify (encode (Canonical.retainedIndex F hF t) Multiplicity)
        (jointCoordinates F t C X)) =
      jointCoordinates F t C (jointAverage (physicalP S T m j) X) := by
  classical
  dsimp only
  ext x y
  exact congrArg (fun Z => Z x.2 y.2)
    (sectorPermutationTwirl_coordinates m j (fun h k => X (x.1,h) (y.1,k)) t).symm

/-- All-input physical form of source P14: reversing the canonical coordinates
after decode/encode gives exactly the actual independent permutation average,
with every outside-reference coefficient retained. -/
theorem sectorPermutationTwirl_joint_eq_codec {R : Type}
    (m : ℕ) (j : Fin (m+1))
    (X : Matrix (R × Sector S T m j) (R × Sector S T m j) ℂ)
    (t : ∀ alpha : Label j.val (m-j.val), Multiplicity alpha) :
    let F := fun alpha : Label j.val (m-j.val) =>
      physicalFourier (S := S) (T := T) m j (productRep alpha)
    let hF := sector_physicalFourier_matrixUnits (S := S) (T := T) m j
    let C := Canonical.rangeFrame F hF t
    jointUncoordinates F t C
      (amplify (decode (Canonical.retainedIndex F hF t) Multiplicity)
        (amplify (encode (Canonical.retainedIndex F hF t) Multiplicity)
          (jointCoordinates F t C X))) = jointAverage (physicalP S T m j) X := by
  classical
  dsimp only
  rw [sectorPermutationTwirl_joint_coordinates]
  apply jointUncoordinates_jointCoordinates
  · exact sector_physicalFourier_matrixUnits m j
  · exact Canonical.rangeFrame_range _ (sector_physicalFourier_matrixUnits m j) t

end C126YoungProduct
