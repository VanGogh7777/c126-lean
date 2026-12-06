module

public import LeanPool.C126.C126PhysicalFlaggedChannels

@[expose] public section


/-! Compression of the SAME accepted physical cyclic protocol.
Recovery is exact on the actual tau and emitted omega family. R E remains a
conditional expectation on arbitrary physical inputs, never an identity there. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace C126CompressedActualCyclicProtocol
open C126FlaggedPhysicalTwirlCodec C126PhysicalFlaggedChannels
open C126FiniteBlockCodec C126MatrixUnitCommutantCodec C126FinitePermutationTwirl
open C126YoungProduct C126PhysicalFourierUnits C126SectorPermutationRepresentation
open C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126TypedCyclicPermutationSymmetry C126TypedCyclicActualCovariance
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable

variable {S T : Type} [Fintype S] [Fintype T]

theorem sectorTwirl_fixed (m : ℕ) (j : Fin (m+1))
    (X : Rect (Sector S T m j) (Sector S T m j))
    (hX : ∀ (g : SectorGroup m j) x y,
      X (sectorPermutation S T m j g.1 g.2 x)
        (sectorPermutation S T m j g.1 g.2 y) = X x y) :
    sectorPermutationTwirl m j X = X := by
  apply average_eq_of_commutes (physicalP S T m j)
  · intro g
    ext x y
    by_cases hxy : x = y <;> simpa [Matrix.one_apply, hxy] using
      congrArg (fun Z => Z x y) (physicalP_isometry_adjoint (S := S) (T := T) m j g)
  · intro g
    apply Eq.symm
    apply permutation_intertwines
    funext x y
    have h := hX g ((sectorPermutation S T m j g.1 g.2).symm x)
      ((sectorPermutation S T m j g.1 g.2).symm y)
    simpa only [Equiv.apply_symm_apply, relabel] using h.symm

theorem flaggedTwirl_diagonal_fixed (m : ℕ)
    (b : ∀ j : Fin (m+1), Rect (Sector S T m j) (Sector S T m j))
    (hb : ∀ j (g : SectorGroup m j) x y,
      b j (sectorPermutation S T m j g.1 g.2 x)
        (sectorPermutation S T m j g.1 g.2 y) = b j x y) :
    flaggedTwirl m (Matrix.of (diagonal b)) = Matrix.of (diagonal b) := by
  unfold flaggedTwirl
  have he (j : Fin (m+1)) :
      (fun x y => diagonal b ⟨j,x⟩ ⟨j,y⟩) = b j := by
    funext x y; simp [diagonal]
  simp only [Matrix.of_apply, he, sectorTwirl_fixed m _ _ (hb _)]
  rfl

theorem flaggedTwirl_jointDiagonal_fixed {W : Type} (m : ℕ)
    (b : ∀ j : Fin (m+1), Rect (W × Sector S T m j) (W × Sector S T m j))
    (hb : ∀ j w v (g : SectorGroup m j) x y,
      b j (w,sectorPermutation S T m j g.1 g.2 x)
        (v,sectorPermutation S T m j g.1 g.2 y) = b j (w,x) (v,y)) :
    amplify (flaggedTwirl m) (Matrix.of (jointDiagonal b)) = Matrix.of (jointDiagonal b) := by
  ext ⟨w,j,x⟩ ⟨v,k,y⟩
  by_cases h : j = k
  · subst k
    simp only [amplify, Matrix.of_apply, flaggedTwirl, diagonal, jointDiagonal, dite_true]
    exact congrArg (fun Z => Z x y)
      (sectorTwirl_fixed m j (fun x y => b j (w,x) (v,y)) (hb j w v))
  · simp [amplify, flaggedTwirl, diagonal, jointDiagonal, h]

theorem flaggedTwirl_tau {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    flaggedTwirl m (Matrix.of (tau E rho theta m)) = Matrix.of (tau E rho theta m) := by
  have he : Matrix.of (tau E rho theta m) = Matrix.of (diagonal
      (fun j => fun x y => (((m+1 : ℕ) : ℂ)⁻¹) * catBlock E rho theta m j x y)) := by
    ext ⟨j,x⟩ ⟨k,y⟩
    by_cases h : j = k
    · subst k; simp [tau, diagonal]
    · simp [tau, diagonal, h]
  rw [he]
  apply flaggedTwirl_diagonal_fixed
  intro j g x y
  rw [catBlock_sitePermutation]

theorem flaggedTwirl_omega {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) :
    amplify (flaggedTwirl m) (Matrix.of (omega E rho theta m)) =
      Matrix.of (omega E rho theta m) := by
  have he : Matrix.of (omega E rho theta m) = Matrix.of (jointDiagonal
      (fun j => fun x y => (((m+1 : ℕ) : ℂ)⁻¹) * jointBlock E rho theta m j x y)) := by
    ext ⟨w,j,x⟩ ⟨v,k,y⟩
    by_cases h : j = k
    · subst k; simp [omega, jointDiagonal]
    · simp [omega, jointDiagonal, h]
  rw [he]
  apply flaggedTwirl_jointDiagonal_fixed
  intro j w v g x y
  rw [jointBlock_sitePermutation]

/-- The entire actual source catalyst is exactly recoverable. -/
theorem actual_tau_recovery {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (t : Anchors m) :
    flaggedDecode m t (flaggedEncode m t (Matrix.of (tau E rho theta m))) =
      Matrix.of (tau E rho theta m) := by
  rw [flaggedDecode_flaggedEncode, flaggedTwirl_tau]

/-- Every emitted-target coefficient, including off-diagonal coefficients, is
recovered together with its full correlated catalyst. -/
theorem actual_omega_recovery {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (t : Anchors m) :
    amplify (flaggedDecode m t)
      (amplify (flaggedEncode m t) (Matrix.of (omega E rho theta m))) =
      Matrix.of (omega E rho theta m) := by
  rw [amplified_flaggedDecode_flaggedEncode, flaggedTwirl_omega]

/-- Literal id_T tensor E after the SAME original cyclic Lambda after id_S tensor R. -/
def compressedProtocol (m : ℕ) (t : Anchors m)
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (X : Rect (S × Encoded (S := S) (T := T) m t) (S × Encoded (S := S) (T := T) m t)) :
    Rect (T × Encoded (S := S) (T := T) m t) (T × Encoded (S := S) (T := T) m t) :=
  amplify (flaggedEncode m t) (Matrix.of (actualCyclicMap m F
    (Matrix.of.symm (amplify (flaggedDecode m t) X))))

theorem amplify_tensor {A B C : Type} (f : Rect A A →ₗ[ℂ] Rect B B)
    (rho : Mat C) (X : Mat A) :
    amplify f (Matrix.of (tensor rho X)) = Matrix.of (tensor rho (Matrix.of.symm (f (Matrix.of X)))) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change f (Matrix.of (fun i j => rho a b * X i j)) x y = rho a b * f (Matrix.of X) x y
  have h := map_smul f (rho a b) (Matrix.of X)
  exact congrArg (fun Z => Z x y) h

/-- Physical source tensor the actual compressed catalyst, in that factor order. -/
def compressedInput {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (rho : Mat S) (theta : Q → Mat T) (m : ℕ) (t : Anchors m) :
    Rect (S × Encoded (S := S) (T := T) m t) (S × Encoded (S := S) (T := T) m t) :=
  Matrix.of (tensor rho (Matrix.of.symm (flaggedEncode m t (Matrix.of (tau E rho theta m)))))

/-- The compressed channel applied to the actual compressed tau produces
precisely the encoding of the actual original omega, using the original n-copy law. -/
theorem compressedProtocol_output {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : E (fun _ => 1) = 1) (rho : Mat S) (theta : Q → Mat T)
    (m : ℕ) (t : Anchors m)
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : F (power rho (m+1)) = mix E (fun q => power (theta q) (m+1))) :
    compressedProtocol m t F (compressedInput E rho theta m t) =
      amplify (flaggedEncode m t) (Matrix.of (omega E rho theta m)) := by
  unfold compressedProtocol compressedInput
  have he : amplify (flaggedDecode m t) (Matrix.of (tensor rho
      (Matrix.of.symm (flaggedEncode m t (Matrix.of (tau E rho theta m)))))) =
      Matrix.of (tensor rho (tau E rho theta m)) := by
    change amplify (flaggedDecoder m t) _ = _
    rw [amplify_tensor, Matrix.of.apply_symm_apply, flaggedDecoder_eq, actual_tau_recovery]
    rfl
  rw [he, Matrix.of.symm_apply_apply, actualCyclicMap_output E hE rho theta m F hF]

/-- Encoding on the catalyst commutes with tracing the emitted target. -/
theorem leftTrace_amplify {A B W : Type} [Fintype W]
    (f : Rect A A →ₗ[ℂ] Rect B B) (X : Rect (W × A) (W × A)) :
    Matrix.of (leftTrace (Matrix.of.symm (amplify f X))) =
      f (Matrix.of (leftTrace (Matrix.of.symm X))) := by
  ext x y
  have h := congrArg (fun Z => Z x y)
    (map_sum f (fun w : W => Matrix.of (fun a b => X (w,a) (w,b))) Finset.univ)
  have he : Matrix.of (leftTrace (Matrix.of.symm X)) =
      ∑ w : W, Matrix.of (fun a b => X (w,a) (w,b)) := by
    ext a b
    simp [leftTrace, Matrix.sum_apply]
  rw [he]
  simpa only [Matrix.sum_apply, leftTrace, amplify, Matrix.of_apply, Matrix.of_symm_apply] using h.symm

/-- Any trace-preserving catalyst channel preserves the complete emitted
reference marginal, including all off-diagonal matrix coefficients. -/
theorem rightTrace_amplify {A B W : Type} [Fintype A] [Fintype B]
    (f : Rect A A → Rect B B) (hf : ∀ X, Matrix.trace (f X) = Matrix.trace X)
    (X : Rect (W × A) (W × A)) :
    rightTrace (Matrix.of.symm (amplify f X)) = rightTrace (Matrix.of.symm X) := by
  funext w v
  exact hf (Matrix.of (fun a b => X (w,a) (v,b)))

/-- Exact return of the ENTIRE compressed catalyst by the same composed channel. -/
theorem compressedProtocol_entire_return {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : E (fun _ => 1) = 1) (rho : Mat S) (theta : Q → Mat T)
    (htheta : ∀ q, tr (theta q) = 1) (m : ℕ) (t : Anchors m)
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : F (power rho (m+1)) = mix E (fun q => power (theta q) (m+1))) :
    Matrix.of (leftTrace (Matrix.of.symm
      (compressedProtocol m t F (compressedInput E rho theta m t)))) =
      flaggedEncode m t (Matrix.of (tau E rho theta m)) := by
  rw [compressedProtocol_output E hE rho theta m t F hF]
  have he : flaggedEncode (S := S) (T := T) m t = flaggedEncoder m t := by
    funext Z; exact (flaggedEncoder_eq m t Z).symm
  rw [he, leftTrace_amplify, Matrix.of.symm_apply_apply,
    exact_entire_catalyst E rho theta htheta m, flaggedEncoder_eq]

/-- The SAME target marginal as before compression, with no reference-dephasing. -/
theorem compressedProtocol_emitted_target {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : E (fun _ => 1) = 1) (rho : Mat S) (theta : Q → Mat T)
    (hrho : tr rho = 1) (htheta : ∀ q, tr (theta q) = 1) (m : ℕ) (t : Anchors m)
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : F (power rho (m+1)) = mix E (fun q => power (theta q) (m+1))) :
    rightTrace (Matrix.of.symm
      (compressedProtocol m t F (compressedInput E rho theta m t))) = mix E theta := by
  rw [compressedProtocol_output E hE rho theta m t F hF,
    rightTrace_amplify _ (flaggedEncode_trace m t), Matrix.of.symm_apply_apply]
  exact exact_emitted_target E rho theta hrho htheta m

/-- Decoding the actual compressed output recovers the complete original
correlated output, stronger than separate marginal preservation. -/
theorem compressedProtocol_output_recovery {Q : Type} (E : (Q → ℂ) →ₗ[ℂ] ℂ)
    (hE : E (fun _ => 1) = 1) (rho : Mat S) (theta : Q → Mat T)
    (m : ℕ) (t : Anchors m)
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : F (power rho (m+1)) = mix E (fun q => power (theta q) (m+1))) :
    amplify (flaggedDecode m t)
      (compressedProtocol m t F (compressedInput E rho theta m t)) = Matrix.of (omega E rho theta m) := by
  rw [compressedProtocol_output E hE rho theta m t F hF, actual_omega_recovery]

/-- Reassociation of two untouched finite reference factors. -/
theorem amplify_amplify_positive {A B V W : Type}
    [Fintype A] [Fintype B] [Fintype V] [Fintype W]
    (f : Rect A A → Rect B B)
    (hf : ∀ (R : Type) [Fintype R] (Z : Rect (R × A) (R × A)),
      Z.PosSemidef → (amplify f Z).PosSemidef)
    (X : Rect (W × (V × A)) (W × (V × A))) (hX : X.PosSemidef) :
    (amplify (amplify f (W := V)) X).PosSemidef := by
  let eA : ((W × V) × A) ≃ (W × (V × A)) := Equiv.prodAssoc W V A
  let eB : ((W × V) × B) ≃ (W × (V × B)) := Equiv.prodAssoc W V B
  have h := hf (W × V) (X.submatrix eA eA) (hX.submatrix eA)
  exact h.submatrix eB.symm

/-- The actual composition is completely positive on arbitrary finite outside
references when the original n-copy map has its genuine Kraus representation. -/
theorem compressedProtocol_amplified_positive {R W : Type} [Fintype R] [Fintype W]
    (m : ℕ) (t : Anchors m)
    (V : R → Rect (Basis T (m+1)) (Basis S (m+1)))
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : Represents V F)
    (X : Rect (W × (S × Encoded (S := S) (T := T) m t))
      (W × (S × Encoded (S := S) (T := T) m t))) (hX : X.PosSemidef) :
    (amplify (compressedProtocol m t F) X).PosSemidef := by
  change (amplify ((amplify (flaggedEncode m t)) ∘
    ((fun Z => Matrix.of (actualCyclicMap m F (Matrix.of.symm Z))) ∘
      amplify (flaggedDecode m t))) X).PosSemidef
  rw [amplify_comp, amplify_comp]
  apply amplify_amplify_positive
  · intro R _ Z hZ
    exact flaggedEncode_amplified_positive m t Z hZ
  apply actualCyclicMap_amplified_posSemidef m V F hF
  apply amplify_amplify_positive
  · intro R _ Z hZ
    exact flaggedDecode_amplified_positive m t Z hZ
  exact hX

theorem compressedProtocol_trace {R : Type} [Fintype R]
    (m : ℕ) (t : Anchors m)
    (V : R → Rect (Basis T (m+1)) (Basis S (m+1)))
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : Represents V F) (hV : Complete V)
    (X : Rect (S × Encoded (S := S) (T := T) m t) (S × Encoded (S := S) (T := T) m t)) :
    Matrix.trace (compressedProtocol m t F X) = Matrix.trace X := by
  unfold compressedProtocol
  rw [flaggedEncode_amplified_trace]
  change tr (actualCyclicMap m F _) = Matrix.trace X
  rw [actualCyclicMap_trace m V F hF hV]
  exact flaggedDecode_amplified_trace m t X

theorem compressedProtocol_amplified_trace {R W : Type} [Fintype R] [Fintype W]
    (m : ℕ) (t : Anchors m)
    (V : R → Rect (Basis T (m+1)) (Basis S (m+1)))
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1)))
    (hF : Represents V F) (hV : Complete V)
    (X : Rect (W × (S × Encoded (S := S) (T := T) m t))
      (W × (S × Encoded (S := S) (T := T) m t))) :
    Matrix.trace (amplify (compressedProtocol m t F) X) = Matrix.trace X :=
  amplify_trace _ (compressedProtocol_trace m t V F hF hV) X

/-- Complex linearity of the reference extension. -/
def amplifyLinear {A B W : Type} (f : Rect A A →ₗ[ℂ] Rect B B) :
    Rect (W × A) (W × A) →ₗ[ℂ] Rect (W × B) (W × B) where
  toFun := amplify f
  map_add' X Y := by
    ext ⟨w,x⟩ ⟨v,y⟩
    exact congrArg (fun Z => Z x y) (map_add f
      (Matrix.of (fun a b => X (w,a) (v,b))) (Matrix.of (fun a b => Y (w,a) (v,b))))
  map_smul' c X := by
    ext ⟨w,x⟩ ⟨v,y⟩
    exact congrArg (fun Z => Z x y) (map_smul f c (Matrix.of (fun a b => X (w,a) (v,b))))

/-- Linear-map realization retains the original physical cyclic Kraus channel. -/
def compressedLinear {R : Type} [Fintype R] (m : ℕ) (t : Anchors m)
    (V : R → Rect (Basis T (m+1)) (Basis S (m+1))) :
    Rect (S × Encoded (S := S) (T := T) m t) (S × Encoded (S := S) (T := T) m t) →ₗ[ℂ]
      Rect (T × Encoded (S := S) (T := T) m t) (T × Encoded (S := S) (T := T) m t) :=
  (amplifyLinear (flaggedEncoder m t)).comp
    ((krausLinear (physicalKraus m V)).comp (amplifyLinear (flaggedDecoder m t)))

theorem compressedLinear_eq {R : Type} [Fintype R] (m : ℕ) (t : Anchors m)
    (V : R → Rect (Basis T (m+1)) (Basis S (m+1)))
    (F : Mat (Basis S (m+1)) →ₗ[ℂ] Mat (Basis T (m+1))) (hF : Represents V F)
    (X : Rect (S × Encoded (S := S) (T := T) m t) (S × Encoded (S := S) (T := T) m t)) :
    compressedLinear m t V X = compressedProtocol m t F X := by
  have he : flaggedEncode (S := S) (T := T) m t = flaggedEncoder m t := by
    funext Z; exact (flaggedEncoder_eq m t Z).symm
  unfold compressedLinear compressedProtocol
  simp only [LinearMap.comp_apply]
  change amplify (flaggedEncoder m t)
    (krausLinear (physicalKraus m V) (amplify (flaggedDecoder m t) X)) = _
  rw [← actualCyclicMap_eq_linear m V F hF, he]
  rfl

end C126CompressedActualCyclicProtocol
