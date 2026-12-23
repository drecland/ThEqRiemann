import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-!
Proof lemmas for the zero-class and tensorial classification layer.
Every statement below is discharged by definitional unfolding (`rfl`, `Iff.rfl`)
or by projecting a field of a structure from `BigEqTheoremDef`.
-/

namespace PreuvesZerosClassesTensorielles

open BigEqTheoremDef
open scoped BigOperators
open MeasureTheory

/-! ### Atomic moments and Hankel matrices -/

theorem atomicMoment_eq_sum (K : ℕ) (nodes weights : Fin K → ℂ) (k : ℕ) :
    atomicMoment K nodes weights k = ∑ j : Fin K, weights j * nodes j ^ k :=
  rfl

theorem hankel0_apply (K : ℕ) (nodes weights : Fin K → ℂ) (a b : Fin K) :
    hankel0 K nodes weights a b = atomicMoment K nodes weights (a.val + b.val) :=
  rfl

theorem hankel1_apply (K : ℕ) (nodes weights : Fin K → ℂ) (a b : Fin K) :
    hankel1 K nodes weights a b = atomicMoment K nodes weights (a.val + b.val + 1) :=
  rfl

theorem vandermonde_apply (K : ℕ) (nodes : Fin K → ℂ) (a j : Fin K) :
    vandermonde K nodes a j = nodes j ^ a.val :=
  rfl

theorem finiteAtomic_moment_eq (K : ℕ) (D : FiniteAtomicMomentData K) (k : ℕ) :
    D.moment k = atomicMoment K D.nodes D.weights k :=
  D.moment_eq k

theorem finiteAtomic_nodes_injective (K : ℕ) (D : FiniteAtomicMomentData K) :
    Function.Injective D.nodes :=
  D.nodes_distinct

/-! ### Hankel inversion data -/

theorem hankelInverse_left (K : ℕ) (D : HankelInverseData K) :
    D.inverseCandidate * hankel0 K D.nodes D.weights = 1 :=
  D.left_inverse

theorem hankelInverse_right (K : ℕ) (D : HankelInverseData K) :
    hankel0 K D.nodes D.weights * D.inverseCandidate = 1 :=
  D.right_inverse

theorem hankelInverse_det_ne_zero (K : ℕ) (D : HankelInverseData K) :
    (hankel0 K D.nodes D.weights).det ≠ 0 :=
  D.determinant_nonzero

theorem hankelInverse_companion (K : ℕ) (D : HankelInverseData K) :
    D.companionProduct = D.inverseCandidate * hankel1 K D.nodes D.weights :=
  D.companionProduct_eq

theorem hankelInverse_similar_to_diagonal (K : ℕ) (D : HankelInverseData K) :
    ∃ S : Matrix (Fin K) (Fin K) ℂ,
      IsUnit S.det ∧ D.companionProduct = S * diagonalNodes K D.nodes * S⁻¹ :=
  D.similar_to_diagonal

/-! ### Functional Hankel families -/

theorem functionalHankel_admissible_iff {I : Type*} {r : ℕ}
    (D : FunctionalHankelData I r) (s : I) :
    D.admissible s ↔ (D.H0 s).det ≠ 0 :=
  D.admissible_iff s

theorem functionalHankel_inverse_left {I : Type*} {r : ℕ}
    (D : FunctionalHankelData I r) (s : I) (h : D.admissible s) :
    D.inverseCandidate s * D.H0 s = 1 :=
  D.inverse_left s h

theorem functionalHankel_reconstruction {I : Type*} {r : ℕ}
    (D : FunctionalHankelData I r) (s : I) (h : D.admissible s) :
    D.reconstructed s = D.inverseCandidate s * D.H1 s :=
  D.reconstruction_eq s h

/-! ### Dunford-Riesz spectral data -/

theorem dunford_moment_eq {n : ℕ} (D : DunfordRieszData n) (k : ℕ) :
    D.moment k = D.operator ^ k * D.spectralProjector :=
  D.moment_eq k

theorem dunford_trace_spectral_sum {n : ℕ} (D : DunfordRieszData n) (k : ℕ) :
    D.traceMoment k = ∑ zeta ∈ D.eigenvalues, (D.algebraicMultiplicity zeta : ℂ) * zeta ^ k :=
  D.trace_spectral_sum k

/-! ### Spectral measure decomposition -/

theorem spectralDecomposition_measure {μ μpp μac μsc reference : Measure ℂ}
    (h : IsSpectralDecomposition μ μpp μac μsc reference) :
    MeasureDecomposition μ μpp μac μsc :=
  And.left h

theorem spectralDecomposition_pure_point {μ μpp μac μsc reference : Measure ℂ}
    (h : IsSpectralDecomposition μ μpp μac μsc reference) :
    IsPurePointMeasure μpp :=
  (And.right h).1

theorem spectralDecomposition_absolutely_continuous {μ μpp μac μsc reference : Measure ℂ}
    (h : IsSpectralDecomposition μ μpp μac μsc reference) :
    IsAbsolutelyContinuousMeasure μac reference :=
  (And.right (And.right h)).1

theorem spectralDecomposition_singular_continuous {μ μpp μac μsc reference : Measure ℂ}
    (h : IsSpectralDecomposition μ μpp μac μsc reference) :
    IsSingularContinuousMeasure μsc reference :=
  (And.right (And.right h)).2

/-! ### Critical line, real axis and unit circle -/

theorem criticalLineValue_def (z : ℂ) : criticalLineValue z = z + star z - 1 :=
  rfl

theorem realAxisValue_def (z : ℂ) : realAxisValue z = z - star z :=
  rfl

theorem unitCircleValue_def (z : ℂ) : unitCircleValue z = z * star z - 1 :=
  rfl

theorem onCriticalLine_iff (z : ℂ) : OnCriticalLine z ↔ z.re = (1 / 2 : ℝ) :=
  Iff.rfl

theorem onRealAxis_iff (z : ℂ) : OnRealAxis z ↔ z.im = 0 :=
  Iff.rfl

theorem onUnitCircle_iff (z : ℂ) : OnUnitCircle z ↔ ‖z‖ = 1 :=
  Iff.rfl

/-! ### Holomorphic zero cells and their GET data -/

theorem zeroCell_getData_nodes {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) :
    D.getData.nodes = D.zero :=
  rfl

theorem zeroCell_getData_multiplicities {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (j : Fin D.K) :
    D.getData.multiplicities j = D.multiplicity j :=
  rfl

theorem zeroCell_zero_set_eq_range {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) :
    {z | z ∈ D.cell ∧ f z = 0} = Set.range D.zero :=
  D.zero_set_eq_range

theorem zeroCell_contour_moment {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (k : ℕ) :
    D.contourMoment k = 2 * (Real.pi : ℂ) * Complex.I * D.moment k :=
  D.contour_moment_eq k

theorem zeroCell_moment_eq_sum {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (k : ℕ) :
    D.moment k = ∑ j : Fin D.K, (D.multiplicity j : ℂ) * D.zero j ^ k :=
  D.logarithmic_residue_moment k

/-! ### Zero cell to GET bridge -/

theorem zeroCellBridge_spectrum {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} (B : ZeroCellGETBridge D) :
    spectrum ℂ B.companion = {z | z ∈ D.cell ∧ f z = 0} :=
  B.characteristic_roots

theorem zeroCellBridge_charpoly {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} (B : ZeroCellGETBridge D) (z : ℂ) :
    (z ∈ D.cell ∧ f z = 0) ↔
      Polynomial.eval z (Matrix.charpoly B.companion) = 0 :=
  B.characteristic_polynomial_roots z

/-! ### Countable exhaustion of holomorphic zeros -/

theorem exhaustion_covers_zeros {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) :
    {z | z ∈ U ∧ f z = 0} =
      ⋃ n, Set.range (fun j : Fin (E.cell n).K => (E.cell n).zero j) :=
  E.covers_zeros

theorem exhaustion_zero_set_countable {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) :
    {z | z ∈ U ∧ f z = 0}.Countable :=
  E.zero_set_countable

theorem exhaustion_no_accumulation {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) {z : ℂ} (hz : z ∈ U) :
    z ∉ closure ({w | w ∈ U ∧ f w = 0} \ {z}) :=
  E.no_interior_accumulation z hz

/-! ### Tensorial values and equivalence classes -/

theorem tensorPolynomialContraction_eq {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (T : ElementarySpectralTensor H) :
    tensorPolynomialContraction Q T = complexMixedPolynomialEvaluation Q T.eigenvalue :=
  rfl

theorem tensorialValueClass_iff {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (c : ℂ) (T : ElementarySpectralTensor H) :
    TensorialValueClass Q c T ↔ tensorPolynomialContraction Q T = c :=
  Iff.rfl

theorem tensorialEquivalence_iff {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (T T' : ElementarySpectralTensor H) :
    TensorialEquivalence Q T T' ↔
      tensorPolynomialContraction Q T = tensorPolynomialContraction Q T' :=
  Iff.rfl

theorem mem_tensorEquivalenceClass {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (T T' : ElementarySpectralTensor H) :
    T' ∈ TensorEquivalenceClass Q T ↔ TensorialEquivalence Q T T' :=
  Iff.rfl

theorem polynomialZeroFamily_iff (Q : ℕ × ℕ →₀ ℂ) (c : ℂ) (S : Set ℂ) :
    PolynomialZeroFamily Q c S ↔
      ∀ z, z ∈ S → complexMixedPolynomialEvaluation Q z = c :=
  Iff.rfl

/-! ### Zero tensor polynomial data -/

theorem zeroTensor_extraction {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} {M : ZeroBlockSpectralModel D}
    {Q : ℕ × ℕ →₀ ℂ} (T : ZeroTensorPolynomialData D M Q) (j : Fin D.K) :
    (T.tensor j).extracts_eigenvalue M.operator M.adjointOperator = D.zero j :=
  T.tensor_direct_extraction j

theorem zeroTensor_contraction {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} {M : ZeroBlockSpectralModel D}
    {Q : ℕ × ℕ →₀ ℂ} (T : ZeroTensorPolynomialData D M Q) (j : Fin D.K) :
    tensorPolynomialContraction Q (T.tensor j) =
      complexMixedPolynomialEvaluation Q (D.zero j) :=
  T.tensor_contraction_eq_scalar j

theorem zeroTensor_operator_zero_iff_roots {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} {M : ZeroBlockSpectralModel D}
    {Q : ℕ × ℕ →₀ ℂ} (T : ZeroTensorPolynomialData D M Q) :
    T.operator_evaluation = 0 ↔
      ∀ j, complexMixedPolynomialEvaluation Q (D.zero j) = 0 :=
  T.zero_operator_iff_all_roots

theorem zeroTensor_equivalence_iff_scalar {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} {M : ZeroBlockSpectralModel D}
    {Q : ℕ × ℕ →₀ ℂ} (T : ZeroTensorPolynomialData D M Q) (j k : Fin D.K) :
    TensorialEquivalence Q (T.tensor j) (T.tensor k) ↔
      complexMixedPolynomialEvaluation Q (D.zero j) =
        complexMixedPolynomialEvaluation Q (D.zero k) :=
  T.tensor_equivalence_class j k

/-! ### Concrete mixed-polynomial evaluations -/

lemma complexMixedPolynomialEvaluation_add (Q₁ Q₂ : ℕ × ℕ →₀ ℂ) (z : ℂ) :
    complexMixedPolynomialEvaluation (Q₁ + Q₂) z =
      complexMixedPolynomialEvaluation Q₁ z + complexMixedPolynomialEvaluation Q₂ z := by
  change (Q₁ + Q₂).sum (fun e c => c * z ^ e.1 * star z ^ e.2) =
    Q₁.sum (fun e c => c * z ^ e.1 * star z ^ e.2) +
    Q₂.sum (fun e c => c * z ^ e.1 * star z ^ e.2)
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

lemma complexMixedPolynomialEvaluation_sub (Q₁ Q₂ : ℕ × ℕ →₀ ℂ) (z : ℂ) :
    complexMixedPolynomialEvaluation (Q₁ - Q₂) z =
      complexMixedPolynomialEvaluation Q₁ z - complexMixedPolynomialEvaluation Q₂ z := by
  change (Q₁ - Q₂).sum (fun e c => c * z ^ e.1 * star z ^ e.2) =
    Q₁.sum (fun e c => c * z ^ e.1 * star z ^ e.2) -
    Q₂.sum (fun e c => c * z ^ e.1 * star z ^ e.2)
  rw [Finsupp.sum_sub_index]
  intros; ring

lemma complexMixedPolynomialEvaluation_single (e : ℕ × ℕ) (c z : ℂ) :
    complexMixedPolynomialEvaluation (Finsupp.single e c) z = c * z ^ e.1 * star z ^ e.2 := by
  change (Finsupp.single e c).sum (fun e' c' => c' * z ^ e'.1 * star z ^ e'.2) =
    c * z ^ e.1 * star z ^ e.2
  rw [Finsupp.sum_single_index]
  simp

theorem complexMixedPolynomialEvaluation_realAxis (z : ℂ) :
    complexMixedPolynomialEvaluation realAxisPolynomial z = z - star z := by
  rw [realAxisPolynomial, complexMixedPolynomialEvaluation_sub,
    complexMixedPolynomialEvaluation_single, complexMixedPolynomialEvaluation_single]
  simp

theorem complexMixedPolynomialEvaluation_criticalLine (z : ℂ) :
    complexMixedPolynomialEvaluation criticalLineZeroPolynomial z = z + star z - 1 := by
  rw [criticalLineZeroPolynomial, criticalLinePolynomial,
    complexMixedPolynomialEvaluation_sub, complexMixedPolynomialEvaluation_add,
    complexMixedPolynomialEvaluation_single, complexMixedPolynomialEvaluation_single,
    complexMixedPolynomialEvaluation_single]
  simp

theorem complexMixedPolynomialEvaluation_unitCircle (z : ℂ) :
    complexMixedPolynomialEvaluation unitCircleZeroPolynomial z = z * star z - 1 := by
  rw [unitCircleZeroPolynomial, unitCirclePolynomial,
    complexMixedPolynomialEvaluation_sub,
    complexMixedPolynomialEvaluation_single, complexMixedPolynomialEvaluation_single]
  simp

theorem realAxisPolynomial_zero_iff (z : ℂ) :
    complexMixedPolynomialEvaluation realAxisPolynomial z = 0 ↔ z.im = 0 := by
  rw [complexMixedPolynomialEvaluation_realAxis]
  constructor
  · intro h
    have hre := congrArg Complex.im h
    simpa using hre
  · intro h
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, h]

theorem criticalLinePolynomial_zero_iff (z : ℂ) :
    complexMixedPolynomialEvaluation criticalLineZeroPolynomial z = 0 ↔ z.re = (1 / 2 : ℝ) := by
  rw [complexMixedPolynomialEvaluation_criticalLine]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  · intro h
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, h]
    norm_num

theorem unitCirclePolynomial_zero_iff (z : ℂ) :
    complexMixedPolynomialEvaluation unitCircleZeroPolynomial z = 0 ↔ Complex.normSq z = 1 := by
  rw [complexMixedPolynomialEvaluation_unitCircle, sub_eq_zero, Complex.star_def,
    Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj]

/-! ### Direct spectral identities for the block data -/

theorem zeroBlock_normality {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} (M : ZeroBlockSpectralModel D) :
    M.operator ∘ₗ M.adjointOperator = M.adjointOperator ∘ₗ M.operator := M.normal

theorem zeroBlock_projector_orthogonal {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    {D : HolomorphicZeroCellData f U n} (M : ZeroBlockSpectralModel D)
    (i j : Fin D.K) (hij : i ≠ j) : M.projector i ∘ₗ M.projector j = 0 :=
  M.projector_orthogonal i j hij

end PreuvesZerosClassesTensorielles
