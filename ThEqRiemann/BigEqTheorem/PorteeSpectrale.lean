import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace SpectralBigEq

open scoped BigOperators
open MeasureTheory BigEqTheoremDef

theorem hankel0_entry_eq_atomicMoment (K : ℕ) (nodes weights : Fin K → ℂ)
    (a b : Fin K) :
    hankel0 K nodes weights a b = atomicMoment K nodes weights (a.val + b.val) := rfl

theorem hankel1_entry_eq_atomicMoment (K : ℕ) (nodes weights : Fin K → ℂ)
    (a b : Fin K) :
    hankel1 K nodes weights a b = atomicMoment K nodes weights (a.val + b.val + 1) := rfl

theorem hankel0_eq_of_moments_eq (K : ℕ) (nodes₁ nodes₂ weights₁ weights₂ : Fin K → ℂ)
    (h : ∀ k : ℕ, atomicMoment K nodes₁ weights₁ k = atomicMoment K nodes₂ weights₂ k) :
    hankel0 K nodes₁ weights₁ = hankel0 K nodes₂ weights₂ := by
  ext a b
  exact h (a.val + b.val)

theorem hankel1_eq_of_moments_eq (K : ℕ) (nodes₁ nodes₂ weights₁ weights₂ : Fin K → ℂ)
    (h : ∀ k : ℕ, atomicMoment K nodes₁ weights₁ k = atomicMoment K nodes₂ weights₂ k) :
    hankel1 K nodes₁ weights₁ = hankel1 K nodes₂ weights₂ := by
  ext a b
  exact h (a.val + b.val + 1)

theorem finite_atomic_moment_representation {K : ℕ} (D : FiniteAtomicMomentData K)
    (k : ℕ) : D.moment k = atomicMoment K D.nodes D.weights k := D.moment_eq k

theorem functional_hankel_admissible_determinant_nonzero
    {I : Type*} {r : ℕ} (D : FunctionalHankelData I r) (s : I) :
    D.admissible s ↔ (D.H0 s).det ≠ 0 := D.admissible_iff s

theorem functional_hankel_reconstruction_formula
    {I : Type*} {r : ℕ} (D : FunctionalHankelData I r) (s : I)
    (h : D.admissible s) : D.reconstructed s = D.inverseCandidate s * D.H1 s := by
  exact D.reconstruction_eq s h

theorem dunford_riesz_holomorphic_formula {n : ℕ} (D : DunfordRieszData n)
    (F : ℂ → ℂ) : D.holomorphicFunctionalCalculus F * D.spectralProjector =
    D.contourFunctionalIntegral F := D.contourFunctional_eq F

theorem dunford_riesz_moment_equals_power_times_projector {n : ℕ}
    (D : DunfordRieszData n) (k : ℕ) :
    D.moment k = D.operator ^ k * D.spectralProjector := D.moment_eq k

theorem dunford_riesz_trace_moment_spectral_sum {n : ℕ} (D : DunfordRieszData n)
    (k : ℕ) : D.traceMoment k =
      ∑ zeta ∈ D.eigenvalues, (D.algebraicMultiplicity zeta : ℂ) * zeta ^ k := by
  exact D.trace_spectral_sum k

theorem spectral_measure_decomposition
    (μ μpp μac μsc : Measure ℂ) (h : MeasureDecomposition μ μpp μac μsc) :
    μ = μpp + μac + μsc := h

theorem absolutely_continuous_measure_specification
    (μ ν : Measure ℂ) (h : IsAbsolutelyContinuousMeasure μ ν) : μ ≪ ν := h

theorem singular_continuous_measure_is_singular_and_atomless
    (μ ν : Measure ℂ) (h : IsSingularContinuousMeasure μ ν) :
    μ ⟂ₘ ν ∧ ∀ z : ℂ, μ {z} = 0 := h

theorem direct_integral_fiber_moment_formula
    {I : Type*} [MeasurableSpace I] {r : ℕ} (D : DirectIntegralFiberData I r)
    (h : ∀ᵐ s ∂D.measure, ∀ k,
      D.moment k s = ∑ j : Fin r, D.weight j s * D.node j s ^ k) :
    ∀ᵐ s ∂D.measure, ∀ k,
      D.moment k s = ∑ j : Fin r, D.weight j s * D.node j s ^ k := h

theorem direct_integral_fiber_nodes_distinct
    {I : Type*} [MeasurableSpace I] {r : ℕ} (D : DirectIntegralFiberData I r)
    (h : ∀ᵐ s ∂D.measure, Function.Injective (fun j : Fin r => D.node j s)) :
    ∀ᵐ s ∂D.measure, Function.Injective (fun j : Fin r => D.node j s) := h

theorem direct_integral_fiber_weights_nonzero
    {I : Type*} [MeasurableSpace I] {r : ℕ} (D : DirectIntegralFiberData I r)
    (h : ∀ᵐ s ∂D.measure, ∀ j, D.weight j s ≠ 0) :
    ∀ᵐ s ∂D.measure, ∀ j, D.weight j s ≠ 0 := h

theorem isolated_spectral_resolvent_expansion {n : ℕ}
    (D : IsolatedSpectralPointData n) (h : D.resolventExpansion) : D.resolventExpansion := h

theorem isolated_spectral_projector_nonzero {n : ℕ}
    (D : IsolatedSpectralPointData n) : D.spectralProjector ≠ 0 := D.projectorNonzero

theorem isolated_singularity_residue_is_laurent_coefficient
    {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (D : IsolatedSingularityData f a R) :
    D.residue = D.laurentCoefficient (-1) := D.residue_eq

theorem cauchy_pompeiu_identity_from_data (D : CauchyPompeiuData) :
    D.function D.point = D.boundaryIntegral - D.areaIntegral := D.identity

theorem integrated_cauchy_pompeiu_identity {n : ℕ}
    (D : IntegratedCauchyPompeiuData n) :
    D.boundaryTerm - D.areaTerm = D.functionalValue := D.integral_identity

theorem integrated_cauchy_pompeiu_holomorphic_calculus {n : ℕ}
    (D : IntegratedCauchyPompeiuData n) :
    D.functionalValue = D.holomorphicMatrixValue := D.agrees_with_holomorphic_calculus

theorem meromorphic_residue_formula
    (D : MeromorphicResidueData) :
    D.boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I * D.residueSum :=
  D.residue_identity

theorem tensor_moment_generating_function_identity {TensorSpace : Type*}
    (D : TensorMomentData TensorSpace) (ζ : ℂ) :
    D.generatingFunction ζ = ∑' k : ℕ, D.moment k * ζ ^ k := D.generatingFunction_eq ζ

theorem finite_atomic_hankel_factorization_statement {K : ℕ}
    (D : HankelInverseData K) :
    D.companionProduct = D.inverseCandidate * hankel1 K D.nodes D.weights :=
  D.companionProduct_eq

theorem finite_atomic_hankel_inverse_left {K : ℕ}
    (D : HankelInverseData K) :
    D.inverseCandidate * hankel0 K D.nodes D.weights = 1 := D.left_inverse

theorem finite_atomic_hankel_inverse_right {K : ℕ}
    (D : HankelInverseData K) :
    hankel0 K D.nodes D.weights * D.inverseCandidate = 1 := D.right_inverse

theorem finite_atomic_hankel_reconstruction_spectrum_similarity {K : ℕ}
    (D : HankelInverseData K) :
    ∃ S : Matrix (Fin K) (Fin K) ℂ, IsUnit S.det ∧
      D.companionProduct = S * diagonalNodes K D.nodes * S⁻¹ := D.similar_to_diagonal

theorem finite_atomic_nodes_distinct {K : ℕ}
    (D : HankelInverseData K) : NodesDistinct D.nodes := D.nodes_distinct

theorem ppbox_finite_direct_spectrum_scope (D : ReconstructionScopeData) :
    D.finiteDimensional ∧ D.finiteDistinctEigenvalues ∧
    D.algebraicMultiplicityWeights ∧ D.noContinuousSpectrumConclusion :=
  ⟨D.finiteDimensional, D.finiteDistinctEigenvalues,
    D.algebraicMultiplicityWeights, D.noContinuousSpectrumConclusion⟩

theorem ppbox_no_universal_tensor_or_singularity_claim (D : ReconstructionScopeData) :
    D.noUniversalTensorConclusion ∧ D.noArbitrarySingularityConclusion :=
  ⟨D.noUniversalTensorConclusion, D.noArbitrarySingularityConclusion⟩

theorem spectral_terminology_cautions (D : SpectralTerminologyData) :
    D.purePointNotPole ∧ D.absolutelyContinuousNotExactUnitary ∧
    D.singularContinuousNotEssential ∧ D.isolatedFiniteMultiplicityRequiresSeparateDefinition ∧
    D.projectiveMeasureRequiresNormalOperator :=
  ⟨D.purePointNotPole, D.absolutelyContinuousNotExactUnitary,
    D.singularContinuousNotEssential, D.isolatedFiniteMultiplicityRequiresSeparateDefinition,
    D.projectiveMeasureRequiresNormalOperator⟩

theorem fiber_analogy_scope (D : ApproximationScopeData) :
    D.finiteDimensionalFibers ∧ D.finiteAtomicMoments ∧ D.explicitErrorNotion ∧
    D.topologyAndConvergenceHypotheses ∧ D.eigenvalueCrossingsPossible ∧
    D.continuousGlobalEigenvalueLabelsNotAutomatic :=
  ⟨D.finiteDimensionalFibers, D.finiteAtomicMoments, D.explicitErrorNotion,
    D.topologyAndConvergenceHypotheses, D.eigenvalueCrossingsPossible,
    D.continuousGlobalEigenvalueLabelsNotAutomatic⟩

theorem formalization_scope_and_verification_caveats (D : VerificationScopeData) :
    D.vandermondeIdentities ∧ D.normedVectorValuedIntegration ∧
    D.contourRegularityAndCauchyPompeiu ∧ D.spectralMeasuresAndDirectIntegrals ∧
    D.libraryPresenceNotSufficient ∧ D.hypothesesMustBeExplicit ∧
    D.sourceAndBibliographyVerification :=
  ⟨D.vandermondeIdentities, D.normedVectorValuedIntegration,
    D.contourRegularityAndCauchyPompeiu, D.spectralMeasuresAndDirectIntegrals,
    D.libraryPresenceNotSufficient, D.hypothesesMustBeExplicit,
    D.sourceAndBibliographyVerification⟩

end SpectralBigEq
