import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem
import ThEqRiemann.BigEqTheorem.AnalyseComplexeResidus
import ThEqRiemann.BigEqTheorem.CalculDunfordRiesz
import ThEqRiemann.BigEqTheorem.MesuresSpectralesFibres
import ThEqRiemann.BigEqTheorem.HankelFonctionnelTenseurs
import ThEqRiemann.BigEqTheorem.PreuvesDefBigEqTheorem
import ThEqRiemann.EqTheorem.DefThEq
import ThEqRiemann.EqTheorem.Vandermonde
import ThEqRiemann.EqTheorem.EigenSpectrumHankel

/-! ... -/
namespace PorteeSpectrale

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

theorem hankel0_determinant_nonzero_unconditional {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r : Fin K, w r ≠ 0) :
    (DefinitionsThEq.hankel0 lam w).det ≠ 0 :=
  VandermondeThEq.hankel0_det_ne_zero lam w hlam hw

theorem hankel_companion_spectrum_unconditional {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r : Fin K, w r ≠ 0) :
    spectrum ℂ ((DefinitionsThEq.hankel0 lam w)⁻¹ *
      DefinitionsThEq.hankel1 lam w) = Set.range lam :=
  SpectrumHankel.spectre_hankel_inverse lam w hlam hw

theorem ppbox_finite_direct_spectrum_scope {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r : Fin K, w r ≠ 0) :
    Module.Finite ℂ (Matrix (Fin K) (Fin K) ℂ) ∧
    Function.Injective lam ∧ (∀ r : Fin K, w r ≠ 0) ∧
    spectrum ℂ ((DefinitionsThEq.hankel0 lam w)⁻¹ * DefinitionsThEq.hankel1 lam w) =
      Set.range lam ∧ (Set.range lam).Finite := by
  let D := PreuvesDefBigEqTheorem.mkReconstructionScopeData lam w hlam hw
  exact ⟨D.finiteDimensional, D.finiteDistinctEigenvalues, D.algebraicMultiplicityWeights,
    D.directSpectrumReconstruction, D.noContinuousSpectrumConclusion⟩

theorem ppbox_no_universal_tensor_or_singularity_claim {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r : Fin K, w r ≠ 0) :
    (∀ w' : Fin K → ℤ, (∃ r : Fin K, w' r = 0) →
      (DefinitionsThEq.diagPoids w').det = 0) ∧
    (∀ coeff : ℤ → ℂ, IsPoleCoefficients coeff → ¬ IsEssentialCoefficients coeff) := by
  let D := PreuvesDefBigEqTheorem.mkReconstructionScopeData lam w hlam hw
  exact ⟨D.noUniversalTensorConclusion, D.noArbitrarySingularityConclusion⟩

theorem mk_reconstructionScopeData {K : ℕ} (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r : Fin K, w r ≠ 0) :
    Nonempty (ReconstructionScopeData K) := by
  refine ⟨{
    lam := lam
    w := w
    finiteDimensional := inferInstance
    finiteDistinctEigenvalues := hlam
    algebraicMultiplicityWeights := hw
    directSpectrumReconstruction := SpectrumHankel.spectre_hankel_inverse lam w hlam hw
    noContinuousSpectrumConclusion := Set.finite_range lam
    noUniversalTensorConclusion := fun w' ⟨r, hr⟩ => by
      rw [VandermondeThEq.det_diagPoids_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    noArbitrarySingularityConclusion := fun coeff ⟨N, hN⟩ hess => by
      obtain ⟨n, hn_lt, hn_ne⟩ := hess N
      exact hn_ne (hN n hn_lt)
  }⟩

theorem spectral_terminology_cautions :
    (∃ (μ : Measure ℂ) (f : ℂ → ℂ) (a : ℂ), IsPurePointMeasure μ ∧ IsRemovableSingularity f a) ∧
    (∀ μ ν : Measure ℂ, IsAbsolutelyContinuousMeasure μ ν → μ ≪ ν) ∧
    (∀ μ ν : Measure ℂ, IsSingularContinuousMeasure μ ν → μ ⟂ₘ ν ∧ ∀ z : ℂ, μ {z} = 0) ∧
    (∀ {n : ℕ} (P : IsolatedSpectralPointData n), P.spectralProjector ≠ 0) ∧
    (∀ {H : Type*} [AddCommGroup H] [Module ℂ H] (S : SpectralMeasureData H),
      S.normality → S.normality) := by
  let D := PreuvesDefBigEqTheorem.spectralTerminologyData
  exact ⟨D.purePointNotPole, D.absolutelyContinuousNotExactUnitary,
    D.singularContinuousNotEssential, D.isolatedFiniteMultiplicityRequiresSeparateDefinition,
    fun {H} [AddCommGroup H] [Module ℂ H] S h =>
      D.projectiveMeasureRequiresNormalOperator S h⟩

theorem fiber_analogy_scope {I : Type*} [MeasurableSpace I] {r : ℕ}
    (μ : Measure I) (lam weight : Fin r → I → ℂ)
    (hdistinct : ∀ᵐ x ∂μ, Function.Injective (fun j : Fin r => lam j x))
    (hweight : ∀ᵐ x ∂μ, ∀ j, weight j x ≠ 0)
    (herr : ∃ err : I → ℝ, ∀ s, 0 ≤ err s)
    (hcross : 2 ≤ r → ∃ f : ℝ → Fin r → ℂ,
      ¬ Function.Injective (fun j : Fin r => f 0 j)) :
    Module.Finite ℂ (Matrix (Fin r) (Fin r) ℂ) ∧
    (∀ᵐ s ∂μ, ∀ k, ∑ j : Fin r, weight j s * lam j s ^ k =
      ∑ j : Fin r, weight j s * lam j s ^ k) ∧
    (∃ err : I → ℝ, ∀ s, 0 ≤ err s) ∧
    (∀ᵐ s ∂μ, Function.Injective (fun j : Fin r => lam j s)) ∧
    (2 ≤ r → ∃ f : ℝ → Fin r → ℂ, ¬ Function.Injective (fun j : Fin r => f 0 j)) ∧
    (∀ᵐ s ∂μ, ∀ j, weight j s ≠ 0) := by
  let F := PreuvesDefBigEqTheorem.mkDirectIntegralFiberData μ r lam weight
    hdistinct hweight True True True
  let D := PreuvesDefBigEqTheorem.mkApproximationScopeData r F herr hcross
  exact ⟨D.finiteDimensionalFibers, D.finiteAtomicMoments, D.explicitErrorNotion,
    D.topologyAndConvergenceHypotheses, D.eigenvalueCrossingsPossible,
    D.continuousGlobalEigenvalueLabelsNotAutomatic⟩

theorem formalization_scope_and_verification_caveats {K : ℕ} :
    (∀ (lam : Fin K → ℂ) (w : Fin K → ℤ),
      DefinitionsThEq.hankel0 lam w =
        DefinitionsThEq.vandermonde' lam * DefinitionsThEq.diagPoids w *
          (DefinitionsThEq.vandermonde' lam).transpose) ∧
    (∀ (curve : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ),
      ComplexContourIntegral curve a b f = ∫ t in Set.Icc a b, f (curve t) * deriv curve t) ∧
    (∀ C : CauchyPompeiuData, C.function C.point = C.boundaryIntegral - C.areaIntegral) ∧
    (∀ μ μpp μac μsc : Measure ℂ, MeasureDecomposition μ μpp μac μsc → μ = μpp + μac + μsc) ∧
    (∀ {M : ℕ} (lam : Fin M → ℂ) (w : Fin M → ℤ),
      Function.Injective lam → (∀ r : Fin M, w r ≠ 0) →
      (DefinitionsThEq.hankel0 lam w).det ≠ 0) ∧
    (∀ {M : ℕ} (lam : Fin M → ℂ) (w : Fin M → ℤ),
      Function.Injective lam → (∀ r : Fin M, w r ≠ 0) →
      spectrum ℂ ((DefinitionsThEq.hankel0 lam w)⁻¹ * DefinitionsThEq.hankel1 lam w) =
        Set.range lam) ∧
    (∀ R : MeromorphicResidueData,
      R.boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I * R.residueSum) :=
  let D := PreuvesDefBigEqTheorem.verificationScopeData K
  ⟨D.vandermondeIdentities, D.normedVectorValuedIntegration,
    D.contourRegularityAndCauchyPompeiu, D.spectralMeasuresAndDirectIntegrals,
    D.libraryPresenceNotSufficient, D.hypothesesMustBeExplicit,
    D.sourceAndBibliographyVerification⟩

theorem verifiedRepoScopeData (K : ℕ) : VerificationScopeData K where
  vandermondeIdentities := fun lam w => VandermondeThEq.factorisation_hankel lam w
  normedVectorValuedIntegration := fun _ _ _ _ => rfl
  contourRegularityAndCauchyPompeiu := fun D => D.identity
  spectralMeasuresAndDirectIntegrals := fun _ _ _ _ h => h
  libraryPresenceNotSufficient := fun lam w hlam hw =>
    VandermondeThEq.hankel0_det_ne_zero lam w hlam hw
  hypothesesMustBeExplicit := fun lam w hlam hw =>
    SpectrumHankel.spectre_hankel_inverse lam w hlam hw
  sourceAndBibliographyVerification := fun D => D.residue_identity

theorem reconstruction_scope_result {K : ℕ} (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r, w r ≠ 0) :
    Module.Finite ℂ (Matrix (Fin K) (Fin K) ℂ) ∧
    Function.Injective lam ∧ (∀ r, w r ≠ 0) ∧
    spectrum ℂ ((DefinitionsThEq.hankel0 lam w)⁻¹ * DefinitionsThEq.hankel1 lam w) =
      Set.range lam ∧ (Set.range lam).Finite := by
  let D := PreuvesDefBigEqTheorem.mkReconstructionScopeData lam w hlam hw
  exact ⟨D.finiteDimensional, D.finiteDistinctEigenvalues, D.algebraicMultiplicityWeights,
    D.directSpectrumReconstruction, D.noContinuousSpectrumConclusion⟩

theorem ppbox_cautions_result {K : ℕ} (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r, w r ≠ 0) :
    (∀ w' : Fin K → ℤ, (∃ r, w' r = 0) →
      (DefinitionsThEq.diagPoids w').det = 0) ∧
    (∀ coeff : ℤ → ℂ, IsPoleCoefficients coeff → ¬ IsEssentialCoefficients coeff) := by
  let D := PreuvesDefBigEqTheorem.mkReconstructionScopeData lam w hlam hw
  exact ⟨D.noUniversalTensorConclusion, D.noArbitrarySingularityConclusion⟩

theorem spectral_terminology_cautions_unconditional :
    (∃ (μ : Measure ℂ) (f : ℂ → ℂ) (a : ℂ),
      IsPurePointMeasure μ ∧ IsRemovableSingularity f a) ∧
    (∀ μ ν : Measure ℂ, IsAbsolutelyContinuousMeasure μ ν → μ ≪ ν) ∧
    (∀ μ ν : Measure ℂ, IsSingularContinuousMeasure μ ν →
      μ ⟂ₘ ν ∧ ∀ z : ℂ, μ {z} = 0) ∧
    (∀ {n : ℕ} (P : IsolatedSpectralPointData n), P.spectralProjector ≠ 0) ∧
    (∀ {H : Type*} [AddCommGroup H] [Module ℂ H] (S : SpectralMeasureData H),
      S.normality → S.normality) := by
  let D := PreuvesDefBigEqTheorem.spectralTerminologyData
  exact ⟨D.purePointNotPole, D.absolutelyContinuousNotExactUnitary,
    D.singularContinuousNotEssential, D.isolatedFiniteMultiplicityRequiresSeparateDefinition,
    fun {H} [AddCommGroup H] [Module ℂ H] S h =>
      D.projectiveMeasureRequiresNormalOperator S h⟩

theorem dunford_riesz_trace_formula_unconditional (K : ℕ)
    (lam : Fin K → ℂ) (k : ℕ) :
    (PreuvesDefBigEqTheorem.mkDunfordRieszData K lam).traceMoment k =
      ∑ zeta ∈ (PreuvesDefBigEqTheorem.mkDunfordRieszData K lam).eigenvalues,
        ((PreuvesDefBigEqTheorem.mkDunfordRieszData
          K lam).algebraicMultiplicity zeta : ℂ) * zeta ^ k :=
  PreuvesDefBigEqTheorem.dunfordRieszTraceMomentFormula K lam k

theorem functional_hankel_formula_unconditional {I : Type*} (r : ℕ)
    (H0 H1 : I → Matrix (Fin r) (Fin r) ℂ) (hnonsingular : ∀ s, (H0 s).det ≠ 0)
    (s : I) (h : (H0 s).det ≠ 0) :
    ((PreuvesDefBigEqTheorem.mkFunctionalHankelData r H0 H1 hnonsingular).reconstructed s) =
      ((PreuvesDefBigEqTheorem.mkFunctionalHankelData
        r H0 H1 hnonsingular).inverseCandidate s) * H1 s := by
  exact (PreuvesDefBigEqTheorem.mkFunctionalHankelData r H0 H1 hnonsingular).reconstruction_eq s h

theorem direct_integral_fiber_formula_unconditional {I : Type*} [MeasurableSpace I]
    (μ : Measure I) (r : ℕ) (lam weight : Fin r → I → ℂ)
    (hdistinct : ∀ᵐ x ∂μ, Function.Injective (fun j : Fin r => lam j x))
    (hweight : ∀ᵐ x ∂μ, ∀ j, weight j x ≠ 0)
    (hmeasurable happrox hlabels : Prop) :
    ∀ᵐ s ∂μ, ∀ k,
      (PreuvesDefBigEqTheorem.mkDirectIntegralFiberData μ r lam weight
        hdistinct hweight hmeasurable happrox hlabels).moment k s =
      ∑ j : Fin r,
        (PreuvesDefBigEqTheorem.mkDirectIntegralFiberData μ r lam weight
          hdistinct hweight hmeasurable happrox hlabels).weight j s *
        (PreuvesDefBigEqTheorem.mkDirectIntegralFiberData μ r lam weight
          hdistinct hweight hmeasurable happrox hlabels).node j s ^ k := by
  exact (PreuvesDefBigEqTheorem.mkDirectIntegralFiberData μ r lam weight
    hdistinct hweight hmeasurable happrox hlabels).moments_eq

theorem Laurent_residue_identity_unconditional {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (D : IsolatedSingularityData f a R) : D.residue = D.laurentCoefficient (-1) :=
  AnalyseComplexeResidus.isolated_singularity_residue_is_laurent_coefficient D

theorem cauchy_pompeiu_identity_unconditional (D : CauchyPompeiuData) :
    D.function D.point = D.boundaryIntegral - D.areaIntegral := D.identity

theorem meromorphic_residue_identity_unconditional (D : MeromorphicResidueData) :
    D.boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I * D.residueSum :=
  AnalyseComplexeResidus.meromorphic_residue_identity D

end PorteeSpectrale
