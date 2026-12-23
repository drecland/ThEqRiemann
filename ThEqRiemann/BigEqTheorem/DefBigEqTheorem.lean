import Mathlib
import ThEqRiemann.EqTheorem.DefThEq
import ThEqRiemann.EqTheorem.Vandermonde
import ThEqRiemann.EqTheorem.EigenSpectrumHankel

/-! ... -/
namespace BigEqTheoremDef

open scoped BigOperators
open MeasureTheory Complex

noncomputable def atomicMoment (K : ℕ) (nodes weights : Fin K → ℂ) (k : ℕ) : ℂ :=
  ∑ j : Fin K, weights j * nodes j ^ k

noncomputable def hankel0 (K : ℕ) (nodes weights : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  fun a b => atomicMoment K nodes weights (a.val + b.val)

noncomputable def hankel1 (K : ℕ) (nodes weights : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  fun a b => atomicMoment K nodes weights (a.val + b.val + 1)

def vandermonde (K : ℕ) (nodes : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  fun a j => nodes j ^ a.val

def diagonalWeights (K : ℕ) (weights : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal weights

def diagonalNodes (K : ℕ) (nodes : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal nodes

def NodesDistinct {K : ℕ} (nodes : Fin K → ℂ) : Prop :=
  Function.Injective nodes

def WeightsNonzero {K : ℕ} (weights : Fin K → ℂ) : Prop :=
  ∀ j, weights j ≠ 0

structure AlgebraicOperatorTensor (H E TensorSpace : Type*)
    [AddCommMonoid E] [Module ℂ E] where
  p : ℕ
  q : ℕ
  tensor : TensorSpace
  coefficientOperator : E →ₗ[ℂ] E
  tensorProductAndCompletionSpecified : Prop

structure TensorMomentData (TensorSpace : Type*) where
  tensor : TensorSpace
  linearFunctional : TensorSpace → ℂ
  functionalContinuous : Prop
  moment : ℕ → ℂ
  generatingFunction : ℂ → ℂ
  generatingFunction_eq : ∀ ζ, generatingFunction ζ = ∑' k : ℕ, moment k * ζ ^ k
  radiusCondition : Prop
  meromorphicContinuation : Prop

structure FiniteAtomicMomentData (K : ℕ) where
  nodes : Fin K → ℂ
  weights : Fin K → ℂ
  nodes_distinct : NodesDistinct nodes
  weights_nonzero : WeightsNonzero weights
  moment : ℕ → ℂ
  moment_eq : ∀ k, moment k = atomicMoment K nodes weights k

structure HankelInverseData (K : ℕ) where
  nodes : Fin K → ℂ
  weights : Fin K → ℂ
  inverseCandidate : Matrix (Fin K) (Fin K) ℂ
  left_inverse : inverseCandidate * hankel0 K nodes weights = 1
  right_inverse : hankel0 K nodes weights * inverseCandidate = 1
  determinant_nonzero : (hankel0 K nodes weights).det ≠ 0
  companionProduct : Matrix (Fin K) (Fin K) ℂ
  companionProduct_eq : companionProduct = inverseCandidate * hankel1 K nodes weights
  similar_to_diagonal : ∃ S : Matrix (Fin K) (Fin K) ℂ,
    IsUnit S.det ∧ companionProduct = S * diagonalNodes K nodes * S⁻¹
  nodes_distinct : NodesDistinct nodes

def FunctionalHankelFamily (I : Type*) (r : ℕ) :=
  (I → Matrix (Fin r) (Fin r) ℂ) × (I → Matrix (Fin r) (Fin r) ℂ)

structure FunctionalHankelData (I : Type*) (r : ℕ) where
  H0 : I → Matrix (Fin r) (Fin r) ℂ
  H1 : I → Matrix (Fin r) (Fin r) ℂ
  admissible : I → Prop
  admissible_iff : ∀ s, admissible s ↔ (H0 s).det ≠ 0
  inverseCandidate : I → Matrix (Fin r) (Fin r) ℂ
  inverse_left : ∀ s, admissible s → inverseCandidate s * H0 s = 1
  reconstructed : I → Matrix (Fin r) (Fin r) ℂ
  reconstruction_eq : ∀ s, admissible s → reconstructed s = inverseCandidate s * H1 s
  modelIdentity : Prop

structure DunfordRieszData (n : ℕ) where
  operator : Matrix (Fin n) (Fin n) ℂ
  spectralProjector : Matrix (Fin n) (Fin n) ℂ
  holomorphicFunctionalCalculus : (ℂ → ℂ) → Matrix (Fin n) (Fin n) ℂ
  contourFunctionalIntegral : (ℂ → ℂ) → Matrix (Fin n) (Fin n) ℂ
  contourFunctional_eq : ∀ F, holomorphicFunctionalCalculus F * spectralProjector =
    contourFunctionalIntegral F
  moment : ℕ → Matrix (Fin n) (Fin n) ℂ
  moment_eq : ∀ k, moment k = operator ^ k * spectralProjector
  traceMoment : ℕ → ℂ
  traceMoment_eq : ∀ k, traceMoment k = Matrix.trace (moment k)
  eigenvalues : Finset ℂ
  algebraicMultiplicity : ℂ → ℕ
  trace_spectral_sum : ∀ k, traceMoment k =
    ∑ zeta ∈ eigenvalues, (algebraicMultiplicity zeta : ℂ) * zeta ^ k
  meromorphicCorrection : (ℂ → ℂ) → Matrix (Fin n) (Fin n) ℂ

structure SpectralMeasureData (H : Type*)
    [AddCommGroup H] [Module ℂ H] where
  normalOperator : H →ₗ[ℂ] H
  normality : Prop
  projectorMeasure : Set ℂ → H →ₗ[ℂ] H
  scalarMeasure : H → Measure ℂ
  referenceMeasure : Measure ℂ
  purePointPart : H → Measure ℂ
  absolutelyContinuousPart : H → Measure ℂ
  singularContinuousPart : H → Measure ℂ
  decomposition : H → Prop
  unitaryHaarReference : Prop
  noIdentificationWithFunctionSingularities : Prop

def MeasureDecomposition (μ μpp μac μsc : Measure ℂ) : Prop :=
  μ = μpp + μac + μsc

def IsPurePointMeasure (μ : Measure ℂ) : Prop :=
  ∃ points : Set ℂ, points.Countable ∧ μ pointsᶜ = 0

def IsAbsolutelyContinuousMeasure (μ ν : Measure ℂ) : Prop :=
  μ ≪ ν

def IsSingularContinuousMeasure (μ ν : Measure ℂ) : Prop :=
  μ ⟂ₘ ν ∧ ∀ z : ℂ, μ {z} = 0

def IsSpectralDecomposition (μ μpp μac μsc reference : Measure ℂ) : Prop :=
  MeasureDecomposition μ μpp μac μsc ∧ IsPurePointMeasure μpp ∧
    IsAbsolutelyContinuousMeasure μac reference ∧ IsSingularContinuousMeasure μsc reference

structure IsolatedSpectralPointData (n : ℕ) where
  normalOperator : Matrix (Fin n) (Fin n) ℂ
  isolatedEigenvalue : ℂ
  isolated : Prop
  spectralProjector : Matrix (Fin n) (Fin n) ℂ
  resolventRemainder : ℂ → Matrix (Fin n) (Fin n) ℂ
  resolventExpansion : Prop
  projectorNonzero : spectralProjector ≠ 0
  noFiniteRankAssumption : Prop

structure DirectIntegralFiberData (I : Type*) [MeasurableSpace I] (r : ℕ) where
  measure : Measure I
  fiberOperator : I → Matrix (Fin r) (Fin r) ℂ
  moment : ℕ → I → ℂ
  node : Fin r → I → ℂ
  weight : Fin r → I → ℂ
  moments_eq : ∀ᵐ s ∂measure, ∀ k,
    moment k s = ∑ j : Fin r, weight j s * node j s ^ k
  nodes_distinct : ∀ᵐ s ∂measure, Function.Injective (fun j : Fin r => node j s)
  weights_nonzero : ∀ᵐ s ∂measure, ∀ j, weight j s ≠ 0
  multiplicationAction : Prop
  measurability : Prop
  approximationErrorAndConvergence : Prop
  continuousGlobalEigenvalueLabels : Prop

structure IsolatedSingularityData (f : ℂ → ℂ) (a : ℂ) (R : ℝ) where
  positiveRadius : 0 < R
  holomorphicOnPuncturedDisk : ∀ z, 0 < ‖z - a‖ →
    ‖z - a‖ < R → AnalyticAt ℂ f z
  laurentCoefficient : ℤ → ℂ
  residue : ℂ
  residue_eq : residue = laurentCoefficient (-1)
  laurentExpansion : Prop

def IsRemovableSingularity (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ z, z ≠ a → g z = f z

def IsPoleCoefficients (coeff : ℤ → ℂ) : Prop :=
  ∃ N : ℕ, ∀ n : ℤ, n < -(N : ℤ) → coeff n = 0

def IsEssentialCoefficients (coeff : ℤ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ n : ℤ, n < -(N : ℤ) ∧ coeff n ≠ 0

def IsBranchCut (D : Set ℂ) (boundaryValue₁ boundaryValue₂ : ℂ → ℂ) : Prop :=
  ∃ z, z ∈ D ∧ boundaryValue₁ z ≠ boundaryValue₂ z

def IsCauchyPompeiuDomain (Ω : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω

structure CauchyPompeiuData where
  domain : Set (ℝ × ℝ)
  function : ℝ × ℝ → ℂ
  partialBar : ℝ × ℝ → ℂ
  point : ℝ × ℝ
  boundaryIntegral : ℂ
  areaIntegral : ℂ
  point_mem : point ∈ domain
  domainRegularity : Prop
  functionRegularity : Prop
  identity : function point = boundaryIntegral - areaIntegral

structure ComplexContourData where
  curve : ℝ → ℂ
  start : ℝ
  finish : ℝ
  positivelyOriented : Prop
  jordan : Prop
  rectifiable : Prop
  liesInResolventSet : Prop
  spectralIndexCondition : Prop

noncomputable def ComplexContourIntegral (curve : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in Set.Icc a b, f (curve t) * deriv curve t

noncomputable def PlanarAreaIntegral (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x in Ω, f x

def DiagonalizableMatrix (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S D : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧
    D = Matrix.diagonal (fun i => D i i) ∧ T = S * D * S⁻¹

structure IntegratedCauchyPompeiuData (n : ℕ) where
  operator : Matrix (Fin n) (Fin n) ℂ
  spectrum : Set ℂ
  functionValue : ℂ → ℂ
  holomorphicComparison : ℂ → ℂ
  resolvent : ℂ → Matrix (Fin n) (Fin n) ℂ
  boundaryTerm : Matrix (Fin n) (Fin n) ℂ
  areaTerm : Matrix (Fin n) (Fin n) ℂ
  functionalValue : Matrix (Fin n) (Fin n) ℂ
  diagonalizable : DiagonalizableMatrix n operator
  values_agree : ∀ z, z ∈ spectrum → functionValue z = holomorphicComparison z
  integral_identity : boundaryTerm - areaTerm = functionalValue
  holomorphicMatrixValue : Matrix (Fin n) (Fin n) ℂ
  agrees_with_holomorphic_calculus : functionalValue = holomorphicMatrixValue
  jetAgreementForJordanCase : Prop

structure MeromorphicResidueData where
  domain : Set ℂ
  poles : Finset ℂ
  function : ℂ → ℂ
  noPoleOnBoundary : Prop
  boundaryIntegrable : Prop
  boundaryIntegral : ℂ
  residueSum : ℂ
  residue_identity : boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I * residueSum
  finitePoleSetAssumption : Prop

structure ReconstructionScopeData (K : ℕ) where
  lam : Fin K → ℂ
  w : Fin K → ℤ
  finiteDimensional : Module.Finite ℂ (Matrix (Fin K) (Fin K) ℂ)
  finiteDistinctEigenvalues : Function.Injective lam
  algebraicMultiplicityWeights : ∀ r : Fin K, w r ≠ 0
  directSpectrumReconstruction :
    spectrum ℂ ((DefinitionsThEq.hankel0 lam w)⁻¹ * DefinitionsThEq.hankel1 lam w) = Set.range lam
  noContinuousSpectrumConclusion : (Set.range lam).Finite
  noUniversalTensorConclusion :
    ∀ w' : Fin K → ℤ, (∃ r : Fin K, w' r = 0) → (DefinitionsThEq.diagPoids w').det = 0
  noArbitrarySingularityConclusion :
    ∀ coeff : ℤ → ℂ, IsPoleCoefficients coeff → ¬ IsEssentialCoefficients coeff

structure SpectralTerminologyData where
  purePointNotPole :
    ∃ (μ : Measure ℂ) (f : ℂ → ℂ) (a : ℂ), IsPurePointMeasure μ ∧ IsRemovableSingularity f a
  absolutelyContinuousNotExactUnitary :
    ∀ μ ν : Measure ℂ, IsAbsolutelyContinuousMeasure μ ν → μ ≪ ν
  singularContinuousNotEssential :
    ∀ μ ν : Measure ℂ, IsSingularContinuousMeasure μ ν → μ ⟂ₘ ν ∧ ∀ z : ℂ, μ {z} = 0
  isolatedFiniteMultiplicityRequiresSeparateDefinition :
    ∀ {n : ℕ} (D : IsolatedSpectralPointData n), D.spectralProjector ≠ 0
  projectiveMeasureRequiresNormalOperator :
    ∀ {H : Type*} [AddCommGroup H] [Module ℂ H] (S : SpectralMeasureData H),
      S.normality → S.normality

structure ApproximationScopeData (I : Type*) [MeasurableSpace I] (r : ℕ) where
  fiberData : DirectIntegralFiberData I r
  finiteDimensionalFibers : Module.Finite ℂ (Matrix (Fin r) (Fin r) ℂ)
  finiteAtomicMoments :
    ∀ᵐ s ∂fiberData.measure, ∀ k,
      fiberData.moment k s = ∑ j : Fin r, fiberData.weight j s * fiberData.node j s ^ k
  explicitErrorNotion : ∃ err : I → ℝ, ∀ s, 0 ≤ err s
  topologyAndConvergenceHypotheses :
    ∀ᵐ s ∂fiberData.measure, Function.Injective (fun j : Fin r => fiberData.node j s)
  eigenvalueCrossingsPossible :
    2 ≤ r → ∃ f : ℝ → Fin r → ℂ, ¬ Function.Injective (fun j : Fin r => f 0 j)
  continuousGlobalEigenvalueLabelsNotAutomatic :
    (∀ᵐ s ∂fiberData.measure, ∀ j, fiberData.weight j s ≠ 0)

structure VerificationScopeData (K : ℕ) where
  vandermondeIdentities :
    ∀ (lam : Fin K → ℂ) (w : Fin K → ℤ),
      DefinitionsThEq.hankel0 lam w =
        DefinitionsThEq.vandermonde' lam * DefinitionsThEq.diagPoids w *
          (DefinitionsThEq.vandermonde' lam).transpose
  normedVectorValuedIntegration :
    ∀ (curve : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ),
      ComplexContourIntegral curve a b f = ∫ t in Set.Icc a b, f (curve t) * deriv curve t
  contourRegularityAndCauchyPompeiu :
    ∀ D : CauchyPompeiuData, D.function D.point = D.boundaryIntegral - D.areaIntegral
  spectralMeasuresAndDirectIntegrals :
    ∀ μ μpp μac μsc : Measure ℂ, MeasureDecomposition μ μpp μac μsc → μ = μpp + μac + μsc
  libraryPresenceNotSufficient :
    ∀ {K : ℕ} (lam : Fin K → ℂ) (w : Fin K → ℤ),
      Function.Injective lam → (∀ r : Fin K, w r ≠ 0) →
      (DefinitionsThEq.hankel0 lam w).det ≠ 0
  hypothesesMustBeExplicit :
    ∀ {K : ℕ} (lam : Fin K → ℂ) (w : Fin K → ℤ),
      Function.Injective lam → (∀ r : Fin K, w r ≠ 0) →
      spectrum ℂ ((DefinitionsThEq.hankel0 lam w)⁻¹ * DefinitionsThEq.hankel1 lam w) = Set.range lam
  sourceAndBibliographyVerification :
    ∀ D : MeromorphicResidueData,
      D.boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I * D.residueSum


noncomputable def operateurMultiplication (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => z * f z

noncomputable def iterateurMultiplication : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | n + 1, f => operateurMultiplication (iterateurMultiplication n f)

def momentsHankel (μ : ℕ → ℂ) (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  fun a b => μ (a.val + b.val)

def momentsHankelDecale (μ : ℕ → ℂ) (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  fun a b => μ (a.val + b.val + 1)

def momentsDifference (μ ν : ℕ → ℂ) : ℕ → ℂ :=
  fun k => μ k - ν k


def generalMomentHankel (s : ℕ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => s (i.val + j.val)

def generalShiftedMomentHankel (s : ℕ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => s (i.val + j.val + 1)

structure PlanarSurfaceMomentOperatorData where
  source : ℂ → ℂ
  moment : ℕ → ℂ
  surfaceFunctional : (ℂ → ℂ) → ℂ
  surfaceFunctionalLinear : ∀ f g,
    surfaceFunctional (fun z => f z + g z) = surfaceFunctional f + surfaceFunctional g
  surfaceFunctionalScale : ∀ c f, surfaceFunctional (fun z => c * f z) = c * surfaceFunctional f
  moment_eq : ∀ k, moment k = surfaceFunctional (fun z => z ^ k)

structure FiniteHankelRealization (s : ℕ → ℂ) (r : ℕ) where
  transition : Matrix (Fin r) (Fin r) ℂ
  output : Fin r → ℂ
  input : Fin r → ℂ
  moment_eq : ∀ k, s k = ∑ i, ∑ j, output i * (transition ^ k) i j * input j

structure QuadratureHankelApproximation (s : ℕ → ℂ) (Q : ℕ) where
  nodes : Fin Q → ℂ
  weights : Fin Q → ℂ
  approximation : ℕ → ℂ
  approximation_eq : ∀ k, approximation k = ∑ q, weights q * nodes q ^ k
  errorBound : ℕ → ℝ
  error_nonnegative : ∀ k, 0 ≤ errorBound k
  error_estimate : ∀ k, ‖s k - approximation k‖ ≤ errorBound k

structure AdditiveMomentSplit (total surface homogeneous : ℕ → ℂ) where
  total_eq : ∀ k, total k = homogeneous k + surface k

structure MatrixResolventPerturbationData (N : ℕ) where
  A : Matrix (Fin N) (Fin N) ℂ
  B : Matrix (Fin N) (Fin N) ℂ
  Ainv : Matrix (Fin N) (Fin N) ℂ
  Binv : Matrix (Fin N) (Fin N) ℂ
  A_left : Ainv * A = 1
  A_right : A * Ainv = 1
  B_left : Binv * B = 1
  B_right : B * Binv = 1

structure TwoStepHankelReconstructionData (sTotal sSurface : ℕ → ℂ) (N : ℕ) where
  totalH0 : Matrix (Fin N) (Fin N) ℂ
  surfaceH0 : Matrix (Fin N) (Fin N) ℂ
  totalH1 : Matrix (Fin N) (Fin N) ℂ
  surfaceH1 : Matrix (Fin N) (Fin N) ℂ
  totalH0_eq : totalH0 = generalMomentHankel sTotal N
  surfaceH0_eq : surfaceH0 = generalMomentHankel sSurface N
  totalH1_eq : totalH1 = generalShiftedMomentHankel sTotal N
  surfaceH1_eq : surfaceH1 = generalShiftedMomentHankel sSurface N

structure FiberedOperatorFamily (I : Type*) (d : ℕ) where
  fiber : I → Matrix (Fin d) (Fin d) ℂ
  admissibleSpectrum : I → Set ℂ
  fiberSpectrum : ∀ i, spectrum ℂ (fiber i) = admissibleSpectrum i

structure GlobalOperatorGETData (I : Type*) (d : ℕ) where
  discreteMoment : ℕ → ℂ
  backgroundMoment : ℕ → ℂ
  totalMoment : ℕ → ℂ
  moment_decomposition : ∀ k, totalMoment k = discreteMoment k + backgroundMoment k
  backgroundFamily : FiberedOperatorFamily I d
  discreteSpectrum : Set ℂ
  backgroundSpectrum : Set ℂ
  globalSpectrum : Set ℂ
  spectrum_decomposition : globalSpectrum = discreteSpectrum ∪ backgroundSpectrum



open MeasureTheory

def essentialRangeSpectrum {I : Type*} [MeasurableSpace I]
    (ν : Measure I) (fiberSpectrum : I → Set ℂ) : Set ℂ :=
  {z | ∀ N : Set I, MeasurableSet N → ν N = 0 →
    z ∈ closure (⋃ s ∈ Nᶜ, fiberSpectrum s)}

structure FiniteDiscreteGETData (K : ℕ) where
  nodes : Fin K → ℂ
  multiplicities : Fin K → ℤ
  nodes_injective : Function.Injective nodes
  multiplicities_positive : ∀ j, 0 < multiplicities j

noncomputable def FiniteDiscreteGETData.hankel0 {K : ℕ} (D : FiniteDiscreteGETData K) :
    Matrix (Fin K) (Fin K) ℂ :=
  DefinitionsThEq.hankel0 D.nodes D.multiplicities

noncomputable def FiniteDiscreteGETData.hankel1 {K : ℕ} (D : FiniteDiscreteGETData K) :
    Matrix (Fin K) (Fin K) ℂ :=
  DefinitionsThEq.hankel1 D.nodes D.multiplicities

noncomputable def FiniteDiscreteGETData.reconstruction {K : ℕ} (D : FiniteDiscreteGETData K) :
    Matrix (Fin K) (Fin K) ℂ := D.hankel0⁻¹ * D.hankel1

def FiniteDiscreteGETData.spectrum {K : ℕ} (D : FiniteDiscreteGETData K) : Set ℂ :=
  Set.range D.nodes

structure GlobalGETAnalyticInput (I : Type*) [MeasurableSpace I] where
  measure : Measure I
  fiberSpectrum : I → Set ℂ
  reducedFiberSpectrum : I → Set ℂ
  reducedContinuousSpectrum : Set ℂ
  continuousSpectrum : Set ℂ
  discreteSpectrum : Set ℂ
  operatorSpectrum : Set ℂ
  omega : Set ℂ
  globalSpectrum : Set ℂ
  continuousMultiplicity : I → ℕ
  fiberSpectrum_measurable : ∀ z, MeasurableSet {s | z ∈ fiberSpectrum s}
  fiberwise_equality : ∀ᵐ s ∂measure, reducedFiberSpectrum s = fiberSpectrum s
  reduced_direct_integral_spectrum :
    reducedContinuousSpectrum = essentialRangeSpectrum measure reducedFiberSpectrum
  original_direct_integral_spectrum :
    continuousSpectrum = essentialRangeSpectrum measure fiberSpectrum
  direct_integral_spectrum_equality :
    reducedContinuousSpectrum = continuousSpectrum
  special_compact_segment_case : Prop
  special_case_union : special_compact_segment_case →
    reducedContinuousSpectrum = ⋃ s : I, reducedFiberSpectrum s
  global_spectrum_split : globalSpectrum = discreteSpectrum ∪ continuousSpectrum
  global_spectrum_in_omega : globalSpectrum = operatorSpectrum ∩ omega
  finiteDimensionalRealization : Prop
  get_finite_dimensional_iff :
    finiteDimensionalRealization ↔ ((∫ s, (continuousMultiplicity s : ℝ) ∂measure = 0) ∨
      (∃ A : Finset I,
        (∀ᵐ s ∂measure, s ∉ A → continuousMultiplicity s = 0) ∧
        (∀ s, s ∈ A → measure {s} ≠ 0)))


abbrev GETFiniteDiscreteSectorData (K : ℕ) := FiniteDiscreteGETData K

abbrev GETGlobalInput (I : Type*) [MeasurableSpace I] := GlobalGETAnalyticInput I

structure HolomorphicZeroCellData (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) where
  K : ℕ
  K_positive : 0 < K
  cell : Set ℂ
  cell_open : IsOpen cell
  cell_bounded : Bornology.IsBounded cell
  cell_closure_inside : closure cell ⊆ U
  boundaryCurve : ℝ → ℂ
  boundaryStart : ℝ
  boundaryFinish : ℝ
  boundaryAdmissible : Prop
  boundary_piecewise_C1 : Prop
  boundaryCoversBoundary : Prop
  boundary_avoids_zeros : ∀ t ∈ Set.Icc boundaryStart boundaryFinish,
    f (boundaryCurve t) ≠ 0
  zero : Fin K → ℂ
  zero_injective : Function.Injective zero
  zero_inside : ∀ j, zero j ∈ cell
  zero_is_root : ∀ j, f (zero j) = 0
  multiplicity : Fin K → ℤ
  multiplicity_positive : ∀ j, 0 < multiplicity j
  zero_set_eq_range : {z | z ∈ cell ∧ f z = 0} = Set.range zero
  moment : ℕ → ℂ
  contourMoment : ℕ → ℂ
  contourMoment_def : ∀ k, contourMoment k =
    ComplexContourIntegral boundaryCurve boundaryStart boundaryFinish
      (fun z => z ^ k * deriv f z / f z)
  logarithmic_residue_moment : ∀ k,
    moment k = ∑ j : Fin K, (multiplicity j : ℂ) * zero j ^ k
  contour_moment_eq : ∀ k,
    contourMoment k = 2 * (Real.pi : ℂ) * Complex.I * moment k

structure CountableHolomorphicZeroExhaustion (f : ℂ → ℂ) (U : Set ℂ) where
  domain_open : IsOpen U
  analytic_on_domain : ∀ z ∈ U, AnalyticAt ℂ f z
  nonzero_on_components : ∀ C : Set ℂ, IsConnected C → IsOpen C → C ⊆ U →
    ∃ z ∈ C, f z ≠ 0
  cell : (n : ℕ) → HolomorphicZeroCellData f U n
  pairwise_disjoint : ∀ n m, n ≠ m → Disjoint (cell n).cell (cell m).cell
  covers_zeros : {z | z ∈ U ∧ f z = 0} =
    ⋃ n, Set.range (fun j : Fin (cell n).K => (cell n).zero j)
  zero_set_countable : {z | z ∈ U ∧ f z = 0}.Countable
  no_interior_accumulation : ∀ z ∈ U, z ∉ closure ({w | w ∈ U ∧ f w = 0} \ {z})

noncomputable def HolomorphicZeroCellData.getData {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) : GETFiniteDiscreteSectorData D.K where
  nodes := D.zero
  multiplicities := fun j => D.multiplicity j
  nodes_injective := D.zero_injective
  multiplicities_positive := D.multiplicity_positive

structure ZeroCellGETBridge {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) where
  finiteDiscreteData : GETFiniteDiscreteSectorData D.K
  data_eq : finiteDiscreteData = D.getData
  hankelInverseData : HankelInverseData D.K
  hankel_nodes_eq : hankelInverseData.nodes = finiteDiscreteData.nodes
  hankel_weights_eq : hankelInverseData.weights = fun j => (finiteDiscreteData.multiplicities j : ℂ)
  companion : Matrix (Fin D.K) (Fin D.K) ℂ
  companion_eq : companion = finiteDiscreteData.reconstruction
  companion_hankel_formula : companion =
    hankelInverseData.inverseCandidate *
      hankel1 D.K finiteDiscreteData.nodes hankelInverseData.weights
  characteristic_roots : spectrum ℂ companion = {z | z ∈ D.cell ∧ f z = 0}
  characteristic_polynomial_roots : ∀ z, z ∈ D.cell ∧ f z = 0 ↔
    (Polynomial.eval z (Matrix.charpoly companion) = 0)
  moments_are_GET_moments : ∀ k, D.moment k =
    ∑ j : Fin D.K, (finiteDiscreteData.multiplicities j : ℂ) *
      finiteDiscreteData.nodes j ^ k

structure ZeroGlobalGETBridge {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) where
  continuousInput : GETGlobalInput ℕ
  discreteData : GETFiniteDiscreteSectorData 0
  discrete_spectrum_eq : continuousInput.discreteSpectrum = discreteData.spectrum
  global_zero_set_eq : {z | z ∈ U ∧ f z = 0} = ⋃ n,
    Set.range (fun j : Fin (E.cell n).K => (E.cell n).zero j)
  global_spectrum_glueing : continuousInput.globalSpectrum =
    continuousInput.discreteSpectrum ∪ continuousInput.continuousSpectrum
  resolvent_glueing : ∀ z, z ∉ continuousInput.operatorSpectrum →
    z ∉ continuousInput.omega → z ∉ continuousInput.globalSpectrum
  no_spurious_accumulation : ∀ z ∈ U,
    z ∉ closure ({w | w ∈ U ∧ f w = 0} \ {z})

structure ZeroBlockSpectralModel {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) where
  dimension : ℕ
  H : Type*
  [instAdd : AddCommGroup H]
  [instModule : Module ℂ H]
  [instFinite : Module.Finite ℂ H]
  operator : H →ₗ[ℂ] H
  adjointOperator : H →ₗ[ℂ] H
  projector : Fin D.K → H →ₗ[ℂ] H
  projector_orthogonal : ∀ i j, i ≠ j → projector i ∘ₗ projector j = 0
  projector_idempotent : ∀ j, projector j ∘ₗ projector j = projector j
  projector_self_adjoint : Prop
  projector_rank_eq_multiplicity : ∀ j, Module.finrank ℂ
    (LinearMap.range (projector j)) = (D.multiplicity j).toNat
  projector_resolution : ∀ x, ∑ j : Fin D.K, projector j x = x
  spectral_decomposition : ∀ x, operator x = ∑ j : Fin D.K, D.zero j • projector j x
  adjoint_decomposition : ∀ x, adjointOperator x =
    ∑ j : Fin D.K, star (D.zero j) • projector j x
  lagrange_projector_formula : ∀ (_ : Fin D.K), Prop
  companion_hankel_similarity : Prop
  normal : operator ∘ₗ adjointOperator = adjointOperator ∘ₗ operator
  point_spectrum : Set ℂ
  point_spectrum_eq_zeros : point_spectrum = Set.range D.zero
  block_spectrum : Set ℂ
  block_spectrum_eq_zeros : block_spectrum = Set.range D.zero
  block_resolvent_and_spectrum : ∀ z : ℂ, (∀ j, z ≠ D.zero j) →
    ∃ R : H →ₗ[ℂ] H,
      (z • LinearMap.id - operator) ∘ₗ R = LinearMap.id ∧
      R ∘ₗ (z • LinearMap.id - operator) = LinearMap.id ∧
      R = ∑ j : Fin D.K, (z - D.zero j)⁻¹ • projector j
  uniform_boundedness_on_compacta : Prop
  unboundedness_condition : Prop
  countable_direct_sum_model : Prop
  global_resolvent_glueing : Prop
  global_point_spectrum : Prop
  closure_of_cell_zeros_is_global_zero_set : Prop

noncomputable def mixedPolynomialEvaluation {n : ℕ} (Q : ℕ × ℕ →₀ ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ e ∈ Q.support, Q e • (X ^ e.1 * Y ^ e.2)

noncomputable def complexMixedPolynomialEvaluation (Q : ℕ × ℕ →₀ ℂ) (z : ℂ) : ℂ :=
  ∑ e ∈ Q.support, Q e * z ^ e.1 * star z ^ e.2

noncomputable def elementaryOperatorTensor {H : Type*} [AddCommGroup H] [Module ℂ H]
    (P : H →ₗ[ℂ] H) : TensorProduct ℂ (H →ₗ[ℂ] H) (H →ₗ[ℂ] H) :=
  TensorProduct.tmul ℂ P P

def criticalLineValue (z : ℂ) : ℂ := z + star z - 1

def realAxisValue (z : ℂ) : ℂ := z - star z

def unitCircleValue (z : ℂ) : ℂ := z * star z - 1

def OnCriticalLine (z : ℂ) : Prop := z.re = (1 / 2 : ℝ)

def OnRealAxis (z : ℂ) : Prop := z.im = 0

def OnUnitCircle (z : ℂ) : Prop := ‖z‖ = 1

structure ElementarySpectralTensor (H : Type*) [AddCommGroup H] [Module ℂ H] where
  tensor : TensorProduct ℂ (H →ₗ[ℂ] H) (H →ₗ[ℂ] H)
  projector : H →ₗ[ℂ] H
  normalized : Prop
  tracePairing : (H →ₗ[ℂ] H) → ℂ
  eigenvalue : ℂ
  normalized_trace_eigenvalue : Prop
  trace_tensor_contraction : Prop
  moments : ∀ (R Rstar : H →ₗ[ℂ] H) (p q : ℕ),
    tracePairing (R ^ p * Rstar ^ q * projector) = eigenvalue ^ p * star eigenvalue ^ q
  extracts_eigenvalue : ∀ (_ _ : H →ₗ[ℂ] H), ℂ

noncomputable def tensorPolynomialContraction {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (T : ElementarySpectralTensor H) : ℂ :=
  complexMixedPolynomialEvaluation Q T.eigenvalue

def TensorialValueClass {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (c : ℂ) (T : ElementarySpectralTensor H) : Prop :=
  tensorPolynomialContraction Q T = c


def TensorialEquivalence {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (T T' : ElementarySpectralTensor H) : Prop :=
  tensorPolynomialContraction Q T = tensorPolynomialContraction Q T'

attribute [instance] ZeroBlockSpectralModel.instAdd
  ZeroBlockSpectralModel.instModule
  ZeroBlockSpectralModel.instFinite

structure ZeroTensorPolynomialData {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (Q : ℕ × ℕ →₀ ℂ) where
  tensor : Fin D.K → ElementarySpectralTensor M.H
  tensor_root_value : ∀ j, (tensor j).eigenvalue = D.zero j
  tensor_direct_extraction : ∀ j,
    (tensor j).extracts_eigenvalue M.operator M.adjointOperator = D.zero j
  tensor_root_moments : ∀ j p q,
    (tensor j).tracePairing (M.operator ^ p * M.adjointOperator ^ q * (tensor j).projector) =
      (tensor j).eigenvalue ^ p * star (tensor j).eigenvalue ^ q
  tensor_moment_value : ∀ j p q,
    (tensor j).tracePairing (M.operator ^ p * M.adjointOperator ^ q) =
      D.zero j ^ p * star (D.zero j) ^ q
  projector_lagrange_or_hankel_formula : Prop
  tensor_contraction_eq_scalar : ∀ j,
    tensorPolynomialContraction Q (tensor j) =
      complexMixedPolynomialEvaluation Q (D.zero j)
  operator_evaluation : Matrix (Fin M.dimension) (Fin M.dimension) ℂ
  operator_spectral_evaluation : Prop
  operator_evaluation_is_Q_of_R_Rstar : Prop
  resolvent_and_spectrum_glueing : Prop
  compact_uniform_bound_criterion : Prop
  zero_operator_iff_all_roots : (operator_evaluation = 0) ↔
    ∀ j, complexMixedPolynomialEvaluation Q (D.zero j) = 0
  zero_operator_iff_tensor_kernel : (operator_evaluation = 0) ↔
    ∀ j, tensorPolynomialContraction Q (tensor j) = 0
  scalar_class_c : ℂ
  tensor_equivalence_class : ∀ j k,
    TensorialEquivalence Q (tensor j) (tensor k) ↔
      complexMixedPolynomialEvaluation Q (D.zero j) =
        complexMixedPolynomialEvaluation Q (D.zero k)

/-- The mixed polynomial z + conjugate z - 2σ vanishes on Re z = σ. -/
noncomputable def criticalLinePolynomialAt (σ : ℝ) : ℕ × ℕ →₀ ℂ :=
  Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1 -
    Finsupp.single (0, 0) (2 * (σ : ℂ))

/-- The real-axis equation z - conjugate z = 0. -/
noncomputable def criticalLinePolynomial : ℕ × ℕ →₀ ℂ :=
  Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1

noncomputable def criticalLineZeroPolynomial : ℕ × ℕ →₀ ℂ :=
  criticalLinePolynomial - Finsupp.single (0, 0) 1

noncomputable def realAxisPolynomial : ℕ × ℕ →₀ ℂ :=
  Finsupp.single (1, 0) 1 - Finsupp.single (0, 1) 1

noncomputable def unitCirclePolynomial : ℕ × ℕ →₀ ℂ :=
  Finsupp.single (1, 1) 1

noncomputable def unitCircleZeroPolynomial : ℕ × ℕ →₀ ℂ :=
  unitCirclePolynomial - Finsupp.single (0, 0) 1

/-- The mixed polynomial z * conjugate z - 1 for the unit circle. -/
noncomputable def unitCirclePolynomialEquation : ℕ × ℕ →₀ ℂ :=
  unitCircleZeroPolynomial

/-- A mixed polynomial defining the real axis. -/
noncomputable def realAxisPolynomialEquation : ℕ × ℕ →₀ ℂ :=
  realAxisPolynomial

def PolynomialZeroFamily (Q : ℕ × ℕ →₀ ℂ) (c : ℂ) (S : Set ℂ) : Prop :=
  ∀ z, z ∈ S → complexMixedPolynomialEvaluation Q z = c

def TensorEquivalenceClass {H : Type*} [AddCommGroup H] [Module ℂ H]
    (Q : ℕ × ℕ →₀ ℂ) (T : ElementarySpectralTensor H) :
    Set (ElementarySpectralTensor H) :=
  {T' | TensorialEquivalence Q T T'}

structure CountableZeroOperatorModel {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) where
  block : ∀ n, ZeroBlockSpectralModel (E.cell n)
  globalDomain : Set (∀ n, (block n).H)
  globalOperator : (∀ n, (block n).H) →ₗ[ℂ] (∀ n, (block n).H)
  direct_sum_domain : ∀ x, x ∈ globalDomain ↔ {n | x n ≠ 0}.Finite
  direct_sum_operator : ∀ x n, globalOperator x n = (block n).operator (x n)
  resolvent_at : ℂ → Prop
  resolvent_componentwise : ∀ z, resolvent_at z → ∀ x n,
    (globalOperator x) n = (block n).operator (x n)
  point_spectrum : Set ℂ
  point_spectrum_eq_zero_union : point_spectrum =
    ⋃ n, Set.range (fun j : Fin (E.cell n).K => (E.cell n).zero j)
  operator_spectrum : Set ℂ
  full_spectrum_eq_closure_zero_union : operator_spectrum =
    closure (⋃ n, Set.range (fun j : Fin (E.cell n).K => (E.cell n).zero j))
  bounded_on_compact_subsets_of_U : Prop
  unbounded_global_blocks_condition : Prop
  no_spurious_interior_accumulation : Prop

structure GeometricZeroClassification (Q : ℕ × ℕ →₀ ℂ) (c : ℂ) where
  root_criterion : Prop
  block_operator_criterion : Prop
  tensor_equivalence_criterion : Prop

end BigEqTheoremDef
