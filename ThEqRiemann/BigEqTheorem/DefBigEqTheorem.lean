import Mathlib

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

structure ReconstructionScopeData where
  finiteDimensional : Prop
  finiteDistinctEigenvalues : Prop
  algebraicMultiplicityWeights : Prop
  noContinuousSpectrumConclusion : Prop
  noUniversalTensorConclusion : Prop
  noArbitrarySingularityConclusion : Prop

structure SpectralTerminologyData where
  purePointNotPole : Prop
  absolutelyContinuousNotExactUnitary : Prop
  singularContinuousNotEssential : Prop
  isolatedFiniteMultiplicityRequiresSeparateDefinition : Prop
  projectiveMeasureRequiresNormalOperator : Prop

structure ApproximationScopeData where
  finiteDimensionalFibers : Prop
  finiteAtomicMoments : Prop
  explicitErrorNotion : Prop
  topologyAndConvergenceHypotheses : Prop
  eigenvalueCrossingsPossible : Prop
  continuousGlobalEigenvalueLabelsNotAutomatic : Prop

structure VerificationScopeData where
  vandermondeIdentities : Prop
  normedVectorValuedIntegration : Prop
  contourRegularityAndCauchyPompeiu : Prop
  spectralMeasuresAndDirectIntegrals : Prop
  libraryPresenceNotSufficient : Prop
  hypothesesMustBeExplicit : Prop
  sourceAndBibliographyVerification : Prop

end BigEqTheoremDef
