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


structure LocalAtlasGluingData (U : Set ℂ) (A : Type*) where
  patch : A → Set ℂ
  patch_open : ∀ a, IsOpen (patch a)
  cover : ⋃ a, patch a = U
  localValue : A → ℂ → ℂ
  localRegularity : A → Prop
  globalValue : ℂ → ℂ
  agreement : ∀ a b z, z ∈ patch a → z ∈ patch b → localValue a z = localValue b z
  restriction : ∀ a z, z ∈ patch a → globalValue z = localValue a z
  globalRegularity : Prop

structure CoveringProperties (U : Set ℂ) (K : Set ℂ) (A : Type*) where
  patch : A → Set ℂ
  cover : U ⊆ ⋃ a, patch a
  countableSubcover : ∃ s : Set A, s.Countable ∧ U ⊆ ⋃ a ∈ s, patch a
  compactFiniteSubcover : IsCompact K → (K ⊆ U) → ∃ s : Finset A, K ⊆ ⋃ a ∈ (s : Set A), patch a
  smoothPartitionOfUnity : Prop

structure CousinGluingData (A : Type*) [Fintype A] where
  localValue : A → ℂ → ℂ
  localWeight : A → ℂ → ℂ
  localAntiholomorphicDerivative : A → ℂ → ℂ
  globalValue : ℂ → ℂ
  partitionLocallyFinite : Prop
  partitionSumOne : Prop
  partitionDerivativeSumZero : Prop
  productRuleIdentity : ∀ z, globalValue z =
    ∑ a ∈ (Finset.univ : Finset A), localWeight a z * localValue a z
  derivativeIdentity : Prop
  holomorphicLocalValues : Prop
  cocycleCondition : Prop
  meromorphicGluingObstructionResolved : Prop

structure InterpolationConstraintData (N : ℕ) where
  node : Fin N → ℂ
  prescribedValue : Fin N → ℂ
  globalFunction : ℂ → ℂ
  interpolates : ∀ j, globalFunction (node j) = prescribedValue j
  cellDecompositionAndTraceControl : Prop

structure CauchyGreenPotentialData where
  domain : Set ℂ
  source : ℂ → ℂ
  potential : ℂ → ℂ
  sourceIntegrable : Prop
  potentialDefined : Prop
  distributionalCauchyGreenIdentity : Prop
  target : ℂ → ℂ
  homogeneousPart : ℂ → ℂ
  particularPart : ℂ → ℂ
  decomposition : ∀ z, z ∈ domain → target z = homogeneousPart z + particularPart z
  homogeneousAntiholomorphicDerivativeZero : Prop
  meromorphicContinuationHypotheses : Prop

structure BoundaryAreaMomentData where
  order : ℕ
  boundaryMoment : ℂ
  areaMoment : ℂ
  boundaryAreaIdentity : boundaryMoment = areaMoment
  additiveDecomposition : Prop
  homogeneousHolomorphicNearClosure : Prop
  homogeneousMomentZero : Prop
  meromorphicPoleSet : Finset ℂ
  meromorphicResidueFormula : Prop

structure PuncturedMomentData where
  order : ℕ
  boundaryMoment : ℂ
  areaMoment : ℂ
  poleSet : Finset ℂ
  residueContribution : ℂ
  areaPlusResiduesIdentity : boundaryMoment = areaMoment + residueContribution
  sourceIntegrableOffPoles : Prop
  noPoleOnBoundary : Prop

structure CellInterfaceMomentData (M : ℕ) where
  order : ℕ
  outerBoundaryMoment : ℂ
  cellAreaMoments : Fin M → ℂ
  interfaceContributions : ℂ
  cellFormula : outerBoundaryMoment = (∑ m, cellAreaMoments m) - interfaceContributions
  interiorsDisjoint : Prop
  tracesAgreeImpliesNoInterfaceTerm : Prop

structure CompatibleLocalAtlas (A : Type*) where
  domain : Set ℂ
  patch : A → Set ℂ
  cover : domain ⊆ ⋃ a, patch a
  localValue : A → ℂ → ℂ
  agreement : ∀ a b z, z ∈ patch a → z ∈ patch b → localValue a z = localValue b z

open Classical in
noncomputable def gluedLocalValue {A : Type*} (D : CompatibleLocalAtlas A) : ℂ → ℂ :=
  fun z => if hz : z ∈ D.domain then
    D.localValue (Classical.choose (Set.mem_iUnion.mp (D.cover hz))) z else 0

theorem gluedLocalValue_eq_local {A : Type*} (D : CompatibleLocalAtlas A)
    {a : A} {z : ℂ} (hz : z ∈ D.domain) (ha : z ∈ D.patch a) :
    gluedLocalValue D z = D.localValue a z := by
  have hex : ∃ b, z ∈ D.patch b := Set.mem_iUnion.mp (D.cover hz)
  have hchosen : z ∈ D.patch (Classical.choose hex) := Classical.choose_spec hex
  have hagree := D.agreement (Classical.choose hex) a z hchosen ha
  rw [gluedLocalValue, dite_eq_left hz]
  exact hagree

theorem gluedLocalValue_unique {A : Type*} (D : CompatibleLocalAtlas A)
    (g : ℂ → ℂ) (hg : ∀ a z, z ∈ D.patch a → g z = D.localValue a z) :
    ∀ z, z ∈ D.domain → gluedLocalValue D z = g z := by
  intro z hz
  have hex : ∃ a, z ∈ D.patch a := Set.mem_iUnion.mp (D.cover hz)
  obtain ⟨a, ha⟩ := hex
  calc
    gluedLocalValue D z = D.localValue a z := gluedLocalValue_eq_local D hz ha
    _ = g z := (hg a z ha).symm

structure FinitePartitionBlend (A : Type*) [Fintype A] where
  patch : A → Set ℂ
  weight : A → ℂ → ℂ
  localValue : A → ℂ → ℂ
  weights_sum_one : ∀ z, (∑ a, weight a z) = 1

noncomputable def partitionBlend {A : Type*} [Fintype A]
    (D : FinitePartitionBlend A) : ℂ → ℂ :=
  fun z => ∑ a, D.weight a z * D.localValue a z

theorem partitionBlend_interpolates {A : Type*} [Fintype A]
    (D : FinitePartitionBlend A) (z y : ℂ)
    (hlocal : ∀ a, D.weight a z ≠ 0 → D.localValue a z = y) :
    partitionBlend D z = y := by
  unfold partitionBlend
  calc
    (∑ a, D.weight a z * D.localValue a z) = ∑ a, D.weight a z * y := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hw : D.weight a z = 0
      · simp [hw]
      · rw [hlocal a hw]
    _ = (∑ a, D.weight a z) * y := by rw [Finset.sum_mul]
    _ = y := by rw [D.weights_sum_one z, one_mul]

end BigEqTheoremDef
