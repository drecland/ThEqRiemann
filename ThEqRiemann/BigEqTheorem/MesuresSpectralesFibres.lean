import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace MesuresSpectralesFibres

open BigEqTheoremDef MeasureTheory
open scoped BigOperators

theorem dirac_is_pure_point (a : ℂ) : IsPurePointMeasure (Measure.dirac a) := by
  refine ⟨{a}, Set.countable_singleton a, ?_⟩
  simp

theorem pure_point_measure_decomposition (μ : Measure ℂ)
    (_ : IsPurePointMeasure μ) :
    MeasureDecomposition μ μ 0 0 := by
  simp [MeasureDecomposition]

theorem absolutely_continuous_refl (μ : Measure ℂ) :
    IsAbsolutelyContinuousMeasure μ μ := by
  intro s hs
  exact hs

theorem absolutely_continuous_zero (ν : Measure ℂ) :
    IsAbsolutelyContinuousMeasure (0 : Measure ℂ) ν := by
  intro s hs
  simp

noncomputable def finiteAtomicMoment (K : ℕ) (lam weight : Fin K → ℂ)
    (k : ℕ) : ℂ :=
  ∑ r : Fin K, weight r * lam r ^ k

theorem finiteAtomicMoment_eq (K : ℕ) (lam weight : Fin K → ℂ) (k : ℕ) :
    finiteAtomicMoment K lam weight k =
      ∑ r : Fin K, weight r * lam r ^ k := rfl


noncomputable def mkDirectIntegralFiberData {I : Type*} [MeasurableSpace I]
    (μ : Measure I) (r : ℕ) (lam weight : Fin r → I → ℂ)
    (hdistinct : ∀ᵐ x ∂μ, Function.Injective (fun j : Fin r => lam j x))
    (hweight : ∀ᵐ x ∂μ, ∀ j, weight j x ≠ 0)
    (hmeasurable : Prop) (happrox : Prop)
    (hlabels : Prop) : DirectIntegralFiberData I r where
  measure := μ
  fiberOperator := fun x => Matrix.diagonal (fun j => lam j x)
  moment := fun k x => ∑ j : Fin r, weight j x * lam j x ^ k
  node := lam
  weight := weight
  moments_eq := Filter.Eventually.of_forall (fun _ _ => rfl)
  nodes_distinct := hdistinct
  weights_nonzero := hweight
  multiplicationAction := True
  measurability := hmeasurable
  approximationErrorAndConvergence := happrox
  continuousGlobalEigenvalueLabels := hlabels

def crossingBranches (x : ℝ) : Fin 2 → ℂ :=
  fun j => if j.val = 0 then (x : ℂ) else -(x : ℂ)

theorem crossingBranches_equal_at_zero :
    crossingBranches 0 0 = crossingBranches 0 1 := by
  simp [crossingBranches]

theorem crossingBranches_not_injective_at_zero :
    ¬ Function.Injective (crossingBranches 0) := by
  intro hinj
  have h := hinj (crossingBranches_equal_at_zero)
  have : (0 : Fin 2) = 1 := h
  exact Fin.zero_ne_one this

theorem mkSpectralTerminologyData : SpectralTerminologyData where
  purePointNotPole := by
    refine ⟨Measure.dirac 0, fun _ => 0, 0, ?_, ?_⟩
    · exact dirac_is_pure_point 0
    · exact ⟨fun _ => 0, analyticAt_const, by intro z hz; simp⟩
  absolutelyContinuousNotExactUnitary := fun μ ν h => h
  singularContinuousNotEssential := fun μ ν h => h
  isolatedFiniteMultiplicityRequiresSeparateDefinition := fun P => P.projectorNonzero
  projectiveMeasureRequiresNormalOperator := fun S h => h

end MesuresSpectralesFibres
