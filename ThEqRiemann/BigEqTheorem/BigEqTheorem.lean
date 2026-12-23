import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem
import ThEqRiemann.EqTheorem.Vandermonde
import ThEqRiemann.EqTheorem.EigenSpectrumHankel
import ThEqRiemann.BigEqTheorem.PreuvesDefBigEqTheorem
import ThEqRiemann.BigEqTheorem.ResolutionIntegreePompeiuDunford

/-! ... -/
namespace BigEqTheorem

open BigEqTheoremDef MeasureTheory
open scoped BigOperators

structure FiniteDiscreteConclusion (K : ℕ) (D : FiniteDiscreteGETData K) : Prop where
  determinant_formula : D.hankel0.det =
    (∏ j : Fin K, (D.multiplicities j : ℂ)) *
      (∏ a : Fin K, ∏ b ∈ Finset.Ioi a, (D.nodes b - D.nodes a)) ^ 2
  determinant_nonzero : D.hankel0.det ≠ 0
  hankel0_isUnit : IsUnit D.hankel0
  diagonalizable : DiagonalizableMatrix K D.reconstruction
  simple_spectrum : spectrum ℂ D.reconstruction = D.spectrum
  distinct_spectrum : D.spectrum.Finite ∧ Function.Injective D.nodes

theorem finite_discrete_sector {K : ℕ} (D : FiniteDiscreteGETData K) :
    FiniteDiscreteConclusion K D := by
  let w := D.multiplicities
  have hw : ∀ j : Fin K, w j ≠ 0 := fun j => ne_of_gt (D.multiplicities_positive j)
  have hdet : D.hankel0.det =
      (∏ j : Fin K, (D.multiplicities j : ℂ)) *
        (∏ a : Fin K, ∏ b ∈ Finset.Ioi a, (D.nodes b - D.nodes a)) ^ 2 := by
    change (DefinitionsThEq.hankel0 D.nodes w).det = _
    rw [VandermondeThEq.det_hankel0_eq_sq_mul,
      VandermondeThEq.det_vandermonde'_eq_prod,
      VandermondeThEq.det_diagPoids_eq_prod]
    ring
  have hnonzero : D.hankel0.det ≠ 0 := by
    change (DefinitionsThEq.hankel0 D.nodes w).det ≠ 0
    exact VandermondeThEq.hankel0_det_ne_zero D.nodes w D.nodes_injective hw
  have hunit : IsUnit D.hankel0 := by
    change IsUnit (DefinitionsThEq.hankel0 D.nodes w)
    exact VandermondeThEq.isUnit_hankel0 D.nodes w D.nodes_injective hw
  have hsim := PreuvesDefBigEqTheorem.hankel_companion_spectral_similarity
    D.nodes w D.nodes_injective hw
  have hdiag : DiagonalizableMatrix K D.reconstruction := by
    rcases hsim with ⟨S, hS, hSsim⟩
    refine ⟨S, Matrix.diagonal D.nodes, hS, ?_, ?_⟩
    · simp
    · exact hSsim
  have hspectrum : spectrum ℂ D.reconstruction = D.spectrum := by
    change spectrum ℂ ((DefinitionsThEq.hankel0 D.nodes w)⁻¹ *
      DefinitionsThEq.hankel1 D.nodes w) = Set.range D.nodes
    exact SpectrumHankel.spectre_hankel_inverse D.nodes w D.nodes_injective hw
  refine ⟨hdet, hnonzero, hunit, hdiag, hspectrum, ?_⟩
  exact ⟨Set.finite_range D.nodes, D.nodes_injective⟩

theorem zero_discrete_sector_convention (D : FiniteDiscreteGETData 0) :
    D.spectrum = ∅ := by
  simp [FiniteDiscreteGETData.spectrum]

structure GlobalGETConclusion {I : Type*} [MeasurableSpace I]
    (D : GlobalGETAnalyticInput I) : Prop where
  fiberwise_spectrum : ∀ᵐ s ∂D.measure,
    D.reducedFiberSpectrum s = D.fiberSpectrum s
  reduced_continuous_essential_range :
    D.reducedContinuousSpectrum = essentialRangeSpectrum D.measure D.reducedFiberSpectrum
  original_continuous_essential_range :
    D.continuousSpectrum = essentialRangeSpectrum D.measure D.fiberSpectrum
  reduced_equals_original_continuous_spectrum :
    D.reducedContinuousSpectrum = D.continuousSpectrum
  compact_segment_case : D.special_compact_segment_case →
    D.reducedContinuousSpectrum = ⋃ s : I, D.reducedFiberSpectrum s
  global_spectrum_union :
    D.globalSpectrum = D.discreteSpectrum ∪ D.reducedContinuousSpectrum
  global_spectrum_in_omega :
    D.globalSpectrum = D.operatorSpectrum ∩ D.omega
  finite_dimensional_criterion :
    D.finiteDimensionalRealization ↔ ((∫ s, (D.continuousMultiplicity s : ℝ) ∂D.measure = 0) ∨
      (∃ A : Finset I,
        (∀ᵐ s ∂D.measure, s ∉ A → D.continuousMultiplicity s = 0) ∧
        (∀ s, s ∈ A → D.measure {s} ≠ 0)))

theorem global_spectral_characterization {I : Type*} [MeasurableSpace I]
    (D : GlobalGETAnalyticInput I) : GlobalGETConclusion D := by
  refine ⟨D.fiberwise_equality, D.reduced_direct_integral_spectrum,
    D.original_direct_integral_spectrum, D.direct_integral_spectrum_equality,
    D.special_case_union, ?_, D.global_spectrum_in_omega, D.get_finite_dimensional_iff⟩
  rw [D.global_spectrum_split, ← D.direct_integral_spectrum_equality]

theorem Big_Equationnary_global_Theorem {K : ℕ}
    (Ddisc : FiniteDiscreteGETData K) {I : Type*} [MeasurableSpace I]
    (Dcont : GlobalGETAnalyticInput I)
    (hdiscrete : Dcont.discreteSpectrum = Ddisc.spectrum) :
    FiniteDiscreteConclusion K Ddisc ∧ GlobalGETConclusion Dcont := by
  exact ⟨finite_discrete_sector Ddisc, by
    let C := global_spectral_characterization Dcont
    cases C with
    | mk hf hr ho he hs hg ht hd =>
      refine ⟨hf, hr, ho, he, hs, ?_, ht, hd⟩
      rw [hg, hdiscrete]⟩

/-- A finite spectral-sum consequence of the Pompeiu-Dunford resolution theorem. -/
theorem finite_pompeiu_dunford_resolution {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (D : ResolutionIntegreePompeiuDunford.PompeiuDunfordResolution ι n) :
    D.integratedOperator = D.holomorphicOperator :=
  ResolutionIntegreePompeiuDunford.integrated_eq_holomorphic D

end BigEqTheorem
