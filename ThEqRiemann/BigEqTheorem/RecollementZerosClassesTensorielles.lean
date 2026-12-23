import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem
import ThEqRiemann.BigEqTheorem.PreuvesZerosClassesTensorielles
import ThEqRiemann.BigEqTheorem.BigEqTheorem
import ThEqRiemann.BigEqTheorem.HankelFonctionnelTenseurs
import ThEqRiemann.BigEqTheorem.PreuvesDefBigEqTheorem
import ThEqRiemann.BigEqTheorem.AnalyseComplexeResidus
import ThEqRiemann.BigEqTheorem.ResolutionIntegreePompeiuDunford

/-! ... -/
namespace RecollementZerosClassesTensorielles

open BigEqTheoremDef
open scoped BigOperators

theorem finite_sector_is_reconstructible {K : ℕ}
    (D : GETFiniteDiscreteSectorData K) :
    BigEqTheorem.FiniteDiscreteConclusion K D := by
  exact BigEqTheorem.finite_discrete_sector D

theorem global_sector_is_reconstructible {K : ℕ}
    (Ddisc : GETFiniteDiscreteSectorData K)
    {I : Type*} [MeasurableSpace I] (Dcont : GETGlobalInput I)
    (hdiscrete : Dcont.discreteSpectrum = Ddisc.spectrum) :
    BigEqTheorem.FiniteDiscreteConclusion K Ddisc ∧
      BigEqTheorem.GlobalGETConclusion Dcont := by
  exact BigEqTheorem.Big_Equationnary_global_Theorem Ddisc Dcont hdiscrete

theorem companion_roots_are_cell_zeros {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (B : ZeroCellGETBridge D) :
    spectrum ℂ B.companion = {z | z ∈ D.cell ∧ f z = 0} := by
  exact B.characteristic_roots

theorem cell_zero_iff_companion_charpoly_root {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (B : ZeroCellGETBridge D) (z : ℂ) :
    (z ∈ D.cell ∧ f z = 0) ↔
      Polynomial.eval z (Matrix.charpoly B.companion) = 0 := by
  exact B.characteristic_polynomial_roots z

theorem a_zero_is_recovered_by_its_tensor {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (Q : ℕ × ℕ →₀ ℂ) (T : ZeroTensorPolynomialData D M Q) (j : Fin D.K) :
    (T.tensor j).extracts_eigenvalue M.operator M.adjointOperator = D.zero j := by
  exact T.tensor_direct_extraction j

theorem tensor_mixed_moment_and_scalar_evaluation {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (Q : ℕ × ℕ →₀ ℂ) (T : ZeroTensorPolynomialData D M Q) (j : Fin D.K) :
    tensorPolynomialContraction Q (T.tensor j) =
      complexMixedPolynomialEvaluation Q (D.zero j) := by
  exact T.tensor_contraction_eq_scalar j

theorem block_equation_iff_all_zero_values {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (Q : ℕ × ℕ →₀ ℂ) (T : ZeroTensorPolynomialData D M Q) :
    T.operator_evaluation = 0 ↔
      ∀ j, complexMixedPolynomialEvaluation Q (D.zero j) = 0 := by
  exact T.zero_operator_iff_all_roots

theorem block_equation_iff_tensor_kernel {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (Q : ℕ × ℕ →₀ ℂ) (T : ZeroTensorPolynomialData D M Q) :
    T.operator_evaluation = 0 ↔
      ∀ j, tensorPolynomialContraction Q (T.tensor j) = 0 := by
  exact T.zero_operator_iff_tensor_kernel

theorem tensor_equivalence_is_scalar_equivalence {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (Q : ℕ × ℕ →₀ ℂ) (T : ZeroTensorPolynomialData D M Q)
    (j k : Fin D.K) :
    TensorialEquivalence Q (T.tensor j) (T.tensor k) ↔
      complexMixedPolynomialEvaluation Q (D.zero j) =
        complexMixedPolynomialEvaluation Q (D.zero k) := by
  exact T.tensor_equivalence_class j k

theorem global_zero_set_is_countable_union {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) :
    {z | z ∈ U ∧ f z = 0} =
      ⋃ n, Set.range (fun j : Fin (E.cell n).K => (E.cell n).zero j) := by
  exact E.covers_zeros

theorem no_zero_accumulation_inside_domain {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) (z : ℂ) (hz : z ∈ U) :
    z ∉ closure ({w | w ∈ U ∧ f w = 0} \ {z}) := by
  exact E.no_interior_accumulation z hz

theorem global_glueing_certificate {f : ℂ → ℂ} {U : Set ℂ}
    (E : CountableHolomorphicZeroExhaustion f U) (B : ZeroGlobalGETBridge E) :
    {z | z ∈ U ∧ f z = 0} = ⋃ n,
      Set.range (fun j : Fin (E.cell n).K => (E.cell n).zero j) := by
  exact B.global_zero_set_eq

theorem critical_line_condition {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (T : ZeroTensorPolynomialData D M criticalLineZeroPolynomial) :
    T.operator_evaluation = 0 ↔ ∀ j, (D.zero j).re = (1 / 2 : ℝ) := by
  rw [T.zero_operator_iff_all_roots]
  simp only [PreuvesZerosClassesTensorielles.criticalLinePolynomial_zero_iff]

theorem real_axis_condition {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (T : ZeroTensorPolynomialData D M realAxisPolynomial) :
    T.operator_evaluation = 0 ↔ ∀ j, (D.zero j).im = 0 := by
  rw [T.zero_operator_iff_all_roots]
  simp only [PreuvesZerosClassesTensorielles.realAxisPolynomial_zero_iff]

theorem unit_circle_condition {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (T : ZeroTensorPolynomialData D M unitCircleZeroPolynomial) :
    T.operator_evaluation = 0 ↔ ∀ j, Complex.normSq (D.zero j) = 1 := by
  rw [T.zero_operator_iff_all_roots]
  simp only [PreuvesZerosClassesTensorielles.unitCirclePolynomial_zero_iff]

theorem real_axis_tensor_kernel_iff {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (T : ZeroTensorPolynomialData D M realAxisPolynomial) :
    (∀ j, tensorPolynomialContraction realAxisPolynomial (T.tensor j) = 0) ↔
      ∀ j, (D.zero j).im = 0 := by
  simp only [T.tensor_contraction_eq_scalar,
    PreuvesZerosClassesTensorielles.realAxisPolynomial_zero_iff]

theorem critical_line_tensor_kernel_iff {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (T : ZeroTensorPolynomialData D M criticalLineZeroPolynomial) :
    (∀ j, tensorPolynomialContraction criticalLineZeroPolynomial (T.tensor j) = 0) ↔
      ∀ j, (D.zero j).re = (1 / 2 : ℝ) := by
  simp only [T.tensor_contraction_eq_scalar,
    PreuvesZerosClassesTensorielles.criticalLinePolynomial_zero_iff]

theorem unit_circle_tensor_kernel_iff {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (D : HolomorphicZeroCellData f U n) (M : ZeroBlockSpectralModel D)
    (T : ZeroTensorPolynomialData D M unitCircleZeroPolynomial) :
    (∀ j, tensorPolynomialContraction unitCircleZeroPolynomial (T.tensor j) = 0) ↔
      ∀ j, Complex.normSq (D.zero j) = 1 := by
  simp only [T.tensor_contraction_eq_scalar,
    PreuvesZerosClassesTensorielles.unitCirclePolynomial_zero_iff]

end RecollementZerosClassesTensorielles
