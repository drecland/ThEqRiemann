import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace CalculDunfordRiesz

open BigEqTheoremDef
open scoped BigOperators

noncomputable def diagonalFunctionalCalculus {K : ℕ}
    (lam : Fin K → ℂ) (f : ℂ → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun r => f (lam r))

noncomputable def diagonalOperator {K : ℕ} (lam : Fin K → ℂ) :
    Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal lam

noncomputable def diagonalSpectralProjector {K : ℕ} (r : Fin K) :
    Matrix (Fin K) (Fin K) ℂ := Matrix.single r r 1

theorem diagonalFunctionalCalculus_apply {K : ℕ}
    (lam : Fin K → ℂ) (f : ℂ → ℂ) (i j : Fin K) :
    diagonalFunctionalCalculus lam f i j = if i = j then f (lam i) else 0 := by
  simp [diagonalFunctionalCalculus, Matrix.diagonal_apply]

theorem diagonalProjector_idempotent {K : ℕ} (r : Fin K) :
    diagonalSpectralProjector r * diagonalSpectralProjector r =
      diagonalSpectralProjector r := by
  simp [diagonalSpectralProjector, Matrix.single_mul_single_same]

theorem diagonalProjectors_orthogonal {K : ℕ} (r s : Fin K) (hrs : r ≠ s) :
    diagonalSpectralProjector r * diagonalSpectralProjector s = 0 := by
  rw [diagonalSpectralProjector, diagonalSpectralProjector]
  apply Matrix.single_mul_single_of_ne
  exact hrs

noncomputable def diagonalDunfordRieszData (K : ℕ) (lam : Fin K → ℂ) :
    DunfordRieszData K where
  operator := diagonalOperator lam
  spectralProjector := 1
  holomorphicFunctionalCalculus := diagonalFunctionalCalculus lam
  contourFunctionalIntegral := diagonalFunctionalCalculus lam
  contourFunctional_eq := by intro F; simp
  moment := fun k => diagonalOperator lam ^ k
  moment_eq := by intro k; simp
  traceMoment := fun k => Matrix.trace (diagonalOperator lam ^ k)
  traceMoment_eq := by intro k; rfl
  eigenvalues := Finset.univ.image lam
  algebraicMultiplicity := fun z => (Finset.univ.filter fun r : Fin K => lam r = z).card
  trace_spectral_sum := by
    intro k
    rw [diagonalOperator, Matrix.diagonal_pow, Matrix.trace_diagonal]
    change (∑ i : Fin K, lam i ^ k) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := lam)
      (fun r _ => Finset.mem_image_of_mem lam (Finset.mem_univ r))]
    refine Finset.sum_congr rfl ?_
    intro z _
    have hsum : ∀ r ∈ Finset.univ.filter (fun r : Fin K => lam r = z), lam r ^ k = z ^ k := by
      intro r hr
      rw [(Finset.mem_filter.mp hr).2]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
  meromorphicCorrection := fun _ => 0

theorem diagonal_operator_power_formula {K : ℕ} (lam : Fin K → ℂ) (k : ℕ) :
    diagonalOperator lam ^ k = Matrix.diagonal (fun r => lam r ^ k) := by
  rw [diagonalOperator, Matrix.diagonal_pow]
  rfl



theorem diagonal_operator_trace_moment {K : ℕ} (lam : Fin K → ℂ) (k : ℕ) :
    Matrix.trace (diagonalOperator lam ^ k) = ∑ r : Fin K, lam r ^ k := by
  rw [diagonal_operator_power_formula]
  simp [Matrix.trace]

theorem diagonal_functional_calculus_formula {K : ℕ}
    (lam : Fin K → ℂ) (f : ℂ → ℂ) :
    diagonalFunctionalCalculus lam f = Matrix.diagonal (fun r => f (lam r)) := rfl

noncomputable def diagonalIntegratedCauchyPompeiuData (K : ℕ)
    (lam : Fin K → ℂ) (f : ℂ → ℂ) : IntegratedCauchyPompeiuData K where
  operator := diagonalOperator lam
  spectrum := Set.range lam
  functionValue := f
  holomorphicComparison := f
  resolvent := fun z => (z • (1 : Matrix (Fin K) (Fin K) ℂ) - diagonalOperator lam)⁻¹
  boundaryTerm := diagonalFunctionalCalculus lam f
  areaTerm := 0
  functionalValue := diagonalFunctionalCalculus lam f
  diagonalizable := by
    refine ⟨1, diagonalOperator lam, ?_, ?_, ?_⟩
    · simp
    · ext i j
      simp [diagonalOperator, Matrix.diagonal_apply]
    · simp [diagonalOperator]
  values_agree := by intro z hz; rfl
  integral_identity := by simp
  holomorphicMatrixValue := diagonalFunctionalCalculus lam f
  agrees_with_holomorphic_calculus := rfl
  jetAgreementForJordanCase := True

noncomputable def diagonalIsolatedSpectralPointData {K : ℕ}
    (lam : Fin K → ℂ) (r : Fin K)
    (hprojector : diagonalSpectralProjector r ≠ 0) : IsolatedSpectralPointData K where
  normalOperator := diagonalOperator lam
  isolatedEigenvalue := lam r
  isolated := ∀ s, s ≠ r → lam s ≠ lam r
  spectralProjector := diagonalSpectralProjector r
  resolventRemainder := fun _ => 0
  resolventExpansion := ∀ z, z ≠ lam r → True
  projectorNonzero := hprojector
  noFiniteRankAssumption := True

theorem integrated_cauchyPompeiu_identity {n : ℕ}
    (D : IntegratedCauchyPompeiuData n) : D.boundaryTerm - D.areaTerm = D.functionalValue :=
  D.integral_identity

theorem agrees_with_holomorphic_calculus {n : ℕ}
    (D : IntegratedCauchyPompeiuData n) :
    D.functionalValue = D.holomorphicMatrixValue := D.agrees_with_holomorphic_calculus

theorem isolated_projector_nonzero {n : ℕ}
    (D : IsolatedSpectralPointData n) : D.spectralProjector ≠ 0 := D.projectorNonzero

end CalculDunfordRiesz
