import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace GrandTheoremeEquationnaireOperateur

open BigEqTheoremDef

theorem moment_decomposition_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    momentsHankel μ K =
      momentsHankel (momentsDifference μ ν) K + momentsHankel ν K := by
  ext a b
  simp [momentsHankel, momentsDifference]

theorem moment_decomposition_shifted_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    momentsHankelDecale μ K =
      momentsHankelDecale (momentsDifference μ ν) K + momentsHankelDecale ν K := by
  ext a b
  simp [momentsHankelDecale, momentsDifference]

theorem global_moment_decomposition (D : GlobalOperatorGETData I d) (k : ℕ) :
    D.totalMoment k = D.discreteMoment k + D.backgroundMoment k :=
  D.moment_decomposition k

theorem global_hankel_discrete_isolation
    (disc bg total : ℕ → ℂ) (N : ℕ)
    (h : ∀ k, total k = disc k + bg k) :
    generalMomentHankel disc N =
      generalMomentHankel total N - generalMomentHankel bg N := by
  ext i j
  simp [generalMomentHankel, h]

theorem global_shifted_hankel_discrete_isolation
    (disc bg total : ℕ → ℂ) (N : ℕ)
    (h : ∀ k, total k = disc k + bg k) :
    generalShiftedMomentHankel disc N =
      generalShiftedMomentHankel total N - generalShiftedMomentHankel bg N := by
  ext i j
  simp [generalShiftedMomentHankel, h]

theorem global_spectrum_split (D : GlobalOperatorGETData I d) :
    D.globalSpectrum = D.discreteSpectrum ∪ D.backgroundSpectrum :=
  D.spectrum_decomposition

end GrandTheoremeEquationnaireOperateur
