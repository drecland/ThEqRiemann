import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace PerturbationHankelVariationConstante

open BigEqTheoremDef

theorem hankel_difference_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    momentsHankel (momentsDifference μ ν) K =
      momentsHankel μ K - momentsHankel ν K := by
  ext a b
  simp [momentsHankel, momentsDifference]

theorem hankel_shift_difference_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    momentsHankelDecale (momentsDifference μ ν) K =
      momentsHankelDecale μ K - momentsHankelDecale ν K := by
  ext a b
  simp [momentsHankelDecale, momentsDifference]

theorem hankel_addition_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    momentsHankel (fun k => μ k + ν k) K =
      momentsHankel μ K + momentsHankel ν K := by
  ext a b
  simp [momentsHankel]

theorem shifted_hankel_addition_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    momentsHankelDecale (fun k => μ k + ν k) K =
      momentsHankelDecale μ K + momentsHankelDecale ν K := by
  ext a b
  simp [momentsHankelDecale]

theorem general_hankel_difference_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    generalMomentHankel (fun k => μ k - ν k) K =
      generalMomentHankel μ K - generalMomentHankel ν K := by
  ext a b
  simp [generalMomentHankel]

theorem general_hankel_addition_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    generalMomentHankel (fun k => μ k + ν k) K =
      generalMomentHankel μ K + generalMomentHankel ν K := by
  ext a b
  simp [generalMomentHankel]

theorem general_shifted_hankel_addition_entrywise (μ ν : ℕ → ℂ) (K : ℕ) :
    generalShiftedMomentHankel (fun k => μ k + ν k) K =
      generalShiftedMomentHankel μ K + generalShiftedMomentHankel ν K := by
  ext a b
  simp [generalShiftedMomentHankel]

theorem matrix_inverse_perturbation_identity
    {N : ℕ} (D : MatrixResolventPerturbationData N) :
    D.Binv - D.Ainv = -D.Binv * (D.B - D.A) * D.Ainv := by
  calc
    D.Binv - D.Ainv = D.Binv * (D.A * D.Ainv) - (D.Binv * D.B) * D.Ainv := by
      rw [D.A_right, D.B_left]
      simp
    _ = -D.Binv * (D.B - D.A) * D.Ainv := by noncomm_ring

theorem exact_pencil_variation
    {N : ℕ} (H0 M0 S0 H1 M1 S1 Rraw Rhom : Matrix (Fin N) (Fin N) ℂ)
    (h0 : H0 = M0 - S0) (h1 : H1 = M1 - S1)
    (hr : M0 * Rraw = M1) (hinv : Rhom = H0⁻¹ * H1)
    (hleft : H0⁻¹ * H0 = 1) :
    Rhom = Rraw + H0⁻¹ * (S0 * Rraw - S1) := by
  have hm : M0 = H0 + S0 := by
    rw [h0]
    noncomm_ring
  calc
    Rhom = H0⁻¹ * (M1 - S1) := by rw [hinv, h1]
    _ = H0⁻¹ * (M0 * Rraw - S1) := by rw [hr]
    _ = H0⁻¹ * ((H0 + S0) * Rraw - S1) := by rw [hm]
    _ = Rraw + H0⁻¹ * (S0 * Rraw - S1) := by
      rw [Matrix.add_mul, add_sub_assoc,
        Matrix.mul_add, ← Matrix.mul_assoc, hleft, Matrix.one_mul]

end PerturbationHankelVariationConstante
