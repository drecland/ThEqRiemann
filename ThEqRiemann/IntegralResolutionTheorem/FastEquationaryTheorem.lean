import mathlib
import ThEqRiemann.IntegralResolutionTheorem.ResIntegralDef
import ThEqRiemann.IntegralResolutionTheorem.IntResTheorem
import ThEqRiemann.EqTheorem.EquationnaryTheorem
import ThEqRiemann.EqTheorem.EigenSpectrumHankel

/-! ... -/
namespace FastEqTheorem

open ResDef DefinitionsThEq CircInt2 Matrix
open Module ResDef DefinitionsThEq
open scoped Matrix BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem dunfordRieszMoment_eq_resolutionMoment
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) (k : ℕ) :
    dunfordRieszMoment T c R k = resolutionMoment T k := by
  have hF : DifferentiableOn ℂ (fun z : ℂ => z ^ k) (Metric.closedBall c R) := by
    fun_prop
  have hFf : ∀ μ ∈ spec T, (fun z : ℂ => z ^ k) μ = μ ^ k := by
    intro μ hμ
    rfl
  simpa [dunfordRieszMoment, resolutionMoment, resInt] using
    (ResIntTheorem.resolution_integrale_residus T (fun μ => μ ^ k)
      (fun z => z ^ k) c R hR hspec hF hFf)

theorem resolutionMoment_eq_spectral_sum (T : End ℂ V) (k : ℕ) :
    resolutionMoment T k = ∑ μ ∈ spec T, (mT T μ : ℂ) * μ ^ k := by
  simp [resolutionMoment, resInt, nsmul_eq_mul]

theorem dunfordRieszMoment_eq_spectral_sum
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) (k : ℕ) :
    dunfordRieszMoment T c R k = ∑ μ ∈ spec T, (mT T μ : ℂ) * μ ^ k := by
  rw [dunfordRieszMoment_eq_resolutionMoment T c R hR hspec k]
  exact resolutionMoment_eq_spectral_sum T k

theorem resolutionHankel0_eq_hankel0
    (T : End ℂ V) (K : ℕ) (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hmom : ∀ k : ℕ, resolutionMoment T k =
      ∑ j : Fin K, (w j : ℂ) * (lam j) ^ k) :
    resolutionHankel0 T K = hankel0 lam w := by
  ext i j
  simp only [resolutionHankel0, DefinitionsThEq.hankel0]
  exact hmom ((i : ℕ) + (j : ℕ))

theorem resolutionHankel1_eq_hankel1
    (T : End ℂ V) (K : ℕ) (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hmom : ∀ k : ℕ, resolutionMoment T k =
      ∑ j : Fin K, (w j : ℂ) * (lam j) ^ k) :
    resolutionHankel1 T K = hankel1 lam w := by
  ext i j
  simp only [resolutionHankel1, DefinitionsThEq.hankel1,
    DefinitionsThEq.momentsHankel]
  exact hmom ((i : ℕ) + (j : ℕ) + 1)

theorem weighted_observation_factorization {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℂ) :
    hankel0Obs lam w = vandermondeObs lam * diagonalObs w *
      (vandermondeObs lam).transpose := by
  ext i j
  simp only [hankel0Obs, obsMoment, vandermondeObs, diagonalObs,
    Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pow_add]
  ring

theorem weighted_observation_hankel1_factorization {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℂ) :
    hankel1Obs lam w = vandermondeObs lam * diagonalObs (fun j => w j * lam j) *
      (vandermondeObs lam).transpose := by
  ext i j
  simp only [hankel1Obs, obsMoment, vandermondeObs, diagonalObs,
    Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [pow_succ, pow_add]
  ring

theorem weighted_observation_hankel_det_ne_zero {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℂ)
    (hlam : Function.Injective lam) (hw : ∀ j, w j ≠ 0) :
    (hankel0Obs lam w).det ≠ 0 := by
  rw [weighted_observation_factorization]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [diagonalObs, Matrix.det_diagonal]
  have hv_eq : vandermondeObs lam = (Matrix.vandermonde lam).transpose := by
    ext i j
    simp [vandermondeObs, Matrix.vandermonde]
  have hv : (vandermondeObs lam).det ≠ 0 := by
    rw [hv_eq, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  have hwprod : (∏ j : Fin K, w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => hw j)
  exact mul_ne_zero (mul_ne_zero hv hwprod) hv

theorem weighted_observation_hankel0_isUnit {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℂ)
    (hlam : Function.Injective lam) (hw : ∀ j, w j ≠ 0) :
    IsUnit (hankel0Obs lam w) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact (isUnit_iff_ne_zero.mpr
    (weighted_observation_hankel_det_ne_zero lam w hlam hw))

theorem equationary_static_spectrum
    (K : ℕ) (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ j, w j ≠ 0) :
    IsUnit (hankel0 lam w) ∧
      spectrum ℂ ((hankel0 lam w)⁻¹ * hankel1 lam w) = Set.range lam := by
  exact ⟨VandermondeThEq.isUnit_hankel0 lam w hlam hw,
    SpectrumHankel.spectre_hankel_inverse lam w hlam hw⟩

theorem equationary_general_theorem_is_available
    (K : ℕ) (C : CadreGeometrique) (γΩ : ℝ → ℂ) (g : ℂ → ℂ) (y₀ : ℂ)
    (lamFun : ℂ → Fin K → ℂ) (w : ℂ → Fin K → ℤ)
    (hlam : ∀ y, Function.Injective (lamFun y))
    (hw : ∀ y r, w y r ≠ 0)
    (hmom : ∀ y k, momentsParametres C γΩ g y k =
      ∑ r : Fin K, (w y r : ℂ) * (lamFun y r) ^ k)
    (lamLim : Fin K → ℂ)
    (hlim : Filter.Tendsto lamFun (nhdsWithin y₀ {y₀}ᶜ) (nhds lamLim))
    (Pf : Set ℂ) (hPf : Set.range lamLim = Pf) :
    (∀ y : ℂ, IsUnit (hankel0Dynamique K C γΩ g y) ∧
      spectrum ℂ ((hankel0Dynamique K C γΩ g y)⁻¹ *
        hankel1Dynamique K C γΩ g y) = Set.range (lamFun y)) ∧
      (∃ Mlim : Matrix (Fin K) (Fin K) ℂ,
        Filter.Tendsto
          (fun y => (hankel0Dynamique K C γΩ g y)⁻¹ * hankel1Dynamique K C γΩ g y)
          (nhdsWithin y₀ {y₀}ᶜ) (nhds Mlim) ∧ spectrum ℂ Mlim = Pf) := by
  exact ThEq.equationary_theorem K C γΩ g y₀ lamFun w hlam hw hmom lamLim hlim Pf hPf

end FastEqTheorem
