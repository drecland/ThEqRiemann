import Mathlib
import ThEqRiemann.IntegralResolutionTheorem.ResIntegralDef
import ThEqRiemann.IntegralResolutionTheorem.IntResTheorem
import ThEqRiemann.EqTheorem.EquationnaryTheorem
import ThEqRiemann.EqTheorem.EigenSpectrumHankel

/-! ... -/
namespace FastEqTheorem

open ResDef DefinitionsThEq CircInt2 Matrix Module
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




theorem contour_integral_eq_trace_aeval
    (T : End ℂ V) (F : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall c R)) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C(c, R), F z * LinearMap.trace ℂ V
        (Ring.inverse ((algebraMap ℂ (End ℂ V) z) - T))) =
      LinearMap.trace ℂ V (Polynomial.aeval T (pf T F)) := by
  have h_res := ResIntTheorem.resolution_integrale_residus T F F c R hR hspec hF
    (fun μ _ => rfl)
  let e : Fin (spec T).card ≃ spec T := (Finset.equivFin (spec T)).symm
  have h_tr := (ResIntTheorem.resolution_integrale T F e).2.2.2.2
  exact h_res.trans h_tr.symm


theorem logSpectralPrimitive_contour_eq_trace_aeval
    (T : End ℂ V) (Φ F : ℂ → ℂ) (U : Set ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hU : Metric.sphere c R ⊆ U)
    (hΦ : IsLogSpectralPrimitive T Φ U)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall c R)) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C(c, R), F z * deriv Φ z) =
      LinearMap.trace ℂ V (Polynomial.aeval T (pf T F)) := by
  have h_eq_sphere : Set.EqOn
      (fun z => F z * deriv Φ z)
      (fun z => F z * LinearMap.trace ℂ V
        (Ring.inverse ((algebraMap ℂ (End ℂ V) z) - T)))
      (Metric.sphere c R) := by
    intro z hz
    dsimp only
    rw [(hΦ z (hU hz)).deriv]
  rw [circleIntegral.integral_congr hR.le h_eq_sphere]
  exact contour_integral_eq_trace_aeval T F c R hR hspec hF


lemma isNilpotent_aeval_of_eval_eq_zero_on_spec
    (T : End ℂ V) (D : Polynomial ℂ)
    (hD : ∀ μ ∈ spec T, D.eval μ = 0) :
    IsNilpotent (Polynomial.aeval T D) := by
  have h_splits : (LinearMap.charpoly T).Splits :=
    IsAlgClosed.splits (LinearMap.charpoly T)
  have h_card : (LinearMap.charpoly T).roots.card = (LinearMap.charpoly T).natDegree :=
    h_splits.natDegree_eq_card_roots.symm
  have h_eq_prod :
      ((LinearMap.charpoly T).roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod =
        LinearMap.charpoly T :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (LinearMap.charpoly_monic T) h_card
  refine ⟨(LinearMap.charpoly T).roots.card, ?_⟩
  rw [← map_pow]
  have h_factor_dvd : ∀ μ ∈ (LinearMap.charpoly T).roots,
      (Polynomial.X - Polynomial.C μ) ∣ D := by
    intro μ hμ
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    apply hD μ
    simpa [spec] using hμ
  have h_dvd : LinearMap.charpoly T ∣ D ^ (LinearMap.charpoly T).roots.card := by
    rw [← h_eq_prod]
    simpa [Multiset.map_const', Multiset.prod_replicate] using
      Multiset.prod_dvd_prod_of_dvd
        (fun μ => Polynomial.X - Polynomial.C μ) (fun _ => D) h_factor_dvd
  rcases h_dvd with ⟨Q, hQ⟩
  rw [hQ, map_mul, LinearMap.aeval_self_charpoly, zero_mul]

lemma multiset_prod_X_sub_C_dvd_pow
    (s : Multiset ℂ) (D : Polynomial ℂ)
    (h : ∀ μ ∈ s, (Polynomial.X - Polynomial.C μ) ∣ D) :
    (s.map (fun μ => Polynomial.X - Polynomial.C μ)).prod ∣ D ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    apply mul_dvd_mul
    · exact h a (Multiset.mem_cons_self a s)
    · exact ih (fun μ hμ => h μ (Multiset.mem_cons_of_mem hμ))

lemma trace_eq_zero_of_isNilpotent {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {N : End ℂ W} (hN : IsNilpotent N) :
    LinearMap.trace ℂ W N = 0 := by
  let b := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ b N]
  have hM : IsNilpotent (LinearMap.toMatrix b b N) :=
    hN.map (LinearMap.toMatrixAlgEquiv b)
  exact (Matrix.isNilpotent_trace_of_isNilpotent hM).eq_zero

theorem trace_aeval_eq_resInt (T : End ℂ V) (Q : Polynomial ℂ) :
    LinearMap.trace ℂ V (Polynomial.aeval T Q) =
      resInt T (fun μ => Q.eval μ) := by
  let f : ℂ → ℂ := fun μ => Q.eval μ
  have e : Fin (spec T).card ≃ spec T := (Finset.equivFin (spec T)).symm
  have h_pf := ResIntTheorem.resolution_integrale T f e
  have h_interp : ∀ μ ∈ spec T, (Q - pf T f).eval μ = 0 := by
    intro μ hμ
    rw [Polynomial.eval_sub, h_pf.2.2.2.1 μ hμ]
    simp [f]
  have h_nil : IsNilpotent (Polynomial.aeval T (Q - pf T f)) := by
    let s := (LinearMap.charpoly T).roots
    have h_splits : (LinearMap.charpoly T).Splits :=
      IsAlgClosed.splits (LinearMap.charpoly T)
    have h_eq_prod : LinearMap.charpoly T =
        (s.map (fun μ => Polynomial.X - Polynomial.C μ)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (LinearMap.charpoly_monic T) h_splits.natDegree_eq_card_roots.symm).symm
    refine ⟨s.card, ?_⟩
    rw [← map_pow]
    have h_dvd : LinearMap.charpoly T ∣ (Q - pf T f) ^ s.card := by
      rw [h_eq_prod]
      apply multiset_prod_X_sub_C_dvd_pow
      intro μ hμ
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      apply h_interp μ
      simpa [spec, s] using hμ
    rcases h_dvd with ⟨R_poly, hR_poly⟩
    rw [hR_poly, map_mul, LinearMap.aeval_self_charpoly, zero_mul]
  have h_tr_sub : LinearMap.trace ℂ V (Polynomial.aeval T (Q - pf T f)) = 0 :=
    trace_eq_zero_of_isNilpotent h_nil
  rw [map_sub, map_sub, sub_eq_zero] at h_tr_sub
  exact h_tr_sub.trans h_pf.2.2.2.2

theorem contour_integral_polynomial_eq_trace_aeval
    (T : End ℂ V) (Q : Polynomial ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C(c, R), Q.eval z * LinearMap.trace ℂ V
        (Ring.inverse ((algebraMap ℂ (End ℂ V) z) - T))) =
      LinearMap.trace ℂ V (Polynomial.aeval T Q) := by
  have hF : DifferentiableOn ℂ (fun z => Q.eval z) (Metric.closedBall c R) :=
    fun z _ => Q.differentiableAt.differentiableWithinAt
  have h_res := ResIntTheorem.resolution_integrale_residus T
    (fun μ => Q.eval μ) (fun z => Q.eval z) c R hR hspec hF (fun _ _ => rfl)
  exact h_res.trans (trace_aeval_eq_resInt T Q).symm

theorem resolutionMoment_eq_trace_pow (T : End ℂ V) (k : ℕ) :
    resolutionMoment T k = traceMoment T k := by
  have h := trace_aeval_eq_resInt T (Polynomial.X ^ k)
  simpa [resolutionMoment, traceMoment] using h.symm

theorem dunfordRieszMoment_eq_trace_pow
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) (k : ℕ) :
    dunfordRieszMoment T c R k = traceMoment T k := by
  rw [dunfordRieszMoment_eq_resolutionMoment T c R hR hspec k]
  exact resolutionMoment_eq_trace_pow T k

lemma mT_pos_of_mem_spec (T : End ℂ V) {μ : ℂ} (hμ : μ ∈ spec T) :
    0 < mT T μ := by
  have h_mem_roots : μ ∈ (LinearMap.charpoly T).roots := by
    simpa [spec] using hμ
  have h_root : (LinearMap.charpoly T).IsRoot μ :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero).mp h_mem_roots
  have h_eig : T.HasEigenvalue μ := by
    exact (MtRes.mem_spec_iff T μ).mp hμ
  have h_le : T.eigenspace μ ≤ T.maxGenEigenspace μ := by
    dsimp [Module.End.eigenspace, Module.End.maxGenEigenspace]
    exact (T.genEigenspace μ).monotone le_top
  have h_max_ne_bot : T.maxGenEigenspace μ ≠ ⊥ :=
    fun h_eq => h_eig (le_bot_iff.mp (h_eq ▸ h_le))
  by_contra h_not_pos
  have h_zero : Module.finrank ℂ (T.maxGenEigenspace μ) = 0 :=
    Nat.eq_zero_of_not_pos h_not_pos
  have _ : Subsingleton (T.maxGenEigenspace μ) :=
    Module.finrank_zero_iff.mp h_zero
  exact h_max_ne_bot Submodule.eq_bot_of_subsingleton

theorem dunfordRieszMoment_zero_eq_finrank
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) :
    dunfordRieszMoment T c R 0 = (Module.finrank ℂ V : ℂ) := by
  rw [dunfordRieszMoment_eq_trace_pow T c R hR hspec 0]
  simp [traceMoment]

theorem spectral_vacancy_iff_moment_zero
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) :
    dunfordRieszMoment T c R 0 = 0 ↔ spec T = ∅ := by
  rw [dunfordRieszMoment_eq_spectral_sum T c R hR hspec 0]
  simp only [pow_zero, mul_one]
  constructor
  · intro h_sum
    by_contra h_ne
    rcases Finset.nonempty_iff_ne_empty.mpr h_ne with ⟨μ₀, hμ₀⟩
    have h_nat_sum : ((∑ μ ∈ spec T, mT T μ : ℕ) : ℂ) = 0 := by
      simpa [Nat.cast_sum] using h_sum
    have h_zero : ∑ μ ∈ spec T, mT T μ = 0 := Nat.cast_eq_zero.mp h_nat_sum
    have h_le : mT T μ₀ ≤ ∑ μ ∈ spec T, mT T μ :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ₀
    exact (Nat.lt_irrefl 0)
      (lt_of_lt_of_le (mT_pos_of_mem_spec T hμ₀) (h_zero ▸ h_le))
  · intro h_empty
    simp [h_empty]

theorem dunfordRieszHankel0_eq_resolutionHankel0
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) (n : ℕ) :
    dunfordRieszHankel0 T c R n = resolutionHankel0 T n := by
  ext i j
  simp only [dunfordRieszHankel0, resolutionHankel0, Matrix.of_apply]
  exact dunfordRieszMoment_eq_resolutionMoment T c R hR hspec ((i : ℕ) + (j : ℕ))

theorem dunfordRieszHankel1_eq_resolutionHankel1
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) (n : ℕ) :
    dunfordRieszHankel1 T c R n = resolutionHankel1 T n := by
  ext i j
  simp only [dunfordRieszHankel1, resolutionHankel1, Matrix.of_apply]
  exact dunfordRieszMoment_eq_resolutionMoment T c R hR hspec ((i : ℕ) + (j : ℕ) + 1)


theorem resolutionHankel0_eq_traceHankel0 (T : End ℂ V) (n : ℕ) :
    resolutionHankel0 T n = traceHankel0 T n := by
  ext i j
  simp only [resolutionHankel0, traceHankel0, Matrix.of_apply]
  exact resolutionMoment_eq_trace_pow T ((i : ℕ) + (j : ℕ))

theorem resolutionHankel1_eq_traceHankel1 (T : End ℂ V) (n : ℕ) :
    resolutionHankel1 T n = traceHankel1 T n := by
  ext i j
  simp only [resolutionHankel1, traceHankel1, Matrix.of_apply]
  exact resolutionMoment_eq_trace_pow T ((i : ℕ) + (j : ℕ) + 1)

theorem resolutionHankel0_det_eq_zero_of_card_lt
    (T : End ℂ V) {n : ℕ} (hn : (spec T).card < n) :
    (resolutionHankel0 T n).det = 0 := by
  let P : Polynomial ℂ := ∏ μ ∈ spec T, (Polynomial.X - Polynomial.C μ)
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _
    (fun μ _ => Polynomial.monic_X_sub_C μ)
  have hP_deg : P.natDegree = (spec T).card := by
    rw [Polynomial.natDegree_prod _ _ (fun μ _ => (Polynomial.monic_X_sub_C μ).ne_zero)]
    simp
  have hP_eval : ∀ μ ∈ spec T, P.eval μ = 0 := by
    intro μ hμ
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hμ (by simp)
  let v : Fin n → ℂ := fun j => P.coeff (j : ℕ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hK : P.coeff (spec T).card = 0 := by
      have := congr_fun hv0 ⟨(spec T).card, hn⟩
      simpa [v] using this
    have h1 : P.coeff (spec T).card = 1 := by
      rw [← hP_deg]
      exact hP_monic.leadingCoeff
    exact one_ne_zero (h1.symm.trans hK)
  have hMul : (resolutionHankel0 T n).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, resolutionHankel0, Matrix.of_apply,
      resolutionMoment_eq_spectral_sum, Pi.zero_apply, v]
    trans ∑ μ ∈ spec T, (mT T μ : ℂ) * μ ^ (i : ℕ) * P.eval μ
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      have h_poly : P.eval μ = ∑ j : Fin n, P.coeff (j : ℕ) * μ ^ (j : ℕ) := by
        rw [Polynomial.eval_eq_sum_range' (hP_deg.trans_lt hn),
          Fin.sum_univ_eq_sum_range (fun k => P.coeff k * μ ^ k)]
      rw [h_poly, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_add]
      ring
    · refine Finset.sum_eq_zero (fun μ hμ => ?_)
      rw [hP_eval μ hμ, mul_zero]
  by_contra h_det
  have h_unit : IsUnit (resolutionHankel0 T n).det := isUnit_iff_ne_zero.mpr h_det
  exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero h_unit.ne_zero hMul)


theorem fast_equationary_theorem_trace (T : End ℂ V) :
    let K := (spec T).card
    (traceMoment T 0 = (Module.finrank ℂ V : ℂ)) ∧
    (traceMoment T 0 = 0 ↔ spec T = ∅) ∧
    IsUnit (traceHankel0 T K) ∧
    ((traceHankel0 T K).det ≠ 0) ∧
    (∀ n : ℕ, K < n → (traceHankel0 T n).det = 0) ∧
    spectrum ℂ ((traceHankel0 T K)⁻¹ * traceHankel1 T K) = (spec T : Set ℂ) := by
  intro K
  let e : Fin K ≃ spec T := (spec T).equivFin.symm
  let lam : Fin K → ℂ := fun j => (e j : ℂ)
  let w : Fin K → ℤ := fun j => (mT T (e j) : ℤ)
  have hlam : Function.Injective lam :=
    Subtype.val_injective.comp e.injective
  have hw : ∀ j : Fin K, w j ≠ 0 := by
    intro j
    exact Int.natCast_ne_zero.mpr (mT_pos_of_mem_spec T (e j).2).ne'
  have hmom : ∀ k : ℕ, resolutionMoment T k =
      ∑ j : Fin K, (w j : ℂ) * (lam j) ^ k := by
    intro k
    rw [resolutionMoment_eq_spectral_sum]
    rw [← Finset.sum_attach (spec T)]
    refine (Equiv.sum_comp e (fun x : spec T => (mT T x : ℂ) * (x : ℂ) ^ k)).symm.trans ?_
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [lam, w]
  have hH0 : traceHankel0 T K = hankel0 lam w := by
    rw [← resolutionHankel0_eq_traceHankel0, resolutionHankel0_eq_hankel0 T K lam w hmom]
  have hH1 : traceHankel1 T K = hankel1 lam w := by
    rw [← resolutionHankel1_eq_traceHankel1, resolutionHankel1_eq_hankel1 T K lam w hmom]
  have h_static := equationary_static_spectrum K lam w hlam hw
  have h_range : Set.range lam = (spec T : Set ℂ) := by
    ext μ
    simp only [Set.mem_range, Finset.mem_coe, lam]
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).2
    · intro hμ
      exact ⟨e.symm ⟨μ, hμ⟩, by simp⟩
  have h_tr0 : traceMoment T 0 = (Module.finrank ℂ V : ℂ) := by
    simp [traceMoment]
  have h_vac : traceMoment T 0 = 0 ↔ spec T = ∅ := by
    rw [← resolutionMoment_eq_trace_pow T 0, resolutionMoment_eq_spectral_sum]
    simp only [pow_zero, mul_one]
    constructor
    · intro h_sum
      by_contra h_ne
      rcases Finset.nonempty_iff_ne_empty.mpr h_ne with ⟨μ₀, hμ₀⟩
      have h_nat : ((∑ μ ∈ spec T, mT T μ : ℕ) : ℂ) = 0 := by
        simpa [Nat.cast_sum] using h_sum
      have h_zero : ∑ μ ∈ spec T, mT T μ = 0 := Nat.cast_eq_zero.mp h_nat
      have h_le : mT T μ₀ ≤ ∑ μ ∈ spec T, mT T μ :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ₀
      exact (lt_irrefl 0)
        (lt_of_lt_of_le (mT_pos_of_mem_spec T hμ₀) (h_zero ▸ h_le))
    · intro h_empty
      simp [h_empty]
  have h_unit : IsUnit (traceHankel0 T K) := hH0 ▸ h_static.1
  have h_det_ne : (traceHankel0 T K).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h_unit)
  have h_det_gt : ∀ n : ℕ, K < n → (traceHankel0 T n).det = 0 := by
    intro n hn
    rw [← resolutionHankel0_eq_traceHankel0]
    exact resolutionHankel0_det_eq_zero_of_card_lt T hn
  have h_spec_eq : spectrum ℂ ((traceHankel0 T K)⁻¹ * traceHankel1 T K) =
      (spec T : Set ℂ) := by
    rw [hH0, hH1, h_static.2, h_range]
  exact ⟨h_tr0, h_vac, h_unit, h_det_ne, h_det_gt, h_spec_eq⟩


theorem fast_equationary_theorem
    (T : End ℂ V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) :
    let K := (spec T).card
    (∀ k : ℕ, dunfordRieszMoment T c R k = LinearMap.trace ℂ V (T ^ k)) ∧
    (dunfordRieszMoment T c R 0 = 0 ↔ spec T = ∅) ∧
    IsUnit (dunfordRieszHankel0 T c R K) ∧
    ((dunfordRieszHankel0 T c R K).det ≠ 0) ∧
    (∀ n : ℕ, K < n → (dunfordRieszHankel0 T c R n).det = 0) ∧
    spectrum ℂ ((dunfordRieszHankel0 T c R K)⁻¹ * dunfordRieszHankel1 T c R K) =
      (spec T : Set ℂ) := by
  intro K
  rcases fast_equationary_theorem_trace T with
    ⟨_, h_vac, h_unit, h_det_ne, h_det_gt, h_spec_eq⟩
  have hH0 : ∀ n : ℕ, dunfordRieszHankel0 T c R n = traceHankel0 T n := by
    intro n
    rw [dunfordRieszHankel0_eq_resolutionHankel0 T c R hR hspec n,
      resolutionHankel0_eq_traceHankel0 T n]
  have hH1 : ∀ n : ℕ, dunfordRieszHankel1 T c R n = traceHankel1 T n := by
    intro n
    rw [dunfordRieszHankel1_eq_resolutionHankel1 T c R hR hspec n,
      resolutionHankel1_eq_traceHankel1 T n]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact dunfordRieszMoment_eq_trace_pow T c R hR hspec k
  · rw [dunfordRieszMoment_eq_trace_pow T c R hR hspec 0]
    exact h_vac
  · rw [hH0 K]
    exact h_unit
  · rw [hH0 K]
    exact h_det_ne
  · intro n hn
    rw [hH0 n]
    exact h_det_gt n hn
  · rw [hH0 K, hH1 K]
    exact h_spec_eq


theorem fast_equationary_primitive_moments
    (T : End ℂ V) (Φ : ℂ → ℂ) (U : Set ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hU : Metric.sphere c R ⊆ U)
    (hΦ : IsLogSpectralPrimitive T Φ U)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R) (k : ℕ) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C(c, R), z ^ k * deriv Φ z) = LinearMap.trace ℂ V (T ^ k) := by
  have h_eq_sphere : Set.EqOn
      (fun z => z ^ k * deriv Φ z)
      (fun z => z ^ k * LinearMap.trace ℂ V
        (Ring.inverse ((algebraMap ℂ (End ℂ V) z) - T)))
      (Metric.sphere c R) := by
    intro z hz
    dsimp only
    rw [(hΦ z (hU hz)).deriv]
  rw [circleIntegral.integral_congr hR.le h_eq_sphere]
  exact dunfordRieszMoment_eq_trace_pow T c R hR hspec k



















end FastEqTheorem
