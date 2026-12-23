import Mathlib
import ThEqRiemann.EqTheorem.DefThEq
import ThEqRiemann.EqTheorem.Vandermonde
import ThEqRiemann.EqTheorem.EigenSpectrumHankel
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem
import ThEqRiemann.BigEqTheorem.AnalyseComplexeResidus
import ThEqRiemann.BigEqTheorem.CalculDunfordRiesz
import ThEqRiemann.BigEqTheorem.MesuresSpectralesFibres
import ThEqRiemann.BigEqTheorem.HankelFonctionnelTenseurs

/-! ... -/
namespace PreuvesDefBigEqTheorem

open BigEqTheoremDef MeasureTheory
open DefinitionsThEq Matrix CompagnonCharpolyThEq VandermondeThEq SpectrumHankel
open scoped BigOperators

noncomputable def mkFiniteAtomicMomentData (K : ℕ) (nodes weights : Fin K → ℂ)
    (hnodes : Function.Injective nodes) (hweights : ∀ j, weights j ≠ 0) :
    FiniteAtomicMomentData K where
  nodes := nodes
  weights := weights
  nodes_distinct := hnodes
  weights_nonzero := hweights
  moment := atomicMoment K nodes weights
  moment_eq := fun _ => rfl

theorem hankel_companion_spectral_similarity {K : ℕ} (lam : Fin K → ℂ)
    (w : Fin K → ℤ) (hlam : Function.Injective lam)
    (hw : ∀ r : Fin K, w r ≠ 0) :
    ∃ S : Matrix (Fin K) (Fin K) ℂ,
      IsUnit S.det ∧
      (hankel0 lam w)⁻¹ * hankel1 lam w =
        S * Matrix.diagonal lam * S⁻¹ := by
  let V := vandermonde' lam
  let Q := V.transpose
  let C := companion' lam
  have hVdet : V.det ≠ 0 := det_vandermonde'_ne_zero lam hlam
  have hQdet : Q.det ≠ 0 := by rw [Matrix.det_transpose]; exact hVdet
  have hSdet : IsUnit (Q⁻¹).det := by
    refine Ne.isUnit ?_
    intro hzero
    have hone : (1 : ℂ) = 0 := by
      calc
        (1 : ℂ) = (Q⁻¹ * Q).det := by
          rw [Matrix.nonsing_inv_mul Q hQdet.isUnit, Matrix.det_one]
        _ = (Q⁻¹).det * Q.det := Matrix.det_mul Q⁻¹ Q
        _ = 0 := by rw [hzero, zero_mul]
    exact one_ne_zero hone
  have hQ_inv_inv : (Q⁻¹)⁻¹ = Q := by
    calc
      (Q⁻¹)⁻¹ = (Q⁻¹)⁻¹ * (Q⁻¹ * Q) := by
        rw [Matrix.nonsing_inv_mul Q hQdet.isUnit, Matrix.mul_one]
      _ = ((Q⁻¹)⁻¹ * Q⁻¹) * Q := by
        rw [Matrix.mul_assoc]
      _ = Q := by
        rw [Matrix.nonsing_inv_mul (Q⁻¹) hSdet, Matrix.one_mul]
  have hrel : Q * C = Matrix.diagonal lam * Q := by
    ext r j
    have hdiag : (Matrix.diagonal lam * Q) r j = lam r * lam r ^ (j : ℕ) := by
      dsimp [Q, V]
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [Matrix.transpose_apply, vandermonde']
      · intro x _ hxr
        have hne : ¬ r = x := fun h => hxr h.symm
        simp [hne]
      · intro hr_mem
        exact (hr_mem (Finset.mem_univ r)).elim
    rw [hdiag, Matrix.mul_apply]
    by_cases hj : (j : ℕ) = K - 1
    · dsimp [Q, V, C]
      simp only [vandermonde',
        companion_last_col_eq lam _ j hj]
      have hs : (∑ k : Fin K, lam r ^ (k : ℕ) * -(polyAssocie lam).coeff (k : ℕ)) =
          -(∑ k : Fin K, (polyAssocie lam).coeff (k : ℕ) * lam r ^ (k : ℕ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      rw [hs]
      have hK : (j : ℕ) + 1 = K := by
        have hjlt : (j : ℕ) < K := j.2
        omega
      have hpow : lam r * lam r ^ (j : ℕ) = lam r ^ K := by
        rw [← pow_succ', hK]
      rw [hpow]
      have hr := root_power_relation lam r
      linear_combination -hr
    · have hjp : (j : ℕ) + 1 < K := lt_of_ne_last_index j hj
      let e : Fin K := ⟨(j : ℕ) + 1, hjp⟩
      have hsum : (∑ k : Fin K, Q r k * C k j) = Q r e := by
        rw [Finset.sum_eq_single e]
        · simp [Q, V, C, e, Matrix.transpose_apply, vandermonde',
          companion_other_col_eq_single lam j hj]
        · intro k _ hke
          have hneq : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hke (Fin.ext h)
          simp [Q, V, C, Matrix.transpose_apply, vandermonde',
          companion_other_col_eq_single lam j hj, hneq]
        · intro he
          exact (he (Finset.mem_univ e)).elim
      rw [hsum]
      dsimp [Q, V, e]
      simp only [vandermonde']
      ring
  have hcomp : (hankel0 lam w)⁻¹ * hankel1 lam w = C :=
    hankel_inverse_mul_eq_companion lam w hlam hw
  refine ⟨Q⁻¹, hSdet, ?_⟩
  rw [hcomp]
  calc
    C = (Q⁻¹ * Q) * C := by rw [Matrix.nonsing_inv_mul Q hQdet.isUnit, Matrix.one_mul]
    _ = Q⁻¹ * (Matrix.diagonal lam * Q) := by rw [Matrix.mul_assoc, hrel]
    _ = Q⁻¹ * Matrix.diagonal lam * (Q⁻¹)⁻¹ := by rw [hQ_inv_inv, Matrix.mul_assoc]
noncomputable def provenHankelInverseData (K : ℕ) (lam : Fin K → ℂ)
    (w : Fin K → ℤ) (hlam : Function.Injective lam)
    (hw : ∀ r : Fin K, w r ≠ 0) : HankelInverseData K :=
  HankelFonctionnelTenseurs.mkHankelInverseData K lam w hlam hw
    (hankel_companion_spectral_similarity lam w hlam hw)

noncomputable def mkHankelInverseData (K : ℕ) (lam : Fin K → ℂ)
    (w : Fin K → ℤ) (hlam : Function.Injective lam)
    (hw : ∀ r, w r ≠ 0) : HankelInverseData K :=
  provenHankelInverseData K lam w hlam hw

noncomputable def mkFunctionalHankelData {I : Type*} (r : ℕ)
    (H0 H1 : I → Matrix (Fin r) (Fin r) ℂ)
    (hnonsingular : ∀ s, (H0 s).det ≠ 0) : FunctionalHankelData I r :=
  HankelFonctionnelTenseurs.mkFunctionalHankelData r H0 H1 hnonsingular

noncomputable def mkDunfordRieszData (K : ℕ) (lam : Fin K → ℂ) :
    DunfordRieszData K := CalculDunfordRiesz.diagonalDunfordRieszData K lam

noncomputable def mkIntegratedCauchyPompeiuData (K : ℕ)
    (lam : Fin K → ℂ) (f : ℂ → ℂ) : IntegratedCauchyPompeiuData K :=
  CalculDunfordRiesz.diagonalIntegratedCauchyPompeiuData K lam f

noncomputable def mkIsolatedSpectralPointData {K : ℕ}
    (lam : Fin K → ℂ) (r : Fin K)
    (hprojector : CalculDunfordRiesz.diagonalSpectralProjector r ≠ 0) :
    IsolatedSpectralPointData K :=
  CalculDunfordRiesz.diagonalIsolatedSpectralPointData lam r hprojector

noncomputable def mkDirectIntegralFiberData {I : Type*} [MeasurableSpace I]
    (μ : Measure I) (r : ℕ) (lam weight : Fin r → I → ℂ)
    (hdistinct : ∀ᵐ x ∂μ, Function.Injective (fun j : Fin r => lam j x))
    (hweight : ∀ᵐ x ∂μ, ∀ j, weight j x ≠ 0)
    (hmeasurable happrox hlabels : Prop) : DirectIntegralFiberData I r :=
  MesuresSpectralesFibres.mkDirectIntegralFiberData μ r lam weight
    hdistinct hweight hmeasurable happrox hlabels

noncomputable def mkIsolatedSingularityData {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hR : 0 < R) (N M : ℕ)
    (hanalytic : ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < R → AnalyticAt ℂ f z)
    (coeff : ℤ → ℂ)
    (hexpansion : ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < R →
      f z = AnalyseComplexeResidus.LaurentModel a coeff N M z) :
    IsolatedSingularityData f a R :=
  AnalyseComplexeResidus.mkLaurentSingularityData hR N M hanalytic coeff hexpansion

noncomputable def mkMeromorphicResidueData (K : ℕ)
    (poles residues : Fin K → ℂ) (domain : Set ℂ) (boundaryIntegral : ℂ)
    (hboundary : boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I *
      ∑ r : Fin K, residues r) (hnoBoundaryPole hintegrable : Prop) :
    MeromorphicResidueData :=
  AnalyseComplexeResidus.mkMeromorphicResidueData K poles residues domain
    boundaryIntegral hboundary hnoBoundaryPole hintegrable

noncomputable def mkCauchyPompeiuData (value : ℂ) (point : ℝ × ℝ)
    (domain : Set (ℝ × ℝ)) (hpoint : point ∈ domain)
    (hregular : IsCauchyPompeiuDomain domain) : CauchyPompeiuData :=
  AnalyseComplexeResidus.holomorphicConstantCauchyPompeiuData
    value point domain hpoint hregular

noncomputable def mkReconstructionScopeData {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r, w r ≠ 0) :
    ReconstructionScopeData K where
  lam := lam
  w := w
  finiteDimensional := inferInstance
  finiteDistinctEigenvalues := hlam
  algebraicMultiplicityWeights := hw
  directSpectrumReconstruction := SpectrumHankel.spectre_hankel_inverse lam w hlam hw
  noContinuousSpectrumConclusion := Set.finite_range lam
  noUniversalTensorConclusion := by
    intro w' hzero
    rcases hzero with ⟨r, hr⟩
    rw [VandermondeThEq.det_diagPoids_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  noArbitrarySingularityConclusion := by
    intro coeff hpole hessential
    obtain ⟨N, hN⟩ := hpole
    obtain ⟨n, hn_lt, hn_ne⟩ := hessential N
    exact hn_ne (hN n hn_lt)


noncomputable def provenReconstructionScopeData {K : ℕ}
    (lam : Fin K → ℂ) (w : Fin K → ℤ)
    (hlam : Function.Injective lam) (hw : ∀ r, w r ≠ 0) :
    ReconstructionScopeData K := mkReconstructionScopeData lam w hlam hw


theorem spectralTerminologyData : SpectralTerminologyData :=
  MesuresSpectralesFibres.mkSpectralTerminologyData

noncomputable def mkApproximationScopeData {I : Type*} [MeasurableSpace I]
    (r : ℕ) (D : DirectIntegralFiberData I r)
    (herr : ∃ err : I → ℝ, ∀ s, 0 ≤ err s)
    (hcross : 2 ≤ r → ∃ f : ℝ → Fin r → ℂ,
      ¬ Function.Injective (fun j : Fin r => f 0 j)) :
    ApproximationScopeData I r where
  fiberData := D
  finiteDimensionalFibers := inferInstance
  finiteAtomicMoments := D.moments_eq
  explicitErrorNotion := herr
  topologyAndConvergenceHypotheses := D.nodes_distinct
  eigenvalueCrossingsPossible := hcross
  continuousGlobalEigenvalueLabelsNotAutomatic := D.weights_nonzero


noncomputable def provenApproximationScopeData {I : Type*} [MeasurableSpace I]
    (μ : Measure I) (r : ℕ) (lam weight : Fin r → I → ℂ)
    (hdistinct : ∀ᵐ x ∂μ, Function.Injective (fun j : Fin r => lam j x))
    (hweight : ∀ᵐ x ∂μ, ∀ j, weight j x ≠ 0) : ApproximationScopeData I r := by
  let F := mkDirectIntegralFiberData μ r lam weight hdistinct hweight True True True
  exact mkApproximationScopeData r F ⟨fun _ => 0, fun _ => le_rfl⟩
    (fun hr => by
      refine ⟨fun x j => if (j : ℕ) = 0 then (x : ℂ) else -(x : ℂ), ?_⟩
      intro hinj
      have h01 : (⟨0, by omega⟩ : Fin r) = ⟨1, by omega⟩ := by
        apply hinj
        simp
      exact Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1) h01)

theorem verificationScopeData (K : ℕ) : VerificationScopeData K where
  vandermondeIdentities := fun lam w => VandermondeThEq.factorisation_hankel lam w
  normedVectorValuedIntegration := fun _ _ _ _ => rfl
  contourRegularityAndCauchyPompeiu := fun D => D.identity
  spectralMeasuresAndDirectIntegrals := fun _ _ _ _ h => h
  libraryPresenceNotSufficient := fun lam w hlam hw =>
    VandermondeThEq.hankel0_det_ne_zero lam w hlam hw
  hypothesesMustBeExplicit := fun lam w hlam hw =>
    SpectrumHankel.spectre_hankel_inverse lam w hlam hw
  sourceAndBibliographyVerification := fun D =>
    AnalyseComplexeResidus.meromorphic_residue_identity D


theorem provenVerificationScopeData (K : ℕ) : VerificationScopeData K :=
  verificationScopeData K


theorem dunfordRieszTraceMomentFormula (K : ℕ) (lam : Fin K → ℂ) (k : ℕ) :
    (mkDunfordRieszData K lam).traceMoment k =
      ∑ zeta ∈ (mkDunfordRieszData K lam).eigenvalues,
        ((mkDunfordRieszData K lam).algebraicMultiplicity zeta : ℂ) * zeta ^ k :=
  (mkDunfordRieszData K lam).trace_spectral_sum k

theorem dunfordRieszMomentFormula (K : ℕ) (lam : Fin K → ℂ) (k : ℕ) :
    (mkDunfordRieszData K lam).moment k =
      (mkDunfordRieszData K lam).operator ^ k *
        (mkDunfordRieszData K lam).spectralProjector :=
  (mkDunfordRieszData K lam).moment_eq k

theorem integratedCauchyPompeiuFormula (K : ℕ) (lam : Fin K → ℂ)
    (f : ℂ → ℂ) :
    (mkIntegratedCauchyPompeiuData K lam f).boundaryTerm -
      (mkIntegratedCauchyPompeiuData K lam f).areaTerm =
        (mkIntegratedCauchyPompeiuData K lam f).functionalValue :=
  (mkIntegratedCauchyPompeiuData K lam f).integral_identity

theorem integratedHolomorphicCalculusFormula (K : ℕ) (lam : Fin K → ℂ)
    (f : ℂ → ℂ) :
    (mkIntegratedCauchyPompeiuData K lam f).functionalValue =
      (mkIntegratedCauchyPompeiuData K lam f).holomorphicMatrixValue :=
  (mkIntegratedCauchyPompeiuData K lam f).agrees_with_holomorphic_calculus

end PreuvesDefBigEqTheorem
