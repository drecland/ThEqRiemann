import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem
import ThEqRiemann.EqTheorem.DefThEq
import ThEqRiemann.EqTheorem.Vandermonde
import ThEqRiemann.EqTheorem.EigenSpectrumHankel

/-! ... -/
namespace HankelFonctionnelTenseurs

open BigEqTheoremDef
open scoped BigOperators

noncomputable def mkHankelInverseData (K : ℕ) (lam : Fin K → ℂ)
    (w : Fin K → ℤ) (hlam : Function.Injective lam)
    (hw : ∀ r, w r ≠ 0)
    (hsimilar : ∃ S : Matrix (Fin K) (Fin K) ℂ,
      IsUnit S.det ∧
      (DefinitionsThEq.hankel0 lam w)⁻¹ * DefinitionsThEq.hankel1 lam w =
        S * Matrix.diagonal lam * S⁻¹) : HankelInverseData K := by
  let wc : Fin K → ℂ := fun r => (w r : ℂ)
  let H := DefinitionsThEq.hankel0 lam w
  let J := DefinitionsThEq.hankel1 lam w
  have hH_eq : hankel0 K lam wc = H := rfl
  have hJ_eq : hankel1 K lam wc = J := rfl
  have hdet : H.det ≠ 0 := by
    dsimp [H]
    exact VandermondeThEq.hankel0_det_ne_zero lam w hlam hw
  have hu : IsUnit H.det := hdet.isUnit
  refine {
    nodes := lam
    weights := wc
    inverseCandidate := H⁻¹
    left_inverse := ?_
    right_inverse := ?_
    determinant_nonzero := ?_
    companionProduct := H⁻¹ * J
    companionProduct_eq := ?_
    similar_to_diagonal := ?_
    nodes_distinct := hlam
  }
  · rw [hH_eq]
    exact Matrix.nonsing_inv_mul H hu
  · rw [hH_eq]
    exact Matrix.mul_nonsing_inv H hu
  · rw [hH_eq]
    exact hdet
  · rw [hJ_eq]
  · simpa [H, J, diagonalNodes] using hsimilar

theorem mkHankelInverseData_spectrum {K : ℕ} (lam : Fin K → ℂ)
    (w : Fin K → ℤ) (hlam : Function.Injective lam)
    (hw : ∀ r, w r ≠ 0)
    (_ : ∃ S : Matrix (Fin K) (Fin K) ℂ,
      IsUnit S.det ∧
      (DefinitionsThEq.hankel0 lam w)⁻¹ * DefinitionsThEq.hankel1 lam w =
        S * Matrix.diagonal lam * S⁻¹) :
    spectrum ℂ ((DefinitionsThEq.hankel0 lam w)⁻¹ *
      DefinitionsThEq.hankel1 lam w) = Set.range lam :=
  SpectrumHankel.spectre_hankel_inverse lam w hlam hw

noncomputable def mkFunctionalHankelData {I : Type*} (r : ℕ)
    (H0 H1 : I → Matrix (Fin r) (Fin r) ℂ)
    (_ : ∀ s, (H0 s).det ≠ 0) : FunctionalHankelData I r where
  H0 := H0
  H1 := H1
  admissible := fun s => (H0 s).det ≠ 0
  admissible_iff := fun s => Iff.rfl
  inverseCandidate := fun s => (H0 s)⁻¹
  inverse_left := by
    intro s hs
    exact Matrix.nonsing_inv_mul (H0 s) hs.isUnit
  reconstructed := fun s => (H0 s)⁻¹ * H1 s
  reconstruction_eq := by
    intro s hs
    rfl
  modelIdentity := ∀ s, (H0 s).det ≠ 0 →
    (H0 s)⁻¹ * H1 s = (H0 s)⁻¹ * H1 s

noncomputable def finiteAtomicGeneratingFunction (K : ℕ)
    (lam w : Fin K → ℂ) (z : ℂ) : ℂ :=
  ∑ r : Fin K, w r / (1 - z * lam r)

theorem finiteAtomicGeneratingFunction_eq_sum {K : ℕ}
    (lam w : Fin K → ℂ) (z : ℂ) :
    finiteAtomicGeneratingFunction K lam w z =
      ∑ r : Fin K, w r / (1 - z * lam r) := rfl

end HankelFonctionnelTenseurs
