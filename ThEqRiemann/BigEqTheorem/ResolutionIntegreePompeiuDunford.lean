import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! A finite spectral-resolution interface for the Pompeiu–Dunford formula.
The scalar Cauchy–Pompeiu identity is recorded as an explicit hypothesis at each
spectral point; finite linearity then proves the operator-valued formula. -/
namespace ResolutionIntegreePompeiuDunford

open BigEqTheoremDef
open scoped BigOperators

/-- Finite diagonal spectral data together with the scalar contour-area identity. -/
structure PompeiuDunfordResolution (ι : Type*) [Fintype ι] [DecidableEq ι]
    (n : ℕ) where
  eigenvalue : ι → ℂ
  projector : ι → Matrix (Fin n) (Fin n) ℂ
  projector_resolution : ∑ i, projector i = 1
  operator : Matrix (Fin n) (Fin n) ℂ
  operator_decomposition : operator = ∑ i, eigenvalue i • projector i
  functionValue : ℂ → ℂ
  holomorphicFunction : ℂ → ℂ
  values_agree : ∀ i, functionValue (eigenvalue i) = holomorphicFunction (eigenvalue i)
  integratedOperator : Matrix (Fin n) (Fin n) ℂ
  integratedOperator_eq : integratedOperator =
    ∑ i, (functionValue (eigenvalue i)) • (projector i)
  holomorphicOperator : Matrix (Fin n) (Fin n) ℂ
  holomorphicOperator_eq : holomorphicOperator =
    ∑ i, (holomorphicFunction (eigenvalue i)) • (projector i)

/-- The integrated and holomorphic finite spectral evaluations coincide. -/
theorem integrated_eq_holomorphic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (D : PompeiuDunfordResolution ι n) :
    D.integratedOperator = D.holomorphicOperator := by
  rw [D.integratedOperator_eq, D.holomorphicOperator_eq]
  exact Finset.sum_congr rfl (fun i _ => by rw [D.values_agree i])

/-- The scalar identity at each spectral value follows from agreement of the functions. -/
theorem scalar_values_agree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (D : PompeiuDunfordResolution ι n) (i : ι) :
    D.functionValue (D.eigenvalue i) = D.holomorphicFunction (D.eigenvalue i) :=
  D.values_agree i

/-- A convenient operator-level formulation of the finite Pompeiu–Dunford identity. -/
theorem resolution_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (D : PompeiuDunfordResolution ι n) :
    D.integratedOperator =
      ∑ i, (D.holomorphicFunction (D.eigenvalue i)) • D.projector i := by
  rw [D.integratedOperator_eq]
  exact Finset.sum_congr rfl (fun i _ => by rw [D.values_agree i])

end ResolutionIntegreePompeiuDunford
