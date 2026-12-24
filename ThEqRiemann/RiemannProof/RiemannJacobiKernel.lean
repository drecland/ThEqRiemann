import Mathlib

/-!
The Jacobi-theta kernel used in the shifted Riemann xi representation.

This file contains the kernel definitions and their definitional series
identity.  The analytic estimates and xi integral representation still need
to be supplied before this file can discharge the declarations consumed by
RiemannDefinition.lean.
-/
namespace RiemannJacobi

open Set Complex

noncomputable def riemannPhiTerm (n : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u) -
    3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u)) *
    Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))

/-- The real-valued theta kernel in the shifted xi representation. -/
noncomputable def riemannPhi (u : ℝ) : ℝ :=
  ∑' n : ℕ, riemannPhiTerm n u

/-- The standard Jacobi-theta kernel, normalized for the shifted xi function. -/
noncomputable def Jacobi_theta_kernel (u : ℝ) : ℝ :=
  2 * riemannPhi u

theorem riemannPhi_eq_tsum (u : ℝ) :
    riemannPhi u = ∑' n : ℕ, riemannPhiTerm n u := by
  rfl

theorem Jacobi_theta_kernel_eq_two_mul_riemannPhi (u : ℝ) :
    Jacobi_theta_kernel u = 2 * riemannPhi u := by
  rfl

end RiemannJacobi
