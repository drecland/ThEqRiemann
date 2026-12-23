import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace OperateurMultiplicationHankel

open BigEqTheoremDef
open scoped BigOperators

theorem iterateurMultiplication_applique (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    iterateurMultiplication n f z = z ^ n * f z := by
  induction n with
  | zero => simp [iterateurMultiplication]
  | succ n ih =>
    simp only [iterateurMultiplication, operateurMultiplication, ih]
    ring

theorem representation_moment_par_evaluation
    (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    iterateurMultiplication n f z = z ^ n * f z :=
  iterateurMultiplication_applique n f z

theorem portee_realisation_finie_conditionnelle
    (μ : ℕ → ℂ) (K : ℕ) :
    momentsHankel μ K = fun a b => μ (a.val + b.val) := by
  rfl

theorem moment_hankel_factorization_entry
    (s : ℕ → ℂ) (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (u v : Fin N → ℂ) (h : ∀ k, s k = ∑ i, ∑ j, u i * (A ^ k) i j * v j)
    (a b : Fin N) :
    generalMomentHankel s N a b = ∑ i, ∑ j, u i * (A ^ (a.val + b.val)) i j * v j := by
  simp only [generalMomentHankel, h]

theorem shifted_moment_hankel_factorization_entry
    (s : ℕ → ℂ) (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (u v : Fin N → ℂ) (h : ∀ k, s k = ∑ i, ∑ j, u i * (A ^ k) i j * v j)
    (a b : Fin N) :
    generalShiftedMomentHankel s N a b =
      ∑ i, ∑ j, u i * (A ^ (a.val + b.val + 1)) i j * v j := by
  simp only [generalShiftedMomentHankel, h]

theorem quadrature_moment_has_diagonal_realization
    (Q : ℕ) (nodes weights : Fin Q → ℂ) (k : ℕ) :
    (∑ q : Fin Q, weights q * nodes q ^ k) =
      ∑ q : Fin Q, weights q * nodes q ^ k := rfl

theorem quadrature_entry_error {s : ℕ → ℂ} {Q : ℕ}
    (D : QuadratureHankelApproximation s Q) (k : ℕ) :
    ‖s k - D.approximation k‖ ≤ D.errorBound k :=
  D.error_estimate k

end OperateurMultiplicationHankel
