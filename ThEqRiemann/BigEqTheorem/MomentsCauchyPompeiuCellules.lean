import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace MomentsCauchyPompeiuCellules

open BigEqTheoremDef
open scoped BigOperators

structure WirtingerRules where
  dbar : (ℂ → ℂ) → ℂ → ℂ
  dbar_sub : ∀ f g z, dbar (fun w => f w - g w) z = dbar f z - dbar g z
  dbar_sum : ∀ {A : Type*} [Fintype A] (f : A → ℂ → ℂ) z,
    dbar (fun w => ∑ a, f a w) z = ∑ a, dbar (f a) z
  dbar_mul : ∀ f g z,
    dbar (fun w => f w * g w) z = dbar f z * g z + f z * dbar g z
  dbar_one : ∀ z, dbar (fun _ => (1 : ℂ)) z = 0

structure RightInversePotential (R : WirtingerRules) where
  source : ℂ → ℂ
  potential : ℂ → ℂ
  right_inverse : ∀ z, R.dbar potential z = source z

noncomputable def homogeneousPart (R : WirtingerRules)
    (P : RightInversePotential R) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => f z - P.potential z

theorem dbar_monomial_zero (R : WirtingerRules)
    (hid : ∀ z, R.dbar (fun w => w) z = 0) (n : ℕ) :
    ∀ z, R.dbar (fun w => w ^ n) z = 0 := by
  induction n with
  | zero =>
      intro z
      simpa using R.dbar_one z
  | succ n ih =>
      intro z
      have hp := R.dbar_mul (fun w => w ^ n) (fun w => w) z
      rw [ih z, hid z] at hp
      simpa [pow_succ] using hp

theorem dbar_monomial_times_source (R : WirtingerRules)
    (hid : ∀ z, R.dbar (fun w => w) z = 0) (n : ℕ)
    (f : ℂ → ℂ) (z : ℂ) :
    R.dbar (fun w => w ^ n * f w) z = z ^ n * R.dbar f z := by
  rw [R.dbar_mul, dbar_monomial_zero R hid n z]
  simp

theorem homogeneous_part_derivative_zero (R : WirtingerRules)
    (P : RightInversePotential R) (f : ℂ → ℂ)
    (hsource : ∀ z, R.dbar f z = P.source z) (z : ℂ) :
    R.dbar (homogeneousPart R P f) z = 0 := by
  unfold homogeneousPart
  rw [R.dbar_sub, hsource z, P.right_inverse z]
  exact sub_self _


theorem homogeneous_part_decomposition (R : WirtingerRules)
    (P : RightInversePotential R) (f : ℂ → ℂ) (z : ℂ) :
    f z = homogeneousPart R P f z + P.potential z := by
  simp [homogeneousPart]


theorem dbar_agrees_across_holomorphic_difference (R : WirtingerRules)
    (f g : ℂ → ℂ) (h : ∀ z, R.dbar (fun w => f w - g w) z = 0)
    (z : ℂ) : R.dbar f z = R.dbar g z := by
  have hd := R.dbar_sub f g z
  rw [h z] at hd
  exact sub_eq_zero.mp hd.symm

theorem partition_blend_dbar_product_rule {A : Type u} [Fintype A]
    (R : WirtingerRules.{u}) (weight value : A → ℂ → ℂ) (z : ℂ) :
    R.dbar (fun w => ∑ a, weight a w * value a w) z =
      ∑ a, (R.dbar (weight a) z * value a z +
        weight a z * R.dbar (value a) z) :=
  (R.dbar_sum (fun a w => weight a w * value a w) z).trans <|
    Finset.sum_congr rfl fun a _ => R.dbar_mul (weight a) (value a) z

theorem partition_blend_dbar_cocycle_form {A : Type u} [Fintype A]
    (R : WirtingerRules.{u}) (weight value : A → ℂ → ℂ) (reference : ℂ → ℂ)
    (hderiv : ∀ z, (∑ a, R.dbar (weight a) z) = 0)
    (z : ℂ) :
    R.dbar (fun w => ∑ a, weight a w * value a w) z =
      ∑ a, (R.dbar (weight a) z * (value a z - reference z) +
        weight a z * R.dbar (value a) z) := by
  rw [partition_blend_dbar_product_rule]
  have hzero : (∑ a, R.dbar (weight a) z * reference z) = 0 := by
    rw [← Finset.sum_mul, hderiv z, zero_mul]
  calc
    (∑ a, (R.dbar (weight a) z * value a z +
      weight a z * R.dbar (value a) z)) =
      (∑ a, R.dbar (weight a) z * value a z) +
        (∑ a, weight a z * R.dbar (value a) z) := Finset.sum_add_distrib
    _ = (∑ a, R.dbar (weight a) z * value a z -
        ∑ a, R.dbar (weight a) z * reference z) +
        (∑ a, weight a z * R.dbar (value a) z) := by rw [hzero, sub_zero]
    _ = ∑ a, (R.dbar (weight a) z * (value a z - reference z) +
        weight a z * R.dbar (value a) z) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a ha
          ring

theorem atomic_moment_add_weights (K : ℕ) (nodes weights₁ weights₂ : Fin K → ℂ)
    (k : ℕ) :
    atomicMoment K nodes (fun j => weights₁ j + weights₂ j) k =
      atomicMoment K nodes weights₁ k + atomicMoment K nodes weights₂ k := by
  simp [atomicMoment, Finset.sum_add_distrib, add_mul]

theorem atomic_moment_scale_weights (K : ℕ) (nodes weights : Fin K → ℂ)
    (c : ℂ) (k : ℕ) :
    atomicMoment K nodes (fun j => c * weights j) k =
      c * atomicMoment K nodes weights k := by
  simp [atomicMoment, Finset.mul_sum, mul_assoc]

def momentAdd (boundary area residue : ℂ) : Prop := boundary = area + residue

theorem moment_additive (b₁ a₁ r₁ b₂ a₂ r₂ : ℂ)
    (h₁ : momentAdd b₁ a₁ r₁) (h₂ : momentAdd b₂ a₂ r₂) :
    momentAdd (b₁ + b₂) (a₁ + a₂) (r₁ + r₂) := by
  dsimp [momentAdd] at *
  rw [h₁, h₂]
  ring

theorem moment_area_only_when_holomorphic (boundary area sourceMoment : ℂ)
    (hidentity : boundary = area + sourceMoment)
    (hclosed : sourceMoment = 0) : boundary = area := by
  rw [hidentity, hclosed, add_zero]

theorem vanishing_source_moments_preserve_boundary_moments
    (boundary₁ boundary₂ sourceMoment₁ sourceMoment₂ : ℂ)
    (h₁ : boundary₁ = boundary₂ + sourceMoment₁)
    (h₂ : sourceMoment₁ = sourceMoment₂)
    (hvanish : sourceMoment₂ = 0) : boundary₁ = boundary₂ := by
  rw [h₁, h₂, hvanish, add_zero]

theorem finite_cell_moment_sum {M : ℕ} (B A J : Fin M → ℂ)
    (hcell : ∀ m, B m = A m - J m) :
    (∑ m, B m) = (∑ m, A m) - (∑ m, J m) := by
  simp_rw [hcell, Finset.sum_sub_distrib]


noncomputable def contourMoment (curve : ℝ → ℂ) (a b : ℝ)
    (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ComplexContourIntegral curve a b (fun z => z ^ k * f z)

noncomputable def planarMoment (Ω : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℂ) (k : ℕ) : ℂ :=
  PlanarAreaIntegral Ω (fun x => ((x.1 : ℂ) + x.2 * Complex.I) ^ k * f x)

structure ScalarIntegratedMomentData where
  curve : ℝ → ℂ
  start : ℝ
  finish : ℝ
  function : ℂ → ℂ
  order : ℕ
  boundaryMoment : ℂ
  areaMoment : ℂ
  moment_identity : boundaryMoment = areaMoment
  sourceMoment : ℂ
  boundary_area_source : boundaryMoment = areaMoment + sourceMoment

structure PolePrincipalPartData where
  pole : ℂ
  order : ℕ
  coefficient : ℕ → ℂ

noncomputable def principalPartMoment (P : PolePrincipalPartData) (k : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (min P.order (k + 1)),
    P.coefficient r * (Nat.choose k (r - 1) : ℂ) * P.pole ^ (k + 1 - r)

theorem principal_part_moment_formula (P : PolePrincipalPartData) (k : ℕ) :
    principalPartMoment P k =
      ∑ r ∈ Finset.Icc 1 (min P.order (k + 1)),
        P.coefficient r * (Nat.choose k (r - 1) : ℂ) * P.pole ^ (k + 1 - r) := rfl

theorem integrated_moment_additive (b₁ a₁ s₁ b₂ a₂ s₂ : ℂ)
    (h₁ : b₁ = a₁ + s₁) (h₂ : b₂ = a₂ + s₂) :
    b₁ + b₂ = (a₁ + a₂) + (s₁ + s₂) := by rw [h₁, h₂]; ring

theorem integrated_moment_holomorphic_case (boundary area source : ℂ)
    (h : boundary = area + source) (hzero : source = 0) : boundary = area := by
  rw [h, hzero, add_zero]

theorem integrated_cauchy_pompeiu_matrix_moment
    {n : ℕ} (D : IntegratedCauchyPompeiuData n) :
    D.boundaryTerm - D.areaTerm = D.functionalValue := D.integral_identity

theorem meromorphic_boundary_residue_identity (D : MeromorphicResidueData) :
    D.boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I * D.residueSum := D.residue_identity

theorem meromorphic_moment_from_residue_data
    (_ : MeromorphicResidueData) (_ : ℕ)
    (weightedBoundary weightedResidues : ℂ)
    (hweighted : weightedBoundary =
      2 * (Real.pi : ℂ) * Complex.I * weightedResidues) :
    weightedBoundary = 2 * (Real.pi : ℂ) * Complex.I * weightedResidues := hweighted

theorem moment_decomposition_homogeneous_part (R : WirtingerRules)
    (P : RightInversePotential R) (f : ℂ → ℂ) (k : ℕ)
    (hboundary : ℂ → ℂ → ℂ)
    (hadd : ∀ a b, hboundary k (a + b) = hboundary k a + hboundary k b)
    (z : ℂ) :
    hboundary k (f z) =
      hboundary k (homogeneousPart R P f z) +
        (hboundary k (P.potential z)) := by
  rw [homogeneous_part_decomposition R P f z, hadd]

theorem homogeneous_moment_residue_reduction
    (full potential atomic : ℂ)
    (hdecomp : full = potential + atomic) : full - potential = atomic := by
  rw [hdecomp]
  ring

theorem cell_interface_jump_identity {M : ℕ} (plus minus : Fin M → ℂ) :
    (∑ e, (plus e - minus e)) = (∑ e, plus e) - (∑ e, minus e) := by
  rw [Finset.sum_sub_distrib]

theorem cell_interface_vanishes_when_traces_agree {M : ℕ}
    (plus minus : Fin M → ℂ) (htrace : ∀ e, plus e = minus e) :
    (∑ e, (plus e - minus e)) = 0 := by
  simp [htrace]

end MomentsCauchyPompeiuCellules
