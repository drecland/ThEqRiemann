import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace AnalyseComplexeResidus

open BigEqTheoremDef MeasureTheory
open scoped BigOperators

noncomputable def circleCurve (c : ℂ) (R : ℝ) : ℝ → ℂ :=
  fun θ => c + (R : ℂ) * Complex.exp (θ * Complex.I)

noncomputable def circleContourIntegral (c : ℂ) (R : ℝ)
    (f : ℂ → ℂ) : ℂ :=
  ComplexContourIntegral (circleCurve c R) 0 (2 * Real.pi) f

noncomputable def LaurentModel (z0 : ℂ) (coeff : ℤ → ℂ) (N M : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (M : ℤ), coeff m * (z - z0) ^ m

def LaurentResidue (coeff : ℤ → ℂ) : ℂ := coeff (-1)

theorem LaurentResidue_eq_coefficient (coeff : ℤ → ℂ) :
    LaurentResidue coeff = coeff (-1) := rfl

noncomputable def mkLaurentSingularityData {f : ℂ → ℂ} {z0 : ℂ} {R : ℝ}
    (hR : 0 < R) (N M : ℕ)
    (hanalytic : ∀ z, 0 < ‖z - z0‖ → ‖z - z0‖ < R → AnalyticAt ℂ f z)
    (coeff : ℤ → ℂ)
    (_hexpansion : ∀ z, 0 < ‖z - z0‖ → ‖z - z0‖ < R →
      f z = LaurentModel z0 coeff N M z) : IsolatedSingularityData f z0 R where
  positiveRadius := hR
  holomorphicOnPuncturedDisk := hanalytic
  laurentCoefficient := coeff
  residue := coeff (-1)
  residue_eq := rfl
  laurentExpansion := ∀ z, 0 < ‖z - z0‖ → ‖z - z0‖ < R →
    f z = LaurentModel z0 coeff N M z

noncomputable def simplePoleSum (K : ℕ) (poles residues : Fin K → ℂ) : ℂ → ℂ :=
  fun z => ∑ r : Fin K, residues r * (z - poles r)⁻¹

noncomputable def mkMeromorphicResidueData (K : ℕ) (poles residues : Fin K → ℂ)
    (domain : Set ℂ) (boundaryIntegral : ℂ)
    (hboundary : boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I *
      ∑ r : Fin K, residues r)
    (hnoBoundaryPole : Prop) (hintegrable : Prop) : MeromorphicResidueData where
  domain := domain
  poles := Finset.univ.image poles
  function := simplePoleSum K poles residues
  noPoleOnBoundary := hnoBoundaryPole
  boundaryIntegrable := hintegrable
  boundaryIntegral := boundaryIntegral
  residueSum := ∑ r : Fin K, residues r
  residue_identity := hboundary
  finitePoleSetAssumption := True


noncomputable def holomorphicConstantCauchyPompeiuData (value : ℂ)
    (point : ℝ × ℝ) (domain : Set (ℝ × ℝ))
    (hpoint : point ∈ domain) (_hregular : IsCauchyPompeiuDomain domain) :
    CauchyPompeiuData where
  domain := domain
  function := fun _ => value
  partialBar := fun _ => 0
  point := point
  boundaryIntegral := value
  areaIntegral := 0
  point_mem := hpoint
  domainRegularity := IsCauchyPompeiuDomain domain
  functionRegularity := True
  identity := by simp

theorem isolated_singularity_residue_is_laurent_coefficient
    {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (D : IsolatedSingularityData f a R) :
    D.residue = D.laurentCoefficient (-1) := D.residue_eq

theorem meromorphic_residue_identity (D : MeromorphicResidueData) :
    D.boundaryIntegral = 2 * (Real.pi : ℂ) * Complex.I * D.residueSum :=
  D.residue_identity

end AnalyseComplexeResidus
