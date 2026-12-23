import Mathlib
import ThEqRiemann.BigEqTheorem.DefBigEqTheorem

/-! ... -/
namespace AtlasRecollementCousin

open BigEqTheoremDef
open scoped BigOperators

variable {A : Type*}

theorem compatible_gluing_restricts {D : CompatibleLocalAtlas A}
    {a : A} {z : ℂ} (hz : z ∈ D.domain) (ha : z ∈ D.patch a) :
    gluedLocalValue D z = D.localValue a z :=
  gluedLocalValue_eq_local D hz ha

theorem compatible_gluing_unique {D : CompatibleLocalAtlas A}
    (g : ℂ → ℂ) (hg : ∀ a z, z ∈ D.patch a → g z = D.localValue a z) :
    ∀ z, z ∈ D.domain → gluedLocalValue D z = g z :=
  gluedLocalValue_unique D g hg

structure CountablyPresentedCover (Ω : Set ℂ) where
  patch : ℕ → Set ℂ
  covers : Ω ⊆ ⋃ n, patch n

theorem countably_presented_subcover {Ω : Set ℂ}
    (D : CountablyPresentedCover Ω) :
    ∃ J : Set ℕ, J.Countable ∧ Ω ⊆ ⋃ n ∈ J, D.patch n := by
  refine ⟨Set.univ, Set.countable_univ, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (D.covers hz)
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨Set.mem_univ n, hn⟩⟩

def additiveDifferenceCocycle {A : Type*} (f : A → ℂ → ℂ) :
    A → A → ℂ → ℂ := fun i j z => f i z - f j z

theorem difference_cocycle_identity {A : Type*} (f : A → ℂ → ℂ)
    (i j k : A) (z : ℂ) :
    additiveDifferenceCocycle f i j z + additiveDifferenceCocycle f j k z =
      additiveDifferenceCocycle f i k z := by
  simp [additiveDifferenceCocycle]

theorem difference_cocycle_diagonal {A : Type*} (f : A → ℂ → ℂ)
    (i : A) (z : ℂ) : additiveDifferenceCocycle f i i z = 0 := by
  simp [additiveDifferenceCocycle]

theorem difference_cocycle_antisymmetric {A : Type*} (f : A → ℂ → ℂ)
    (i j : A) (z : ℂ) :
    additiveDifferenceCocycle f j i z = -additiveDifferenceCocycle f i j z := by
  simp [additiveDifferenceCocycle]

theorem partition_blend_identity {A : Type*} [Fintype A]
    (D : FinitePartitionBlend A) (z : ℂ) :
    partitionBlend D z =
      ∑ a ∈ (Finset.univ : Finset A), D.weight a z * D.localValue a z := by
  simp [partitionBlend]

theorem interpolation_from_partition {A : Type*} [Fintype A]
    (D : FinitePartitionBlend A) (z y : ℂ)
    (hlocal : ∀ a, D.weight a z ≠ 0 → D.localValue a z = y) :
    partitionBlend D z = y :=
  partitionBlend_interpolates D z y hlocal


structure CountableBasisRefinement {X : Type*} [TopologicalSpace X]
    (Ω : Set X) (U : ℕ → Set X) where
  basis : ℕ → Set X
  point_refinement : ∀ x, x ∈ Ω → ∃ n, x ∈ basis n
  refinement_cover : ∀ n, ∃ i, basis n ⊆ U i

theorem countable_subcover_from_basis {X : Type*} [TopologicalSpace X]
    {Ω : Set X} {U : ℕ → Set X} (D : CountableBasisRefinement Ω U) :
    ∃ J : Set ℕ, J.Countable ∧ Ω ⊆ ⋃ i ∈ J, U i := by
  let selected : ℕ → ℕ := fun n => Classical.choose (D.refinement_cover n)
  refine ⟨Set.range selected, Set.countable_range selected, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := D.point_refinement x hx
  have hsubset := Classical.choose_spec (D.refinement_cover n)
  have hxU : x ∈ U (selected n) := hsubset hn
  exact Set.mem_iUnion.mpr ⟨selected n, Set.mem_iUnion.mpr ⟨⟨n, rfl⟩, hxU⟩⟩

theorem compact_finite_subcover {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, K ⊆ ⋃ i ∈ (s : Set ι), U i := by
  exact hK.elim_finite_subcover U hopen hcover

noncomputable def cousinCorrection {A : Type*} [Fintype A]
    (weight localValue : A → ℂ → ℂ) (i : A) : ℂ → ℂ :=
  fun z => ∑ j, weight j z * (localValue i z - localValue j z)

theorem cousin_correction_difference {A : Type*} [Fintype A]
    (weight localValue : A → ℂ → ℂ)
    (hsum : ∀ z, (∑ j, weight j z) = 1) (i j : A) (z : ℂ) :
    cousinCorrection weight localValue i z - cousinCorrection weight localValue j z =
      localValue i z - localValue j z := by
  unfold cousinCorrection
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ x, (weight x z * (localValue i z - localValue x z) -
      weight x z * (localValue j z - localValue x z))) =
      ∑ x, weight x z * (localValue i z - localValue j z) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
    _ = (∑ x, weight x z) * (localValue i z - localValue j z) := by
      rw [← Finset.sum_mul]
    _ = localValue i z - localValue j z := by rw [hsum z, one_mul]

theorem cousin_corrected_locals_agree {A : Type*} [Fintype A]
    (weight localValue : A → ℂ → ℂ)
    (hsum : ∀ z, (∑ j, weight j z) = 1) (i j : A) (z : ℂ) :
    localValue i z - cousinCorrection weight localValue i z =
      localValue j z - cousinCorrection weight localValue j z := by
  have h := cousin_correction_difference weight localValue hsum i j z
  linear_combination -h

theorem partition_blend_interpolates_at_nodes {A : Type*} [Fintype A]
    (D : FinitePartitionBlend A) (N : ℕ) (nodes values : Fin N → ℂ)
    (hlocal : ∀ m a, D.weight a (nodes m) ≠ 0 → D.localValue a (nodes m) = values m) :
    ∀ m, partitionBlend D (nodes m) = values m := by
  intro m
  exact partitionBlend_interpolates D (nodes m) (values m) (hlocal m)

end AtlasRecollementCousin
