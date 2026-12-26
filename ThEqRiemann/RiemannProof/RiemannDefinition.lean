import Mathlib

/-! -/
namespace RiemannDef

open Set Complex



noncomputable def xi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s

noncomputable def xiEntiere (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + 1 / 2

lemma xi_eq_xiEntiere (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = xiEntiere s := by
  have h1' : (s - 1) ≠ 0 := sub_ne_zero.mpr h1
  have h1'' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold xi xiEntiere
  rw [completedRiemannZeta_eq]
  field_simp
  ring

lemma xi_eq_of_re_pos (s : ℂ) (hs : 0 < s.re) :
    xi s = (1 / 2 : ℂ) * s * (s - 1) * (Gammaℝ s * riemannZeta s) := by
  have h0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hz : riemannZeta s = completedRiemannZeta s / Gammaℝ s :=
    riemannZeta_def_of_ne_zero h0
  have hc : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [hz]; field_simp
  unfold xi
  rw [hc]

lemma xiEntiere_differentiable : Differentiable ℂ xiEntiere := by
  unfold xiEntiere
  have hΛ : Differentiable ℂ completedRiemannZeta₀ :=
    differentiable_completedZeta₀
  fun_prop

lemma xiEntiere_one_sub (s : ℂ) : xiEntiere (1 - s) = xiEntiere s := by
  unfold xiEntiere
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma xi_eq_poly (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + 1 / 2 := by
  have h1' : (s - 1) ≠ 0 := sub_ne_zero.mpr h1
  have h1'' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp
  ring

lemma xi_eq_of_ne (s : ℂ) (_ : s ≠ 0) (h1 : s ≠ 1) :
    xi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  have h1' : (s - 1) ≠ 0 := sub_ne_zero.mpr h1
  have h1'' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold xi
  rw [completedRiemannZeta_eq]

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta_one_sub]
  ring

def RiemannHypothesisXi : Prop :=
  ∀ s : ℂ, xiEntiere s = 0 → s.re = 1 / 2

---------------------------------------------------------------------

noncomputable def xiDecale (z : ℂ) : ℂ := xiEntiere (1 / 2 + z)

noncomputable def integrandeMoment (k : ℕ) (z : ℂ) : ℂ :=
  (-Complex.I * z) ^ k * deriv xiDecale z / xiDecale z

noncomputable def nuMoment (γ : ℝ → ℂ) (k : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) *
    ∫ t in (0:ℝ)..1, deriv γ t * integrandeMoment k (γ t)

---------------------------------------------------------------------

def LambdaZeros : Set ℂ := {γ | xiEntiere (1 / 2 + Complex.I * γ) = 0}

noncomputable def momentTronque
  (E : Finset ℂ) (k : ℕ) : ℂ := ∑ γ ∈ E, γ ^ k

def RiemannHypothesisLambda : Prop := ∀ γ ∈ LambdaZeros, γ.im = 0

lemma riemannXi_iff_lambda : RiemannHypothesisXi ↔ RiemannHypothesisLambda := by
  constructor
  · intro h γ hγ
    have := h _ hγ
    simp [Complex.add_re, Complex.mul_re] at this
    linarith
  · intro h s hs
    have hγ : (-Complex.I * (s - 1 / 2)) ∈ LambdaZeros := by
      unfold LambdaZeros
      simp only [Set.mem_ofPred_eq]
      have : (1 / 2 : ℂ) + Complex.I * (-Complex.I * (s - 1 / 2)) = s := by
        ring_nf; simp [Complex.I_sq]
      rw [this]; exact hs
    have := h _ hγ
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im] at this
    linarith

noncomputable def GLambda (γ : ℂ) : ℂ :=
  xiEntiere (1 / 2 + Complex.I * γ)



-----------------------------------------------------------------------------------------------

open Finset Matrix Polynomial BigOperators ComplexConjugate

noncomputable def momentFusion (E : Finset ℂ) (m : ℂ → ℕ) (k : ℕ) : ℂ :=
  ∑ γ ∈ E, (m γ : ℂ) * γ ^ k

noncomputable def hankelFusion (E : Finset ℂ) (m : ℂ → ℕ) (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => momentFusion E m (i + j)

noncomputable def hankelFusion' (E : Finset ℂ) (m : ℂ → ℕ) (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => momentFusion E m ((i : ℕ) + (j : ℕ))

def MultSymm (m : ℂ → ℕ) : Prop := ∀ γ : ℂ, m (conj γ) = m γ

def ConjStable (E : Finset ℂ) : Prop := ∀ γ ∈ E, conj γ ∈ E

abbrev Idx (E : Finset ℂ) (m : ℂ → ℕ) := Σ γ : E, Fin (m γ)

noncomputable def Tdiag (E : Finset ℂ) (m : ℂ → ℕ) : Matrix (Idx E m) (Idx E m) ℂ :=
  Matrix.diagonal fun p => (p.1 : ℂ)

noncomputable def Tjordan (E : Finset ℂ) (m : ℂ → ℕ) : Matrix (Idx E m) (Idx E m) ℂ :=
  Matrix.of fun p q =>
    if p = q then (p.1 : ℂ)
    else if p.1 = q.1 ∧ (q.2 : ℕ) = (p.2 : ℕ) + 1 then 1 else 0

noncomputable def Nil (E : Finset ℂ) (m : ℂ → ℕ) : Matrix (Idx E m) (Idx E m) ℂ :=
  Tjordan E m - Tdiag E m

noncomputable def polyOf {D : ℕ} (c : Fin D → ℂ) : ℂ[X] :=
  ∑ j : Fin D, C (c j) * X ^ (j : ℕ)

noncomputable def polyTilde {D : ℕ} (c : Fin D → ℂ) : ℂ[X] :=
  ∑ k : Fin D, C (conj (c k)) * X ^ (k : ℕ)

def HankelFusionPosDef (E : Finset ℂ) (m : ℂ → ℕ) (D : ℕ) : Prop :=
  ∀ c : Fin D → ℂ, c ≠ 0 → 0 < (star c ⬝ᵥ
  (hankelFusion' E m D).mulVec c).re

def HankelFusionPosDefReal (E : Finset ℂ) (m : ℂ → ℕ) (D : ℕ) : Prop :=
  ∀ c : Fin D → ℝ, c ≠ 0 →
    0 < (star (fun i => (c i : ℂ)) ⬝ᵥ
    (hankelFusion' E m D).mulVec (fun i => (c i : ℂ))).re

-----------------------------------------------------------------------


structure Exhaustion where
  Λ : Set ℂ
  E : ℕ → Finset ℂ
  D : ℕ → ℕ
  m : ℂ → ℕ
  hD : ∀ N, (E N).card = D N
  hE : ∀ N, ConjStable (E N)
  hm : MultSymm m
  hm_pos : ∀ γ ∈ Λ, 0 < m γ
  hsub : ∀ N, (E N : Set ℂ) ⊆ Λ
  hcov : ∀ γ ∈ Λ, ∃ N, γ ∈ E N

----------------------------------------------------------------------

noncomputable abbrev blockMatrix {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (C : Matrix (Fin q) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks A B C D

noncomputable def schurComplementA {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (C : Matrix (Fin q) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  D - C * A⁻¹ * B

noncomputable def schurComplementD {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (C : Matrix (Fin q) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  A - B * D⁻¹ * C

noncomputable def schurL {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (C : Matrix (Fin q) (Fin p) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 (C * A⁻¹) 1

noncomputable def schurDelta {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ)
    (C : Matrix (Fin q) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks A 0 0 (schurComplementA A B C D)

noncomputable def schurU {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 (A⁻¹ * B) 0 1

---------------------------------------------------------------------

def scal (d : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => d

def bordee {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) (u : Matrix (Fin p) (Fin 1) ℂ) (m : ℂ) :
    Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks M u 0 (scal m)

def diagBordee {p : ℕ} (l : Fin p → ℂ) (lam : ℂ) :
    Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal l) 0 0 (scal lam)

def passage {p : ℕ} (P : Matrix (Fin p) (Fin p) ℂ) (b : Matrix (Fin p) (Fin 1) ℂ)
    (c : Matrix (Fin 1) (Fin p) ℂ) (d : ℂ) :
    Matrix (Fin p ⊕ Fin 1) (Fin p ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks P b c (scal d)

noncomputable def schurScal {p : ℕ} (P : Matrix (Fin p) (Fin p) ℂ) (b : Matrix (Fin p) (Fin 1) ℂ)
    (c : Matrix (Fin 1) (Fin p) ℂ) (d : ℂ) : ℂ :=
  d - (c * P⁻¹ * b) 0 0

structure HypProlong {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) (P : Matrix (Fin p) (Fin p) ℂ)
    (l : Fin p → ℂ) (lam : ℂ) : Prop where
  hP : IsUnit P.det
  hdiag : P⁻¹ * M * P = Matrix.diagonal l
  hlam : ∀ i, l i ≠ lam

---------------------------------------------------------------------

def eqFin (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
  finSumFinEquiv


def versFin {n : ℕ} (A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.reindex (eqFin n) (eqFin n) A

noncomputable def Dn (lam : ℕ → ℂ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun i : Fin (n + 1) => lam i.val)

noncomputable def Mseq (lam : ℕ → ℂ) (u : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) ℂ) :
    (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  | 0 => Matrix.of fun _ _ => lam 0
  | n + 1 => versFin (bordee (Mseq lam u n) (u n) (lam (n + 1)))

noncomputable def bVec (lam : ℕ → ℂ) {n : ℕ} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (un : Matrix (Fin (n + 1)) (Fin 1) ℂ) (lamNew : ℂ) : Matrix (Fin (n + 1)) (Fin 1) ℂ :=
  P * Matrix.diagonal
    (fun i : Fin (n + 1) => (lamNew - lam i.val)⁻¹) * P⁻¹ * un

noncomputable def Pseq (lam : ℕ → ℂ) (u : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) ℂ) :
    (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  | 0 => 1
  | n + 1 =>
      versFin (passage (Pseq lam u n) (bVec lam (Pseq lam u n) (u n) (lam (n + 1))) 0 1)

---------------------------------------------------------------------

def EstUnitriSup {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j : Fin n, j < i → R i j = 0) ∧ (∀ i : Fin n, R i i = 1)

noncomputable def mom {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (n : ℕ) (hn : n ≤ D) (k : ℕ) : ℂ :=
  ∑ i : Fin n, (mult (Fin.castLE hn i) : ℂ) * γ (Fin.castLE hn i) ^ k

noncomputable def hankelN {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (n : ℕ) (hn : n ≤ D) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => mom γ mult n hn (i.val + j.val)

noncomputable def hVec {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (p : ℕ) (hp : p + 1 ≤ D) : Matrix (Fin p) (Fin 1) ℂ :=
  Matrix.of fun i _ => mom γ mult (p + 1) hp (p + i.val)

noncomputable def coinHankel {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (p : ℕ) (hp : p + 1 ≤ D) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j => mom γ mult (p + 1) hp (i.val + j.val)

noncomputable def schurN {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (p : ℕ) (hp : p + 1 ≤ D) : ℂ :=
  mom γ mult (p + 1) hp (2 * p)
    - ((hVec γ mult p hp)ᵀ * (coinHankel γ mult p hp)⁻¹ *
      hVec γ mult p hp) 0 0

---------------------------------------------------------------------


noncomputable def diagZeros {D : ℕ} (γ : Fin D → ℂ) (n : ℕ) (hnD : n ≤ D) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => γ (Fin.castLE hnD i))

noncomputable abbrev bordure {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (p : ℕ) (hp : p + 1 ≤ D) : Matrix (Fin p) (Fin 1) ℂ :=
  hVec γ mult p hp

noncomputable abbrev blocHankel {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (p : ℕ) (hp : p + 1 ≤ D) : Matrix (Fin p) (Fin p) ℂ :=
  coinHankel γ mult p hp

noncomputable abbrev sN {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (p : ℕ) (hp : p + 1 ≤ D) : ℂ :=
  schurN γ mult p hp

noncomputable def blocPrincipal {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (n : ℕ) (hnD : n ≤ D) (k : ℕ) (_ : k ≤ n) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => mom γ mult n hnD (i.val + j.val)

noncomputable def pivotsN {D : ℕ} (γ : Fin D → ℂ) (mult : Fin D → ℕ)
    (n : ℕ) (hnD : n ≤ D) (k : Fin n) : ℂ :=
  (blocPrincipal γ mult n hnD (k.val + 1) (by omega)).det
    / (blocPrincipal γ mult n hnD k.val (by omega)).det

def blocPrinc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) ℂ :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

------------------------------------------------------------------------

noncomputable def momentZ (γ : ℕ → ℂ) (n r : ℕ) : ℂ :=
  ∑ k : Fin n, (γ k) ^ r

noncomputable def hankelZ (γ : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => momentZ γ n ((i : ℕ) + j)

noncomputable def hankelR (τ : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k : Fin n, (τ k) ^ ((i : ℕ) + j)

def HR (γ : ℕ → ℂ) (n : ℕ) : Prop :=
  ∃ τ : ℕ → ℝ, (∀ k < n, γ k = (τ k : ℂ)) ∧
    (∀ i < n, ∀ j < n, i ≠ j → τ i ≠ τ j)

lemma hankelZ_eq_map_hankelR (γ : ℕ → ℂ) (τ : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, γ k = (τ k : ℂ)) :
    hankelZ γ n = (hankelR τ n).map (fun x : ℝ => (x : ℂ)) := by
  ext i j
  simp only [hankelZ, hankelR, momentZ, Matrix.of_apply, Matrix.map_apply]
  push_cast
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [h (k : ℕ) k.isLt]

------------------------------------------------------------------------

def newton (γ : ℕ → ℂ) (m : ℕ → ℕ) (n k : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, (m j : ℂ) * γ j ^ k

def Hn (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p q => newton γ m n (p + q)

def Hn_shift (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun p q => newton γ m n (p + q + 1)

def Delta (γ : ℕ → ℂ) (m : ℕ → ℕ) (n r : ℕ) : ℂ :=
  (Matrix.of fun (p q : Fin r) => newton γ m n (p + q)).det

def Vn (γ : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (j : Fin n) (p : Fin n) => γ (j + 1) ^ (p : ℕ)

lemma Vn_eq_vandermonde (γ : ℕ → ℂ) (n : ℕ) :
    Vn γ n = Matrix.vandermonde (fun j : Fin n => γ ((j : ℕ) + 1)) := by
  ext j p
  simp [Vn, Matrix.vandermonde_apply]

def Mn (m : ℕ → ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j : Fin n => (m ((j : ℕ) + 1) : ℂ)

noncomputable def Cn (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (Hn γ m n)⁻¹ * Hn_shift γ m n

noncomputable def Dn' (γ : ℕ → ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j : Fin n => γ (j + 1)

def bn (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : Fin (n - 1) → ℂ :=
  fun p => newton γ m n (n - 1 + p)

def Hsub (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.of fun p q => newton γ m n (p + q)

noncomputable def Schur (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : ℂ :=
  newton γ m n (2 * n - 2) - (bn γ m n) ⬝ᵥ
  ((Hsub γ m n)⁻¹ *ᵥ (bn γ m n))

noncomputable def PiPoly (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : ℂ[X] :=
  C ((Delta γ m n n)⁻¹) *
    (Matrix.of fun (p : Fin (n + 1)) (q : Fin (n + 1)) =>
      if (p : ℕ) < n then C
      (newton γ m n (p + q)) else (X : ℂ[X]) ^ (q : ℕ)).det


variable (Xi : ℂ → ℂ)

structure ZeroEnumeration (Xi : ℂ → ℂ) (γ : ℕ → ℂ) (m : ℕ → ℕ) : Prop where
  zero_mem   : ∀ n, 1 ≤ n → Xi (γ n) = 0
  injective  : ∀ m n, 1 ≤ m → 1 ≤ n → γ m = γ n → m = n
  exhaustive : ∀ z, Xi z = 0 → ∃ n, 1 ≤ n ∧ γ n = z
  mono_norm  : ∀ m n, 1 ≤ m → m ≤ n → ‖γ m‖ ≤ ‖γ n‖
  palier_strict : ∀ n, 1 ≤ n → ‖γ (n+1)‖ = ‖γ n‖ →
      (γ (n+1) = starRingEnd ℂ (γ n)) ∧ ‖γ (n+2)‖ ≠ ‖γ n‖
  mult_pos   : ∀ n, 1 ≤ n → 1 ≤ m n
  real_one   : (γ 1).im = 0
  real_two   : (γ 2).im = 0
  conj_mult  : ∀ i j, 1 ≤ i → 1 ≤ j → γ j =
    starRingEnd ℂ (γ i) → m j = m i



def HankelPositive (γ : ℕ → ℂ) (m : ℕ → ℕ) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ k, k ≤ 2 * n - 1 → (newton γ m n k).im = 0) ∧
    (∀ r, 1 ≤ r → r ≤ n → 0 <
    (Delta γ m n r).re ∧ (Delta γ m n r).im = 0)

def H2R (m₁ m₂ : ℕ) (g₁ g₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q => (m₁ : ℝ) *
  g₁ ^ ((p : ℕ) + q) + (m₂ : ℝ) * g₂ ^ ((p : ℕ) + q)


noncomputable def momentForm (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) (P : ℂ[X]) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, (m j : ℂ) * P.eval (γ j)

noncomputable def nodalPoly (γ : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.Icc 1 n, (X - C (γ j))

noncomputable def borderMat {R : Type*} [CommRing R] (f : ℂ →+* R)
    (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) (r : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun p q => if (p : ℕ) < n then f
  (newton γ m n (p + q)) else r q

noncomputable def cofac (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) (j : Fin (n + 1)) : ℂ :=
  (-1) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
    ((borderMat (RingHom.id ℂ) γ m n 0).submatrix
      (Fin.last n).succAbove j.succAbove).det

noncomputable def sZero (γ : ℕ → ℂ) (j : ℕ) : ℂ :=
(1 : ℂ) / 2 + Complex.I * γ j


-------------------------------------------------------------------

structure PalierCritique (γ : ℕ → ℂ) (m : ℕ → ℕ) (n₀ : ℕ) : Prop where
  n0_ge       : 3 ≤ n₀
  reels_avant : ∀ j, 1 ≤ j → j < n₀ → (γ j).im = 0
  non_reel    : (γ n₀).im ≠ 0
  conj_zero   : γ (n₀ + 1) = conj (γ n₀)
  mult_pos    : ∀ j, 1 ≤ j → j ≤ n₀ + 1 → 1 ≤ m j
  mult_conj   : m (n₀ + 1) = m n₀
  injectif    : ∀ i j, 1 ≤ i → i ≤ n₀ + 1 → 1 ≤ j → j ≤ n₀ + 1 → γ i = γ j → i = j



--------------------------------------------------------------------

def zerosCritiques : Set ℂ :=
  {s : ℂ | riemannZeta s = 0 ∧ s.re = 1 / 2}

-- the proof of the Hardy-theorem is not in mathlib ---
-- so HardyTheorem is the placeholder
-- to the theorem here.
def HardyTheorem : Prop :=
  Set.Infinite zerosCritiques


--------------------------------------------------------------------

def zerosNonTriviaux : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0}

def Omega (γ : ℕ → ℂ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (sZero γ n).re ≠ 1 / 2}

def zCritEnum (γ : ℕ → ℂ) : Set ℂ :=
  {s : ℂ | ∃ n, 1 ≤ n ∧ (γ n).im = 0 ∧ s = sZero γ n}

def ConjugueSuit (γ : ℕ → ℂ) (m : ℕ → ℕ) (n₀ : ℕ) : Prop :=
  γ (n₀ + 1) = conj (γ n₀) ∧ m (n₀ + 1) = m n₀

def PropagationDefaut (γ : ℕ → ℂ) (n₀ : ℕ) : Prop :=
  ∀ N, n₀ ≤ N → (γ N).im ≠ 0

noncomputable def XiRiemann (z : ℂ) : ℂ := xiDecale (Complex.I * z)

lemma XiRiemann_eq (z : ℂ) :
  XiRiemann z = xiEntiere (1 / 2 + Complex.I * z) := rfl

--------------------------------------------------------------------

def DeuxPremiersZerosReels : Prop :=
  ∃ a b : ℂ, a ≠ b ∧ XiRiemann a = 0 ∧ XiRiemann b = 0 ∧
    a.im = 0 ∧ b.im = 0 ∧ ‖a‖ ≤ ‖b‖ ∧
    ∀ z : ℂ, XiRiemann z = 0 → z ≠ a → z ≠ b → ‖b‖ ≤ ‖z‖

lemma deux_premiers_zeros_reels (hDeux : DeuxPremiersZerosReels) :
    ∃ a b : ℂ, a ≠ b ∧ XiRiemann a = 0 ∧ XiRiemann b = 0 ∧
      a.im = 0 ∧ b.im = 0 ∧ ‖a‖ ≤ ‖b‖ ∧
      ∀ z : ℂ, XiRiemann z = 0 → z ≠ a → z ≠ b → ‖b‖ ≤ ‖z‖ :=
  hDeux

noncomputable def cle (z : ℂ) : ℝ ×ₗ (ℝ ×ₗ ℝ) :=
  toLex (‖z‖, toLex (z.re, z.im))

lemma predecesseurs_finis (S : Set ℂ)
    (hfin : ∀ R : ℝ, (S ∩ Metric.closedBall (0 : ℂ) R).Finite) (z : ℂ) :
    {w | w ∈ S ∧ cle w < cle z}.Finite := by
  refine (hfin ‖z‖).subset ?_
  intro w ⟨hwS, hlt⟩
  refine ⟨hwS, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  unfold cle at hlt
  rcases Prod.Lex.lt_iff.mp hlt with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

noncomputable def rang (S : Set ℂ)
    (hfin : ∀ R : ℝ, (S ∩ Metric.closedBall (0 : ℂ) R).Finite) (z : ℂ) : ℕ :=
  (predecesseurs_finis S hfin z).toFinset.card

def prepend2 (a b : ℂ) (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => a
  | 1 => b
  | n + 2 => g n

@[simp] lemma prepend2_zero (a b : ℂ) (g : ℕ → ℂ) : prepend2 a b g 0 = a := by
  simp [prepend2]

@[simp] lemma prepend2_one (a b : ℂ) (g : ℕ → ℂ) : prepend2 a b g 1 = b := by
  simp [prepend2]

@[simp] lemma prepend2_add_two (a b : ℂ) (g : ℕ → ℂ) (k : ℕ) :
    prepend2 a b g (k + 2) = g k := by
  simp [prepend2]

def ConjAdjacent (γ : ℕ → ℂ) : Prop :=
  ∀ n, 3 ≤ n → 0 < (γ n).im → γ (n + 1) = (starRingEnd ℂ) (γ n)

def ConjStable' (γ : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ) : Prop :=
  ∃ σ : ℕ → ℕ,
    (∀ j ∈ Finset.Icc 1 N, σ j ∈ Finset.Icc 1 N) ∧
    Set.InjOn σ (Finset.Icc 1 N) ∧
    (∀ j ∈ Finset.Icc 1 N, γ (σ j) = (starRingEnd ℂ) (γ j)) ∧
    (∀ j ∈ Finset.Icc 1 N, m (σ j) = m j)

structure ConjCompatible (γ : ℕ → ℂ) (m : ℕ → ℕ) : Prop where
  conj_next : ∀ n₀, 3 ≤ n₀ → (γ n₀).im ≠ 0 → γ (n₀ + 1) = starRingEnd ℂ (γ n₀)
  mult_next : ∀ n₀, 3 ≤ n₀ → (γ n₀).im ≠ 0 → m (n₀ + 1) = m n₀

structure ConjCompatible' (γ : ℕ → ℂ) (m : ℕ → ℕ) : Prop where
  conj_next : ∀ n, 3 ≤ n → (γ n).im ≠ 0 → γ (n - 1) ≠ starRingEnd ℂ (γ n) →
    γ (n + 1) = starRingEnd ℂ (γ n) ∧ m (n + 1) = m n

lemma conjCompatible_imp_conjCompatible' (γ : ℕ → ℂ) (m : ℕ → ℕ)
    (h : ConjCompatible γ m) : ConjCompatible' γ m := by
  refine ⟨?_⟩
  intro n hn him _hprev
  constructor
  · exact h.conj_next n hn him
  · exact h.mult_next n hn him




structure ConfigurationDegenereePaire (γ : ℕ → ℂ) (m : ℕ → ℕ) (n : ℕ) : Prop where
  n_ge_three   : 3 ≤ n
  im_ne_zero   : (γ n).im ≠ 0
  prev_eq_conj : γ (n - 1) = (starRingEnd ℂ) (γ n)
  mult_eq      : m (n - 1) = m n
  mult_pos_n   : 1 ≤ m n
  det_prev_pos : 0 < (Delta γ m (n - 2) (n - 2)).re
  prev_reels   : ∀ k, 1 ≤ k → k ≤ n - 2 → (γ k).im = 0


def HconjFirst (γ : ℕ → ℂ) (m : ℕ → ℕ) : Prop :=
  ∀ n, 3 ≤ n → (γ n).im ≠ 0 →
    (∀ j, 1 ≤ j → j < n → (γ j).im = 0) →
    γ (n + 1) = (starRingEnd ℂ) (γ n) ∧ m (n + 1) = m n

def vecteurMomentLocal (γ : ℕ → ℂ) (j : ℕ) (N : ℕ) : Fin N → ℂ :=
  fun p => (γ j) ^ (p : ℕ)

structure OrdreSpectralIntraPalier (γ : ℕ → ℂ) (m : ℕ → ℕ) : Prop where
  paire_ouverte :
    ∀ n₀ n, 3 ≤ n₀ → n₀ ≤ n → (γ n₀).im ≠ 0 →
      (∀ j, 1 ≤ j → j < n₀ → (γ j).im = 0) →
      Even (n - n₀) → (γ n).im ≠ 0 →
      γ (n + 1) = (starRingEnd ℂ) (γ n) ∧
      m (n + 1) = m n ∧
      γ (n - 1) ≠ (starRingEnd ℂ) (γ n)
  paire_fermee :
    ∀ n₀ n, 3 ≤ n₀ → n₀ ≤ n → (γ n₀).im ≠ 0 →
      (∀ j, 1 ≤ j → j < n₀ → (γ j).im = 0) →
      Odd (n - n₀) → (γ n).im ≠ 0 →
      γ (n - 1) = (starRingEnd ℂ) (γ n)
  pas_reel_apres_paire :
    ∀ n, 3 ≤ n → (γ n).im ≠ 0 →
      γ (n - 1) = (starRingEnd ℂ) (γ n) →
      (γ (n + 1)).im ≠ 0

def seuilSpectral (n₁ : ℕ) : ℕ := max n₁ 3

noncomputable def poleBlocSup (γ : ℕ → ℂ) (n₁ k : ℕ) : ℂ :=
  let z := γ (seuilSpectral n₁ + 2 * k)
  ⟨(k : ℝ), |z.im| + 1⟩

@[simp]
lemma poleBlocSup_im (γ : ℕ → ℂ) (n₁ k : ℕ) :
    (poleBlocSup γ n₁ k).im = |(γ (seuilSpectral n₁ + 2 * k)).im| + 1 := rfl

lemma poleBlocSup_im_pos (γ : ℕ → ℂ) (n₁ k : ℕ) :
    0 < (poleBlocSup γ n₁ k).im := by
  rw [poleBlocSup_im]
  positivity

@[simp]
lemma poleBlocSup_re (γ : ℕ → ℂ) (n₁ k : ℕ) :
    (poleBlocSup γ n₁ k).re = (k : ℝ) := rfl

lemma poleBlocSup_injective (γ : ℕ → ℂ) (n₁ : ℕ) :
    ∀ k₁ k₂, poleBlocSup γ n₁ k₁ = poleBlocSup γ n₁ k₂ → k₁ = k₂ := by
  intro k₁ k₂ h
  have h_re := congrArg Complex.re h
  simp only [poleBlocSup_re, Nat.cast_inj] at h_re
  exact h_re

lemma poleBlocSup_im_ne_zero (γ : ℕ → ℂ) (n₁ k : ℕ) :
    (poleBlocSup γ n₁ k).im ≠ 0 :=
  ne_of_gt (poleBlocSup_im_pos γ n₁ k)

noncomputable def gammaAlign (γ : ℕ → ℂ) (n₁ : ℕ) (n : ℕ) : ℂ :=
  if n < seuilSpectral n₁ then
    ((γ n).re : ℂ)
  else
    let k := (n - seuilSpectral n₁) / 2
    if (n - seuilSpectral n₁) % 2 = 0 then
      poleBlocSup γ n₁ k
    else
      (starRingEnd ℂ) (poleBlocSup γ n₁ k)

def mAlign (m : ℕ → ℕ) (n₁ : ℕ) (n : ℕ) : ℕ :=
  if n < seuilSpectral n₁ then
    m n
  else
    let k := (n - seuilSpectral n₁) / 2
    m (seuilSpectral n₁ + 2 * k)

def CanonicalZeroEnumerationExists : Prop :=
  ∃ (γ : ℕ → ℂ) (m : ℕ → ℕ),
    ZeroEnumeration XiRiemann γ m ∧
    (∀ n, 3 ≤ n → (γ n).im ≠ 0 →
      ((∀ j, 1 ≤ j → j < n → (γ j).im = 0) →
        γ (n + 1) = (starRingEnd ℂ) (γ n) ∧ m (n + 1) = m n) ∧
      (γ (n + 1)).im ≠ 0)


def PaliersStrictsXiRiemann : Prop :=
  ∀ z w : ℂ, XiRiemann z = 0 → XiRiemann w = 0 → z ≠ w → ‖z‖ = ‖w‖ →
    w = starRingEnd ℂ z

structure HypotheseGeometrieSpectraleXi : Prop where
  paliers_stricts : PaliersStrictsXiRiemann
  align_perm : ∀ (γ₀ : ℕ → ℂ) (m₀ : ℕ → ℕ),
    ZeroEnumeration XiRiemann γ₀ m₀ →
    ∃ σ : Equiv.Perm ℕ,
      (∀ n < 3, σ n = n) ∧
      (∀ n, 1 ≤ n → ‖γ₀ (σ n)‖ = ‖γ₀ n‖) ∧
      (∀ n, 3 ≤ n → ((γ₀ ∘ σ) n).im ≠ 0 →
        (∀ j, 1 ≤ j → j < n → ((γ₀ ∘ σ) j).im = 0) →
        (γ₀ ∘ σ) = gammaAlign (γ₀ ∘ σ) n ∧
        (m₀ ∘ σ) = mAlign (m₀ ∘ σ) n)




----------------------------------------------------------------------
-- Complement Riemann

noncomputable def Tspan : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => ContinuousLinearMap.toSpanSingleton ℂ c
      map_add' := fun c d => by ext; simp
      map_smul' := fun r c => by ext; simp }

noncomputable def hFacteur (z : ℂ) : ℂ :=
  (2 : ℂ) ^ ((1/2 : ℂ) - z) *
  Complex.log 2 / (1 - (2 : ℂ) ^ ((1/2 : ℂ) - z))

noncomputable def etaPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((-1 : ℂ) ^ (n - 1)) / ((n : ℂ) ^ s)

def zerosXiDecale : Set ℂ := {z | xiDecale z = 0}

def ZeroNonTrivial (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

noncomputable def momentLocal (f : ℂ → ℂ) (zm : ℂ) : ℂ :=
  ((analyticOrderAt f zm).toNat : ℂ) * zm

noncomputable def deviation (z : ℂ) : ℝ := Real.arcsin (z.re / ‖z‖)

noncomputable def moment1 (m : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ) * ((-Complex.I) * z)

structure BijHolPresOrient (c₁ c₂ : ℂ) (ε : ℝ) (φ : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ φ (Metric.closedBall c₁ ε)
  bij : Set.BijOn φ (Metric.sphere c₁ ε) (Metric.sphere c₂ ε)
  chgt : ∀ G : ℂ → ℂ,
    (∮ w in C(c₂, ε), G w) = ∮ z in C(c₁, ε), G (φ z) * deriv φ z

noncomputable def mobiusDisque (c₁ c₂ : ℂ) (R₁ R₂ : ℝ) (a : ℂ) (θ : ℝ) : ℂ → ℂ :=
  fun z => c₂ + (R₂ : ℂ) * Complex.exp (θ * Complex.I) *
    ((z - c₁ - a * R₁) / ((R₁ : ℂ) - (starRingEnd ℂ) a * (z - c₁)))

noncomputable def mobiusUnite (a : ℂ) : ℂ → ℂ :=
  fun w => (w - a) / (1 - (starRingEnd ℂ) a * w)

structure BijHolPresOrientContinuity (c₁ c₂ : ℂ) (ε : ℝ) (φ : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ φ (Metric.closedBall c₁ ε)
  bij : Set.BijOn φ (Metric.sphere c₁ ε) (Metric.sphere c₂ ε)
  chgt : ∀ G : ℂ → ℂ, ContinuousOn G (Metric.sphere c₂ ε) →
    (∮ w in C(c₂, ε), G w) = ∮ z in C(c₁, ε), G (φ z) * deriv φ z

noncomputable def mobiusPsiDeriv (a : ℂ) (u : ℝ) : ℝ :=
  (1 - ‖a‖^2) / ‖(1 : ℂ) -
  (starRingEnd ℂ) a * Complex.exp (u * Complex.I)‖^2

noncomputable def mobiusPsi (a : ℂ) (ψ₀ : ℝ) (t : ℝ) : ℝ :=
  ψ₀ + ∫ u in (0 : ℝ)..t, mobiusPsiDeriv a u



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

private noncomputable def jacobi_term (n : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)
    - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u))
    * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))

private lemma jacobi_term_pos (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 < jacobi_term n u := by
  unfold jacobi_term
  apply mul_pos
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hn_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hexp2 : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hpi : (3 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hfactor :
        2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)
          - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u) =
        Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u) *
          (2 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u) - 3) := by
      have hexp_split : Real.exp (9 / 2 * u) = Real.exp (5 / 2 * u) * Real.exp (2 * u) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp_split]
      ring
    rw [hfactor]
    apply mul_pos
    · positivity
    · have h1 : 1 ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u) :=
        one_le_mul_of_one_le_of_one_le hn_sq hexp2
      have hge : 2 * Real.pi ≤ 2 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u) := by
        nlinarith [Real.pi_pos]
      linarith
  · exact Real.exp_pos _

private lemma summable_jacobi_term (u : ℝ) :
    Summable (fun n : ℕ => jacobi_term n u) := by
  let c : ℝ := Real.pi * Real.exp (2 * u)
  have hc : 0 < c := by positivity
  have hbound : ∀ n : ℕ,
      ‖jacobi_term n u‖ ≤
      (2 * Real.pi ^ 2 * Real.exp (9 / 2 * u) + 3 * Real.pi * Real.exp (5 / 2 * u)) *
        (((n : ℝ) + 1) ^ 4 * Real.exp (-c * ((n : ℝ) + 1))) := by
    intro n
    unfold jacobi_term
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hn_sq_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hn_pow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by nlinarith
    have hexp_le :
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)) ≤
        Real.exp (-c * ((n : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      dsimp [c]
      nlinarith [Real.pi_pos, Real.exp_pos (2 * u)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs :
        |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)
          - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u)| ≤
        (2 * Real.pi ^ 2 * Real.exp (9 / 2 * u) + 3 * Real.pi * Real.exp (5 / 2 * u)) *
          ((n : ℝ) + 1) ^ 4 := by
      calc
        |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)
            - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u)|
          ≤ |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)| +
              |3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u)| := abs_sub _ _
        _ = 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u) +
              3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u) := by
              rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        _ ≤ (2 * Real.pi ^ 2 * Real.exp (9 / 2 * u) + 3 * Real.pi * Real.exp (5 / 2 * u)) *
              ((n : ℝ) + 1) ^ 4 := by
              have h3pos : 0 ≤ 3 * Real.pi * Real.exp (5 / 2 * u) := by positivity
              have h3 : 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u) ≤
                  3 * Real.pi * ((n : ℝ) + 1) ^ 4 * Real.exp (5 / 2 * u) := by
                nlinarith [hn_pow, h3pos]
              linarith
    calc
      |2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)
          - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u)| *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))
        ≤ ((2 * Real.pi ^ 2 * Real.exp (9 / 2 * u) + 3 * Real.pi * Real.exp (5 / 2 * u)) *
            ((n : ℝ) + 1) ^ 4) * Real.exp (-c * ((n : ℝ) + 1)) := by
            gcongr
      _ = (2 * Real.pi ^ 2 * Real.exp (9 / 2 * u) + 3 * Real.pi * Real.exp (5 / 2 * u)) *
            (((n : ℝ) + 1) ^ 4 * Real.exp (-c * ((n : ℝ) + 1))) := by ring
  refine Summable.of_norm_bounded ?_ hbound
  apply Summable.mul_left
  have hsum_nat : Summable (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-c * (n : ℝ))) := by
    simpa [mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 4 hc
  simpa [Nat.cast_add, Nat.cast_one, neg_mul] using (summable_nat_add_iff 1).mpr hsum_nat

theorem Jacobi_theta_kernel_pos {u : ℝ} (hu : 0 ≤ u) :
    0 < Jacobi_theta_kernel u := by
  change 0 < 2 * ∑' n : ℕ, jacobi_term n u
  apply mul_pos (by norm_num)
  have h0 : 0 < jacobi_term 0 u := jacobi_term_pos 0 hu
  have hle : jacobi_term 0 u ≤ ∑' n : ℕ, jacobi_term n u :=
    (summable_jacobi_term u).le_tsum 0 (fun n _ => le_of_lt (jacobi_term_pos n hu))
  linarith

private lemma exp_two_mul_ge_linear {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, ∀ u : ℝ, 0 ≤ u → A * u - B ≤ Real.exp (2 * u) := by
  refine ⟨(A + 1) * Real.log (A + 1), fun u hu => ?_⟩
  have hA1 : 0 < A + 1 := by linarith
  have hexp : Real.exp (2 * u) = (A + 1) * Real.exp (2 * u - Real.log (A + 1)) := by
    rw [Real.exp_sub, Real.exp_log hA1]
    field_simp
  have hlin : 2 * u - Real.log (A + 1) + 1 ≤ Real.exp (2 * u - Real.log (A + 1)) :=
    Real.add_one_le_exp _
  have hmul : (A + 1) * (2 * u - Real.log (A + 1) + 1) ≤ Real.exp (2 * u) := by
    rw [hexp]
    exact mul_le_mul_of_nonneg_left hlin (le_of_lt hA1)
  nlinarith

theorem integrableOn_Jacobi_theta_kernel_cosh (σ : ℝ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => Jacobi_theta_kernel u * Real.cosh (σ * u)) (Set.Ioi (0 : ℝ)) := by
  let A : ℝ := 2 * (9 / 2 + |σ| + 1) / Real.pi
  have hA : 0 ≤ A := by positivity
  obtain ⟨B, hB⟩ := exp_two_mul_ge_linear hA
  let g : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi / 2) * ((n : ℝ) + 1))
  have hg_sum : Summable g := by
    have hc : 0 < Real.pi / 2 := by positivity
    have hsum_nat : Summable (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-(Real.pi / 2) * (n : ℝ))) := by
      simpa [mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 4 hc
    simpa [Nat.cast_add, Nat.cast_one, neg_mul, g] using (summable_nat_add_iff 1).mpr hsum_nat
  let C : ℝ := 4 * Real.pi ^ 2 * Real.exp ((Real.pi / 2) * B) * ∑' n : ℕ, g n
  have hdom : MeasureTheory.IntegrableOn
    (fun u : ℝ => C * Real.exp ((-1 : ℝ) * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul C
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => Jacobi_theta_kernel u * Real.cosh (σ * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul ?_
      (Real.continuous_cosh.measurable.comp
      (measurable_const.mul measurable_id))
    refine Measurable.const_mul ?_ 2
    refine Measurable.tsum fun n => ?_
    unfold riemannPhiTerm
    fun_prop
  refine hdom.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hpos_prod : 0 ≤ Jacobi_theta_kernel u * Real.cosh (σ * u) :=
    mul_nonneg (le_of_lt (Jacobi_theta_kernel_pos hu0)) (le_of_lt (Real.cosh_pos _))
  rw [Real.norm_eq_abs, abs_of_nonneg hpos_prod]
  have hcosh : Real.cosh (σ * u) ≤ Real.exp (|σ| * u) := by
    rw [Real.cosh_eq]
    have h1 : σ * u ≤ |σ| * u := mul_le_mul_of_nonneg_right (le_abs_self σ) hu0
    have h2 : -(σ * u) ≤ |σ| * u := by
      have : -σ ≤ |σ| := neg_le_abs σ
      nlinarith
    have he1 : Real.exp (σ * u) ≤ Real.exp (|σ| * u) := Real.exp_le_exp.mpr h1
    have he2 : Real.exp (-(σ * u)) ≤ Real.exp (|σ| * u) := Real.exp_le_exp.mpr h2
    linarith
  have hterm : ∀ n : ℕ, jacobi_term n u ≤
      2 * Real.pi ^ 2 * Real.exp ((Real.pi / 2) * B) * Real.exp (-(|σ| + 1) * u) * g n := by
    intro n
    unfold jacobi_term
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hexp2 : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hpoly : 2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)
        - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u) ≤
        2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u) := by
      have : 0 ≤ 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u) := by positivity
      linarith
    have hxy : (1 / 2 : ℝ) * ((n : ℝ) + 1) + (1 / 2 : ℝ) * Real.exp (2 * u) ≤
        ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u) := by
      have h1 : 0 ≤ (((n : ℝ) + 1) ^ 2 - 1 / 2) * (Real.exp (2 * u) - 1) := by
        apply mul_nonneg <;> nlinarith
      have h2 : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 - 1 / 2 := by nlinarith
      nlinarith
    have hAu : A * u - B ≤ Real.exp (2 * u) := hB u hu0
    have hexp_arg :
        -Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u) ≤
        -(Real.pi / 2) * ((n : ℝ) + 1) - (9 / 2 + |σ| + 1) * u + (Real.pi / 2) * B := by
      have hpiA : (Real.pi / 2) * A = 9 / 2 + |σ| + 1 := by
        dsimp [A]
        field_simp [Real.pi_ne_zero]
      have hmul_pi : (Real.pi / 2) * ((n : ℝ) + 1) + (Real.pi / 2) * (A * u - B) ≤
          Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u) := by
        nlinarith [Real.pi_pos, hxy, hAu]
      nlinarith [hpiA]
    have hexp_bound :
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)) ≤
        Real.exp (-(Real.pi / 2) * ((n : ℝ) + 1)) *
          Real.exp (-(9 / 2 + |σ| + 1) * u) * Real.exp ((Real.pi / 2) * B) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)
          - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 / 2 * u))
          * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))
        ≤ (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 / 2 * u)) *
          (Real.exp (-(Real.pi / 2) * ((n : ℝ) + 1)) *
            Real.exp (-(9 / 2 + |σ| + 1) * u) * Real.exp ((Real.pi / 2) * B)) := by
            exact mul_le_mul hpoly hexp_bound (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = 2 * Real.pi ^ 2 * Real.exp ((Real.pi / 2) * B) *
          (Real.exp (9 / 2 * u) * Real.exp (-(9 / 2 + |σ| + 1) * u)) * g n := by
            dsimp [g]
            ring
      _ = 2 * Real.pi ^ 2 * Real.exp ((Real.pi / 2) * B) * Real.exp (-(|σ| + 1) * u) * g n := by
            rw [← Real.exp_add]
            congr 2
            ring_nf
  have htsum :
      ∑' n : ℕ, jacobi_term n u ≤
      2 * Real.pi ^ 2 * Real.exp ((Real.pi / 2) * B) * Real.exp (-(|σ| + 1) * u) *
        ∑' n : ℕ, g n := by
    rw [← tsum_mul_left]
    exact (summable_jacobi_term u).tsum_le_tsum hterm (hg_sum.mul_left _)
  have hkernel :
      Jacobi_theta_kernel u ≤
      C * Real.exp (-(|σ| + 1) * u) := by
    change 2 * ∑' n : ℕ, jacobi_term n u ≤ C * Real.exp (-(|σ| + 1) * u)
    dsimp [C]
    nlinarith
  calc
    Jacobi_theta_kernel u * Real.cosh (σ * u)
      ≤ (C * Real.exp (-(|σ| + 1) * u)) * Real.exp (|σ| * u) := by
          exact mul_le_mul hkernel hcosh (le_of_lt (Real.cosh_pos _))
            (mul_nonneg (by
              dsimp [C]
              exact mul_nonneg (by positivity) (tsum_nonneg fun n => by dsimp [g]; positivity))
              (le_of_lt (Real.exp_pos _)))
    _ = C * (Real.exp (-(|σ| + 1) * u) * Real.exp (|σ| * u)) := by ring
    _ = C * Real.exp ((-1 : ℝ) * u) := by
          rw [← Real.exp_add]
          congr 2
          ring

private noncomputable def jacobi_psi (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

private noncomputable def jacobi_psi_deriv (t : ℝ) : ℝ :=
  -∑' n : ℕ, Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

private noncomputable def jacobi_psi_deriv2 (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)

private lemma jacobi_theta_kernel_eq_psi (u : ℝ) :
    Jacobi_theta_kernel u =
      2 * Real.exp (u / 2) *
        (2 * Real.exp (4 * u) * jacobi_psi_deriv2 (Real.exp (2 * u))
          + 3 * Real.exp (2 * u) * jacobi_psi_deriv (Real.exp (2 * u))) := by
  have ht : 0 < Real.exp (2 * u) := Real.exp_pos _
  have h1 : Summable (fun n : ℕ =>
      Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))) := by
    have hc : 0 < Real.pi * Real.exp (2 * u) := by positivity
    have hsum_nat : Summable (fun n : ℕ =>
        (n : ℝ) ^ 4 * Real.exp (-(Real.pi * Real.exp (2 * u)) * (n : ℝ))) := by
      simpa [mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 4 hc
    have hshift : Summable (fun n : ℕ =>
        ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi * Real.exp (2 * u)) * ((n : ℝ) + 1))) := by
      simpa [Nat.cast_add, Nat.cast_one, neg_mul] using (summable_nat_add_iff 1).mpr hsum_nat
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hshift.mul_left (Real.pi ^ 2))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hn_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hexp :
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)) ≤
        Real.exp (-(Real.pi * Real.exp (2 * u)) * ((n : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, ht]
    rw [← mul_assoc]
    gcongr
  have h2 : Summable (fun n : ℕ =>
      Real.pi * ((n : ℝ) + 1) ^ 2 *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))) := by
    have hc : 0 < Real.pi * Real.exp (2 * u) := by positivity
    have hsum_nat : Summable (fun n : ℕ =>
        (n : ℝ) ^ 2 * Real.exp (-(Real.pi * Real.exp (2 * u)) * (n : ℝ))) := by
      simpa [mul_comm] using Real.summable_pow_mul_exp_neg_nat_mul 2 hc
    have hshift : Summable (fun n : ℕ =>
        ((n : ℝ) + 1) ^ 2 * Real.exp (-(Real.pi * Real.exp (2 * u)) * ((n : ℝ) + 1))) := by
      simpa [Nat.cast_add, Nat.cast_one, neg_mul] using (summable_nat_add_iff 1).mpr hsum_nat
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hshift.mul_left Real.pi)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hn_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hexp :
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)) ≤
        Real.exp (-(Real.pi * Real.exp (2 * u)) * ((n : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, ht]
    rw [← mul_assoc]
    gcongr
  change 2 * ∑' n : ℕ, jacobi_term n u = _
  unfold jacobi_psi_deriv2 jacobi_psi_deriv
  rw [mul_neg, ← sub_eq_add_neg]
  have hsub :
      2 * Real.exp (4 * u) * ∑' n : ℕ,
          Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 *
            Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)) -
      3 * Real.exp (2 * u) * ∑' n : ℕ,
          Real.pi * ((n : ℝ) + 1) ^ 2 *
            Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)) =
      ∑' n : ℕ,
          (2 * Real.exp (4 * u) *
            (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 *
              Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u))) -
           3 * Real.exp (2 * u) *
            (Real.pi * ((n : ℝ) + 1) ^ 2 *
              Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * u)))) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (h1.mul_left (2 * Real.exp (4 * u))).tsum_sub (h2.mul_left (3 * Real.exp (2 * u)))]
  rw [hsub, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold jacobi_term
  have he9 : Real.exp (9 / 2 * u) = Real.exp (u / 2) * Real.exp (4 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have he5 : Real.exp (5 / 2 * u) = Real.exp (u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he9, he5]
  ring

theorem xiDecale_even (z : ℂ) : xiDecale (-z) = xiDecale z := by
  unfold xiDecale
  have h := xiEntiere_one_sub (1 / 2 + z)
  convert h using 1
  ring_nf

theorem shifted_exponents (z : ℂ) :
    (1 / 2 + z) / 2 = 1 / 4 + z / 2 ∧
    (1 / 2 - z) / 2 = 1 / 4 - z / 2 := by
  constructor <;> ring


private lemma summable_pow_mul_exp_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-c * ((n : ℝ) + 1) ^ 2)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-c * (n : ℝ))) := by
    have hgeom : Summable (fun n : ℕ =>
      ((k.factorial : ℝ) / (c / 2) ^ k) * (Real.exp (-(c / 2))) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have hfac : ((c / 2) * (n : ℝ)) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * (n : ℝ)) :=
      Real.pow_div_factorial_le_exp _ (by positivity) k
    have hnk : (n : ℝ) ^ k ≤ ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp ((c / 2) * (n : ℝ)) := by
      rw [mul_pow] at hfac
      have hc2 : (0 : ℝ) < (c / 2) ^ k := by positivity
      have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      rw [div_le_iff₀ hkf] at hfac
      rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
      linarith
    have hexp : Real.exp ((c / 2) * (n : ℝ)) *
      Real.exp (-c * (n : ℝ)) = (Real.exp (-(c / 2))) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    calc (n : ℝ) ^ k * Real.exp (-c * (n : ℝ))
        ≤ (((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp
          ((c / 2) * (n : ℝ))) * Real.exp (-c * (n : ℝ)) := by
          gcongr
      _ = ((k.factorial : ℝ) / (c / 2) ^ k) * (Real.exp (-(c / 2))) ^ n := by
          rw [mul_assoc, hexp]
  have h1_shift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-c * ((n : ℝ) + 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h1
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1_shift
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

private lemma hasDerivAt_jacobi_psi {t : ℝ} (ht : 0 < t) :
    HasDerivAt jacobi_psi (jacobi_psi_deriv t) t := by
  unfold jacobi_psi jacobi_psi_deriv
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (x : ℝ) => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x))
    (g' := fun (n : ℕ) (x : ℝ) => -(Real.pi * ((n : ℝ) + 1) ^
      2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)))
    (u := fun (n : ℕ) => Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)))
    (t := Set.Ioi (t / 2))
    (y₀ := t)
    (y := t)
    ?hu ?ht ?h't ?hg ?hg' ?hy₀ ?hg0 ?hy
  · have hc : 0 < Real.pi * (t / 2) := by positivity
    have hs := (summable_pow_mul_exp_sq hc 2).mul_left Real.pi
    refine hs.congr (fun n => ?_)
    ring_nf
  · exact isOpen_Ioi
  · exact isPreconnected_Ioi
  · intro n y _
    have hlin : HasDerivAt (fun x : ℝ => -Real.pi * ((n : ℝ) + 1) ^ 2 * x)
        (-Real.pi * ((n : ℝ) + 1) ^ 2) y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
    convert hlin.exp using 1
    ring
  · intro n y hy
    have hy' : t / 2 < y := hy
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  · exact Set.mem_Ioi.mpr (by linarith)
  · have hc : 0 < Real.pi * t := by positivity
    have hs := summable_pow_mul_exp_sq hc 0
    refine hs.congr (fun n => ?_)
    simp [mul_assoc, mul_comm]
  · exact Set.mem_Ioi.mpr (by linarith)

private lemma hasDerivAt_jacobi_psi_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt jacobi_psi_deriv (jacobi_psi_deriv2 t) t := by
  unfold jacobi_psi_deriv jacobi_psi_deriv2
  simp_rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (x : ℝ) => -(Real.pi * ((n : ℝ) + 1) ^ 2 *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)))
    (g' := fun (n : ℕ) (x : ℝ) => Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 *
      Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x))
    (u := fun (n : ℕ) => Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * (t / 2)))
    (t := Set.Ioi (t / 2))
    (y₀ := t)
    (y := t)
    ?hu ?ht ?h't ?hg ?hg' ?hy₀ ?hg0 ?hy
  · have hc : 0 < Real.pi * (t / 2) := by positivity
    have hs := (summable_pow_mul_exp_sq hc 4).mul_left (Real.pi ^ 2)
    refine hs.congr (fun n => ?_)
    ring_nf
  · exact isOpen_Ioi
  · exact isPreconnected_Ioi
  · intro n y _
    have hlin : HasDerivAt (fun x : ℝ => -Real.pi * ((n : ℝ) + 1) ^ 2 * x)
        (-Real.pi * ((n : ℝ) + 1) ^ 2) y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (-Real.pi * ((n : ℝ) + 1) ^ 2)
    have hexp := (hlin.exp.const_mul (Real.pi * ((n : ℝ) + 1) ^ 2)).neg
    convert hexp using 1
    ring
  · intro n y hy
    have hy' : t / 2 < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ Real.pi * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  · exact Set.mem_Ioi.mpr (by linarith)
  · have hc : 0 < Real.pi * t := by positivity
    have hs := ((summable_pow_mul_exp_sq hc 2).mul_left Real.pi).neg
    refine hs.congr (fun n => ?_)
    ring_nf
  · exact Set.mem_Ioi.mpr (by linarith)

private lemma jacobi_theta_functional_eq {t : ℝ} (ht : 0 < t) :
    1 + 2 * jacobi_psi t = t ^ (-(1 / 2 : ℝ)) * (1 + 2 * jacobi_psi (1 / t)) := by
  have hpois := Real.tsum_exp_neg_mul_int_sq ht
  have hsplit : ∀ x : ℝ, 0 < x →
      (∑' n : ℤ, Real.exp (-Real.pi * x * (n : ℝ) ^ 2)) = 1 + 2 * jacobi_psi x := by
    intro x hx
    let f : ℤ → ℝ := fun n => Real.exp (-Real.pi * x * (n : ℝ) ^ 2)
    have hsum_pos : Summable (fun n : ℕ => f (n + 1 : ℕ)) := by
      have hc : 0 < Real.pi * x := by positivity
      refine (summable_pow_mul_exp_sq hc 0).congr (fun n => ?_)
      simp only [f, pow_zero, one_mul]
      congr 1
      push_cast
      ring
    have hsum_nat : Summable (fun n : ℕ => f n) :=
      (summable_nat_add_iff 1).1 hsum_pos
    have hsum_neg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
      refine hsum_pos.congr (fun n => ?_)
      simp only [f]
      congr 1
      push_cast
      ring
    change (∑' n : ℤ, f n) = 1 + 2 * jacobi_psi x
    rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg, hsum_nat.tsum_eq_zero_add]
    have hpos_eq : (∑' n : ℕ, f (n + 1 : ℕ)) = jacobi_psi x := by
      unfold jacobi_psi
      congr 1
      ext n
      simp only [f]
      congr 1
      push_cast
      ring
    have hneg_eq : (∑' n : ℕ, f (-((n : ℤ) + 1))) = jacobi_psi x := by
      rw [← hpos_eq]
      congr 1
      ext n
      simp only [f]
      congr 1
      push_cast
      ring
    rw [hpos_eq, hneg_eq]
    simp only [f, Nat.cast_zero, Int.cast_zero, sq, mul_zero, Real.exp_zero]
    ring
  rw [← hsplit t ht, ← hsplit (1 / t) (by positivity)]
  rw [hpois, Real.rpow_neg (le_of_lt ht), one_div]
  congr 2
  ext n
  congr 1
  ring

private lemma jacobi_psi_Boundary_one :
    4 * jacobi_psi_deriv 1 + jacobi_psi 1 = -1 / 2 := by
  have hrhs : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 + 2 * jacobi_psi (1 / t)))
      (-(1 / 2 : ℝ) * (1 + 2 * jacobi_psi 1) - 2 * jacobi_psi_deriv 1) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * 1 ^ (-(3 / 2 : ℝ))) 1 := by
      simpa using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero) (p := -(1 / 2 : ℝ))
    have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-1) 1 := by
      simpa [one_div] using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have hpsi : HasDerivAt (fun t : ℝ => 1 + 2 * jacobi_psi (1 / t))
        ((2 * jacobi_psi_deriv 1) * (-1)) 1 := by
      have hp : HasDerivAt (fun x : ℝ => 1 + 2 * jacobi_psi x)
          (2 * jacobi_psi_deriv 1) (1 / 1) := by
        simpa [div_one] using ((hasDerivAt_jacobi_psi zero_lt_one).const_mul 2).const_add 1
      exact hp.comp 1 hinv
    convert h1.mul hpsi using 1
    simp
    ring
  have heq : (fun x => 1 + 2 * jacobi_psi x) =ᶠ[nhds (1 : ℝ)]
      (fun t => t ^ (-(1 / 2 : ℝ)) * (1 + 2 * jacobi_psi (1 / t))) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact jacobi_theta_functional_eq ht
  have hlhs : HasDerivAt (fun x => 1 + 2 * jacobi_psi x) (2 * jacobi_psi_deriv 1) 1 :=
    ((hasDerivAt_jacobi_psi zero_lt_one).const_mul 2).const_add 1
  have h_eq_deriv := hlhs.unique (hrhs.congr_of_eventuallyEq heq)
  linarith

private lemma cosh_half_log {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Real.exp (Real.log t / 4) * Complex.cosh (z * ((Real.log t / 2 : ℝ) : ℂ)) =
      ((t : ℂ) ^ ((1 / 2 + z) / 2) + (t : ℂ) ^ ((1 / 2 - z) / 2)) / 2 := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [Complex.cosh, Complex.ofReal_exp]
  simp only [Complex.cpow_def_of_ne_zero ht0, ← Complex.ofReal_log (le_of_lt ht)]
  rw [← mul_div_assoc, mul_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> push_cast <;> ring_nf

private lemma integral_Jacobi_theta_kernel_eq_integral_Ioi_one (z : ℂ) :
    2 * ∫ u in Set.Ioi (0 : ℝ),
      (Jacobi_theta_kernel u : ℂ) * Complex.cosh (z * (u : ℂ)) =
    ∫ t in Set.Ioi (1 : ℝ),
      ((2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t : ℝ) : ℂ) *
        (((t : ℂ) ^ ((1 / 2 + z) / 2) + (t : ℂ) ^ ((1 / 2 - z) / 2)) / (t : ℂ)) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => (Jacobi_theta_kernel u : ℂ) * Complex.cosh (z * (u : ℂ)))
    0 (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [mul_zero, one_div, inv_inv] at hcomp
  have hsmul : (2 : ℝ) • ∫ x in Set.Ioi (0 : ℝ),
      (Jacobi_theta_kernel x : ℂ) * Complex.cosh (z * (x : ℂ)) =
      2 * ∫ x in Set.Ioi (0 : ℝ),
      (Jacobi_theta_kernel x : ℂ) * Complex.cosh (z * (x : ℂ)) := by
    simp [Complex.real_smul]
  rw [← hsmul, ← hcomp]
  have hexp := MeasureTheory.integral_comp_exp_Ioi
    (fun t : ℝ =>
      ((2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t : ℝ) : ℂ) *
        (((t : ℂ) ^ ((1 / 2 + z) / 2) + (t : ℂ) ^ ((1 / 2 - z) / 2)) / (t : ℂ))) 0
  rw [Real.exp_zero] at hexp
  rw [← hexp]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  have ht : 0 < Real.exp x := Real.exp_pos x
  have hlog : Real.log (Real.exp x) = x := Real.log_exp x
  have hk := jacobi_theta_kernel_eq_psi (2⁻¹ * x)
  have hcosh := cosh_half_log ht z
  rw [hlog] at hcosh
  have hk' : Jacobi_theta_kernel (2⁻¹ * x) =
      2 * Real.exp (x / 4) *
        (2 * (Real.exp x) ^ 2 * jacobi_psi_deriv2 (Real.exp x) +
          3 * Real.exp x * jacobi_psi_deriv (Real.exp x)) := by
    rw [hk]
    have h1 : 2⁻¹ * x / 2 = x / 4 := by ring
    have h2 : 2 * (2⁻¹ * x) = x := by ring
    have h3 : Real.exp (4 * (2⁻¹ * x)) = (Real.exp x) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [h1, h2, h3]
  have hcosh' : (Real.exp (x / 4) : ℂ) * Complex.cosh (z * ((2⁻¹ * x : ℝ) : ℂ)) =
      ((Real.exp x : ℂ) ^ ((1 / 2 + z) / 2) + (Real.exp x : ℂ) ^ ((1 / 2 - z) / 2)) / 2 := by
    simpa [div_eq_inv_mul] using hcosh
  have hexp_ne : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [hk']
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  simp only [Complex.ofReal_mul] at hcosh'
  rw [mul_left_comm (Real.exp x : ℂ), mul_div_cancel₀ _ hexp_ne]
  linear_combination 2 * (2 * (Real.exp x : ℂ) ^ 2 * (jacobi_psi_deriv2 (Real.exp x) : ℂ) +
    3 * (Real.exp x : ℂ) * (jacobi_psi_deriv (Real.exp x) : ℂ)) * hcosh'

private noncomputable def ibp_primitive (s : ℂ) (t : ℝ) : ℂ :=
  2 * (t : ℂ) * (jacobi_psi_deriv t : ℂ) *
      ((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) +
    (jacobi_psi t : ℂ) *
      ((1 - s) * (t : ℂ) ^ (s / 2) + s * (t : ℂ) ^ ((1 - s) / 2))

private lemma ibp_primitive_one (s : ℂ) :
    ibp_primitive s 1 = -1 / 2 := by
  unfold ibp_primitive
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
  have hb : ((4 * jacobi_psi_deriv 1 + jacobi_psi 1 : ℝ) : ℂ) = -1 / 2 := by
    exact_mod_cast jacobi_psi_Boundary_one
  push_cast at hb
  linear_combination hb

private lemma hasDerivAt_cpow_ofReal (w : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ w) (w * (t : ℂ) ^ w / (t : ℂ)) t := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (t : ℂ) ^ (w - 1) * 1) (t : ℂ) :=
    (hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simpa using ht))
  have h2 := h1.comp_ofReal
  simp only [mul_one] at h2
  convert h2 using 1
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [Complex.cpow_sub _ _ ht0, Complex.cpow_one]
  ring

private lemma hasDerivAt_ibp_primitive (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ibp_primitive s)
      (((2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t : ℝ) : ℂ) *
          (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)) -
        (s * (s - 1) / 2) * ((jacobi_psi t : ℝ) : ℂ) *
          (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ))) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hpsi : HasDerivAt (fun x : ℝ => (jacobi_psi x : ℂ)) (jacobi_psi_deriv t : ℂ) t :=
    (hasDerivAt_jacobi_psi ht).ofReal_comp
  have hpsi' : HasDerivAt (fun x : ℝ => (jacobi_psi_deriv x : ℂ)) (jacobi_psi_deriv2 t : ℂ) t :=
    (hasDerivAt_jacobi_psi_deriv ht).ofReal_comp
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hp1 := hasDerivAt_cpow_ofReal (s / 2) ht
  have hp2 := hasDerivAt_cpow_ofReal ((1 - s) / 2) ht
  have hA : HasDerivAt (fun x : ℝ => 2 * (x : ℂ) * (jacobi_psi_deriv x : ℂ))
      ((2 * 1) * (jacobi_psi_deriv t : ℂ) + (2 * (t : ℂ)) * (jacobi_psi_deriv2 t : ℂ)) t :=
    (hid.const_mul 2).mul hpsi'
  have hK : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (s / 2) + (x : ℂ) ^ ((1 - s) / 2))
      ((s / 2) * (t : ℂ) ^ (s / 2) / (t : ℂ) +
        ((1 - s) / 2) * (t : ℂ) ^ ((1 - s) / 2) / (t : ℂ)) t :=
    hp1.add hp2
  have hL : HasDerivAt (fun x : ℝ => (1 - s) * (x : ℂ) ^ (s / 2) + s * (x : ℂ) ^ ((1 - s) / 2))
      ((1 - s) * ((s / 2) * (t : ℂ) ^ (s / 2) / (t : ℂ)) +
        s * (((1 - s) / 2) * (t : ℂ) ^ ((1 - s) / 2) / (t : ℂ))) t :=
    (hp1.const_mul (1 - s)).add (hp2.const_mul s)
  have hsum := (hA.mul hK).add (hpsi.mul hL)
  convert hsum using 1
  · ext x
    simp only [ibp_primitive, Pi.add_apply, Pi.mul_apply]
  · push_cast
    field_simp [ht0]
    ring

private lemma abs_jacobi_psi_le {t : ℝ} (ht : 1 ≤ t) :
    |jacobi_psi t| ≤ Real.exp (-Real.pi * (t - 1)) *
      ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2) := by
  have hnn : 0 ≤ jacobi_psi t := tsum_nonneg fun n => le_of_lt (Real.exp_pos _)
  rw [abs_of_nonneg hnn, jacobi_psi, ← tsum_mul_left]
  have hs1 : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      summable_pow_mul_exp_sq (mul_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one ht)) 0
  have hs0 : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)) := by
    simpa using summable_pow_mul_exp_sq Real.pi_pos 0
  have hs2 : Summable (fun n : ℕ =>
      Real.exp (-Real.pi * (t - 1)) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)) :=
    hs0.mul_left _
  refine hs1.tsum_le_tsum (fun n => ?_) hs2
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hprod : 0 ≤ Real.pi * (t - 1) * (((n : ℝ) + 1) ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr ht)) (sub_nonneg.mpr hn1)
  have hdiff : -Real.pi * (t - 1) + -Real.pi * ((n : ℝ) + 1) ^ 2 -
      (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) =
      Real.pi * (t - 1) * (((n : ℝ) + 1) ^ 2 - 1) := by ring
  linarith

private lemma abs_jacobi_psi_deriv_le {t : ℝ} (ht : 1 ≤ t) :
    |jacobi_psi_deriv t| ≤ Real.exp (-Real.pi * (t - 1)) *
      ∑' n : ℕ, Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2) := by
  have hnn : 0 ≤ ∑' n : ℕ,
      Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) :=
    tsum_nonneg fun n => by positivity
  rw [jacobi_psi_deriv, abs_neg, abs_of_nonneg hnn, ← tsum_mul_left]
  have hs1 : Summable (fun n : ℕ =>
      Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h0 := summable_pow_mul_exp_sq (mul_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one ht)) 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using h0.mul_left Real.pi
  have hs2 : Summable (fun n : ℕ => Real.exp (-Real.pi * (t - 1)) *
      (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2))) := by
    have h0 := summable_pow_mul_exp_sq Real.pi_pos 2
    have h1 : Summable (fun n : ℕ =>
        Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)) := by
      simpa [mul_assoc] using h0.mul_left Real.pi
    exact h1.mul_left _
  refine hs1.tsum_le_tsum (fun n => ?_) hs2
  have hexp : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) ≤
      Real.exp (-Real.pi * (t - 1)) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hprod : 0 ≤ Real.pi * (t - 1) * (((n : ℝ) + 1) ^ 2 - 1) :=
      mul_nonneg (mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr ht)) (sub_nonneg.mpr hn1)
    have hdiff : -Real.pi * (t - 1) + -Real.pi * ((n : ℝ) + 1) ^ 2 -
        (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) =
        Real.pi * (t - 1) * (((n : ℝ) + 1) ^ 2 - 1) := by ring
    linarith
  calc
    Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)
        ≤ Real.pi * ((n : ℝ) + 1) ^ 2 *
            (Real.exp (-Real.pi * (t - 1)) * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (-Real.pi * (t - 1)) *
          (Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)) := by
      ring

private lemma tendsto_exp_neg_mul_rpow_atTop (α : ℝ) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-Real.pi * (t - 1)) * t ^ α)
      Filter.atTop (nhds 0) := by
  set k : ℕ := Nat.ceil (max α 0)
  have hαk : α ≤ (k : ℝ) := (le_max_left α 0).trans (Nat.le_ceil _)
  have hscale : Filter.Tendsto (fun t : ℝ => Real.pi * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop Real.pi_pos
  have hbase : Filter.Tendsto (fun t : ℝ => (Real.pi * t) ^ k * Real.exp (-(Real.pi * t)))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hscale
  have hdom : Filter.Tendsto (fun t : ℝ => Real.exp (-Real.pi * (t - 1)) * t ^ k)
      Filter.atTop (nhds 0) := by
    have hmul := hbase.const_mul (Real.exp Real.pi / Real.pi ^ k)
    simp only [mul_zero] at hmul
    refine hmul.congr fun t => ?_
    have hpi0 : Real.pi ^ k ≠ 0 := pow_ne_zero k Real.pi_ne_zero
    rw [mul_pow, show -Real.pi * (t - 1) = Real.pi + -(Real.pi * t) by ring, Real.exp_add]
    field_simp [hpi0]
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (le_of_lt (Real.exp_pos _))
      (Real.rpow_nonneg (le_trans zero_le_one ht) α)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hαk)
      (le_of_lt (Real.exp_pos _))

private lemma tendsto_ibp_primitive_atTop (s : ℂ) :
    Filter.Tendsto (ibp_primitive s) Filter.atTop (nhds 0) := by
  set C0 : ℝ := ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)
  set C1 : ℝ := ∑' n : ℕ, Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)
  have h1 : Filter.Tendsto
      (fun t : ℝ => (2 * C1) * (Real.exp (-Real.pi * (t - 1)) * t ^ ((s / 2).re + 1)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_rpow_atTop ((s / 2).re + 1)).const_mul (2 * C1)
  have h2 : Filter.Tendsto
      (fun t : ℝ => (2 * C1) * (Real.exp (-Real.pi * (t - 1)) * t ^ (((1 - s) / 2).re + 1)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_rpow_atTop (((1 - s) / 2).re + 1)).const_mul (2 * C1)
  have h3 : Filter.Tendsto
      (fun t : ℝ => (C0 * ‖1 - s‖) * (Real.exp (-Real.pi * (t - 1)) * t ^ (s / 2).re))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_rpow_atTop (s / 2).re).const_mul (C0 * ‖1 - s‖)
  have h4 : Filter.Tendsto
      (fun t : ℝ => (C0 * ‖s‖) * (Real.exp (-Real.pi * (t - 1)) * t ^ ((1 - s) / 2).re))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_mul_rpow_atTop ((1 - s) / 2).re).const_mul (C0 * ‖s‖)
  have hsum : Filter.Tendsto (fun t : ℝ =>
      (2 * C1) * (Real.exp (-Real.pi * (t - 1)) * t ^ ((s / 2).re + 1)) +
      (2 * C1) * (Real.exp (-Real.pi * (t - 1)) * t ^ (((1 - s) / 2).re + 1)) +
      (C0 * ‖1 - s‖) * (Real.exp (-Real.pi * (t - 1)) * t ^ (s / 2).re) +
      (C0 * ‖s‖) * (Real.exp (-Real.pi * (t - 1)) * t ^ ((1 - s) / 2).re))
      Filter.atTop (nhds 0) := by
    simpa using ((h1.add h2).add h3).add h4
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpsi : ‖(jacobi_psi t : ℂ)‖ ≤ Real.exp (-Real.pi * (t - 1)) * C0 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_jacobi_psi_le ht
  have hpsi' : ‖(jacobi_psi_deriv t : ℂ)‖ ≤ Real.exp (-Real.pi * (t - 1)) * C1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_jacobi_psi_deriv_le ht
  have hp1 : ‖(t : ℂ) ^ (s / 2)‖ = t ^ (s / 2).re := Complex.norm_cpow_eq_rpow_re_of_pos ht0 _
  have hp2 : ‖(t : ℂ) ^ ((1 - s) / 2)‖ = t ^ ((1 - s) / 2).re :=
    Complex.norm_cpow_eq_rpow_re_of_pos ht0 _
  have htr : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hadd1 : t * t ^ (s / 2).re = t ^ ((s / 2).re + 1) := by
    rw [Real.rpow_add ht0, Real.rpow_one, mul_comm]
  have hadd2 : t * t ^ ((1 - s) / 2).re = t ^ (((1 - s) / 2).re + 1) := by
    rw [Real.rpow_add ht0, Real.rpow_one, mul_comm]
  calc
    ‖ibp_primitive s t‖
        ≤ ‖2 * (t : ℂ) * (jacobi_psi_deriv t : ℂ) *
            ((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2))‖ +
          ‖(jacobi_psi t : ℂ) *
            ((1 - s) * (t : ℂ) ^ (s / 2) + s * (t : ℂ) ^ ((1 - s) / 2))‖ :=
      norm_add_le _ _
    _ ≤ 2 * t * (Real.exp (-Real.pi * (t - 1)) * C1) * (t ^ (s / 2).re + t ^ ((1 - s) / 2).re) +
          (Real.exp (-Real.pi * (t - 1)) * C0) *
            (‖1 - s‖ * t ^ (s / 2).re + ‖s‖ * t ^ ((1 - s) / 2).re) := by
      gcongr
      · rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, htr]
        gcongr
        exact (norm_add_le _ _).trans (by rw [hp1, hp2])
      · rw [norm_mul]
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, hp1, hp2])
    _ = (2 * C1) * (Real.exp (-Real.pi * (t - 1)) * t ^ ((s / 2).re + 1)) +
          (2 * C1) * (Real.exp (-Real.pi * (t - 1)) * t ^ (((1 - s) / 2).re + 1)) +
          (C0 * ‖1 - s‖) * (Real.exp (-Real.pi * (t - 1)) * t ^ (s / 2).re) +
          (C0 * ‖s‖) * (Real.exp (-Real.pi * (t - 1)) * t ^ ((1 - s) / 2).re) := by
      rw [← hadd1, ← hadd2]
      ring

private lemma evenKernel_zero_sub_one {t : ℝ} (ht : 0 < t) :
    HurwitzZeta.evenKernel 0 t - 1 = 2 * jacobi_psi t := by
  have h0 : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
  apply Complex.ofReal_injective
  push_cast
  rw [h0, HurwitzZeta.evenKernel_def, jacobi_psi]
  simp only [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_mul]
  rw [jacobiTheta₂]
  simp_rw [jacobiTheta₂_term]
  have hterm : ∀ n : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * n * 0 +
          Real.pi * Complex.I * (n : ℂ) ^ 2 * (Complex.I * t)) =
        ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) * Complex.I_mul_I
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      summable_pow_mul_exp_sq (mul_pos Real.pi_pos ht) 0
  have hsum_neg : Summable (fun n : ℕ => Real.exp (-Real.pi * ((-(n + 1 : ℤ) : ℤ) : ℝ) ^ 2 * t)) :=
    hsum.congr fun n => by congr 1; push_cast; ring
  have htsum := tsum_of_add_one_of_neg_add_one
    (f := fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2 * t))
    (by simpa using hsum) hsum_neg
  simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero,
    Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_sq] at htsum
  have hreal : ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) - 1 =
      2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) := by
    linarith
  simpa only [Complex.ofReal_tsum, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat] using congrArg Complex.ofReal hreal

private lemma hurwitzEvenFEPair_zero_f_sub_f₀ {t : ℝ} (ht : t ∈ Set.Ioi (1 : ℝ)) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f t - (HurwitzZeta.hurwitzEvenFEPair 0).f₀ =
      2 * (jacobi_psi t : ℂ) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, ↓reduceIte]
  exact_mod_cast evenKernel_zero_sub_one ht0

private lemma hurwitzEvenFEPair_zero_g_sub_g₀ {t : ℝ} (ht : t ∈ Set.Ioi (1 : ℝ)) :
    (HurwitzZeta.hurwitzEvenFEPair 0).g t - (HurwitzZeta.hurwitzEvenFEPair 0).g₀ =
      2 * (jacobi_psi t : ℂ) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have h0 : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
  have hcos : HurwitzZeta.cosKernel 0 t = HurwitzZeta.evenKernel 0 t := by
    apply Complex.ofReal_injective
    rw [h0, HurwitzZeta.cosKernel_def, HurwitzZeta.evenKernel_def]
    simp [Complex.ofReal_zero]
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, hcos]
  exact_mod_cast evenKernel_zero_sub_one ht0

private lemma integral_hurwitzEvenFEPair_zero_f_modif (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ),
      ((jacobi_psi t : ℝ) : ℂ) *
        (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)) =
    (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s / 2 - 1) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t) / 2 := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hk : P.k = 1 / 2 := rfl
  have hε : P.ε = 1 := rfl
  have hf_gt_one : ∀ t ∈ Set.Ioi (1 : ℝ), P.f_modif t = 2 * (jacobi_psi t : ℂ) := by
    intro t ht
    have ht_not_Ioo : t ∉ Set.Ioo (0 : ℝ) 1 := fun h => not_lt.mpr (le_of_lt h.2) ht
    simp only [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_of_mem ht,
      Set.indicator_of_notMem ht_not_Ioo, add_zero]
    exact hurwitzEvenFEPair_zero_f_sub_f₀ ht
  have hf_lt_one : ∀ t ∈ Set.Ioi (1 : ℝ),
      P.f_modif t⁻¹ = ((t : ℂ) ^ (1 / 2 : ℂ)) * (2 * (jacobi_psi t : ℂ)) := by
    intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hinv_Ioo : t⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht⟩
    have hinv_not_Ioi : t⁻¹ ∉ Set.Ioi (1 : ℝ) := fun h => not_lt.mpr (le_of_lt hinv_Ioo.2) h
    simp only [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_of_notMem hinv_not_Ioi,
      Set.indicator_of_mem hinv_Ioo, zero_add, hk, hε, one_mul, smul_eq_mul]
    have h_fe_raw : P.f t⁻¹ = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * P.g t := by
      simpa only [one_div, hk, hε, one_mul, smul_eq_mul] using P.h_feq t ht0
    have h_rpow_inv : ((t⁻¹ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.inv_rpow (le_of_lt ht0), ← Real.rpow_neg (le_of_lt ht0), neg_neg,
          Complex.ofReal_cpow (le_of_lt ht0)]
      push_cast
      rfl
    have h_rpow_pos : ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Complex.ofReal_cpow (le_of_lt ht0)]
      push_cast
      rfl
    rw [h_fe_raw, h_rpow_pos, h_rpow_inv, ← mul_sub, hurwitzEvenFEPair_zero_g_sub_g₀ ht]
  have h_int_mellin : ∀ w : ℂ, MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (w - 1) * P.f_modif t) (Set.Ioi 0) := by
    intro w
    let Q := P.toStrongFEPair
    have hQ_top : P.f_modif =O[Filter.atTop] fun x : ℝ => x ^ (-(w.re + 1)) := by
      simpa only [Q, WeakFEPair.toStrongFEPair, sub_zero] using Q.hf_top (-(w.re + 1))
    have hQ_zero : P.f_modif =O[nhdsWithin 0 (Set.Ioi 0)] fun x : ℝ => x ^ (-(w.re - 1)) := by
      simpa only [Q, WeakFEPair.toStrongFEPair, smul_zero, sub_zero] using Q.hf_zero (-(w.re - 1))
    have hmc : MellinConvergent P.f_modif w :=
      mellinConvergent_of_isBigO_rpow P.hf_modif_int hQ_top (by linarith) hQ_zero (by linarith)
    simpa only [MellinConvergent, smul_eq_mul] using hmc
  have h_union : Set.Ioo (0 : ℝ) 1 ∪ Set.Ici 1 = Set.Ioi 0 :=
    Set.Ioo_union_Ici_eq_Ioi zero_lt_one
  have h_disj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt.mpr hx2 hx1.2)
  have h_split :
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) * P.f_modif t) =
      (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) * P.f_modif t) +
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s / 2 - 1) * P.f_modif t) := by
    rw [← h_union, MeasureTheory.setIntegral_union h_disj measurableSet_Ici
      ((h_int_mellin (s / 2)).mono_set Set.Ioo_subset_Ioi_self)
      ((h_int_mellin (s / 2)).mono_set (h_union ▸ Set.subset_union_right))]
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have h_int_gt_one :
      (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s / 2 - 1) * P.f_modif t) =
      ∫ t in Set.Ioi (1 : ℝ),
        2 * (((jacobi_psi t : ℝ) : ℂ) * ((t : ℂ) ^ (s / 2) / (t : ℂ))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht))
    rw [hf_gt_one t ht, Complex.cpow_sub _ _ ht0, Complex.cpow_one]
    ring
  have h_int_lt_one :
      (∫ t in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (s / 2 - 1) * P.f_modif t) =
      ∫ t in Set.Ioi (1 : ℝ),
        2 * (((jacobi_psi t : ℝ) : ℂ) * ((t : ℂ) ^ ((1 - s) / 2) / (t : ℂ))) := by
    have h_img : (fun x : ℝ => x⁻¹) '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨inv_pos.mpr (lt_trans zero_lt_one hx), inv_lt_one_of_one_lt₀ hx⟩
      · rintro ⟨hy0, hy1⟩
        exact ⟨y⁻¹, (one_lt_inv₀ hy0).mpr hy1, inv_inv y⟩
    have h_deriv : ∀ t ∈ Set.Ioi (1 : ℝ),
        HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) (Set.Ioi 1) t :=
      fun t ht => (hasDerivAt_inv (ne_of_gt (lt_trans zero_lt_one ht))).hasDerivWithinAt
    rw [← h_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi h_deriv inv_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htc0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    have habs : |-(t ^ 2)⁻¹| = (t ^ 2)⁻¹ := by
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0))]
    rw [habs, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, hf_lt_one t ht]
    have h_inv_cpow : ((t⁻¹ : ℝ) : ℂ) ^ (s / 2 - 1) = (t : ℂ) ^ (1 - s / 2) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
      have harg : (t : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (le_of_lt ht0)]
        exact Real.pi_ne_zero.symm
      simp only [harg, ↓reduceIte, ← Complex.cpow_neg]
      congr 1; ring
    rw [h_inv_cpow]
    have ht2 : ((t : ℂ) ^ (2 : ℕ))⁻¹ = (t : ℂ) ^ (-2 : ℂ) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]
      norm_num
    rw [ht2]
    calc (t : ℂ) ^ (-2 : ℂ) * ((t : ℂ) ^ (1 - s / 2) * ((t : ℂ) ^ (1 / 2 : ℂ) *
      (2 * ↑(jacobi_psi t))))
      _ = 2 * ↑(jacobi_psi t) * ((t : ℂ) ^ (-2 : ℂ) * (t : ℂ) ^ (1 - s / 2) *
        (t : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = 2 * ↑(jacobi_psi t) * (t : ℂ) ^ ((-2 : ℂ) + (1 - s / 2) + (1 / 2 : ℂ)) := by
          rw [← Complex.cpow_add _ _ htc0, ← Complex.cpow_add _ _ htc0]
      _ = 2 * ↑(jacobi_psi t) * (t : ℂ) ^ ((1 - s) / 2 - 1) := by
          congr 2; ring
      _ = 2 * (↑(jacobi_psi t) * ((t : ℂ) ^ ((1 - s) / 2) / (t : ℂ))) := by
          rw [Complex.cpow_sub _ _ htc0, Complex.cpow_one]; ring
  have h_integrable_term : ∀ w : ℂ, MeasureTheory.IntegrableOn
      (fun t : ℝ => 2 * (((jacobi_psi t : ℝ) : ℂ) * ((t : ℂ) ^ w / (t : ℂ)))) (Set.Ioi 1) := by
    intro w
    refine ((h_int_mellin w).mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht))
    rw [hf_gt_one t ht, Complex.cpow_sub _ _ ht0, Complex.cpow_one]
    ring
  rw [h_split, h_int_lt_one, h_int_gt_one,
      ← MeasureTheory.integral_add (h_integrable_term ((1 - s) / 2)) (h_integrable_term (s / 2)),
      ← MeasureTheory.integral_div]
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)).symm
  ring

private lemma integral_jacobi_psi_eq_completedRiemannZeta₀ (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ),
      ((jacobi_psi t : ℝ) : ℂ) *
        (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)) =
    completedRiemannZeta₀ s := by
  rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀, WeakFEPair.Λ₀]
  simp only [mellin, smul_eq_mul]
  exact integral_hurwitzEvenFEPair_zero_f_modif s


private lemma abs_jacobi_psi_deriv2_le {t : ℝ} (ht : 1 ≤ t) :
    |jacobi_psi_deriv2 t| ≤ Real.exp (-Real.pi * (t - 1)) *
      ∑' n : ℕ, Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hnonneg : 0 ≤ jacobi_psi_deriv2 t :=
    tsum_nonneg (fun n => by positivity)
  rw [abs_of_nonneg hnonneg, ← tsum_mul_left]
  have hs1 : Summable (fun n : ℕ =>
      Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) := by
    have h := (summable_pow_mul_exp_sq (mul_pos Real.pi_pos ht0) 4).mul_left (Real.pi ^ 2)
    refine h.congr (fun n => ?_)
    ring_nf
  have hs2 : Summable (fun n : ℕ =>
      Real.exp (-Real.pi * (t - 1)) *
        (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2))) := by
    have h := (summable_pow_mul_exp_sq Real.pi_pos 4).mul_left (Real.pi ^ 2)
    exact (h.congr (fun n => by ring_nf)).mul_left _
  refine hs1.tsum_le_tsum (fun n => ?_) hs2
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hexp : -Real.pi * ((n : ℝ) + 1) ^ 2 * t ≤
      -Real.pi * (t - 1) + -Real.pi * ((n : ℝ) + 1) ^ 2 := by
    nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr ht)]
  calc Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)
    _ ≤ Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 *
          Real.exp (-Real.pi * (t - 1) + -Real.pi * ((n : ℝ) + 1) ^ 2) := by
        gcongr
    _ = Real.exp (-Real.pi * (t - 1)) *
          (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)) := by
        rw [Real.exp_add]
        ring

private lemma integrableOn_exp_neg_pi_mul_rpow (α : ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-Real.pi * (t - 1)) * t ^ α) (Set.Ioi (1 : ℝ)) := by
  let h : ℝ → ℝ := fun t => Real.exp (-Real.pi * (t - 1)) * t ^ (α + 2)
  have hcont : ContinuousOn h (Set.Ici (1 : ℝ)) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl
        (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))
  have htend : Filter.Tendsto h Filter.atTop (nhds 0) := tendsto_exp_neg_mul_rpow_atTop (α + 2)
  have hev : ∀ᶠ t in Filter.atTop, ‖h t‖ ≤ 1 := by
    have hball : Metric.closedBall (0 : ℝ) 1 ∈ nhds (0 : ℝ) :=
      Metric.closedBall_mem_nhds 0 zero_lt_one
    filter_upwards [htend.eventually hball] with t ht
    simpa [Metric.mem_closedBall, dist_zero_right] using ht
  rcases Filter.eventually_atTop.mp hev with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  rcases isCompact_Icc.exists_bound_of_continuousOn
      (hcont.mono (fun t ht => ht.1) : ContinuousOn h (Set.Icc 1 R)) with ⟨M₁, hM₁⟩
  let M : ℝ := max M₁ 1
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => M * t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul M
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id
        (fun t ht => Or.inl (ne_of_gt (lt_trans zero_lt_one ht))))
          ).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hle : ‖h t‖ ≤ M := by
      by_cases hR : t ≤ R
      · exact (hM₁ t ⟨le_of_lt ht, hR⟩).trans (le_max_left _ _)
      · exact (hR₀ t ((le_max_left R₀ 1).trans (le_of_lt (not_le.mp hR)))).trans (le_max_right _ _)
    have hnonneg : 0 ≤ Real.exp (-Real.pi * (t - 1)) * t ^ α := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hrew : Real.exp (-Real.pi * (t - 1)) * t ^ α = h t * t ^ (-2 : ℝ) := by
      simp only [h]
      rw [mul_assoc, ← Real.rpow_add ht0]
      ring_nf
    rw [hrew]
    have hh_nonneg : 0 ≤ h t := by simp only [h]; positivity
    have htle : h t ≤ M := by rwa [Real.norm_of_nonneg hh_nonneg] at hle
    exact mul_le_mul_of_nonneg_right htle (by positivity)

private lemma continuousOn_ibp_kernel (s : ℂ) :
    ContinuousOn
      (fun t : ℝ => (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)))
      (Set.Ioi (1 : ℝ)) := by
  refine ContinuousOn.div (ContinuousOn.add ?_ ?_) Complex.continuous_ofReal.continuousOn
    (fun t ht => Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp ht))))
  · exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      (fun t ht => Or.inl (by simp [lt_trans zero_lt_one (Set.mem_Ioi.mp ht)]))
  · exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      (fun t ht => Or.inl (by simp [lt_trans zero_lt_one (Set.mem_Ioi.mp ht)]))

private lemma norm_ibp_kernel_le (s : ℂ) {t : ℝ} (ht : t ∈ Set.Ioi (1 : ℝ)) :
    ‖(((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ))‖ ≤
      2 * t ^ (max (s / 2).re ((1 - s) / 2).re - 1) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
  have h1 : ‖(t : ℂ) ^ (s / 2)‖ ≤ t ^ (max (s / 2).re ((1 - s) / 2).re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)
  have h2 : ‖(t : ℂ) ^ ((1 - s) / 2)‖ ≤ t ^ (max (s / 2).re ((1 - s) / 2).re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _)
  calc ‖(t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)‖ / t
    _ ≤ (‖(t : ℂ) ^ (s / 2)‖ + ‖(t : ℂ) ^ ((1 - s) / 2)‖) / t := by
        gcongr; exact norm_add_le _ _
    _ ≤ (t ^ (max (s / 2).re ((1 - s) / 2).re) + t ^ (max (s / 2).re ((1 - s) / 2).re)) / t := by
        gcongr
    _ = 2 * (t ^ (max (s / 2).re ((1 - s) / 2).re) / t ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = 2 * t ^ (max (s / 2).re ((1 - s) / 2).re - 1) := by
        rw [← Real.rpow_sub ht0]

private lemma integrableOn_jacobi_psi_deriv_ibp_g1 (s : ℂ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        ((2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t : ℝ) : ℂ) *
          (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)))
      (Set.Ioi (1 : ℝ)) := by
  let α : ℝ := max (s / 2).re ((1 - s) / 2).re - 1
  let C₂ : ℝ := ∑' n : ℕ, Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)
  let C₁ : ℝ := ∑' n : ℕ, Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)
  let C : ℝ := (2 * C₂ + 3 * C₁) * 2
  have hdom : MeasureTheory.IntegrableOn
      (fun t : ℝ => C * (Real.exp (-Real.pi * (t - 1)) * t ^ (α + 2))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_exp_neg_pi_mul_rpow (α + 2)).const_mul C
  refine hdom.mono' ?_ ?_
  · have hm_d2 : Measurable jacobi_psi_deriv2 := by
      unfold jacobi_psi_deriv2
      refine Measurable.tsum (fun n => ?_)
      exact (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id)))
    have hm_d1 : ContinuousOn jacobi_psi_deriv (Set.Ioi (1 : ℝ)) := fun t ht =>
      (hasDerivAt_jacobi_psi_deriv (lt_trans zero_lt_one ht)).continuousAt.continuousWithinAt
    have hm_poly : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ => ((2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t : ℝ) : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_
      refine MeasureTheory.AEStronglyMeasurable.add ?_ ?_
      · exact ((measurable_const.mul (measurable_id.pow_const 2)).mul hm_d2).aestronglyMeasurable
      · exact ((continuousOn_const.mul continuousOn_id).mul hm_d1
          ).aestronglyMeasurable measurableSet_Ioi
    exact hm_poly.mul ((continuousOn_ibp_kernel s).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have h_le_sq : t ≤ t ^ 2 := by nlinarith
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpoly : |2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t| ≤
        (2 * C₂ + 3 * C₁) * Real.exp (-Real.pi * (t - 1)) * t ^ 2 := by
      have hd2 := abs_jacobi_psi_deriv2_le ht1
      have hd1 := abs_jacobi_psi_deriv_le ht1
      calc |2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t|
        _ ≤ |2 * t ^ 2 * jacobi_psi_deriv2 t| + |3 * t * jacobi_psi_deriv t| := abs_add_le _ _
        _ = 2 * t ^ 2 * |jacobi_psi_deriv2 t| + 3 * t * |jacobi_psi_deriv t| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t ^ 2),
              abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * t)]
        _ ≤ 2 * t ^ 2 * (Real.exp (-Real.pi * (t - 1)) * C₂) +
            3 * t ^ 2 * (Real.exp (-Real.pi * (t - 1)) * C₁) := by
            have hC1 : 0 ≤ Real.exp (-Real.pi * (t - 1)) * C₁ :=
              le_trans (abs_nonneg _) hd1
            nlinarith
        _ = (2 * C₂ + 3 * C₁) * Real.exp (-Real.pi * (t - 1)) * t ^ 2 := by ring
    have hK := norm_ibp_kernel_le s ht
    have hpow : t ^ (2 : ℕ) * t ^ α = t ^ (α + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
      ring_nf
    calc |2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t| *
          ‖(((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ))‖
      _ ≤ ((2 * C₂ + 3 * C₁) * Real.exp (-Real.pi * (t - 1)) * t ^ 2) * (2 * t ^ α) :=
          mul_le_mul hpoly hK (norm_nonneg _) (le_trans (abs_nonneg _) hpoly)
      _ = C * (Real.exp (-Real.pi * (t - 1)) * (t ^ (2 : ℕ) * t ^ α)) := by
          simp only [C]; ring
      _ = C * (Real.exp (-Real.pi * (t - 1)) * t ^ (α + 2)) := by rw [hpow]

private lemma integrableOn_jacobi_psi_deriv_ibp_g2 (s : ℂ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (s * (s - 1) / 2) * ((jacobi_psi t : ℝ) : ℂ) *
          (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)))
      (Set.Ioi (1 : ℝ)) := by
  let α : ℝ := max (s / 2).re ((1 - s) / 2).re - 1
  let C₀ : ℝ := ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2)
  let C : ℝ := ‖s * (s - 1) / 2‖ * C₀ * 2
  have hdom : MeasureTheory.IntegrableOn
      (fun t : ℝ => C * (Real.exp (-Real.pi * (t - 1)) * t ^ α)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_exp_neg_pi_mul_rpow α).const_mul C
  refine hdom.mono' ?_ ?_
  · have hpsi_cont : ContinuousOn jacobi_psi (Set.Ioi (1 : ℝ)) := fun t ht =>
      (hasDerivAt_jacobi_psi (lt_trans zero_lt_one ht)).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hpsi_cont)).mul
      (continuousOn_ibp_kernel s)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpsi := abs_jacobi_psi_le ht1
    have hK := norm_ibp_kernel_le s ht
    calc ‖s * (s - 1) / 2‖ * |jacobi_psi t| *
          ‖(((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ))‖
      _ ≤ ‖s * (s - 1) / 2‖ * (Real.exp (-Real.pi * (t - 1)) * C₀) * (2 * t ^ α) := by
          gcongr
      _ = C * (Real.exp (-Real.pi * (t - 1)) * t ^ α) := by
          simp only [C]; ring


private lemma integral_jacobi_psi_deriv_ibp (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ),
      ((2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t : ℝ) : ℂ) *
        (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)) =
    1 / 2 + (s * (s - 1) / 2) *
      ∫ t in Set.Ioi (1 : ℝ),
        ((jacobi_psi t : ℝ) : ℂ) *
          (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)) := by
  let g1 : ℝ → ℂ := fun t =>
    ((2 * t ^ 2 * jacobi_psi_deriv2 t + 3 * t * jacobi_psi_deriv t : ℝ) : ℂ) *
      (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ))
  let g2 : ℝ → ℂ := fun t =>
    (s * (s - 1) / 2) * ((jacobi_psi t : ℝ) : ℂ) *
      (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ))
  have hint1 : MeasureTheory.IntegrableOn g1 (Set.Ioi (1 : ℝ)) :=
    integrableOn_jacobi_psi_deriv_ibp_g1 s
  have hint2 : MeasureTheory.IntegrableOn g2 (Set.Ioi (1 : ℝ)) :=
    integrableOn_jacobi_psi_deriv_ibp_g2 s
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (1 : ℝ)) (f := ibp_primitive s) (f' := fun t => g1 t - g2 t) (m := (0 : ℂ))
    (fun t ht => hasDerivAt_ibp_primitive s (lt_of_lt_of_le zero_lt_one ht))
    (hint1.sub hint2)
    (tendsto_ibp_primitive_atTop s)
  rw [ibp_primitive_one s] at hftc
  rw [MeasureTheory.integral_sub hint1 hint2] at hftc
  have hmul : ∫ t in Set.Ioi (1 : ℝ), g2 t =
      (s * (s - 1) / 2) * ∫ t in Set.Ioi (1 : ℝ),
        ((jacobi_psi t : ℝ) : ℂ) *
          (((t : ℂ) ^ (s / 2) + (t : ℂ) ^ ((1 - s) / 2)) / (t : ℂ)) := by
    simp only [g2, mul_assoc]
    exact MeasureTheory.integral_const_mul _ _
  linear_combination hftc + hmul

theorem xiDecale_eq_two_mul_integral_Jacobi_theta_kernel (z : ℂ) :
    xiDecale z =
      2 * ∫ u in Set.Ioi (0 : ℝ),
        (Jacobi_theta_kernel u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
  rw [integral_Jacobi_theta_kernel_eq_integral_Ioi_one z]
  have hs_sub : 1 / 2 - z = 1 - (1 / 2 + z) := by ring
  rw [hs_sub, integral_jacobi_psi_deriv_ibp (1 / 2 + z),
    integral_jacobi_psi_eq_completedRiemannZeta₀ (1 / 2 + z)]
  unfold xiDecale xiEntiere
  ring

-- Fourrier_Riemann, not in mathlib ---
theorem exists_riemann_kernel :
    ∃ Phi : ℝ → ℝ, (∀ u ≥ 0, 0 < Phi u) ∧
      (∀ σ : ℝ, MeasureTheory.IntegrableOn
        (fun u : ℝ => Phi u * Real.cosh (σ * u)) (Set.Ioi (0 : ℝ))) ∧
      ∀ z : ℂ, xiDecale z = 2 * ∫ u in Set.Ioi (0 : ℝ),
      (Phi u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
  exact ⟨Jacobi_theta_kernel, fun u hu => Jacobi_theta_kernel_pos hu,
    integrableOn_Jacobi_theta_kernel_cosh, xiDecale_eq_two_mul_integral_Jacobi_theta_kernel⟩


------------------------------------------------------------------------
-- RiemannEndProof ---









end RiemannDef
