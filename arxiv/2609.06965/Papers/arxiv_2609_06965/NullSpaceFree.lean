module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teng-Chao Sun, Tiexiang Li, Wen-Wei Lin,
   Xing-Long Lyu, "Null-Space-Free 6D Spectral Embedding with Local Rayleigh Quotient Recovery
   for 3D Quasiperiodic Maxwell's Eigenproblems", arXiv:2609.06965,
   https://arxiv.org/abs/2609.06965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06965.DiscreteMaxwell

/-! # Null-Space-Free Longitudinal-Transverse Reduction

This module formalizes Section 3 of Sun, Li, Lin, and Lyu (`arXiv:2609.06965`):
- the non-parallelism condition (`Remark 3.1`: `q_ξ` is nonparallel to `t = (1, 1, 1)^T` for every
  retained mode `ξ`) and strict positivity of the modewise normalization factors `Q_q`,
  `3 Q_q - Q_p`, and `3 Q_q^2 - Q_q Q_p`;
- explicit construction of the orthonormal longitudinal basis `U_0 = G Q_q^{-1/2}` and orthonormal
  transverse bases `U_1`, `U_2`, `U_r = [U_1, U_2]`;
- Theorem 3.2 (`thm_null_space_free_basis`): `[U_0, U_1, U_2]` is unitary, `K U_0 = 0`,
  `K U_1 = U_1 Q_q`, `K U_2 = U_2 Q_q`, `range(U_r) = range(K) = ker(G^*)`, and
  `K = U_r Q_r U_r^*` with `Q_r = diag(Q_q, Q_q) > 0`;
- positive definiteness of the reduced operator `K_r = Q_r^{1/2} U_r^* M^{-1} U_r Q_r^{1/2}` and
  exact bijection of positive eigenpairs between `K U = λ̃ M U` and `K_r v = λ̃ v`.

## Main declarations

- `Papers.arxiv_2609_06965.NonParallelAllOnes`, `normSq`, `transverseDenom`, `u1Denom`
- `Papers.arxiv_2609_06965.longitudinalBasis`, `transverseBasis1`, `transverseBasis2`,
  `transverseBasis`, `fullOrthonormalBasis`, `reducedCurlDiag`
- `Papers.arxiv_2609_06965.thm_null_space_free_basis`, `reducedStiffnessMatrix`,
  `reducedStiffnessMatrix_posDef`, `gevp_pos_eigenpair_iff_reduced_eigenpair`

## Source correspondence

- `main_arxiv.tex` (Section 3, Eqs. (3.1)–(3.6), Theorem 3.2).

## Formalization Notes

None.
-/

public section

open Matrix Finset BigOperators
open scoped ComplexOrder

namespace Papers.arxiv_2609_06965

/-! ### Modewise Normalization Factors and Non-Parallelism Condition -/

section Normalization

variable {ι : Type*}

/-- Standing non-parallelism hypothesis (`Remark 3.1`): no effective wave vector `q_ξ` is parallel
to the reference direction `t = (1, 1, 1)^T` (which also ensures `q_ξ ≠ 0`). -/
@[nolint defsWithUnderscore]
def NonParallelAllOnes (q : ι → Fin 3 → ℝ) : Prop :=
  ∀ ξ : ι, ¬(q ξ 0 = q ξ 1 ∧ q ξ 1 = q ξ 2)

theorem nonParallelAllOnes_iff_not_smul (q : ι → Fin 3 → ℝ) :
    NonParallelAllOnes q ↔ ∀ (ξ : ι) (c : ℝ), q ξ ≠ fun _ ↦ c := by
  constructor
  · intro hq ξ c hc
    apply hq ξ
    exact ⟨by rw [hc], by rw [hc]⟩
  · intro h ξ ⟨h01, h12⟩
    apply h ξ (q ξ 1)
    ext i
    fin_cases i <;> simp [h01, h12]

/-- Squared Euclidean norm `‖q_ξ‖_2^2 = q_{ξ,1}^2 + q_{ξ,2}^2 + q_{ξ,3}^2` (`Q_q`). -/
@[nolint defsWithUnderscore]
def normSq (q : ι → Fin 3 → ℝ) (ξ : ι) : ℝ :=
  q ξ 0 ^ 2 + q ξ 1 ^ 2 + q ξ 2 ^ 2

/-- Transverse denominator `3 ‖q_ξ‖_2^2 - (q_{ξ,1} + q_{ξ,2} + q_{ξ,3})^2` (`3 Q_q - Q_p`). -/
@[nolint defsWithUnderscore]
def transverseDenom (q : ι → Fin 3 → ℝ) (ξ : ι) : ℝ :=
  3 * normSq q ξ - (q ξ 0 + q ξ 1 + q ξ 2) ^ 2

/-- First transverse normalization denominator `3 ‖q_ξ‖_2^4 - ‖q_ξ‖_2^2 (∑ q_{ξ,c})^2`
(`3 Q_q^2 - Q_q Q_p`). -/
@[nolint defsWithUnderscore]
def u1Denom (q : ι → Fin 3 → ℝ) (ξ : ι) : ℝ :=
  3 * normSq q ξ ^ 2 - normSq q ξ * (q ξ 0 + q ξ 1 + q ξ 2) ^ 2

theorem transverseDenom_eq_sum_sq (q : ι → Fin 3 → ℝ) (ξ : ι) :
    transverseDenom q ξ = (q ξ 0 - q ξ 1) ^ 2 + (q ξ 1 - q ξ 2) ^ 2 + (q ξ 2 - q ξ 0) ^ 2 := by
  simp only [transverseDenom, normSq]
  ring

theorem u1Denom_eq_mul (q : ι → Fin 3 → ℝ) (ξ : ι) :
    u1Denom q ξ = normSq q ξ * transverseDenom q ξ := by
  simp only [u1Denom, transverseDenom]
  ring

theorem transverseDenom_pos {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) (ξ : ι) :
    0 < transverseDenom q ξ := by
  rw [transverseDenom_eq_sum_sq]
  have h1 := sq_nonneg (q ξ 0 - q ξ 1)
  have h2 := sq_nonneg (q ξ 1 - q ξ 2)
  have h3 := sq_nonneg (q ξ 2 - q ξ 0)
  by_contra hle
  push Not at hle
  have hs1 : q ξ 0 - q ξ 1 = 0 := by nlinarith
  have hs2 : q ξ 1 - q ξ 2 = 0 := by nlinarith
  exact hq ξ ⟨sub_eq_zero.mp hs1, sub_eq_zero.mp hs2⟩

theorem normSq_pos {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) (ξ : ι) :
    0 < normSq q ξ := by
  have ht := transverseDenom_pos hq ξ
  have hsq : 0 ≤ (q ξ 0 + q ξ 1 + q ξ 2) ^ 2 := sq_nonneg _
  simp only [transverseDenom] at ht
  linarith

theorem u1Denom_pos {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) (ξ : ι) :
    0 < u1Denom q ξ := by
  rw [u1Denom_eq_mul]
  exact mul_pos (normSq_pos hq ξ) (transverseDenom_pos hq ξ)

theorem nonParallelAllOnes_ne_zero {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) (ξ : ι) :
    q ξ ≠ 0 := by
  intro h0
  have := normSq_pos hq ξ
  simp [normSq, h0] at this

end Normalization

/-- Reference block `T_1 = [I, I, I]^T ∈ ℂ^{3N_F × N_F}`. -/
@[nolint defsWithUnderscore]
def refOnesBlock (ι : Type*) [DecidableEq ι] : Matrix (Fin 3 × ι) ι ℂ :=
  Matrix.of fun ⟨_, ξ₁⟩ ξ₂ ↦ if ξ₁ = ξ₂ then 1 else 0

section BasisDefs

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal wave-number norm-squared operator `Q_q = Q_1^* Q_1 + Q_2^* Q_2 + Q_3^* Q_3`
(Eq. (3.1)). -/
@[nolint defsWithUnderscore]
def diagNormSq (q : ι → Fin 3 → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun ξ ↦ (normSq q ξ : ℂ)

/-- Diagonal wave-number sum operator `Q_s = Q_1 + Q_2 + Q_3` (Eq. (3.1)). -/
@[nolint defsWithUnderscore]
def diagSum (q : ι → Fin 3 → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun ξ ↦ ((q ξ 0 + q ξ 1 + q ξ 2 : ℝ) : ℂ)

/-- Diagonal squared wave-number sum operator `Q_p = Q_s Q_s^*` (Eq. (3.1)). -/
@[nolint defsWithUnderscore]
def diagSumSq (q : ι → Fin 3 → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun ξ ↦ (((q ξ 0 + q ξ 1 + q ξ 2) ^ 2 : ℝ) : ℂ)

/-- Orthonormal longitudinal basis `U_0 = G Q_q^{-1/2} ∈ ℂ^{3N_F × N_F}`
(Eq. (3.2)). -/
@[nolint defsWithUnderscore]
noncomputable def longitudinalBasis (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) ι ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦
    if ξ₁ = ξ₂ then ((q ξ₁ c / Real.sqrt (normSq q ξ₁) : ℝ) : ℂ) else 0

/-- Unnormalized first transverse block `Û_1` (Eq. (3.3c)). -/
@[nolint defsWithUnderscore]
def transverseBasis1Raw (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) ι ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦
    if ξ₁ = ξ₂ then
      ((normSq q ξ₁ - q ξ₁ c * (q ξ₁ 0 + q ξ₁ 1 + q ξ₁ 2) : ℝ) : ℂ)
    else 0

/-- Orthonormal first transverse basis `U_1 = Û_1 (3 Q_q^2 - Q_q Q_p)^{-1/2}`
(Eq. (3.3d)). -/
@[nolint defsWithUnderscore]
noncomputable def transverseBasis1 (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) ι ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦
    if ξ₁ = ξ₂ then
      (((normSq q ξ₁ - q ξ₁ c * (q ξ₁ 0 + q ξ₁ 1 + q ξ₁ 2)) / Real.sqrt (u1Denom q ξ₁) : ℝ) : ℂ)
    else 0

theorem transverseBasis1_def (q : ι → Fin 3 → ℝ) :
    transverseBasis1 q = Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦ if ξ₁ = ξ₂ then
      (((normSq q ξ₁ - q ξ₁ c * (q ξ₁ 0 + q ξ₁ 1 + q ξ₁ 2)) / Real.sqrt (u1Denom q ξ₁) : ℝ) : ℂ)
    else 0 := by
  rfl

/-- Unnormalized second transverse block `Û_2 = Q^* T_1` (Eq. (3.3g)). -/
@[nolint defsWithUnderscore]
def transverseBasis2Raw (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) ι ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦
    if ξ₁ = ξ₂ then
      ((match c with
        | 0 => q ξ₁ 2 - q ξ₁ 1
        | 1 => q ξ₁ 0 - q ξ₁ 2
        | 2 => q ξ₁ 1 - q ξ₁ 0 : ℝ) : ℂ)
    else 0

/-- Orthonormal second transverse basis `U_2 = Û_2 (3 Q_q - Q_p)^{-1/2}`
(Eq. (3.3h)). -/
@[nolint defsWithUnderscore]
noncomputable def transverseBasis2 (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) ι ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦
    if ξ₁ = ξ₂ then
      (((match c with
        | 0 => q ξ₁ 2 - q ξ₁ 1
        | 1 => q ξ₁ 0 - q ξ₁ 2
        | 2 => q ξ₁ 1 - q ξ₁ 0) / Real.sqrt (transverseDenom q ξ₁) : ℝ) : ℂ)
    else 0

theorem transverseBasis2_def (q : ι → Fin 3 → ℝ) :
    transverseBasis2 q = Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦ if ξ₁ = ξ₂ then (((match c with
      | 0 => q ξ₁ 2 - q ξ₁ 1 | 1 => q ξ₁ 0 - q ξ₁ 2 | 2 => q ξ₁ 1 - q ξ₁ 0) /
      Real.sqrt (transverseDenom q ξ₁) : ℝ) : ℂ) else 0 := by
  rfl

/-- Combined orthonormal transverse basis `U_r = [U_1, U_2] ∈ ℂ^{3N_F × 2N_F}`. -/
@[nolint defsWithUnderscore]
noncomputable def transverseBasis (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ⟨k, ξ₂⟩ ↦
    match k with
    | 0 => transverseBasis1 q (c, ξ₁) ξ₂
    | 1 => transverseBasis2 q (c, ξ₁) ξ₂

theorem transverseBasis_def (q : ι → Fin 3 → ℝ) :
    transverseBasis q = Matrix.of fun ⟨c, ξ₁⟩ ⟨k, ξ₂⟩ ↦
      match k with | 0 => transverseBasis1 q (c, ξ₁) ξ₂ | 1 => transverseBasis2 q (c, ξ₁) ξ₂ := by
  rfl

/-- Full unitary modewise basis `[U_0, U_1, U_2] ∈ ℂ^{3N_F × 3N_F}`. -/
@[nolint defsWithUnderscore]
noncomputable def fullOrthonormalBasis (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ⟨k, ξ₂⟩ ↦
    match k with
    | 0 => longitudinalBasis q (c, ξ₁) ξ₂
    | 1 => transverseBasis1 q (c, ξ₁) ξ₂
    | 2 => transverseBasis2 q (c, ξ₁) ξ₂

/-- Reduced positive diagonal block `Q_r = diag(Q_q, Q_q) ∈ ℂ^{2N_F × 2N_F}`
(Eq. (3.4)). -/
@[nolint defsWithUnderscore]
def reducedCurlDiag (q : ι → Fin 3 → ℝ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.diagonal fun ⟨_, ξ⟩ ↦ (normSq q ξ : ℂ)

/-- Square root `Q_r^{1/2} = diag(Q_q^{1/2}, Q_q^{1/2}) ∈ ℂ^{2N_F × 2N_F}`. -/
@[nolint defsWithUnderscore]
noncomputable def reducedCurlDiagSqrt (q : ι → Fin 3 → ℝ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.diagonal fun ⟨_, ξ⟩ ↦ ((Real.sqrt (normSq q ξ) : ℝ) : ℂ)

theorem reducedCurlDiagSqrt_def (q : ι → Fin 3 → ℝ) :
    reducedCurlDiagSqrt q = Matrix.diagonal fun ⟨_, ξ⟩ ↦ ((Real.sqrt (normSq q ξ) : ℝ) : ℂ) := by
  rfl

/-- Inverse square root `Q_r^{-1/2} = diag(Q_q^{-1/2}, Q_q^{-1/2}) ∈ ℂ^{2N_F × 2N_F}`. -/
@[nolint defsWithUnderscore]
noncomputable def reducedCurlDiagInvSqrt (q : ι → Fin 3 → ℝ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.diagonal fun ⟨_, ξ⟩ ↦ ((1 / Real.sqrt (normSq q ξ) : ℝ) : ℂ)

@[simp]
theorem reducedCurlDiagSqrt_conjTranspose (q : ι → Fin 3 → ℝ) :
    (reducedCurlDiagSqrt q)ᴴ = reducedCurlDiagSqrt q := by
  ext ⟨k₁, ξ₁⟩ ⟨k₂, ξ₂⟩
  simp only [reducedCurlDiagSqrt, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : (k₁, ξ₁) = (k₂, ξ₂)
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm h]
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    simp

end BasisDefs

section NullSpaceFree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reducedCurlDiagSqrt_mul_self
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    reducedCurlDiagSqrt q * reducedCurlDiagSqrt q = reducedCurlDiag q := by
  ext ⟨k₁, ξ₁⟩ ⟨k₂, ξ₂⟩
  simp only [reducedCurlDiagSqrt, reducedCurlDiag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (normSq_pos hq ξ₁).le]
  · rfl

theorem reducedCurlDiagSqrt_mul_invSqrt
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    reducedCurlDiagSqrt q * reducedCurlDiagInvSqrt q = 1 := by
  ext ⟨k₁, ξ₁⟩ ⟨k₂, ξ₂⟩
  simp only [reducedCurlDiagSqrt, reducedCurlDiagInvSqrt, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hsqrt_ne : Real.sqrt (normSq q ξ₁) ≠ 0 := (Real.sqrt_pos.mpr (normSq_pos hq ξ₁)).ne'
    rw [← Complex.ofReal_mul, mul_one_div_cancel hsqrt_ne, Complex.ofReal_one]
  · rfl

theorem reducedCurlDiagInvSqrt_mul_sqrt
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    reducedCurlDiagInvSqrt q * reducedCurlDiagSqrt q = 1 := by
  ext ⟨k₁, ξ₁⟩ ⟨k₂, ξ₂⟩
  simp only [reducedCurlDiagSqrt, reducedCurlDiagInvSqrt, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hsqrt_ne : Real.sqrt (normSq q ξ₁) ≠ 0 := (Real.sqrt_pos.mpr (normSq_pos hq ξ₁)).ne'
    rw [← Complex.ofReal_mul, one_div_mul_cancel hsqrt_ne, Complex.ofReal_one]
  · rfl

theorem diagNormSq_eq_sum_mul (q : ι → Fin 3 → ℝ) :
    diagNormSq q =
      (diagWaveBlock q 0)ᴴ * diagWaveBlock q 0 +
      (diagWaveBlock q 1)ᴴ * diagWaveBlock q 1 +
      (diagWaveBlock q 2)ᴴ * diagWaveBlock q 2 := by
  ext ξ₁ ξ₂
  rw [diagWaveBlock_conjTranspose, diagWaveBlock_conjTranspose, diagWaveBlock_conjTranspose]
  simp only [Matrix.add_apply, diagNormSq, normSq, diagWaveBlock_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    push_cast
    ring
  · simp

theorem diagSumSq_eq_mul_conjTranspose (q : ι → Fin 3 → ℝ) :
    diagSumSq q = diagSum q * (diagSum q)ᴴ := by
  ext ξ₁ ξ₂
  simp only [diagSumSq, diagSum, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : ξ₁ = ξ₂
  · subst h
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RCLike.star_def,
      Complex.conj_ofReal]
    push_cast
    ring
  · simp [h]

/-- Projection identity Eq. (3.3c): `Û_1 = (I - U_0 U_0^*) T_1 Q_q`. -/
theorem transverseBasis1Raw_eq_proj {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    transverseBasis1Raw q =
      (1 - longitudinalBasis q * (longitudinalBasis q)ᴴ) * refOnesBlock ι * diagNormSq q := by
  ext ⟨c, ξ₁⟩ ξ₂
  simp only [transverseBasis1Raw, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sub_apply, Matrix.one_apply, Matrix.conjTranspose_apply, longitudinalBasis,
    refOnesBlock, diagNormSq, Matrix.diagonal_apply, Prod.mk.injEq,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    have hsqrt_ne : (Real.sqrt (normSq q ξ₁) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (normSq_pos hq ξ₁)).ne'
    have hsq : (Real.sqrt (normSq q ξ₁) : ℂ) ^ 2 = (normSq q ξ₁ : ℂ) := by
      exact_mod_cast Real.sq_sqrt (normSq_pos hq ξ₁).le
    have hreal_star (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    simp only [↓reduceIte, Fin.sum_univ_three, hreal_star]
    fin_cases c <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        zero_ne_one, one_ne_zero, Fin.reduceEq, true_and, false_and, ↓reduceIte]
       push_cast
       field_simp [hsqrt_ne]
       rw [hsq]
       ring)
  · simp [hξ]

/-- Curl identity Eq. (3.3g): `Û_2 = Q^* T_1`. -/
theorem transverseBasis2Raw_eq_conjTranspose_curl_mul (q : ι → Fin 3 → ℝ) :
    transverseBasis2Raw q = (discreteCurl q)ᴴ * refOnesBlock ι := by
  ext ⟨c, ξ₁⟩ ξ₂
  simp only [transverseBasis2Raw, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, discreteCurl_apply, refOnesBlock,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    simp only [↓reduceIte, Fin.sum_univ_three]
    fin_cases c <;>
      (simp [curlSymbol_def, Matrix.of_apply]; ring)
  · simp [hξ, Ne.symm hξ]

end NullSpaceFree

/-! ### Unitarity and Spectral Decomposition of the Stiffness Matrix (Theorem 3.2) -/

section ModewiseOrthonormal

private noncomputable def basisEntryReal
    {ι : Type*} (q : ι → Fin 3 → ℝ) (k c : Fin 3) (ξ : ι) : ℝ :=
  match k with
  | 0 => q ξ c / Real.sqrt (normSq q ξ)
  | 1 => (normSq q ξ - q ξ c * (q ξ 0 + q ξ 1 + q ξ 2)) / Real.sqrt (u1Denom q ξ)
  | 2 =>
      (match c with
        | 0 => q ξ 2 - q ξ 1
        | 1 => q ξ 0 - q ξ 2
        | 2 => q ξ 1 - q ξ 0) / Real.sqrt (transverseDenom q ξ)

private lemma fullOrthonormalBasis_diag_eq
    {ι : Type*} [DecidableEq ι] (q : ι → Fin 3 → ℝ) (c k : Fin 3) (ξ : ι) :
    fullOrthonormalBasis q (c, ξ) (k, ξ) = (basisEntryReal q k c ξ : ℂ) := by
  fin_cases k <;>
    simp [fullOrthonormalBasis, longitudinalBasis, transverseBasis1, transverseBasis2,
      basisEntryReal]

private lemma modewise_orthonormal_columns_real
    {ι : Type*} {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) (ξ : ι) (k₁ k₂ : Fin 3) :
    (∑ c : Fin 3, basisEntryReal q k₁ c ξ * basisEntryReal q k₂ c ξ) =
      if k₁ = k₂ then 1 else 0 := by
  have hns_pos := normSq_pos hq ξ
  have htd_pos := transverseDenom_pos hq ξ
  have hu1_pos := u1Denom_pos hq ξ
  have hsq_ns : Real.sqrt (normSq q ξ) ^ 2 = normSq q ξ := Real.sq_sqrt hns_pos.le
  have hsq_td : Real.sqrt (transverseDenom q ξ) ^ 2 = transverseDenom q ξ :=
    Real.sq_sqrt htd_pos.le
  have hsq_u1 : Real.sqrt (u1Denom q ξ) ^ 2 = u1Denom q ξ := Real.sq_sqrt hu1_pos.le
  simp only [Fin.sum_univ_three, basisEntryReal]
  fin_cases k₁ <;> fin_cases k₂
  · simp only [↓reduceIte]
    field_simp [hns_pos.ne']
    rw [hsq_ns]
    simp [normSq]
  · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]
    field_simp [hns_pos.ne', hu1_pos.ne']
    simp only [normSq]; ring
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    field_simp [hns_pos.ne', htd_pos.ne']
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, one_ne_zero, ↓reduceIte]
    field_simp [hns_pos.ne', hu1_pos.ne']
    simp only [normSq]; ring
  · simp only [↓reduceIte]
    field_simp [hu1_pos.ne']
    rw [hsq_u1]
    simp only [u1Denom, normSq]; ring
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    field_simp [hu1_pos.ne', htd_pos.ne']
    ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
    field_simp [hns_pos.ne', htd_pos.ne']
    ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    field_simp [hu1_pos.ne', htd_pos.ne']
    ring
  · simp only [↓reduceIte]
    field_simp [htd_pos.ne']
    rw [hsq_td, transverseDenom_eq_sum_sq]
    ring

private lemma modewise_orthonormal_columns
    {ι : Type*} [DecidableEq ι]
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) (ξ : ι) (k₁ k₂ : Fin 3) :
    (∑ c : Fin 3,
      star (fullOrthonormalBasis q (c, ξ) (k₁, ξ)) *
        fullOrthonormalBasis q (c, ξ) (k₂, ξ)) =
      if k₁ = k₂ then 1 else 0 := by
  have hreal := congrArg Complex.ofReal (modewise_orthonormal_columns_real hq ξ k₁ k₂)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero] at hreal
  convert hreal using 2 with c
  rw [fullOrthonormalBasis_diag_eq, fullOrthonormalBasis_diag_eq,
    RCLike.star_def, Complex.conj_ofReal]

end ModewiseOrthonormal

section NullSpaceFreeSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Column unitarity `[U_0, U_1, U_2]^* [U_0, U_1, U_2] = I`. -/
theorem fullOrthonormalBasis_conjTranspose_mul_self
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    (fullOrthonormalBasis q)ᴴ * fullOrthonormalBasis q = 1 := by
  ext ⟨k₁, ξ₁⟩ ⟨k₂, ξ₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    simp only [and_true]
    have hdiag :
        (∑ c : Fin 3, ∑ ξ : ι,
          star (fullOrthonormalBasis q (c, ξ) (k₁, ξ₁)) *
            fullOrthonormalBasis q (c, ξ) (k₂, ξ₁)) =
        ∑ c : Fin 3,
          star (fullOrthonormalBasis q (c, ξ₁) (k₁, ξ₁)) *
            fullOrthonormalBasis q (c, ξ₁) (k₂, ξ₁) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single ξ₁]
      · intro ξ _ hξ'
        fin_cases k₁ <;>
          simp [fullOrthonormalBasis, longitudinalBasis, transverseBasis1, transverseBasis2, hξ']
      · intro hmem
        exact absurd (Finset.mem_univ ξ₁) hmem
    rw [hdiag]
    exact modewise_orthonormal_columns hq ξ₁ k₁ k₂
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hξ]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero (M := ℂ) fun ξ _ ↦ ?_
    by_cases h1 : ξ = ξ₁
    · subst h1
      fin_cases k₂ <;>
        simp [fullOrthonormalBasis, longitudinalBasis, transverseBasis1, transverseBasis2, hξ]
    · fin_cases k₁ <;>
        simp [fullOrthonormalBasis, longitudinalBasis, transverseBasis1, transverseBasis2, h1]

/-- Row unitarity `[U_0, U_1, U_2] [U_0, U_1, U_2]^* = I`. -/
theorem fullOrthonormalBasis_mul_conjTranspose_self
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    fullOrthonormalBasis q * (fullOrthonormalBasis q)ᴴ = 1 := by
  have hleft := fullOrthonormalBasis_conjTranspose_mul_self hq
  have hdet : IsUnit (fullOrthonormalBasis q).det := Matrix.isUnit_det_of_left_inverse hleft
  rw [← Matrix.inv_eq_left_inv hleft]
  exact Matrix.mul_nonsing_inv _ hdet

/-- Completeness resolution `U_0 U_0^* + U_r U_r^* = I`. -/
theorem longitudinal_plus_transverse_projector
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    longitudinalBasis q * (longitudinalBasis q)ᴴ +
      transverseBasis q * (transverseBasis q)ᴴ = 1 := by
  have hfull := fullOrthonormalBasis_mul_conjTranspose_self hq
  ext ⟨c₁, ξ₁⟩ ⟨c₂, ξ₂⟩
  have hentry := congrFun (congrFun hfull (c₁, ξ₁)) (c₂, ξ₂)
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    fullOrthonormalBasis, transverseBasis, Matrix.of_apply] at hentry ⊢
  linear_combination hentry

/-- Column orthonormality `U_r^* U_r = I`. -/
theorem transverseBasis_conjTranspose_mul_self
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    (transverseBasis q)ᴴ * transverseBasis q = 1 := by
  ext ⟨k₁, ξ₁⟩ ⟨k₂, ξ₂⟩
  have h := congrFun (congrFun (fullOrthonormalBasis_conjTranspose_mul_self hq)
    (k₁.succ, ξ₁)) (k₂.succ, ξ₂)
  fin_cases k₁ <;> fin_cases k₂ <;>
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, fullOrthonormalBasis,
      transverseBasis, Matrix.one_apply] using h

/-- Longitudinal null-space property `K U_0 = 0`. -/
theorem stiffnessMatrix_mul_longitudinalBasis (q : ι → Fin 3 → ℝ) :
    stiffnessMatrix q * longitudinalBasis q = 0 := by
  ext ⟨c, ξ₁⟩ ξ₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stiffnessMatrix_apply,
    longitudinalBasis, Matrix.of_apply, Matrix.zero_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    simp only [↓reduceIte, Fin.sum_univ_three]
    fin_cases c <;>
      (simp [curlSymbol_def]; ring)
  · simp [hξ]

/-- First transverse eigen-block identity `K U_1 = U_1 Q_q`. -/
theorem stiffnessMatrix_mul_transverseBasis1 (q : ι → Fin 3 → ℝ) :
    stiffnessMatrix q * transverseBasis1 q = transverseBasis1 q * diagNormSq q := by
  ext ⟨c, ξ₁⟩ ξ₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stiffnessMatrix_apply,
    transverseBasis1, diagNormSq, Matrix.diagonal_apply, Matrix.of_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    simp only [↓reduceIte, Fin.sum_univ_three]
    fin_cases c <;>
      (simp [curlSymbol_def, normSq]; ring)
  · simp [hξ]

/-- Second transverse eigen-block identity `K U_2 = U_2 Q_q`. -/
theorem stiffnessMatrix_mul_transverseBasis2 (q : ι → Fin 3 → ℝ) :
    stiffnessMatrix q * transverseBasis2 q = transverseBasis2 q * diagNormSq q := by
  ext ⟨c, ξ₁⟩ ξ₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stiffnessMatrix_apply,
    transverseBasis2, diagNormSq, Matrix.diagonal_apply, Matrix.of_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    simp only [↓reduceIte, Fin.sum_univ_three]
    fin_cases c <;>
      (simp [curlSymbol_def, normSq]; ring)
  · simp [hξ]

/-- **Theorem 3.2**: Under the non-parallelism assumption
of Remark 3.1, `[U_0, U_1, U_2]` is unitary, `Q_r = diag(Q_q, Q_q)` is positive definite,
`K = U_r Q_r U_r^*`, and `range(U_r) = range(K) = ker(G^*)`. -/
theorem thm_null_space_free_basis
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) :
    (fullOrthonormalBasis q)ᴴ * fullOrthonormalBasis q = 1 ∧
    fullOrthonormalBasis q * (fullOrthonormalBasis q)ᴴ = 1 ∧
    (reducedCurlDiag q).PosDef ∧
    stiffnessMatrix q = transverseBasis q * reducedCurlDiag q * (transverseBasis q)ᴴ ∧
    (∀ U : Fin 3 × ι → ℂ,
      (∃ w : Fin 2 × ι → ℂ, transverseBasis q *ᵥ w = U) ↔
        ∃ x : Fin 3 × ι → ℂ, stiffnessMatrix q *ᵥ x = U) ∧
    ∀ U : Fin 3 × ι → ℂ,
      (∃ w : Fin 2 × ι → ℂ, transverseBasis q *ᵥ w = U) ↔ (discreteGrad q)ᴴ *ᵥ U = 0 := by
  have hQr_pos : (reducedCurlDiag q).PosDef := by
    refine Matrix.posDef_diagonal_iff.mpr fun ⟨_, ξ⟩ ↦ ?_
    rw [← Complex.ofReal_zero, Complex.real_lt_real]
    exact normSq_pos hq ξ
  have hKU : stiffnessMatrix q * fullOrthonormalBasis q =
      fullOrthonormalBasis q *
        Matrix.diagonal fun ⟨k, ξ⟩ ↦ if k = 0 then (0 : ℂ) else (normSq q ξ : ℂ) := by
    ext ⟨c, ξ₁⟩ ⟨k, ξ₂⟩
    fin_cases k
    · have h0 := congrFun (congrFun (stiffnessMatrix_mul_longitudinalBasis q) (c, ξ₁)) ξ₂
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, fullOrthonormalBasis,
        Matrix.diagonal_apply] using h0
    · have h1 := congrFun (congrFun (stiffnessMatrix_mul_transverseBasis1 q) (c, ξ₁)) ξ₂
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, fullOrthonormalBasis,
        diagNormSq, Matrix.diagonal_apply] using h1
    · have h2 := congrFun (congrFun (stiffnessMatrix_mul_transverseBasis2 q) (c, ξ₁)) ξ₂
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, fullOrthonormalBasis,
        diagNormSq, Matrix.diagonal_apply] using h2
  have hK_decomp :
      stiffnessMatrix q = transverseBasis q * reducedCurlDiag q * (transverseBasis q)ᴴ := by
    have hK_full : stiffnessMatrix q =
        fullOrthonormalBasis q *
          (Matrix.diagonal fun ⟨k, ξ⟩ ↦ if k = 0 then (0 : ℂ) else (normSq q ξ : ℂ)) *
          (fullOrthonormalBasis q)ᴴ := by
      calc
        stiffnessMatrix q = stiffnessMatrix q * 1 := by rw [Matrix.mul_one]
        _ = stiffnessMatrix q * (fullOrthonormalBasis q * (fullOrthonormalBasis q)ᴴ) := by
              rw [fullOrthonormalBasis_mul_conjTranspose_self hq]
        _ = (stiffnessMatrix q * fullOrthonormalBasis q) * (fullOrthonormalBasis q)ᴴ := by
              rw [Matrix.mul_assoc]
        _ = fullOrthonormalBasis q *
              (Matrix.diagonal fun ⟨k, ξ⟩ ↦ if k = 0 then (0 : ℂ) else (normSq q ξ : ℂ)) *
              (fullOrthonormalBasis q)ᴴ := by
              rw [hKU]
    rw [hK_full]
    ext ⟨c₁, ξ₁⟩ ⟨c₂, ξ₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      fullOrthonormalBasis, transverseBasis, reducedCurlDiag, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    simp
  have hrange_K : ∀ U : Fin 3 × ι → ℂ,
      (∃ w : Fin 2 × ι → ℂ, transverseBasis q *ᵥ w = U) ↔
        ∃ x : Fin 3 × ι → ℂ, stiffnessMatrix q *ᵥ x = U := by
    intro U
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨transverseBasis q *ᵥ
          ((reducedCurlDiagInvSqrt q * reducedCurlDiagInvSqrt q) *ᵥ w), ?_⟩
      calc
        stiffnessMatrix q *ᵥ
            (transverseBasis q *ᵥ
              ((reducedCurlDiagInvSqrt q * reducedCurlDiagInvSqrt q) *ᵥ w))
            = (transverseBasis q * reducedCurlDiag q *
                ((transverseBasis q)ᴴ * transverseBasis q) *
                (reducedCurlDiagInvSqrt q * reducedCurlDiagInvSqrt q)) *ᵥ w := by
                rw [hK_decomp]
                simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (transverseBasis q *
              ((reducedCurlDiagSqrt q * reducedCurlDiagSqrt q) *
                (reducedCurlDiagInvSqrt q * reducedCurlDiagInvSqrt q))) *ᵥ w := by
                rw [transverseBasis_conjTranspose_mul_self hq, Matrix.mul_one,
                  reducedCurlDiagSqrt_mul_self hq, Matrix.mul_assoc]
        _ = transverseBasis q *ᵥ w := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (reducedCurlDiagSqrt q) (reducedCurlDiagInvSqrt q),
                  reducedCurlDiagSqrt_mul_invSqrt hq, Matrix.one_mul,
                  reducedCurlDiagSqrt_mul_invSqrt hq, Matrix.mul_one]
    · rintro ⟨x, rfl⟩
      refine ⟨(reducedCurlDiag q * (transverseBasis q)ᴴ) *ᵥ x, ?_⟩
      rw [hK_decomp, mulVec_mulVec, Matrix.mul_assoc]
  have hG_trans : (discreteGrad q)ᴴ * transverseBasis q = 0 := by
    ext ξ₁ ⟨k, ξ₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      discreteGrad_apply, transverseBasis, transverseBasis1, transverseBasis2,
      Matrix.of_apply, Matrix.zero_apply, apply_ite star, star_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    by_cases hξ : ξ₁ = ξ₂
    · subst hξ
      simp only [↓reduceIte, Fin.sum_univ_three, RCLike.star_def, Complex.conj_ofReal]
      fin_cases k
      · simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
        have hu1_ne : Real.sqrt (u1Denom q ξ₁) ≠ 0 :=
          (Real.sqrt_pos.mpr (u1Denom_pos hq ξ₁)).ne'
        field_simp [hu1_ne]
        simp only [normSq]; ring
      · simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
        have htd_ne : Real.sqrt (transverseDenom q ξ₁) ≠ 0 :=
          (Real.sqrt_pos.mpr (transverseDenom_pos hq ξ₁)).ne'
        field_simp [htd_ne]
        ring
    · fin_cases k <;> simp [hξ]
  refine ⟨fullOrthonormalBasis_conjTranspose_mul_self hq,
    fullOrthonormalBasis_mul_conjTranspose_self hq, hQr_pos, hK_decomp, hrange_K, fun U ↦ ?_⟩
  constructor
  · rintro ⟨w, rfl⟩
    rw [mulVec_mulVec, hG_trans, zero_mulVec]
  · intro hGU
    have hU0_orth : (longitudinalBasis q)ᴴ *ᵥ U = 0 := by
      have hU0_fac : (longitudinalBasis q)ᴴ =
          Matrix.diagonal (fun ξ ↦ ((1 / Real.sqrt (normSq q ξ) : ℝ) : ℂ)) *
            (discreteGrad q)ᴴ := by
        ext ξ₁ ⟨c, ξ₂⟩
        by_cases hξ : ξ₁ = ξ₂
        · subst hξ
          simp only [Matrix.conjTranspose_apply, longitudinalBasis, discreteGrad_apply,
            Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte,
            RCLike.star_def, Complex.conj_ofReal, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ]
          push_cast
          ring
        · simp only [Matrix.conjTranspose_apply, longitudinalBasis, discreteGrad_apply,
            Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hξ, star_zero]
          refine (Finset.sum_eq_zero (M := ℂ) fun ξ _ ↦ ?_).symm
          split_ifs with h1 h2
          · subst h1; exact absurd h2.symm hξ
          · simp
          · simp
          · simp
      rw [hU0_fac, ← mulVec_mulVec, hGU, mulVec_zero]
    refine ⟨(transverseBasis q)ᴴ *ᵥ U, ?_⟩
    have hproj := congrArg (fun A ↦ A *ᵥ U) (longitudinal_plus_transverse_projector hq)
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec, hU0_orth, mulVec_zero, zero_add,
      ← mulVec_mulVec] at hproj
    exact hproj

/-- Null-space-free reduced Hermitian positive definite operator
`K_r = Q_r^{1/2} U_r^* M^{-1} U_r Q_r^{1/2} ∈ ℂ^{2N_F × 2N_F}`
(Eq. (3.6)). -/
@[nolint defsWithUnderscore]
noncomputable def reducedStiffnessMatrix
    (q : ι → Fin 3 → ℝ) (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  reducedCurlDiagSqrt q * (transverseBasis q)ᴴ * M⁻¹ * transverseBasis q * reducedCurlDiagSqrt q

theorem reducedStiffnessMatrix_def
    (q : ι → Fin 3 → ℝ) (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ) :
    reducedStiffnessMatrix q M =
      reducedCurlDiagSqrt q * (transverseBasis q)ᴴ * M⁻¹ *
        transverseBasis q * reducedCurlDiagSqrt q := by
  rfl

private lemma matrix_inv_posDef
    {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef) :
    M⁻¹.PosDef := by
  have hu : IsUnit M := hM.isUnit
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  have hM_inv : M⁻¹ = M⁻¹ᴴ * M * M⁻¹ := by
    have hinv_herm : M⁻¹ᴴ = M⁻¹ := by
      rw [M.conjTranspose_nonsing_inv, hM.isHermitian.eq]
    rw [hinv_herm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hinv_inj : Function.Injective M⁻¹.mulVec := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun w ↦ M *ᵥ w) hv
    rwa [mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      one_mulVec, one_mulVec] at h1
  rw [hM_inv]
  exact hM.conjTranspose_mul_mul_same hinv_inj

/-- The reduced operator `K_r = Q_r^{1/2} U_r^* M^{-1} U_r Q_r^{1/2}` is Hermitian positive
definite whenever `q_ξ` is nonparallel to `(1, 1, 1)^T` and `M` is positive definite. -/
theorem reducedStiffnessMatrix_posDef
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q)
    {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef) :
    (reducedStiffnessMatrix q M).PosDef := by
  let B : Matrix (Fin 3 × ι) (Fin 2 × ι) ℂ := transverseBasis q * reducedCurlDiagSqrt q
  have hB_orth : Bᴴ * B = reducedCurlDiag q := by
    calc
      Bᴴ * B = reducedCurlDiagSqrt q * ((transverseBasis q)ᴴ * transverseBasis q) *
          reducedCurlDiagSqrt q := by
            simp only [B, Matrix.conjTranspose_mul, reducedCurlDiagSqrt_conjTranspose,
              Matrix.mul_assoc]
      _ = reducedCurlDiagSqrt q * reducedCurlDiagSqrt q := by
            rw [transverseBasis_conjTranspose_mul_self hq, Matrix.mul_one]
      _ = reducedCurlDiag q := reducedCurlDiagSqrt_mul_self hq
  have hB_inj : Function.Injective B.mulVec := by
    intro v₁ v₂ hv
    have hQr_pos : (reducedCurlDiag q).PosDef := by
      refine Matrix.posDef_diagonal_iff.mpr fun ⟨_, ξ⟩ ↦ ?_
      rw [← Complex.ofReal_zero, Complex.real_lt_real]
      exact normSq_pos hq ξ
    have h1 := congrArg (fun w ↦ Bᴴ *ᵥ w) hv
    rw [mulVec_mulVec, mulVec_mulVec, hB_orth] at h1
    exact Matrix.mulVec_injective_of_isUnit hQr_pos.isUnit h1
  have hKr_eq : reducedStiffnessMatrix q M = Bᴴ * M⁻¹ * B := by
    simp only [reducedStiffnessMatrix, B, Matrix.conjTranspose_mul,
      reducedCurlDiagSqrt_conjTranspose, Matrix.mul_assoc]
  rw [hKr_eq]
  exact (matrix_inv_posDef hM).conjTranspose_mul_mul_same hB_inj

/-- Equivalence between nonzero eigenpairs `(λ̃, U)` of `K U = λ̃ M U` and eigenpairs
`(λ̃, v)` of the reduced problem `K_r v = λ̃ v` (Eq. (3.6)). -/
theorem gevp_pos_eigenpair_iff_reduced_eigenpair
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q)
    {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef) (lam : ℂ) :
    (lam ≠ 0 ∧ ∃ U : Fin 3 × ι → ℂ, U ≠ 0 ∧ stiffnessMatrix q *ᵥ U = lam • (M *ᵥ U)) ↔
      (∃ v : Fin 2 × ι → ℂ, v ≠ 0 ∧ reducedStiffnessMatrix q M *ᵥ v = lam • v) := by
  obtain ⟨_, _, _, hK_decomp, _, hrange_Ur⟩ := thm_null_space_free_basis hq
  have hUr_orth := transverseBasis_conjTranspose_mul_self hq
  have hQr_sqrt_inv := reducedCurlDiagSqrt_mul_invSqrt hq
  have hQr_inv_sqrt := reducedCurlDiagInvSqrt_mul_sqrt hq
  have hQr_sqrt_sq := reducedCurlDiagSqrt_mul_self hq
  have hM_unit : IsUnit M := hM.isUnit
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  constructor
  · rintro ⟨hlam, U, hU, heig⟩
    have hdiv : (discreteGrad q)ᴴ *ᵥ (M *ᵥ U) = 0 := by
      rw [← discreteDiv_eq_conjTranspose_discreteGrad q]
      exact thm_discrete_divergence_free q M U lam hlam heig
    obtain ⟨w, hw⟩ := (hrange_Ur (M *ᵥ U)).mpr hdiv
    let v : Fin 2 × ι → ℂ := reducedCurlDiagInvSqrt q *ᵥ w
    have hMU_eq : M *ᵥ U = transverseBasis q *ᵥ (reducedCurlDiagSqrt q *ᵥ v) := by
      rw [← hw]
      simp only [v, mulVec_mulVec, hQr_sqrt_inv, Matrix.mul_one]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hMU0 : M *ᵥ U = 0 := by
        rw [hMU_eq, hv0, mulVec_zero, mulVec_zero]
      exact hU (Matrix.mulVec_injective_of_isUnit hM_unit (hMU0.trans (mulVec_zero M).symm))
    have hKU_eq : stiffnessMatrix q *ᵥ U =
        transverseBasis q *ᵥ (reducedCurlDiag q *ᵥ ((transverseBasis q)ᴴ *ᵥ U)) := by
      rw [hK_decomp, mulVec_mulVec, mulVec_mulVec]
    have hstep1 :
        reducedCurlDiagSqrt q *ᵥ ((transverseBasis q)ᴴ *ᵥ U) = lam • v := by
      have h1 : transverseBasis q *ᵥ (reducedCurlDiag q *ᵥ ((transverseBasis q)ᴴ *ᵥ U)) =
          transverseBasis q *ᵥ (lam • (reducedCurlDiagSqrt q *ᵥ v)) := by
        rw [← hKU_eq, heig, hMU_eq, mulVec_smul]
      have h2 := congrArg (fun z ↦ (reducedCurlDiagInvSqrt q * (transverseBasis q)ᴴ) *ᵥ z) h1
      have hlhs :
          (reducedCurlDiagInvSqrt q * (transverseBasis q)ᴴ) *ᵥ
            (transverseBasis q *ᵥ (reducedCurlDiag q *ᵥ ((transverseBasis q)ᴴ *ᵥ U))) =
          reducedCurlDiagSqrt q *ᵥ ((transverseBasis q)ᴴ *ᵥ U) := by
        calc
          _ = ((reducedCurlDiagInvSqrt q * ((transverseBasis q)ᴴ * transverseBasis q)) *
                (reducedCurlDiagSqrt q * reducedCurlDiagSqrt q)) *ᵥ
                ((transverseBasis q)ᴴ *ᵥ U) := by
                  simp only [mulVec_mulVec, Matrix.mul_assoc, hQr_sqrt_sq]
          _ = ((reducedCurlDiagInvSqrt q * reducedCurlDiagSqrt q) * reducedCurlDiagSqrt q) *ᵥ
                ((transverseBasis q)ᴴ *ᵥ U) := by
                  rw [hUr_orth, Matrix.mul_one, ← Matrix.mul_assoc]
          _ = reducedCurlDiagSqrt q *ᵥ ((transverseBasis q)ᴴ *ᵥ U) := by
                  rw [hQr_inv_sqrt, Matrix.one_mul]
      have hrhs :
          (reducedCurlDiagInvSqrt q * (transverseBasis q)ᴴ) *ᵥ
            (transverseBasis q *ᵥ (lam • (reducedCurlDiagSqrt q *ᵥ v))) =
          lam • v := by
        calc
          _ = lam • (((reducedCurlDiagInvSqrt q * ((transverseBasis q)ᴴ * transverseBasis q)) *
                reducedCurlDiagSqrt q) *ᵥ v) := by
                  simp only [mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]
          _ = lam • v := by
                  rw [hUr_orth, Matrix.mul_one, hQr_inv_sqrt, one_mulVec]
      exact hlhs.symm.trans (h2.trans hrhs)
    refine ⟨v, hv_ne, ?_⟩
    have hMinv_MU : M⁻¹ *ᵥ (M *ᵥ U) = U := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_det, one_mulVec]
    calc
      reducedStiffnessMatrix q M *ᵥ v
          = (reducedCurlDiagSqrt q * (transverseBasis q)ᴴ * M⁻¹) *ᵥ
              (transverseBasis q *ᵥ (reducedCurlDiagSqrt q *ᵥ v)) := by
                simp only [reducedStiffnessMatrix, mulVec_mulVec, Matrix.mul_assoc]
      _ = (reducedCurlDiagSqrt q * (transverseBasis q)ᴴ * M⁻¹) *ᵥ (M *ᵥ U) := by
            rw [← hMU_eq]
      _ = reducedCurlDiagSqrt q *ᵥ ((transverseBasis q)ᴴ *ᵥ (M⁻¹ *ᵥ (M *ᵥ U))) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = reducedCurlDiagSqrt q *ᵥ ((transverseBasis q)ᴴ *ᵥ U) := by
            rw [hMinv_MU]
      _ = lam • v := hstep1
  · rintro ⟨v, hv, heig⟩
    have hKr_pos := reducedStiffnessMatrix_posDef hq hM
    have hlam_pos : 0 < lam := by
      have hquad_pos := hKr_pos.dotProduct_mulVec_pos hv
      rw [heig, dotProduct_smul, smul_eq_mul] at hquad_pos
      have hv_norm_pos : (0 : ℝ) < Complex.re (star v ⬝ᵥ v) := by
        have hpos : (0 : ℝ) < ∑ i : Fin 2 × ι, Complex.normSq (v i) := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
          refine Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
        simpa [dotProduct, Complex.mul_re, Complex.normSq_apply, sq] using hpos
      have hquad_re : (0 : ℝ) < Complex.re (lam * (star v ⬝ᵥ v)) :=
        (Complex.pos_iff.mp hquad_pos).1
      have him : Complex.im (star v ⬝ᵥ v) = 0 := by
        simp [dotProduct, Complex.mul_im, mul_comm]
      rw [Complex.mul_re, him, mul_zero, sub_zero] at hquad_re
      have hlam_re_pos : 0 < lam.re := pos_of_mul_pos_left hquad_re hv_norm_pos.le
      have hlam_im : lam.im = 0 := by
        have hherm : star (star v ⬝ᵥ (reducedStiffnessMatrix q M *ᵥ v)) =
            star v ⬝ᵥ (reducedStiffnessMatrix q M *ᵥ v) := by
          calc
            star (star v ⬝ᵥ (reducedStiffnessMatrix q M *ᵥ v))
                = star (reducedStiffnessMatrix q M *ᵥ v) ⬝ᵥ v := by
                    rw [star_dotProduct, star_star, dotProduct_comm]
            _ = (star v ᵥ* (reducedStiffnessMatrix q M)ᴴ) ⬝ᵥ v := by
                    rw [star_mulVec]
            _ = star v ⬝ᵥ ((reducedStiffnessMatrix q M)ᴴ *ᵥ v) :=
                    (dotProduct_mulVec (star v) _ v).symm
            _ = star v ⬝ᵥ (reducedStiffnessMatrix q M *ᵥ v) := by
                    rw [hKr_pos.isHermitian.eq]
        have him0 : (star v ⬝ᵥ (reducedStiffnessMatrix q M *ᵥ v)).im = 0 := by
          rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
          exact hherm
        rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_im, him, mul_zero, zero_add] at him0
        exact (mul_eq_zero.mp him0).resolve_right hv_norm_pos.ne'
      have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl hlam_im
      rw [hlam_eq]
      exact_mod_cast hlam_re_pos
    let U : Fin 3 × ι → ℂ := M⁻¹ *ᵥ (transverseBasis q *ᵥ (reducedCurlDiagSqrt q *ᵥ v))
    have hMU : M *ᵥ U = transverseBasis q *ᵥ (reducedCurlDiagSqrt q *ᵥ v) := by
      simp only [U, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_det,
        Matrix.one_mul]
    have hU_ne : U ≠ 0 := by
      intro hU0
      have h1 : transverseBasis q *ᵥ (reducedCurlDiagSqrt q *ᵥ v) = 0 := by
        rw [← hMU, hU0, mulVec_zero]
      have h2 := congrArg (fun z ↦ (reducedCurlDiagInvSqrt q * (transverseBasis q)ᴴ) *ᵥ z) h1
      rw [mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_assoc (reducedCurlDiagInvSqrt q), hUr_orth, Matrix.mul_one,
        hQr_inv_sqrt, one_mulVec, mulVec_zero] at h2
      exact hv h2
    refine ⟨hlam_pos.ne', U, hU_ne, ?_⟩
    calc
      stiffnessMatrix q *ᵥ U
          = (transverseBasis q * reducedCurlDiag q * (transverseBasis q)ᴴ) *ᵥ U := by
              rw [hK_decomp]
      _ = (transverseBasis q * reducedCurlDiagSqrt q) *ᵥ
            ((reducedCurlDiagSqrt q * (transverseBasis q)ᴴ * M⁻¹) *ᵥ
              (transverseBasis q *ᵥ (reducedCurlDiagSqrt q *ᵥ v))) := by
            simp only [U, mulVec_mulVec, Matrix.mul_assoc, ← hQr_sqrt_sq]
      _ = (transverseBasis q * reducedCurlDiagSqrt q) *ᵥ (reducedStiffnessMatrix q M *ᵥ v) := by
            simp only [reducedStiffnessMatrix, mulVec_mulVec, Matrix.mul_assoc]
      _ = (transverseBasis q * reducedCurlDiagSqrt q) *ᵥ (lam • v) := by
            rw [heig]
      _ = lam • (transverseBasis q *ᵥ (reducedCurlDiagSqrt q *ᵥ v)) := by
            rw [mulVec_smul, mulVec_mulVec]
      _ = lam • (M *ᵥ U) := by
            rw [hMU]

end NullSpaceFreeSpectrum

/-! ### Non-Vacuity and Non-Collapse Witnesses -/

/-- Non-vacuity and non-collapse witness on two distinct 3D wave vectors (`ι = Fin 2`),
establishing `NonParallelAllOnes`, Theorem 3.2, and nonzero evaluations of `longitudinalBasis`,
`transverseBasis1`, and `transverseBasis2`. -/
theorem witness_nullSpaceFree_nondegenerate :
    let q : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
    NonParallelAllOnes q ∧
      ((fullOrthonormalBasis q)ᴴ * fullOrthonormalBasis q = 1 ∧
        fullOrthonormalBasis q * (fullOrthonormalBasis q)ᴴ = 1 ∧
        (reducedCurlDiag q).PosDef ∧
        stiffnessMatrix q = transverseBasis q * reducedCurlDiag q * (transverseBasis q)ᴴ ∧
        (∀ U : Fin 3 × Fin 2 → ℂ,
          (∃ w : Fin 2 × Fin 2 → ℂ, transverseBasis q *ᵥ w = U) ↔
            ∃ x : Fin 3 × Fin 2 → ℂ, stiffnessMatrix q *ᵥ x = U) ∧
        ∀ U : Fin 3 × Fin 2 → ℂ,
          (∃ w : Fin 2 × Fin 2 → ℂ, transverseBasis q *ᵥ w = U) ↔
            (discreteGrad q)ᴴ *ᵥ U = 0) ∧
      longitudinalBasis q (0, 0) 0 ≠ 0 ∧
      transverseBasis1 q (1, 0) 0 ≠ 0 ∧
      transverseBasis2 q (1, 0) 0 ≠ 0 := by
  intro q
  have hq : NonParallelAllOnes q := by
    intro ξ h
    fin_cases ξ <;> norm_num [q] at h
  refine ⟨hq, thm_null_space_free_basis hq, ?_, ?_, ?_⟩
  · simp [longitudinalBasis, normSq, q]
  · simp [transverseBasis1, u1Denom, normSq, q]; norm_num
  · simp [transverseBasis2, transverseDenom, normSq, q]; norm_num

end Papers.arxiv_2609_06965
