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

public import Papers.arxiv_2609_06965.ProjectionGrid
public import Mathlib.Analysis.Matrix.PosDef

/-! # Discrete Bloch-Fourier Maxwell Operators and Divergence Constraint

This module formalizes the Fourier-pseudospectral discretization of the 6D periodic Maxwell
eigenproblem `K U = λ̃ M U` from Section 2 of Sun, Li, Lin, and Lyu (`arXiv:2609.06965`):
- the componentwise wave-number diagonal operators `Q_1, Q_2, Q_3`, the `3 × 3` block stiffness
  matrix `K`, the discrete gradient `G`, discrete curl `Q`, and discrete divergence `D = G^*`;
- the pseudospectral mass matrix `M = (I_3 ⊗ ℱ_N) 𝒟_ℰ (I_3 ⊗ ℱ_N)^*` and proof that `M` is
  Hermitian positive definite whenever `ℰ(x_m)` is positive definite on the 6D grid;
- Theorem 2.1 (`thm_discrete_divergence_free`): `K = Q^* Q`, `Q G = 0`, `D Q^* = 0`,
  `ker(K) = range(G)` when `q_ξ ≠ 0`, and `D M U = G^* M U = 0` for every eigenpair `(λ̃, U)` with
  `λ̃ ≠ 0`.

## Main declarations

- `Papers.arxiv_2609_06965.diagWaveBlock`, `stiffnessMatrix`, `discreteGrad`, `discreteCurl`,
  `discreteDiv`
- `Papers.arxiv_2609_06965.pseudospectralMass`, `pseudospectralMass_posDef`
- `Papers.arxiv_2609_06965.stiffnessMatrix_eq_conjTranspose_curl_mul_curl`,
  `discreteCurl_mul_discreteGrad`, `discreteDiv_mul_conjTranspose_discreteCurl`,
  `ker_stiffnessMatrix_eq_range_discreteGrad`, `thm_discrete_divergence_free`

## Source correspondence

- `main_arxiv.tex` (Eqs. (2.13)–(2.16), Eq. (2.17)–Theorem 2.1).

## Formalization Notes

None.
-/

public section

open Matrix Finset BigOperators
open scoped ComplexOrder

namespace Papers.arxiv_2609_06965

section ModeOperatorsDefs

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal wave-number operator `Q_c = diag(q_{ξ, c})` for component `c ∈ {0, 1, 2}`
(Eq. (2.13)). -/
@[nolint defsWithUnderscore]
def diagWaveBlock (q : ι → Fin 3 → ℝ) (c : Fin 3) : Matrix ι ι ℂ :=
  Matrix.diagonal fun ξ ↦ (q ξ c : ℂ)

/-- Definitional expansion of `diagWaveBlock`. -/
theorem diagWaveBlock_def (q : ι → Fin 3 → ℝ) (c : Fin 3) :
    diagWaveBlock q c = Matrix.diagonal fun ξ ↦ (q ξ c : ℂ) := by
  rfl

@[simp]
theorem diagWaveBlock_apply (q : ι → Fin 3 → ℝ) (c : Fin 3) (ξ₁ ξ₂ : ι) :
    diagWaveBlock q c ξ₁ ξ₂ = if ξ₁ = ξ₂ then (q ξ₁ c : ℂ) else 0 := by
  exact Matrix.diagonal_apply _ ξ₁ ξ₂

/-- `Q_c^* = Q_c` because `q_{ξ, c} ∈ ℝ`. -/
@[simp]
theorem diagWaveBlock_conjTranspose (q : ι → Fin 3 → ℝ) (c : Fin 3) :
    (diagWaveBlock q c)ᴴ = diagWaveBlock q c := by
  ext ξ₁ ξ₂
  simp only [Matrix.conjTranspose_apply, diagWaveBlock_apply]
  by_cases h : ξ₁ = ξ₂
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Global Fourier stiffness matrix `K ∈ ℂ^{3N_F × 3N_F}` acting modewise via
`Q_ξ^* Q_ξ` (Eq. (2.13)). -/
@[nolint defsWithUnderscore]
def stiffnessMatrix (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  Matrix.of fun ⟨c₁, ξ₁⟩ ⟨c₂, ξ₂⟩ ↦
    if ξ₁ = ξ₂ then ((curlSymbol (q ξ₁))ᴴ * curlSymbol (q ξ₁)) c₁ c₂ else 0

theorem stiffnessMatrix_apply (q : ι → Fin 3 → ℝ) (c₁ c₂ : Fin 3) (ξ₁ ξ₂ : ι) :
    stiffnessMatrix q (c₁, ξ₁) (c₂, ξ₂) =
      if ξ₁ = ξ₂ then ((curlSymbol (q ξ₁))ᴴ * curlSymbol (q ξ₁)) c₁ c₂ else 0 := by
  rfl

/-- Discrete gradient operator `G = [Q_1; Q_2; Q_3] ∈ ℂ^{3N_F × N_F}`
(Eq. (2.17)). -/
@[nolint defsWithUnderscore]
def discreteGrad (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) ι ℂ :=
  Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦ if ξ₁ = ξ₂ then (q ξ₁ c : ℂ) else 0

@[simp]
theorem discreteGrad_apply (q : ι → Fin 3 → ℝ) (c : Fin 3) (ξ₁ ξ₂ : ι) :
    discreteGrad q (c, ξ₁) ξ₂ = if ξ₁ = ξ₂ then (q ξ₁ c : ℂ) else 0 := by
  rfl

/-- Global discrete curl operator `Q ∈ ℂ^{3N_F × 3N_F}` acting modewise through `Q_ξ`
(Eq. (2.18)). -/
@[nolint defsWithUnderscore]
def discreteCurl (q : ι → Fin 3 → ℝ) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  Matrix.of fun ⟨c₁, ξ₁⟩ ⟨c₂, ξ₂⟩ ↦ if ξ₁ = ξ₂ then curlSymbol (q ξ₁) c₁ c₂ else 0

@[simp]
theorem discreteCurl_apply (q : ι → Fin 3 → ℝ) (c₁ c₂ : Fin 3) (ξ₁ ξ₂ : ι) :
    discreteCurl q (c₁, ξ₁) (c₂, ξ₂) = if ξ₁ = ξ₂ then curlSymbol (q ξ₁) c₁ c₂ else 0 := by
  rfl

/-- Global discrete divergence operator `D = G^* ∈ ℂ^{N_F × 3N_F}`
(Eq. (2.18)). -/
@[nolint defsWithUnderscore]
def discreteDiv (q : ι → Fin 3 → ℝ) : Matrix ι (Fin 3 × ι) ℂ :=
  (discreteGrad q)ᴴ

theorem discreteDiv_eq_conjTranspose_discreteGrad (q : ι → Fin 3 → ℝ) :
    discreteDiv q = (discreteGrad q)ᴴ := by
  rfl

@[simp]
theorem discreteDiv_apply (q : ι → Fin 3 → ℝ) (ξ₁ : ι) (c : Fin 3) (ξ₂ : ι) :
    discreteDiv q ξ₁ (c, ξ₂) = if ξ₂ = ξ₁ then (q ξ₂ c : ℂ) else 0 := by
  simp only [discreteDiv, Matrix.conjTranspose_apply, discreteGrad_apply]
  split_ifs <;> simp

end ModeOperatorsDefs

section ModeOperatorsAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Q_{c₁}` and `Q_{c₂}` commute as diagonal matrices. -/
theorem diagWaveBlock_comm (q : ι → Fin 3 → ℝ) (c₁ c₂ : Fin 3) :
    diagWaveBlock q c₁ * diagWaveBlock q c₂ = diagWaveBlock q c₂ * diagWaveBlock q c₁ := by
  ext ξ₁ ξ₂
  simp only [diagWaveBlock, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs
  · ring
  · rfl

/-- Component-wise `(c₁, c₂)` block formula for `K` matching Eq. (2.13):
`K = [[Q_2^2 + Q_3^2, -Q_1 Q_2, -Q_1 Q_3], [-Q_1 Q_2, Q_1^2 + Q_3^2, -Q_2 Q_3],
      [-Q_1 Q_3, -Q_2 Q_3, Q_1^2 + Q_2^2]]`. -/
theorem stiffnessMatrix_block_eq (q : ι → Fin 3 → ℝ) (c₁ c₂ : Fin 3) :
    (Matrix.of fun ξ₁ ξ₂ ↦ stiffnessMatrix q (c₁, ξ₁) (c₂, ξ₂)) =
      match c₁, c₂ with
      | 0, 0 => diagWaveBlock q 1 ^ 2 + diagWaveBlock q 2 ^ 2
      | 0, 1 => -(diagWaveBlock q 0 * diagWaveBlock q 1)
      | 0, 2 => -(diagWaveBlock q 0 * diagWaveBlock q 2)
      | 1, 0 => -(diagWaveBlock q 0 * diagWaveBlock q 1)
      | 1, 1 => diagWaveBlock q 0 ^ 2 + diagWaveBlock q 2 ^ 2
      | 1, 2 => -(diagWaveBlock q 1 * diagWaveBlock q 2)
      | 2, 0 => -(diagWaveBlock q 0 * diagWaveBlock q 2)
      | 2, 1 => -(diagWaveBlock q 1 * diagWaveBlock q 2)
      | 2, 2 => diagWaveBlock q 0 ^ 2 + diagWaveBlock q 1 ^ 2 := by
  ext ξ₁ ξ₂
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp [stiffnessMatrix_apply, curlSymbol_def, Matrix.mul_apply, Fin.sum_univ_three,
        diagWaveBlock, sq, Matrix.diagonal_mul_diagonal] <;> ring
  · fin_cases c₁ <;> fin_cases c₂ <;>
      simp [stiffnessMatrix_apply, diagWaveBlock, sq, Matrix.diagonal_mul_diagonal, hξ]

/-- Factorized stiffness identity `K = Q^* Q` (Eq. (2.19)). -/
theorem stiffnessMatrix_eq_conjTranspose_curl_mul_curl (q : ι → Fin 3 → ℝ) :
    stiffnessMatrix q = (discreteCurl q)ᴴ * discreteCurl q := by
  ext ⟨c₁, ξ₁⟩ ⟨c₂, ξ₂⟩
  simp only [stiffnessMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, discreteCurl_apply]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    simp only [↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun ξ _ ↦ ?_
    by_cases h1 : ξ = ξ₁
    · subst h1
      simp [hξ]
    · simp [h1]

/-- Discrete curl-gradient exactness `Q G = 0` (Eq. (2.20)). -/
theorem discreteCurl_mul_discreteGrad (q : ι → Fin 3 → ℝ) :
    discreteCurl q * discreteGrad q = 0 := by
  ext ⟨c, ξ₁⟩ ξ₂
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, discreteCurl_apply, discreteGrad_apply,
    Matrix.zero_apply]
  by_cases hξ : ξ₁ = ξ₂
  · subst hξ
    have hvec := congrFun (curlSymbol_mulVec_self (q ξ₁)) c
    simpa [mulVec, dotProduct] using hvec
  · refine Finset.sum_eq_zero fun c' _ ↦ Finset.sum_eq_zero fun ξ _ ↦ ?_
    by_cases h1 : ξ₁ = ξ
    · subst h1
      simp [hξ]
    · simp [h1]

/-- Discrete divergence-adjoint-curl exactness `D Q^* = 0`
(Eq. (2.20)). -/
theorem discreteDiv_mul_conjTranspose_discreteCurl (q : ι → Fin 3 → ℝ) :
    discreteDiv q * (discreteCurl q)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (discreteCurl_mul_discreteGrad q)
  simpa [Matrix.conjTranspose_mul, discreteDiv] using h

/-- The longitudinal columns lie in the stiffness kernel: `K G = 0`. -/
theorem stiffnessMatrix_mul_discreteGrad (q : ι → Fin 3 → ℝ) :
    stiffnessMatrix q * discreteGrad q = 0 := by
  rw [stiffnessMatrix_eq_conjTranspose_curl_mul_curl, Matrix.mul_assoc,
    discreteCurl_mul_discreteGrad, Matrix.mul_zero]

/-- Characterization of `ker(K) = range(G)` when `q_ξ ≠ 0` for every mode `ξ`. -/
theorem ker_stiffnessMatrix_eq_range_discreteGrad
    (q : ι → Fin 3 → ℝ) (hq : ∀ ξ : ι, q ξ ≠ 0) (U : Fin 3 × ι → ℂ) :
    stiffnessMatrix q *ᵥ U = 0 ↔ ∃ α : ι → ℂ, discreteGrad q *ᵥ α = U := by
  have hKpsd : (stiffnessMatrix q).PosSemidef := by
    rw [stiffnessMatrix_eq_conjTranspose_curl_mul_curl]
    exact Matrix.posSemidef_conjTranspose_mul_self (discreteCurl q)
  constructor
  · intro hKU
    have hCU : discreteCurl q *ᵥ U = 0 := by
      have hdot : star U ⬝ᵥ (stiffnessMatrix q *ᵥ U) = 0 := by simp [hKU]
      rw [stiffnessMatrix_eq_conjTranspose_curl_mul_curl, ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_conjTranspose, star_star] at hdot
      have hzero : ∀ i : Fin 3 × ι, (discreteCurl q *ᵥ U) i = 0 := by
        intro i
        have hsum : ∑ j : Fin 3 × ι,
            star ((discreteCurl q *ᵥ U) j) * (discreteCurl q *ᵥ U) j = 0 := hdot
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3 × ι)),
            (0 : ℝ) ≤ Complex.normSq ((discreteCurl q *ᵥ U) j) :=
          fun j _ ↦ Complex.normSq_nonneg _
        have hre : ∑ j : Fin 3 × ι, Complex.normSq ((discreteCurl q *ᵥ U) j) = 0 := by
          have := congrArg Complex.re hsum
          simpa [Complex.mul_re, Complex.normSq_apply, sq] using this
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre i (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp hsq0
      exact funext hzero
    refine ⟨fun ξ ↦
      ((q ξ 0 : ℂ) * U (0, ξ) + (q ξ 1 : ℂ) * U (1, ξ) + (q ξ 2 : ℂ) * U (2, ξ)) /
        ((q ξ 0 : ℂ) ^ 2 + (q ξ 1 : ℂ) ^ 2 + (q ξ 2 : ℂ) ^ 2), ?_⟩
    ext ⟨c, ξ⟩
    have hnorm_ne : ((q ξ 0 : ℂ) ^ 2 + (q ξ 1 : ℂ) ^ 2 + (q ξ 2 : ℂ) ^ 2) ≠ 0 := by
      have hpos : (0 : ℝ) < q ξ 0 ^ 2 + q ξ 1 ^ 2 + q ξ 2 ^ 2 := by
        by_contra hle
        push Not at hle
        have h0 : q ξ 0 = 0 := by nlinarith [sq_nonneg (q ξ 1), sq_nonneg (q ξ 2)]
        have h1 : q ξ 1 = 0 := by nlinarith [sq_nonneg (q ξ 0), sq_nonneg (q ξ 2)]
        have h2 : q ξ 2 = 0 := by nlinarith [sq_nonneg (q ξ 0), sq_nonneg (q ξ 1)]
        apply hq ξ
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      exact_mod_cast hpos.ne'
    have hc0 : -(q ξ 2 : ℂ) * U (1, ξ) + (q ξ 1 : ℂ) * U (2, ξ) = 0 := by
      have h := congrFun hCU (0, ξ)
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, discreteCurl_apply, Pi.zero_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fin.sum_univ_three] at h
      simpa [curlSymbol_def] using h
    have hc1 : (q ξ 2 : ℂ) * U (0, ξ) - (q ξ 0 : ℂ) * U (2, ξ) = 0 := by
      have h := congrFun hCU (1, ξ)
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, discreteCurl_apply, Pi.zero_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fin.sum_univ_three] at h
      simpa [curlSymbol_def, sub_eq_add_neg] using h
    have hc2 : -(q ξ 1 : ℂ) * U (0, ξ) + (q ξ 0 : ℂ) * U (1, ξ) = 0 := by
      have h := congrFun hCU (2, ξ)
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, discreteCurl_apply, Pi.zero_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fin.sum_univ_three] at h
      simpa [curlSymbol_def] using h
    simp only [mulVec, dotProduct, discreteGrad_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [mul_div_assoc', div_eq_iff hnorm_ne]
    fin_cases c
    · change (q ξ 0 : ℂ) * ((q ξ 0 : ℂ) * U (0, ξ) + (q ξ 1 : ℂ) * U (1, ξ) +
          (q ξ 2 : ℂ) * U (2, ξ)) =
        U (0, ξ) * ((q ξ 0 : ℂ) ^ 2 + (q ξ 1 : ℂ) ^ 2 + (q ξ 2 : ℂ) ^ 2)
      linear_combination -(q ξ 2 : ℂ) * hc1 + (q ξ 1 : ℂ) * hc2
    · change (q ξ 1 : ℂ) * ((q ξ 0 : ℂ) * U (0, ξ) + (q ξ 1 : ℂ) * U (1, ξ) +
          (q ξ 2 : ℂ) * U (2, ξ)) =
        U (1, ξ) * ((q ξ 0 : ℂ) ^ 2 + (q ξ 1 : ℂ) ^ 2 + (q ξ 2 : ℂ) ^ 2)
      linear_combination (q ξ 2 : ℂ) * hc0 - (q ξ 0 : ℂ) * hc2
    · change (q ξ 2 : ℂ) * ((q ξ 0 : ℂ) * U (0, ξ) + (q ξ 1 : ℂ) * U (1, ξ) +
          (q ξ 2 : ℂ) * U (2, ξ)) =
        U (2, ξ) * ((q ξ 0 : ℂ) ^ 2 + (q ξ 1 : ℂ) ^ 2 + (q ξ 2 : ℂ) ^ 2)
      linear_combination -(q ξ 1 : ℂ) * hc0 + (q ξ 0 : ℂ) * hc1
  · rintro ⟨α, rfl⟩
    rw [mulVec_mulVec, stiffnessMatrix_mul_discreteGrad, zero_mulVec]

/-- **Theorem 2.1**: Every eigenvector `U` of the discrete
generalized eigenvalue problem `K U = λ̃ M U` with nonzero eigenvalue `λ̃ ≠ 0` (in particular
`λ̃ > 0`) satisfies the mass-weighted discrete divergence constraint `D M U = G^* M U = 0`
(Eq. (2.21)). -/
theorem thm_discrete_divergence_free
    (q : ι → Fin 3 → ℝ) (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ)
    (U : Fin 3 × ι → ℂ) (lam : ℂ) (hlam : lam ≠ 0)
    (heig : stiffnessMatrix q *ᵥ U = lam • (M *ᵥ U)) :
    discreteDiv q *ᵥ (M *ᵥ U) = 0 := by
  have hKpsd : (stiffnessMatrix q).PosSemidef := by
    rw [stiffnessMatrix_eq_conjTranspose_curl_mul_curl]
    exact Matrix.posSemidef_conjTranspose_mul_self (discreteCurl q)
  have hGK : (discreteGrad q)ᴴ * stiffnessMatrix q = 0 := by
    have h := congrArg Matrix.conjTranspose (stiffnessMatrix_mul_discreteGrad q)
    rw [Matrix.conjTranspose_mul, hKpsd.isHermitian.eq, Matrix.conjTranspose_zero] at h
    exact h
  have hmul : lam • (discreteDiv q *ᵥ (M *ᵥ U)) = 0 := by
    calc
      lam • (discreteDiv q *ᵥ (M *ᵥ U))
          = discreteDiv q *ᵥ (lam • (M *ᵥ U)) := by rw [mulVec_smul]
      _ = (discreteGrad q)ᴴ *ᵥ (stiffnessMatrix q *ᵥ U) := by rw [← heig, discreteDiv]
      _ = ((discreteGrad q)ᴴ * stiffnessMatrix q) *ᵥ U := by rw [mulVec_mulVec]
      _ = 0 := by rw [hGK, zero_mulVec]
  exact (smul_eq_zero.mp hmul).resolve_left hlam

end ModeOperatorsAlgebra

/-! ### Pseudospectral Mass Matrix `M` and Positive Definiteness -/

section PseudospectralMass

/-- Block-diagonal grid permittivity operator `𝒟_ℰ ∈ ℂ^{3N_F × 3N_F}` evaluated at the 6D tensor
grid points `x_m` (Eq. (2.14)). -/
@[nolint defsWithUnderscore]
noncomputable def gridPermittivityMatrix
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 × GridPointIdx N) (Fin 3 × GridPointIdx N) ℂ :=
  Matrix.of fun ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ ↦
    if m₁ = m₂ then (E (gridPoint6D T N m₁) c₁ c₂ : ℂ) else 0

theorem gridPermittivityMatrix_def
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    gridPermittivityMatrix N T E = Matrix.of fun ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ ↦
      if m₁ = m₂ then (E (gridPoint6D T N m₁) c₁ c₂ : ℂ) else 0 := by
  rfl

/-- Block 6D discrete Fourier transform `I_3 ⊗ ℱ_N`. -/
@[nolint defsWithUnderscore]
noncomputable def blockDft6D (N : ℕ) :
    Matrix (Fin 3 × FourierModeIdx N) (Fin 3 × GridPointIdx N) ℂ :=
  Matrix.of fun ⟨c₁, j⟩ ⟨c₂, m⟩ ↦ if c₁ = c₂ then dft6D N j m else 0

/-- Pseudospectral mass matrix `M = (I_3 ⊗ ℱ_N) 𝒟_ℰ (I_3 ⊗ ℱ_N)^*`
(Eq. (2.14)). -/
@[nolint defsWithUnderscore]
noncomputable def pseudospectralMass
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 × FourierModeIdx N) (Fin 3 × FourierModeIdx N) ℂ :=
  blockDft6D N * gridPermittivityMatrix N T E * (blockDft6D N)ᴴ

theorem pseudospectralMass_def
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    pseudospectralMass N T E =
      blockDft6D N * gridPermittivityMatrix N T E * (blockDft6D N)ᴴ := by
  rfl

theorem blockDft6D_mul_conjTranspose_self (N : ℕ) (hN : 0 < N) :
    blockDft6D N * (blockDft6D N)ᴴ = 1 := by
  ext ⟨c₁, j₁⟩ ⟨c₂, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDft6D, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [true_and]
    rw [Finset.sum_eq_single c₁]
    · simp only [↓reduceIte]
      have h := congrFun (congrFun (dft6D_mul_conjTranspose_self N hN) j₁) j₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    · intro c _ hc'
      split_ifs with h
      · exact absurd h.symm hc'
      · simp
    · intro hmem
      exact absurd (Finset.mem_univ c₁) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero (M := ℂ) fun m _ ↦ ?_
    split_ifs with h1 h2
    · subst h1
      exact absurd h2.symm hc
    · simp
    · simp
    · simp

theorem blockDft6D_conjTranspose_mul_self (N : ℕ) (hN : 0 < N) :
    (blockDft6D N)ᴴ * blockDft6D N = 1 := by
  ext ⟨c₁, m₁⟩ ⟨c₂, m₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDft6D, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [true_and]
    rw [Finset.sum_eq_single c₁]
    · simp only [↓reduceIte]
      have h := congrFun (congrFun (dft6D_conjTranspose_mul_self N hN) m₁) m₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    · intro c _ hc'
      split_ifs with h
      · exact absurd h hc'
      · simp
    · intro hmem
      exact absurd (Finset.mem_univ c₁) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero (M := ℂ) fun j _ ↦ ?_
    split_ifs with h1 h2
    · subst h1
      exact absurd h2 hc
    · simp
    · simp
    · simp

/-- Each `(c₁, c₂)` block of `M` equals `ℱ_N D_ℰ^{(c₁, c₂)} ℱ_N^*`
(Eq. (2.14)). -/
theorem pseudospectralMass_block_eq
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (c₁ c₂ : Fin 3) :
    (Matrix.of fun j₁ j₂ ↦ pseudospectralMass N T E (c₁, j₁) (c₂, j₂)) =
      dft6D N * Matrix.diagonal (fun m : GridPointIdx N ↦ (E (gridPoint6D T N m) c₁ c₂ : ℂ)) *
        (dft6D N)ᴴ := by
  ext j₁ j₂
  simp only [Matrix.of_apply, pseudospectralMass, Matrix.mul_apply, Fintype.sum_prod_type,
    blockDft6D, gridPermittivityMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single c₂]
  · simp
  · intro c _ hc
    simp [hc.symm]
  · intro hmem
    exact absurd (Finset.mem_univ c₂) hmem

private lemma complex_map_posDef_of_real_posDef
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    (A.map Complex.ofReal).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (hA.1.apply i j)
  · let vr : Fin 3 → ℝ := fun c ↦ (v c).re
    let vi : Fin 3 → ℝ := fun c ↦ (v c).im
    have h01 : A 1 0 = A 0 1 := hA.1.apply 0 1
    have h02 : A 2 0 = A 0 2 := hA.1.apply 0 2
    have h12 : A 2 1 = A 1 2 := hA.1.apply 1 2
    have hquad : star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v) =
        ((vr ⬝ᵥ (A *ᵥ vr) + vi ⬝ᵥ (A *ᵥ vi) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [dotProduct, mulVec, Matrix.map_apply, Fin.sum_univ_three,
          Complex.mul_re, vr, vi, h01, h02, h12]
        ring
      · simp [dotProduct, mulVec, Matrix.map_apply, Fin.sum_univ_three,
          Complex.mul_im, vr, vi, h01, h02, h12]
        ring
    rw [hquad]
    norm_cast
    by_cases hvr : vr = 0
    · have hvi : vi ≠ 0 := by
        intro hvi0
        apply hv
        ext c
        apply Complex.ext
        · exact congrFun hvr c
        · exact congrFun hvi0 c
      have hpos_i := hA.dotProduct_mulVec_pos hvi
      simp only [star_trivial] at hpos_i
      simp [hvr, hpos_i]
    · have hpos_r := hA.dotProduct_mulVec_pos hvr
      simp only [star_trivial] at hpos_r
      have hnonneg_i : 0 ≤ vi ⬝ᵥ (A *ᵥ vi) := by
        have := hA.posSemidef.dotProduct_mulVec_nonneg vi
        simpa [star_trivial] using this
      linarith

/-- If the permittivity tensor `ℰ(x_m)` is positive definite at every 6D grid point `x_m`
and `N > 0`, then the pseudospectral mass matrix `M` is Hermitian positive definite. -/
theorem pseudospectralMass_posDef
    (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) :
    (pseudospectralMass N T E).PosDef := by
  have hD : (gridPermittivityMatrix N T E).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext ⟨c₁, m₁⟩ ⟨c₂, m₂⟩
      simp only [Matrix.conjTranspose_apply, gridPermittivityMatrix, Matrix.of_apply]
      by_cases hm : m₂ = m₁
      · subst hm
        simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
        exact congrArg Complex.ofReal ((hE m₂).1.apply c₁ c₂)
      · simp [hm, Ne.symm hm]
    · have hsum : star x ⬝ᵥ (gridPermittivityMatrix N T E *ᵥ x) =
          ∑ m : GridPointIdx N,
            (fun c ↦ star (x (c, m))) ⬝ᵥ
              ((E (gridPoint6D T N m)).map Complex.ofReal *ᵥ (fun c ↦ x (c, m))) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, gridPermittivityMatrix,
          Matrix.of_apply, Matrix.map_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
          (t := (Finset.univ : Finset (GridPointIdx N)))]
        rfl
      rw [hsum]
      obtain ⟨⟨c₀, m₀⟩, hx₀⟩ := Function.ne_iff.mp hx
      refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
      · exact (complex_map_posDef_of_real_posDef (hE m)).posSemidef.dotProduct_mulVec_nonneg _
      · have hv₀ : (fun c ↦ x (c, m₀)) ≠ 0 := fun h ↦ hx₀ (congrFun h c₀)
        exact (complex_map_posDef_of_real_posDef (hE m₀)).dotProduct_mulVec_pos hv₀
  have hinj : Function.Injective (blockDft6D N).vecMul := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun w ↦ w ᵥ* (blockDft6D N)ᴴ) hv
    simpa [vecMul_vecMul, blockDft6D_mul_conjTranspose_self N hN] using h1
  exact hD.mul_mul_conjTranspose_same hinj

end PseudospectralMass

end Papers.arxiv_2609_06965
