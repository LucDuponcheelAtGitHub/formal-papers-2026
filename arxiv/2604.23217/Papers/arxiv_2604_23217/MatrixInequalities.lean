module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_23217.MatrixSpectral

/-!
# Linear Matrix Inequalities and Lyapunov Quadratic Matrices of Theorem 1

This module defines the Linear Matrix Inequalities (LMIs) and quadratic Lyapunov matrices used
in Theorem 1 and Appendix A of Gootzen and Chong (2026), *"Secure estimator design for Lur'e-type
systems with nonuniformly and synchronously sampled measurements under attacks [extended
version]"* (`arXiv:2604.23217v1`):

- **LMI conditions of Theorem 1**:
  - `Papers.«arxiv-2604.23217».lmiCond1` (repaired `(10)` with `-U * EBar⁻¹` in block `(6, 6)`) and
    `Papers.«arxiv-2604.23217».lmiCond1Raw` (literally printed `(10)` with `+U * EBar⁻¹`),
  - `Papers.«arxiv-2604.23217».lmiCond2` (`(11)`), `Papers.«arxiv-2604.23217».lmiCond2Raw`, and
    `Papers.«arxiv-2604.23217».lmiCond3` (`(12)`),
  - `Papers.«arxiv-2604.23217».lmiCombined1` and `Papers.«arxiv-2604.23217».lmiCombined2`
    (jointly feasible combined LMIs whose Schur complements bound `Q₁ - Q₂ + R₁ + T̄ R₂` and
    `Q₁ - Q₂ + R₁ + T̄ R₃` below `0`),
- **Lyapunov quadratic matrices** (`Papers.«arxiv-2604.23217».q1Mat`–`q7Mat`,
  `Papers.«arxiv-2604.23217».r1Mat`–`r3Mat`) and Schur-complement reductions
  (`Papers.«arxiv-2604.23217».q1_sub_q2_negSemidef`,
  `Papers.«arxiv-2604.23217».r1_add_r2_negDef`, `Papers.«arxiv-2604.23217».r1_add_r3_negDef`,
  `Papers.«arxiv-2604.23217».exists_eps_kappa_convex_neg`).

## Main declarations

- `Papers.«arxiv-2604.23217».lmiCond1Raw`, `Papers.«arxiv-2604.23217».lmiCond1`,
  `Papers.«arxiv-2604.23217».lmiCond2`, `Papers.«arxiv-2604.23217».lmiCond2Raw`,
  `Papers.«arxiv-2604.23217».lmiCond3`, `Papers.«arxiv-2604.23217».lmiCombined1`,
  `Papers.«arxiv-2604.23217».lmiCombined2`.
- `Papers.«arxiv-2604.23217».q1Mat`–`Papers.«arxiv-2604.23217».q7Mat`,
  `Papers.«arxiv-2604.23217».r1Mat`–`Papers.«arxiv-2604.23217».r3Mat`.
- `Papers.«arxiv-2604.23217».q1_sub_q2_negSemidef`,
  `Papers.«arxiv-2604.23217».r1_add_r2_negDef`, `Papers.«arxiv-2604.23217».r1_add_r3_negDef`,
  `Papers.«arxiv-2604.23217».exists_eps_kappa_convex_neg`.

## Source correspondence

- `main-v1.tex`, Theorem 1 (`main-v1.tex:337-359`), Eqs. `(10)`–`(12)` (`main-v1.tex:367-409`),
  and Appendix A (Eqs. `(25)`–`(26)`, `(32)`, `(34)`–`(38)`).
- Eq. `(10)` (`main-v1.tex:376`) prints `(7, 7)` block `+U \bar{\bfE}^{-1}` instead of
  `-U \bar{\bfE}^{-1}` (`lmiCond1Raw` vs `lmiCond1`).
- Eqs. `(11)` and `(12)` write `M(\mathbf{L})^T P_2` in row 7 with
  `\star` in column 7, reversing row 7 and column 7 (`lmiCond2Raw` vs `lmiCond2`, `lmiCond3`).
- Separated conditions Eq. `(38)` (`R₁ + T̄ R₂ < 0`, `R₁ + T̄ R₃ < 0`) are
  infeasible when `0 < Tmax`, `P2.PosDef`, `Nonempty ι`; combined LMIs `lmiCombined1` and
  `lmiCombined2` resolve this (counterexamples and combined Schur proofs follow in companion
  modules).
-/

public section

open Matrix WithLp Set
open scoped ComplexOrder

namespace Papers.arxiv_2604_23217

section Theorem1LMIs

variable {ι μ : Type*} [Fintype ι] [Fintype μ]

/-- Literally printed 7×7 block matrix of Eq. (10) (`main-v1.tex:367`, with `+ U * EBar⁻¹`
in block `(6, 6)`), included to witness its infeasibility when `Nonempty ι`. -/
@[expose] noncomputable def lmiCond1Raw [DecidableEq ι]
    (A B C EBar P1 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (ν μd μw : ℝ) : Matrix (Fin 7 × ι) (Fin 7 × ι) ℝ :=
  blockMat ![
    ![P1 * A + Aᵀ * P1 + ν • 1, P1 * L * CStar, P1 * B + Cᵀ * U,
      P1 * B + CStarᵀ * Kᵀ * U, P1, P1, 0],
    ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0, -(CStarᵀ * Kᵀ * U)],
    ![Bᵀ * P1 + U * C, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0],
    ![Bᵀ * P1 + U * K * CStar, 0, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
    ![P1, 0, 0, 0, (-μd) • 1, 0, 0],
    ![P1, 0, 0, 0, 0, (-μw) • 1, 0],
    ![0, -(U * K * CStar), 0, 0, 0, 0, U * EBar⁻¹]
  ]

lemma lmiCond1Raw_def [DecidableEq ι]
    (A B C EBar P1 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (ν μd μw : ℝ) :
    lmiCond1Raw A B C EBar P1 U CStar K L ν μd μw =
      blockMat ![
        ![P1 * A + Aᵀ * P1 + ν • 1, P1 * L * CStar, P1 * B + Cᵀ * U,
          P1 * B + CStarᵀ * Kᵀ * U, P1, P1, 0],
        ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0, -(CStarᵀ * Kᵀ * U)],
        ![Bᵀ * P1 + U * C, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0],
        ![Bᵀ * P1 + U * K * CStar, 0, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
        ![P1, 0, 0, 0, (-μd) • 1, 0, 0],
        ![P1, 0, 0, 0, 0, (-μw) • 1, 0],
        ![0, -(U * K * CStar), 0, 0, 0, 0, U * EBar⁻¹]
      ] := rfl

/-- Repaired 7×7 block matrix of Eq. (10) (`main-v1.tex:367`, with `- U * EBar⁻¹` in block
`(6, 6)` so its Schur complement yields `Q₁ - Q₂ ≤ 0`). -/
@[expose] noncomputable def lmiCond1 [DecidableEq ι]
    (A B C EBar P1 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (ν μd μw : ℝ) : Matrix (Fin 7 × ι) (Fin 7 × ι) ℝ :=
  blockMat ![
    ![P1 * A + Aᵀ * P1 + ν • 1, P1 * L * CStar, P1 * B + Cᵀ * U,
      P1 * B + CStarᵀ * Kᵀ * U, P1, P1, 0],
    ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0, -(CStarᵀ * Kᵀ * U)],
    ![Bᵀ * P1 + U * C, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0],
    ![Bᵀ * P1 + U * K * CStar, 0, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
    ![P1, 0, 0, 0, (-μd) • 1, 0, 0],
    ![P1, 0, 0, 0, 0, (-μw) • 1, 0],
    ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹)]
  ]

lemma lmiCond1_def [DecidableEq ι]
    (A B C EBar P1 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (ν μd μw : ℝ) :
    lmiCond1 A B C EBar P1 U CStar K L ν μd μw =
      blockMat ![
        ![P1 * A + Aᵀ * P1 + ν • 1, P1 * L * CStar, P1 * B + Cᵀ * U,
          P1 * B + CStarᵀ * Kᵀ * U, P1, P1, 0],
        ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0, -(CStarᵀ * Kᵀ * U)],
        ![Bᵀ * P1 + U * C, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0],
        ![Bᵀ * P1 + U * K * CStar, 0, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
        ![P1, 0, 0, 0, (-μd) • 1, 0, 0],
        ![P1, 0, 0, 0, 0, (-μw) • 1, 0],
        ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹)]
      ] := rfl

/-- 8×8 block matrix of Eq. (11) (`main-v1.tex:380`, with row 6 = `P₂ M(L)` and col 6 =
`M(L)ᵀ P₂`). -/
@[expose] noncomputable def lmiCond2 (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    Matrix (Fin 8 × ι) (Fin 8 × ι) ℝ :=
  blockMat ![
    ![-P3 + N 0 + (N 0)ᵀ, P3 - N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, Aᵀ * P2, N 0],
    ![P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ,
      CStarᵀ * Lᵀ * P2, N 1],
    ![N 2, -(N 2), 0, 0, 0, 0, Bᵀ * P2, N 2],
    ![N 3, -(N 3), 0, 0, 0, 0, Bᵀ * P2, N 3],
    ![N 4, -(N 4), 0, 0, 0, 0, P2, N 4],
    ![N 5, -(N 5), 0, 0, 0, 0, P2, N 5],
    ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2, 0],
    ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, (-Tmax⁻¹) • P2]
  ]

lemma lmiCond2_def (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    lmiCond2 A B CStar L P2 P3 N Tmax =
      blockMat ![
        ![-P3 + N 0 + (N 0)ᵀ, P3 - N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, Aᵀ * P2, N 0],
        ![P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ,
          CStarᵀ * Lᵀ * P2, N 1],
        ![N 2, -(N 2), 0, 0, 0, 0, Bᵀ * P2, N 2],
        ![N 3, -(N 3), 0, 0, 0, 0, Bᵀ * P2, N 3],
        ![N 4, -(N 4), 0, 0, 0, 0, P2, N 4],
        ![N 5, -(N 5), 0, 0, 0, 0, P2, N 5],
        ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2, 0],
        ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, (-Tmax⁻¹) • P2]
      ] := rfl

/-- Literally printed 8×8 block matrix of Eq. (11) (`main-v1.tex:380`, with row 6 and col 6
swapped). -/
@[expose] noncomputable def lmiCond2Raw (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (L : Matrix ι μ ℝ) (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    Matrix (Fin 8 × ι) (Fin 8 × ι) ℝ :=
  blockMat ![
    ![-P3 + N 0 + (N 0)ᵀ, P3 - N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, P2 * A, N 0],
    ![P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ,
      P2 * L * CStar, N 1],
    ![N 2, -(N 2), 0, 0, 0, 0, P2 * B, N 2],
    ![N 3, -(N 3), 0, 0, 0, 0, P2 * B, N 3],
    ![N 4, -(N 4), 0, 0, 0, 0, P2, N 4],
    ![N 5, -(N 5), 0, 0, 0, 0, P2, N 5],
    ![Aᵀ * P2, CStarᵀ * Lᵀ * P2, Bᵀ * P2, Bᵀ * P2, P2, P2, (-Tmax⁻¹) • P2, 0],
    ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, (-Tmax⁻¹) • P2]
  ]

lemma lmiCond2Raw_def (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    lmiCond2Raw A B CStar L P2 P3 N Tmax =
      blockMat ![
        ![-P3 + N 0 + (N 0)ᵀ, P3 - N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, P2 * A, N 0],
        ![P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ,
          P2 * L * CStar, N 1],
        ![N 2, -(N 2), 0, 0, 0, 0, P2 * B, N 2],
        ![N 3, -(N 3), 0, 0, 0, 0, P2 * B, N 3],
        ![N 4, -(N 4), 0, 0, 0, 0, P2, N 4],
        ![N 5, -(N 5), 0, 0, 0, 0, P2, N 5],
        ![Aᵀ * P2, CStarᵀ * Lᵀ * P2, Bᵀ * P2, Bᵀ * P2, P2, P2, (-Tmax⁻¹) • P2, 0],
        ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, (-Tmax⁻¹) • P2]
      ] := rfl

/-- 7×7 block matrix of Eq. (12) (`main-v1.tex:392`, with row 6 = `P₂ M(L)` and col 6 =
`M(L)ᵀ P₂`). -/
@[expose] noncomputable def lmiCond3 (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    Matrix (Fin 7 × ι) (Fin 7 × ι) ℝ :=
  blockMat ![
    ![Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
      Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
      Tmax • (P3 * B) + (N 2)ᵀ, Tmax • (P3 * B) + (N 3)ᵀ,
      Tmax • P3 + (N 4)ᵀ, Tmax • P3 + (N 5)ᵀ, Aᵀ * P2],
    ![Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
      -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
      -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
      -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ, CStarᵀ * Lᵀ * P2],
    ![Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2, 0, 0, 0, 0, Bᵀ * P2],
    ![Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3, 0, 0, 0, 0, Bᵀ * P2],
    ![Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, 0, 0, P2],
    ![Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, 0, P2],
    ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2]
  ]

lemma lmiCond3_def (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    lmiCond3 A B CStar L P2 P3 N Tmax =
      blockMat ![
        ![Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
          Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
          Tmax • (P3 * B) + (N 2)ᵀ, Tmax • (P3 * B) + (N 3)ᵀ,
          Tmax • P3 + (N 4)ᵀ, Tmax • P3 + (N 5)ᵀ, Aᵀ * P2],
        ![Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
          -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
          -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
          -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ, CStarᵀ * Lᵀ * P2],
        ![Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2, 0, 0, 0, 0, Bᵀ * P2],
        ![Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3, 0, 0, 0, 0, Bᵀ * P2],
        ![Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, 0, 0, P2],
        ![Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, 0, P2],
        ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2]
      ] := rfl

/-- Matrix `Q₁(P₁, P₁ L)` of Appendix A (Eq. (25), `main-v1.tex:665`). -/
@[expose] def q1Mat (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P1 : Matrix ι ι ℝ) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  blockMat ![
    ![P1 * A + Aᵀ * P1, P1 * L * CStar, P1 * B, P1 * B, P1, P1],
    ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0],
    ![Bᵀ * P1, 0, 0, 0, 0, 0],
    ![Bᵀ * P1, 0, 0, 0, 0, 0],
    ![P1, 0, 0, 0, 0, 0],
    ![P1, 0, 0, 0, 0, 0]
  ]

lemma q1Mat_def (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ) (P1 : Matrix ι ι ℝ) :
    q1Mat A B CStar L P1 =
      blockMat ![
        ![P1 * A + Aᵀ * P1, P1 * L * CStar, P1 * B, P1 * B, P1, P1],
        ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0],
        ![Bᵀ * P1, 0, 0, 0, 0, 0],
        ![Bᵀ * P1, 0, 0, 0, 0, 0],
        ![P1, 0, 0, 0, 0, 0],
        ![P1, 0, 0, 0, 0, 0]
      ] := rfl

/-- Matrix `Q₂(U, U K, ν, μd, μw)` of Appendix A (Eq. (26), `main-v1.tex:687`). -/
@[expose] noncomputable def q2Mat [DecidableEq ι] (C EBar U : Matrix ι ι ℝ)
    (CStar : Matrix μ ι ℝ) (K : Matrix ι μ ℝ) (ν μd μw : ℝ) :
    Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  blockMat ![
    ![(-ν) • 1, 0, -(Cᵀ * U), -(CStarᵀ * Kᵀ * U), 0, 0],
    ![0, -(CStarᵀ * Kᵀ * U * EBar * K * CStar), 0, 0, 0, 0],
    ![-(U * C), 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
    ![-(U * K * CStar), 0, 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0],
    ![0, 0, 0, 0, μd • 1, 0],
    ![0, 0, 0, 0, 0, μw • 1]
  ]

lemma q2Mat_def [DecidableEq ι] (C EBar U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K : Matrix ι μ ℝ) (ν μd μw : ℝ) :
    q2Mat C EBar U CStar K ν μd μw =
      blockMat ![
        ![(-ν) • 1, 0, -(Cᵀ * U), -(CStarᵀ * Kᵀ * U), 0, 0],
        ![0, -(CStarᵀ * Kᵀ * U * EBar * K * CStar), 0, 0, 0, 0],
        ![-(U * C), 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
        ![-(U * K * CStar), 0, 0, (2 : ℝ) • (U * EBar⁻¹), 0, 0],
        ![0, 0, 0, 0, μd • 1, 0],
        ![0, 0, 0, 0, 0, μw • 1]
      ] := rfl

/-- Matrix `Q₃(P₂, P₂ L) = M(L)ᵀ P₂ M(L)` of Appendix A (Eq. (32), `main-v1.tex:759`). -/
@[expose] def q3Mat [DecidableEq ι] (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 : Matrix ι ι ℝ) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  let M : Fin 6 → Matrix ι ι ℝ := ![A, L * CStar, B, B, 1, 1]
  blockMat fun a b ↦ (M a)ᵀ * P2 * M b

lemma q3Mat_def [DecidableEq ι] (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 : Matrix ι ι ℝ) :
    q3Mat A B CStar L P2 =
      blockMat (fun a b ↦
        (![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] a)ᵀ * P2 *
          ![A, L * CStar, B, B, (1 : Matrix ι ι ℝ), 1] b) := rfl

/-- Matrix `Q₄(N, P₂) = N P₂⁻¹ Nᵀ` of Appendix A (Eq. (34), `main-v1.tex:817`). -/
@[expose] noncomputable def q4Mat [DecidableEq ι] (P2 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) :
    Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  blockMat fun a b ↦ N a * P2⁻¹ * (N b)ᵀ

lemma q4Mat_def [DecidableEq ι] (P2 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) :
    q4Mat P2 N = blockMat (fun a b ↦ N a * P2⁻¹ * (N b)ᵀ) := rfl

/-- Matrix `Q₅(N)` of Appendix A (Eq. (34), `main-v1.tex:817`). -/
@[expose] def q5Mat (N : Fin 6 → Matrix ι ι ℝ) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  blockMat ![
    ![N 0 + (N 0)ᵀ, -N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ],
    ![N 1 - (N 0)ᵀ, -N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ],
    ![N 2, -N 2, 0, 0, 0, 0],
    ![N 3, -N 3, 0, 0, 0, 0],
    ![N 4, -N 4, 0, 0, 0, 0],
    ![N 5, -N 5, 0, 0, 0, 0]
  ]

omit [Fintype ι] in
lemma q5Mat_def (N : Fin 6 → Matrix ι ι ℝ) :
    q5Mat N =
      blockMat ![
        ![N 0 + (N 0)ᵀ, -N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ],
        ![N 1 - (N 0)ᵀ, -N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ],
        ![N 2, -N 2, 0, 0, 0, 0],
        ![N 3, -N 3, 0, 0, 0, 0],
        ![N 4, -N 4, 0, 0, 0, 0],
        ![N 5, -N 5, 0, 0, 0, 0]
      ] := rfl

/-- Matrix `Q₆(P₃)` of Appendix A (Eq. (36), `main-v1.tex:847`). -/
@[expose] def q6Mat (P3 : Matrix ι ι ℝ) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  blockMat ![
    ![-P3, P3, 0, 0, 0, 0],
    ![P3, -P3, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0]
  ]

omit [Fintype ι] in
lemma q6Mat_def (P3 : Matrix ι ι ℝ) :
    q6Mat P3 =
      blockMat ![
        ![-P3, P3, 0, 0, 0, 0],
        ![P3, -P3, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0]
      ] := rfl

/-- Matrix `Q₇(P₃, P₃ L)` of Appendix A (Eq. (37), `main-v1.tex:851`). -/
@[expose] def q7Mat (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P3 : Matrix ι ι ℝ) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  blockMat ![
    ![P3 * A + Aᵀ * P3, P3 * L * CStar - Aᵀ * P3, P3 * B, P3 * B, P3, P3],
    ![CStarᵀ * Lᵀ * P3 - P3 * A, -(P3 * L * CStar + CStarᵀ * Lᵀ * P3),
      -(P3 * B), -(P3 * B), -P3, -P3],
    ![Bᵀ * P3, -(Bᵀ * P3), 0, 0, 0, 0],
    ![Bᵀ * P3, -(Bᵀ * P3), 0, 0, 0, 0],
    ![P3, -P3, 0, 0, 0, 0],
    ![P3, -P3, 0, 0, 0, 0]
  ]

lemma q7Mat_def (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ) (P3 : Matrix ι ι ℝ) :
    q7Mat A B CStar L P3 =
      blockMat ![
        ![P3 * A + Aᵀ * P3, P3 * L * CStar - Aᵀ * P3, P3 * B, P3 * B, P3, P3],
        ![CStarᵀ * Lᵀ * P3 - P3 * A, -(P3 * L * CStar + CStarᵀ * Lᵀ * P3),
          -(P3 * B), -(P3 * B), -P3, -P3],
        ![Bᵀ * P3, -(Bᵀ * P3), 0, 0, 0, 0],
        ![Bᵀ * P3, -(Bᵀ * P3), 0, 0, 0, 0],
        ![P3, -P3, 0, 0, 0, 0],
        ![P3, -P3, 0, 0, 0, 0]
      ] := rfl

/-- $R_1 := \bar{T} Q_3 + Q_5 + Q_6$. -/
@[expose] def r1Mat [DecidableEq ι] (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  Tmax • q3Mat A B CStar L P2 + q5Mat N + q6Mat P3

lemma r1Mat_def [DecidableEq ι] (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P2 P3 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) (Tmax : ℝ) :
    r1Mat A B CStar L P2 P3 N Tmax = Tmax • q3Mat A B CStar L P2 + q5Mat N + q6Mat P3 := rfl

/-- $R_2 := Q_4$. -/
@[expose] noncomputable def r2Mat [DecidableEq ι] (P2 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) :
    Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  q4Mat P2 N

lemma r2Mat_def [DecidableEq ι] (P2 : Matrix ι ι ℝ) (N : Fin 6 → Matrix ι ι ℝ) :
    r2Mat P2 N = q4Mat P2 N := rfl

/-- $R_3 := Q_7$. -/
@[expose] def r3Mat (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ)
    (P3 : Matrix ι ι ℝ) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℝ :=
  q7Mat A B CStar L P3

lemma r3Mat_def (A B : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ) (L : Matrix ι μ ℝ) (P3 : Matrix ι ι ℝ) :
    r3Mat A B CStar L P3 = q7Mat A B CStar L P3 := rfl

/-- Combined 9×9 LMI condition for Theorem 1 (`lmiCombined1 < 0`), combining `Q₁ - Q₂` and
`R₁ + T̄ R₂` directly so that its Schur complement is `-(q1Mat - q2Mat + r1Mat + Tmax • r2Mat) > 0`.
-/
@[expose] noncomputable def lmiCombined1 [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    Matrix (Fin 9 × ι) (Fin 9 × ι) ℝ :=
  blockMat ![
    ![P1 * A + Aᵀ * P1 + ν • 1 - P3 + N 0 + (N 0)ᵀ,
      P1 * L * CStar + P3 - N 0 + (N 1)ᵀ,
      P1 * B + Cᵀ * U + (N 2)ᵀ, P1 * B + CStarᵀ * Kᵀ * U + (N 3)ᵀ,
      P1 + (N 4)ᵀ, P1 + (N 5)ᵀ, 0, Aᵀ * P2, N 0],
    ![CStarᵀ * Lᵀ * P1 + P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ,
      -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ, -(CStarᵀ * Kᵀ * U), CStarᵀ * Lᵀ * P2, N 1],
    ![Bᵀ * P1 + U * C + N 2, -(N 2), (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0, Bᵀ * P2, N 2],
    ![Bᵀ * P1 + U * K * CStar + N 3, -(N 3), 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, Bᵀ * P2, N 3],
    ![P1 + N 4, -(N 4), 0, 0, (-μd) • 1, 0, 0, P2, N 4],
    ![P1 + N 5, -(N 5), 0, 0, 0, (-μw) • 1, 0, P2, N 5],
    ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹), 0, 0],
    ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, 0, (-Tmax⁻¹) • P2, 0],
    ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, 0, (-Tmax⁻¹) • P2]
  ]

lemma lmiCombined1_def [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    lmiCombined1 A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax =
      blockMat ![
        ![P1 * A + Aᵀ * P1 + ν • 1 - P3 + N 0 + (N 0)ᵀ,
          P1 * L * CStar + P3 - N 0 + (N 1)ᵀ,
          P1 * B + Cᵀ * U + (N 2)ᵀ, P1 * B + CStarᵀ * Kᵀ * U + (N 3)ᵀ,
          P1 + (N 4)ᵀ, P1 + (N 5)ᵀ, 0, Aᵀ * P2, N 0],
        ![CStarᵀ * Lᵀ * P1 + P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ,
          -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ, -(CStarᵀ * Kᵀ * U), CStarᵀ * Lᵀ * P2, N 1],
        ![Bᵀ * P1 + U * C + N 2, -(N 2), (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0, Bᵀ * P2, N 2],
        ![Bᵀ * P1 + U * K * CStar + N 3, -(N 3), 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0,
          Bᵀ * P2, N 3],
        ![P1 + N 4, -(N 4), 0, 0, (-μd) • 1, 0, 0, P2, N 4],
        ![P1 + N 5, -(N 5), 0, 0, 0, (-μw) • 1, 0, P2, N 5],
        ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹), 0, 0],
        ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, 0, (-Tmax⁻¹) • P2, 0],
        ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, 0, (-Tmax⁻¹) • P2]
      ] := rfl

/-- Combined 8×8 LMI condition for Theorem 1 (`lmiCombined2 < 0`), combining `Q₁ - Q₂` and
`R₁ + T̄ R₃` directly so that its Schur complement is `-(q1Mat - q2Mat + r1Mat + Tmax • r3Mat) > 0`.
-/
@[expose] noncomputable def lmiCombined2 [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    Matrix (Fin 8 × ι) (Fin 8 × ι) ℝ :=
  blockMat ![
    ![P1 * A + Aᵀ * P1 + ν • 1 + Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
      P1 * L * CStar + Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
      P1 * B + Cᵀ * U + Tmax • (P3 * B) + (N 2)ᵀ,
      P1 * B + CStarᵀ * Kᵀ * U + Tmax • (P3 * B) + (N 3)ᵀ,
      P1 + Tmax • P3 + (N 4)ᵀ, P1 + Tmax • P3 + (N 5)ᵀ, 0, Aᵀ * P2],
    ![CStarᵀ * Lᵀ * P1 + Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
      -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
      -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
      -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ,
      -(CStarᵀ * Kᵀ * U), CStarᵀ * Lᵀ * P2],
    ![Bᵀ * P1 + U * C + Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2,
      (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0, Bᵀ * P2],
    ![Bᵀ * P1 + U * K * CStar + Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3,
      0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, Bᵀ * P2],
    ![P1 + Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, (-μd) • 1, 0, 0, P2],
    ![P1 + Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, (-μw) • 1, 0, P2],
    ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹), 0],
    ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, 0, (-Tmax⁻¹) • P2]
  ]

lemma lmiCombined2_def [DecidableEq ι]
    (A B C EBar P1 P2 P3 U : Matrix ι ι ℝ) (CStar : Matrix μ ι ℝ)
    (K L : Matrix ι μ ℝ) (N : Fin 6 → Matrix ι ι ℝ) (ν μd μw Tmax : ℝ) :
    lmiCombined2 A B C EBar P1 P2 P3 U CStar K L N ν μd μw Tmax =
      blockMat ![
        ![P1 * A + Aᵀ * P1 + ν • 1 + Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
          P1 * L * CStar + Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
          P1 * B + Cᵀ * U + Tmax • (P3 * B) + (N 2)ᵀ,
          P1 * B + CStarᵀ * Kᵀ * U + Tmax • (P3 * B) + (N 3)ᵀ,
          P1 + Tmax • P3 + (N 4)ᵀ, P1 + Tmax • P3 + (N 5)ᵀ, 0, Aᵀ * P2],
        ![CStarᵀ * Lᵀ * P1 + Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
          -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
          -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
          -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ,
          -(CStarᵀ * Kᵀ * U), CStarᵀ * Lᵀ * P2],
        ![Bᵀ * P1 + U * C + Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2,
          (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0, Bᵀ * P2],
        ![Bᵀ * P1 + U * K * CStar + Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3,
          0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, Bᵀ * P2],
        ![P1 + Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, (-μd) • 1, 0, 0, P2],
        ![P1 + Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, (-μw) • 1, 0, P2],
        ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹), 0],
        ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, 0, (-Tmax⁻¹) • P2]
      ] := rfl

section FactoredDiagonalHelpers

lemma diagonal_inv_of_pos [DecidableEq ι] {ζ : ι → ℝ} (hζ : ∀ i, 0 < ζ i) :
    (diagonal ζ)⁻¹ = diagonal (fun i ↦ (ζ i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext i; exact mul_inv_cancel₀ (hζ i).ne'

private lemma diagonal_mul_inv_eq [DecidableEq ι] {u ζ : ι → ℝ} (hζ : ∀ i, 0 < ζ i) :
    diagonal u * (diagonal ζ)⁻¹ = diagonal (fun i ↦ u i * (ζ i)⁻¹) := by
  rw [diagonal_inv_of_pos hζ, diagonal_mul_diagonal]

lemma diagonal_mul_inv_posDef [DecidableEq ι] {u ζ : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i) :
    (diagonal u * (diagonal ζ)⁻¹).PosDef := by
  rw [diagonal_mul_inv_eq hζ, posDef_diagonal_iff]
  intro i
  exact mul_pos (hu i) (inv_pos.mpr (hζ i))

private lemma diagonal_mul_inv_transpose [DecidableEq ι] {u ζ : ι → ℝ} (hζ : ∀ i, 0 < ζ i) :
    (diagonal u * (diagonal ζ)⁻¹)ᵀ = diagonal u * (diagonal ζ)⁻¹ := by
  rw [diagonal_mul_inv_eq hζ, diagonal_transpose]

lemma diagonal_mul_inv_cancel_comm [DecidableEq ι] {u ζ : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i) :
    diagonal u * (diagonal u * (diagonal ζ)⁻¹)⁻¹ * diagonal u = diagonal u * diagonal ζ := by
  have hinv : (diagonal u * (diagonal ζ)⁻¹)⁻¹ = diagonal (fun i ↦ (u i)⁻¹ * ζ i) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_inv_eq hζ, diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i; field_simp [(hu i).ne', (hζ i).ne']
  rw [hinv, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i; field_simp [(hu i).ne']

lemma schur_step_symm [DecidableEq ι] {k : ℕ}
    {B : Fin (k + 1) → Fin (k + 1) → Matrix ι ι ℝ}
    (hSym : ∀ a b, (B a b)ᵀ = B b a) (a b : Fin k) :
    (B a.castSucc b.castSucc -
        B a.castSucc (Fin.last k) * (B (Fin.last k) (Fin.last k))⁻¹ *
          B (Fin.last k) b.castSucc)ᵀ =
      B b.castSucc a.castSucc -
        B b.castSucc (Fin.last k) * (B (Fin.last k) (Fin.last k))⁻¹ *
          B (Fin.last k) a.castSucc := by
  have hDt : ((B (Fin.last k) (Fin.last k))⁻¹)ᵀ = (B (Fin.last k) (Fin.last k))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSym (Fin.last k) (Fin.last k)]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hSym a.castSucc b.castSucc, hSym a.castSucc (Fin.last k), hSym (Fin.last k) b.castSucc, hDt]

end FactoredDiagonalHelpers

private lemma blockMat_neg_lmi1_symm [DecidableEq ι]
    {A B C P1 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K L : Matrix ι μ ℝ} {u ζ : ι → ℝ} {ν μd μw : ℝ}
    (hζ : ∀ i, 0 < ζ i) (hP1 : P1.IsHermitian) :
    let U := diagonal u
    let EBar := diagonal ζ
    let M : Fin 7 → Fin 7 → Matrix ι ι ℝ := ![
      ![P1 * A + Aᵀ * P1 + ν • 1, P1 * L * CStar, P1 * B + Cᵀ * U,
        P1 * B + CStarᵀ * Kᵀ * U, P1, P1, 0],
      ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0, -(CStarᵀ * Kᵀ * U)],
      ![Bᵀ * P1 + U * C, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0],
      ![Bᵀ * P1 + U * K * CStar, 0, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
      ![P1, 0, 0, 0, (-μd) • 1, 0, 0],
      ![P1, 0, 0, 0, 0, (-μw) • 1, 0],
      ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹)]
    ]
    ∀ a b : Fin 7, (-M a b)ᵀ = -M b a := by
  intro U EBar M a b
  have hP1t : P1ᵀ = P1 := hP1.eq
  have hUt : Uᵀ = U := diagonal_transpose u
  have hUEt : (U * EBar⁻¹)ᵀ = U * EBar⁻¹ := diagonal_mul_inv_transpose hζ
  rw [Matrix.transpose_neg]
  congr 1
  fin_cases a <;> fin_cases b <;> dsimp only [M] <;>
    simp [hP1t, hUt, hUEt, Matrix.mul_assoc];
    abel

/-- Schur complement of repaired Eq. (10) (`main-v1.tex:367`): if `(-lmiCond1 ...).PosSemidef`,
`U = diagonal u` (`u_i > 0`), `EBar = diagonal ζ` (`ζ_i > 0`), and `P1.IsHermitian`, then
`(-(q1Mat - q2Mat)).PosSemidef`. -/
theorem q1_sub_q2_negSemidef [DecidableEq ι]
    {A B C P1 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K L : Matrix ι μ ℝ} {u ζ : ι → ℝ} {ν μd μw : ℝ}
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i) (hP1 : P1.IsHermitian)
    (hlmi : (-lmiCond1 A B C (diagonal ζ) P1 (diagonal u) CStar K L ν μd μw).PosSemidef) :
    (-(q1Mat A B CStar L P1 - q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw)).PosSemidef := by
  let U := diagonal u
  let EBar := diagonal ζ
  let M : Fin 7 → Fin 7 → Matrix ι ι ℝ := ![
    ![P1 * A + Aᵀ * P1 + ν • 1, P1 * L * CStar, P1 * B + Cᵀ * U,
      P1 * B + CStarᵀ * Kᵀ * U, P1, P1, 0],
    ![CStarᵀ * Lᵀ * P1, 0, 0, 0, 0, 0, -(CStarᵀ * Kᵀ * U)],
    ![Bᵀ * P1 + U * C, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0, 0],
    ![Bᵀ * P1 + U * K * CStar, 0, 0, (-2 : ℝ) • (U * EBar⁻¹), 0, 0, 0],
    ![P1, 0, 0, 0, (-μd) • 1, 0, 0],
    ![P1, 0, 0, 0, 0, (-μw) • 1, 0],
    ![0, -(U * K * CStar), 0, 0, 0, 0, -(U * EBar⁻¹)]
  ]
  have hUE_pos : (U * EBar⁻¹).PosDef := diagonal_mul_inv_posDef hu hζ
  have hUE_comm : U * (U * EBar⁻¹)⁻¹ * U = U * EBar := diagonal_mul_inv_cancel_comm hu hζ
  have hD : (-M (Fin.last 6) (Fin.last 6)).PosDef := by
    have hdiag : -M (Fin.last 6) (Fin.last 6) = U * EBar⁻¹ := by simp [M]
    rwa [hdiag]
  have hNeg : (-lmiCond1 A B C EBar P1 U CStar K L ν μd μw) = blockMat (fun a b ↦ -M a b) := by
    ext ⟨a, i⟩ ⟨b, j⟩; rfl
  rw [hNeg, blockMat_schur_posSemidef_iff (fun a b ↦ -M a b)
    (blockMat_neg_lmi1_symm hζ hP1) hD] at hlmi
  have hEq :
      blockMat (fun a b : Fin 6 ↦
        -M a.castSucc b.castSucc -
          (-M a.castSucc (Fin.last 6)) * (-M (Fin.last 6) (Fin.last 6))⁻¹ *
            (-M (Fin.last 6) b.castSucc)) =
      -(q1Mat A B CStar L P1 - q2Mat C EBar U CStar K ν μd μw) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [blockMat_apply, Matrix.neg_apply, Matrix.sub_apply]
    change (-M a.castSucc b.castSucc -
        (-M a.castSucc (Fin.last 6)) * (-M (Fin.last 6) (Fin.last 6))⁻¹ *
          (-M (Fin.last 6) b.castSucc)) i j =
      -((q1Mat A B CStar L P1) (a, i) (b, j) -
        (q2Mat C EBar U CStar K ν μd μw) (a, i) (b, j))
    rw [q1Mat, q2Mat, blockMat_apply, blockMat_apply]
    have hM16 :
        CStarᵀ * (Kᵀ * (U * ((U * EBar⁻¹)⁻¹ * (U * (K * CStar))))) =
          CStarᵀ * (Kᵀ * (U * (EBar * (K * CStar)))) := by
      simp only [← Matrix.mul_assoc]
      calc
        CStarᵀ * Kᵀ * U * (U * EBar⁻¹)⁻¹ * U * K * CStar
          = CStarᵀ * Kᵀ * (U * (U * EBar⁻¹)⁻¹ * U) * K * CStar := by simp only [Matrix.mul_assoc]
        _ = CStarᵀ * Kᵀ * (U * EBar) * K * CStar := by rw [hUE_comm]
        _ = CStarᵀ * Kᵀ * U * EBar * K * CStar := by simp only [Matrix.mul_assoc]
    fin_cases a <;> fin_cases b <;>
      simp [M, Fin.castSucc, Fin.last, Matrix.mul_assoc, hM16]
  rwa [hEq] at hlmi

private lemma blockMat_neg_lmi2_symm
    {A B : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {L : Matrix ι μ ℝ} {P2 P3 : Matrix ι ι ℝ} {N : Fin 6 → Matrix ι ι ℝ} {Tmax : ℝ}
    (hP2 : P2.IsHermitian) (hP3 : P3.IsHermitian) :
    let M : Fin 8 → Fin 8 → Matrix ι ι ℝ := ![
      ![-P3 + N 0 + (N 0)ᵀ, P3 - N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, Aᵀ * P2, N 0],
      ![P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ,
        CStarᵀ * Lᵀ * P2, N 1],
      ![N 2, -(N 2), 0, 0, 0, 0, Bᵀ * P2, N 2],
      ![N 3, -(N 3), 0, 0, 0, 0, Bᵀ * P2, N 3],
      ![N 4, -(N 4), 0, 0, 0, 0, P2, N 4],
      ![N 5, -(N 5), 0, 0, 0, 0, P2, N 5],
      ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2, 0],
      ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, (-Tmax⁻¹) • P2]
    ]
    ∀ a b : Fin 8, (-M a b)ᵀ = -M b a := by
  intro M a b
  have hP2t : P2ᵀ = P2 := hP2.eq
  have hP3t : P3ᵀ = P3 := hP3.eq
  rw [Matrix.transpose_neg]
  congr 1
  fin_cases a <;> fin_cases b <;> dsimp only [M] <;>
    simp [hP2t, hP3t, Matrix.mul_assoc] <;>
    abel

/-- Schur complement of Eq. (11) (`main-v1.tex:380`): if `(-lmiCond2 ...).PosDef`, `0 < Tmax`,
and `P2.PosDef`, `P3.IsHermitian`, then `(-(r1Mat + Tmax • r2Mat)).PosDef`. -/
theorem r1_add_r2_negDef [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ} {L : Matrix ι μ ℝ}
    {P2 P3 : Matrix ι ι ℝ} {N : Fin 6 → Matrix ι ι ℝ} {Tmax : ℝ}
    (hT : 0 < Tmax) (hP2 : P2.PosDef) (hP3 : P3.IsHermitian)
    (hlmi : (-lmiCond2 A B CStar L P2 P3 N Tmax).PosDef) :
    (-(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N)).PosDef := by
  let M : Fin 8 → Fin 8 → Matrix ι ι ℝ := ![
    ![-P3 + N 0 + (N 0)ᵀ, P3 - N 0 + (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, Aᵀ * P2, N 0],
    ![P3 + N 1 - (N 0)ᵀ, -P3 - N 1 - (N 1)ᵀ, -(N 2)ᵀ, -(N 3)ᵀ, -(N 4)ᵀ, -(N 5)ᵀ,
      CStarᵀ * Lᵀ * P2, N 1],
    ![N 2, -(N 2), 0, 0, 0, 0, Bᵀ * P2, N 2],
    ![N 3, -(N 3), 0, 0, 0, 0, Bᵀ * P2, N 3],
    ![N 4, -(N 4), 0, 0, 0, 0, P2, N 4],
    ![N 5, -(N 5), 0, 0, 0, 0, P2, N 5],
    ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2, 0],
    ![(N 0)ᵀ, (N 1)ᵀ, (N 2)ᵀ, (N 3)ᵀ, (N 4)ᵀ, (N 5)ᵀ, 0, (-Tmax⁻¹) • P2]
  ]
  have hD_pos : ((Tmax⁻¹) • P2).PosDef := hP2.smul (inv_pos.mpr hT)
  have hD7 : (-M (Fin.last 7) (Fin.last 7)).PosDef := by
    have hdiag : -M (Fin.last 7) (Fin.last 7) = Tmax⁻¹ • P2 := by simp [M]
    rwa [hdiag]
  have hNeg : (-lmiCond2 A B CStar L P2 P3 N Tmax) = blockMat (fun a b ↦ -M a b) := by
    ext ⟨a, i⟩ ⟨b, j⟩; rfl
  rw [hNeg, blockMat_schur_posDef_iff (fun a b ↦ -M a b)
    (blockMat_neg_lmi2_symm hP2.1 hP3) hD7] at hlmi
  let M7 : Fin 7 → Fin 7 → Matrix ι ι ℝ := fun a b ↦
    -M a.castSucc b.castSucc -
      (-M a.castSucc (Fin.last 7)) * (-M (Fin.last 7) (Fin.last 7))⁻¹ *
        (-M (Fin.last 7) b.castSucc)
  have hSym7 : ∀ a b : Fin 7, (M7 a b)ᵀ = M7 b a :=
    fun a b ↦ schur_step_symm (blockMat_neg_lmi2_symm hP2.1 hP3) a b
  have hD6 : (M7 (Fin.last 6) (Fin.last 6)).PosDef := by
    have h66 : M7 (Fin.last 6) (Fin.last 6) = (Tmax⁻¹) • P2 := by simp [M7, M]
    rw [h66]; exact hD_pos
  rw [blockMat_schur_posDef_iff M7 hSym7 hD6] at hlmi
  have hP2_det : IsUnit P2.det := IsUnit.mk0 P2.det hP2.det_pos.ne'
  have hP2_mul_inv : P2 * P2⁻¹ = 1 := Matrix.mul_nonsing_inv P2 hP2_det
  have hP2_left : ∀ X : Matrix ι ι ℝ, P2 * (P2⁻¹ * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hP2_mul_inv, Matrix.one_mul]
  have hInv : (Tmax⁻¹ • P2)⁻¹ = Tmax • P2⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, hP2_mul_inv]
  have hD7_inv : (-M (Fin.last 7) (Fin.last 7))⁻¹ = Tmax • P2⁻¹ := by
    have : -M (Fin.last 7) (Fin.last 7) = Tmax⁻¹ • P2 := by simp [M]
    rw [this, hInv]
  have hD6_inv : (M7 (Fin.last 6) (Fin.last 6))⁻¹ = Tmax • P2⁻¹ := by
    have : M7 (Fin.last 6) (Fin.last 6) = Tmax⁻¹ • P2 := by simp [M7, M]
    rw [this, hInv]
  have hEq :
      blockMat (fun a b : Fin 6 ↦
        M7 a.castSucc b.castSucc -
          M7 a.castSucc (Fin.last 6) * (M7 (Fin.last 6) (Fin.last 6))⁻¹ *
            M7 (Fin.last 6) b.castSucc) =
      -(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    change (M7 a.castSucc b.castSucc -
        M7 a.castSucc (Fin.last 6) * (M7 (Fin.last 6) (Fin.last 6))⁻¹ *
          M7 (Fin.last 6) b.castSucc) i j =
      -((Tmax • q3Mat A B CStar L P2 + q5Mat N + q6Mat P3) (a, i) (b, j) +
        Tmax * (q4Mat P2 N) (a, i) (b, j))
    rw [q3Mat, q5Mat, q6Mat, q4Mat]
    simp only [blockMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hD6_inv]
    simp only [M7, hD7_inv]
    change (-M a.castSucc.castSucc b.castSucc.castSucc -
        -M a.castSucc.castSucc (Fin.last 7) * (Tmax • P2⁻¹) *
          -M (Fin.last 7) b.castSucc.castSucc -
      (-M a.castSucc.castSucc (Fin.last 6).castSucc -
          -M a.castSucc.castSucc (Fin.last 7) * (Tmax • P2⁻¹) *
            -M (Fin.last 7) (Fin.last 6).castSucc) * (Tmax • P2⁻¹) *
        (-M (Fin.last 6).castSucc b.castSucc.castSucc -
          -M (Fin.last 6).castSucc (Fin.last 7) * (Tmax • P2⁻¹) *
            -M (Fin.last 7) b.castSucc.castSucc)) i j = _
    fin_cases a <;> fin_cases b <;>
      simp [M, Fin.castSucc, Fin.last, Matrix.mul_assoc, hP2_left] <;>
      ring_nf
  rwa [hEq] at hlmi

private lemma blockMat_neg_lmi3_symm {A B : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {L : Matrix ι μ ℝ} {P2 P3 : Matrix ι ι ℝ} {N : Fin 6 → Matrix ι ι ℝ} {Tmax : ℝ}
    (hP2 : P2.IsHermitian) (hP3 : P3.IsHermitian) :
    let M : Fin 7 → Fin 7 → Matrix ι ι ℝ := ![
      ![Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
        Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
        Tmax • (P3 * B) + (N 2)ᵀ, Tmax • (P3 * B) + (N 3)ᵀ,
        Tmax • P3 + (N 4)ᵀ, Tmax • P3 + (N 5)ᵀ, Aᵀ * P2],
      ![Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
        -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
        -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
        -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ, CStarᵀ * Lᵀ * P2],
      ![Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2, 0, 0, 0, 0, Bᵀ * P2],
      ![Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3, 0, 0, 0, 0, Bᵀ * P2],
      ![Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, 0, 0, P2],
      ![Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, 0, P2],
      ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2]
    ]
    ∀ a b : Fin 7, (-M a b)ᵀ = -M b a := by
  intro M a b
  have hP2t : P2ᵀ = P2 := hP2.eq
  have hP3t : P3ᵀ = P3 := hP3.eq
  rw [Matrix.transpose_neg]
  congr 1
  fin_cases a <;> fin_cases b <;> dsimp only [M] <;>
    simp [hP2t, hP3t, Matrix.mul_assoc] <;>
    abel

/-- Schur complement of Eq. (12) (`main-v1.tex:392`): if `(-lmiCond3 ...).PosDef`, `0 < Tmax`,
and `P2.PosDef`, `P3.IsHermitian`, then `(-(r1Mat + Tmax • r3Mat)).PosDef`. -/
theorem r1_add_r3_negDef [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ} {L : Matrix ι μ ℝ}
    {P2 P3 : Matrix ι ι ℝ} {N : Fin 6 → Matrix ι ι ℝ} {Tmax : ℝ}
    (hT : 0 < Tmax) (hP2 : P2.PosDef) (hP3 : P3.IsHermitian)
    (hlmi : (-lmiCond3 A B CStar L P2 P3 N Tmax).PosDef) :
    (-(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3)).PosDef := by
  let M : Fin 7 → Fin 7 → Matrix ι ι ℝ := ![
    ![Tmax • (P3 * A + Aᵀ * P3) - P3 + N 0 + (N 0)ᵀ,
      Tmax • (P3 * L * CStar - Aᵀ * P3) + P3 - N 0 + (N 1)ᵀ,
      Tmax • (P3 * B) + (N 2)ᵀ, Tmax • (P3 * B) + (N 3)ᵀ,
      Tmax • P3 + (N 4)ᵀ, Tmax • P3 + (N 5)ᵀ, Aᵀ * P2],
    ![Tmax • (CStarᵀ * Lᵀ * P3 - P3 * A) + P3 + N 1 - (N 0)ᵀ,
      -(Tmax • (P3 * L * CStar + CStarᵀ * Lᵀ * P3)) - P3 - N 1 - (N 1)ᵀ,
      -(Tmax • (P3 * B)) - (N 2)ᵀ, -(Tmax • (P3 * B)) - (N 3)ᵀ,
      -(Tmax • P3) - (N 4)ᵀ, -(Tmax • P3) - (N 5)ᵀ, CStarᵀ * Lᵀ * P2],
    ![Tmax • (Bᵀ * P3) + N 2, -(Tmax • (Bᵀ * P3)) - N 2, 0, 0, 0, 0, Bᵀ * P2],
    ![Tmax • (Bᵀ * P3) + N 3, -(Tmax • (Bᵀ * P3)) - N 3, 0, 0, 0, 0, Bᵀ * P2],
    ![Tmax • P3 + N 4, -(Tmax • P3) - N 4, 0, 0, 0, 0, P2],
    ![Tmax • P3 + N 5, -(Tmax • P3) - N 5, 0, 0, 0, 0, P2],
    ![P2 * A, P2 * L * CStar, P2 * B, P2 * B, P2, P2, (-Tmax⁻¹) • P2]
  ]
  have hD : (-M (Fin.last 6) (Fin.last 6)).PosDef := by
    have hdiag : -M (Fin.last 6) (Fin.last 6) = Tmax⁻¹ • P2 := by simp [M]
    rw [hdiag]
    exact hP2.smul (inv_pos.mpr hT)
  have hNeg : (-lmiCond3 A B CStar L P2 P3 N Tmax) = blockMat (fun a b ↦ -M a b) := by
    ext ⟨a, i⟩ ⟨b, j⟩; rfl
  rw [hNeg, blockMat_schur_posDef_iff (fun a b ↦ -M a b)
    (blockMat_neg_lmi3_symm hP2.1 hP3) hD] at hlmi
  have hP2_det : IsUnit P2.det := IsUnit.mk0 P2.det hP2.det_pos.ne'
  have hP2_mul_inv : P2 * P2⁻¹ = 1 := Matrix.mul_nonsing_inv P2 hP2_det
  have hP2_left : ∀ X : Matrix ι ι ℝ, P2 * (P2⁻¹ * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hP2_mul_inv, Matrix.one_mul]
  have hD_inv : (-M (Fin.last 6) (Fin.last 6))⁻¹ = Tmax • P2⁻¹ := by
    have : -M (Fin.last 6) (Fin.last 6) = Tmax⁻¹ • P2 := by simp [M]
    rw [this]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, hP2_mul_inv]
  have hEq :
      blockMat (fun a b : Fin 6 ↦
        -M a.castSucc b.castSucc -
          (-M a.castSucc (Fin.last 6)) * (-M (Fin.last 6) (Fin.last 6))⁻¹ *
            (-M (Fin.last 6) b.castSucc)) =
      -(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    change (-M a.castSucc b.castSucc -
        (-M a.castSucc (Fin.last 6)) * (-M (Fin.last 6) (Fin.last 6))⁻¹ *
          (-M (Fin.last 6) b.castSucc)) i j =
      -((Tmax • q3Mat A B CStar L P2 + q5Mat N + q6Mat P3) (a, i) (b, j) +
        Tmax * (q7Mat A B CStar L P3) (a, i) (b, j))
    rw [q3Mat, q5Mat, q6Mat, q7Mat]
    simp only [blockMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hD_inv]
    fin_cases a <;> fin_cases b <;>
      simp [M, Fin.castSucc, Fin.last, Matrix.mul_assoc, hP2_left] <;>
      ring_nf
  rwa [hEq] at hlmi

private lemma r2Mat_isHermitian [DecidableEq ι] {P2 : Matrix ι ι ℝ} (hP2 : P2.IsHermitian)
    (N : Fin 6 → Matrix ι ι ℝ) : (r2Mat P2 N).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have hP2inv : (P2⁻¹)ᵀ = P2⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      congrArg (fun X : Matrix ι ι ℝ ↦ X⁻¹) hP2.eq
  have hsub : (N b * P2⁻¹ * (N a)ᵀ)ᵀ = N a * P2⁻¹ * (N b)ᵀ := by
    simp [Matrix.mul_assoc, hP2inv]
  simpa [r2Mat, q4Mat, Matrix.conjTranspose_apply] using congr_fun (congr_fun hsub i) j

/-- Convexity and $\varepsilon$-perturbation bound for the time-varying matrix
$R_1 + \frac{\tau}{1-\varepsilon} R_2 + (\bar{T} - \tau) R_3$: when `-(R₁ + T̄ R₂)` and
`-(R₁ + T̄ R₃)` are positive definite, there exist `ε ∈ (0, 1)` and `κ > 0` such that the
quadratic form is bounded above by `-κ ‖v‖²` uniformly for all `τ ∈ [0, T̄]`. -/
theorem exists_eps_kappa_convex_neg [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ} {L : Matrix ι μ ℝ}
    {P2 P3 : Matrix ι ι ℝ} {N : Fin 6 → Matrix ι ι ℝ} {Tmax : ℝ}
    (hT : 0 < Tmax) (hP2 : P2.PosDef)
    (h2 : (-(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r2Mat P2 N)).PosDef)
    (h3 : (-(r1Mat A B CStar L P2 P3 N Tmax + Tmax • r3Mat A B CStar L P3)).PosDef) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ κ > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) Tmax,
      ∀ v : EuclideanSpace ℝ (Fin 6 × ι),
        ofLp v ⬝ᵥ
          ((r1Mat A B CStar L P2 P3 N Tmax + (τ / (1 - ε)) • r2Mat P2 N +
            (Tmax - τ) • r3Mat A B CStar L P3) *ᵥ ofLp v) ≤
          -(κ * ‖v‖ ^ 2) :=
  exists_eps_kappa_convex_neg_of_hermitian hT (r2Mat_isHermitian hP2.1 N) h2 h3

end Theorem1LMIs

end Papers.arxiv_2604_23217
