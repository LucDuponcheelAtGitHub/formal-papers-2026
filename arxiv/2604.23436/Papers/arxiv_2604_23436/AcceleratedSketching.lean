module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Nesterov's Accelerated Sketching Solver and Block Transition Analysis

This module formalizes the Nesterov-accelerated sketch-and-project linear solver (`NASketch`) and
its block transition and marginal operator representation in Lean with standard axioms:

1. **Sketching projection matrix** (`sketchProj`, `expectedSketchProj`):
   $\tilde{Z} = B S (S^\top B^2 S)^\dagger S^\top B$, identification with the orthogonal range
   projector `(B * S).rangeProjector` when $B$ is symmetric, symmetry, idempotence, positive
   semidefiniteness of $\tilde{Z}$ and $I - \tilde{Z}$, Loewner bounds $0 \le \tilde{Z} \le I$,
   spectral operator norm bounds $\|\tilde{Z}\| \le 1$ and $\|I - \tilde{Z}\| \le 1$, and
   Bochner expectation $Z = \mathbb{E}[\tilde{Z}]$.
2. **Spectral parameters $(\mu, \nu)$ and Nesterov parameters $(\alpha, \beta, \gamma)$**
   (`paramMu`, `paramNu`, `paramAlpha`, `paramBeta`, `paramGamma`):
   Rayleigh quotient characterizations of $\mu = \lambda_{\min}(Z)$ and
   $\nu = \|Z^{-1/2} \mathbb{E}[\tilde{Z} Z^{-1} \tilde{Z}] Z^{-1/2}\|$, the sandwich
   $1 \le \nu \le 1 / \mu = \|Z^{-1}\|$, algebraic parameter identities, and range bounds
   $\alpha \in (0, 1)$, $\beta \in [0, 1)$, and $1 \le \gamma \le 1 / \sqrt{\gamma_S}$.
3. **Nesterov's accelerated sketching solver**:
   inner loop step `naSketchStep`, multi-step state recurrence `naSketchState`, output `naSketch`,
   residual evolution with respect to the exact Newton step $\Delta x = -B^{-1} g$, and reduction
   to unaccelerated sketch-and-project when $(\alpha, \beta, \gamma) = (1/2, 0, 1)$ (or
   $\beta = 0, \gamma = 1$).
4. **Block transition matrices and marginal sketching operators**:
   $2 \times 2$ block transition step `sketchBlockStep`, ordered product `sketchBlockProd`,
   marginal operator `sketchMarginalOp`, expected marginal operator `expectedMarginalOp`,
   residual representation, conditional expectation and zero-mean martingale residual, and
   unaccelerated product reduction $\tilde{K}_t = \prod_{j=0}^{\tau-1} (I - \tilde{Z}_{t,j})$ and
   $K_t = (I - Z_t)^\tau$ when $\gamma = 1$.

## Main declarations

- `Papers.«arxiv-2604.23436».sketchProj`, `Papers.«arxiv-2604.23436».expectedSketchProj`,
  `Papers.«arxiv-2604.23436».sketchProj_eq_rangeProjector_mul`,
  `Papers.«arxiv-2604.23436».isSymm_sketchProj`,
  `Papers.«arxiv-2604.23436».sketchProj_mul_sketchProj`,
  `Papers.«arxiv-2604.23436».posSemidef_sketchProj`,
  `Papers.«arxiv-2604.23436».posSemidef_one_sub_sketchProj`,
  `Papers.«arxiv-2604.23436».norm_sketchProj_le_one`,
  `Papers.«arxiv-2604.23436».norm_one_sub_sketchProj_le_one`.
- `Papers.«arxiv-2604.23436».paramMu`, `Papers.«arxiv-2604.23436».paramNu`,
  `Papers.«arxiv-2604.23436».paramGamma`, `Papers.«arxiv-2604.23436».paramAlpha`,
  `Papers.«arxiv-2604.23436».paramBeta`,
  `Papers.«arxiv-2604.23436».one_le_paramNu_and_le_inv_paramMu`,
  `Papers.«arxiv-2604.23436».paramAlpha_bounds`, `Papers.«arxiv-2604.23436».paramBeta_bounds`,
  `Papers.«arxiv-2604.23436».paramGamma_bounds`.
- `Papers.«arxiv-2604.23436».naSketchMidpoint`, `Papers.«arxiv-2604.23436».naSketchDir`,
  `Papers.«arxiv-2604.23436».naSketchStep`, `Papers.«arxiv-2604.23436».naSketchState`,
  `Papers.«arxiv-2604.23436».naSketch`.
- `Papers.«arxiv-2604.23436».sketchBlockStep`, `Papers.«arxiv-2604.23436».sketchBlockProd`,
  `Papers.«arxiv-2604.23436».sketchMarginalOp`, `Papers.«arxiv-2604.23436».expectedBlockStep`,
  `Papers.«arxiv-2604.23436».expectedMarginalOp`.

## Source correspondence

- Section 2.2 (`main.tex`, lines 192–263): `sketchProj`, `expectedSketchProj`, `paramMu`,
  `paramNu`, `paramGamma`, `paramAlpha`, `paramBeta`, `naSketchMidpoint`, `naSketchDir`,
  `naSketchStep`, `naSketchState`, `naSketch`, `one_le_paramNu_and_le_inv_paramMu`.
- Section 3.2 (`main.tex`, lines 315–354) and Appendix A.1 (`appendix.tex`, lines 11–162):
  `sketchBlockStep`, `sketchBlockProd`, `sketchMarginalOp`, `expectedBlockStep`,
  `expectedMarginalOp`, `naSketchState_sub_eq_sketchBlockProd_mulVec`,
  `naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec`,
  `sketchMarginalOp_gamma_one`, `expectedMarginalOp_gamma_one`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2604_23436

/-! ### 1. Sketching Projection Matrix $\tilde{Z}$ and Expected Projection $Z$ -/

section SketchProj

variable {d s : ℕ}

private lemma mul_pinv_transpose_mul_self_mul_transpose_real {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) :
    C * (Cᵀ * C).pinv * Cᵀ = C * C.pinv := by
  let D : Matrix n m ℝ := (Cᴴ * C) * (Cᴴ * C).pinv * Cᴴ - Cᴴ
  have hDC : D * C = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc ((Cᴴ * C) * (Cᴴ * C).pinv) Cᴴ C,
      mul_pinv_mul_self (Cᴴ * C), sub_self]
  have hCD : Cᴴ * Dᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero] using congrArg Matrix.conjTranspose hDC
  have hDD : D * Dᴴ = 0 := by
    calc D * Dᴴ
        = (Cᴴ * C) * (Cᴴ * C).pinv * (Cᴴ * Dᴴ) - Cᴴ * Dᴴ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc ((Cᴴ * C) * (Cᴴ * C).pinv) Cᴴ Dᴴ]
      _ = 0 := by rw [hCD, Matrix.mul_zero, sub_zero]
  have hDh : Dᴴ = 0 := conjTranspose_mul_self_eq_zero.mp (by simpa using hDD)
  have hD : (Cᴴ * C) * (Cᴴ * C).pinv * Cᴴ = Cᴴ :=
    sub_eq_zero.mp (by
      simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using
        congrArg Matrix.conjTranspose hDh)
  have hpinvH : (Cᴴ * C).pinvᴴ = (Cᴴ * C).pinv := by
    rw [← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hright : C * (Cᴴ * C).pinv * (Cᴴ * C) = C := by
    have h := congrArg Matrix.conjTranspose hD
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hpinvH, Matrix.mul_assoc] using h
  have hLS : IsLeastSquaresInverse C ((Cᴴ * C).pinv * Cᴴ) := by
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.mul_assoc] using hright
    · rw [← Matrix.mul_assoc]
      exact isHermitian_mul_mul_conjTranspose C (by rw [IsHermitian, hpinvH])
  have heq := hLS.mul_eq (isLeastSquaresInverse_pinv C)
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using heq

/-- The **sketching projection matrix**
$\tilde{Z}(B, S) = B S (S^\top B^2 S)^\dagger S^\top B \in \mathbb{R}^{d \times d}$ associated with
a Hessian matrix `B : Matrix (Fin d) (Fin d) ℝ` and a sketching matrix
`S : Matrix (Fin d) (Fin s) ℝ`. -/
noncomputable def sketchProj (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin s) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  B * S * (Sᵀ * B ^ 2 * S).pinv * Sᵀ * B

/-- Definitional expansion of `sketchProj`. -/
theorem sketchProj_def (B : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin s) ℝ) :
    sketchProj B S = B * S * (Sᵀ * B ^ 2 * S).pinv * Sᵀ * B :=
  rfl

/-- With a zero sketching matrix `S = 0`, `sketchProj B 0 = 0`. -/
@[simp, grind =]
theorem sketchProj_zero_right (B : Matrix (Fin d) (Fin d) ℝ) :
    sketchProj B (0 : Matrix (Fin d) (Fin s) ℝ) = 0 := by
  simp [sketchProj_def]

/-- With a zero Hessian matrix `B = 0`, `sketchProj 0 S = 0`. -/
@[simp, grind =]
theorem sketchProj_zero_left (S : Matrix (Fin d) (Fin s) ℝ) :
    sketchProj (0 : Matrix (Fin d) (Fin d) ℝ) S = 0 := by
  simp [sketchProj_def]

/-- When `B` is symmetric, `sketchProj B S` equals the orthogonal range projector
`(B * S).rangeProjector = (B * S) * (B * S).pinv` onto the column space of `B * S`. -/
theorem sketchProj_eq_rangeProjector_mul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    sketchProj B S = (B * S).rangeProjector := by
  have hgram : (B * S)ᵀ * (B * S) = Sᵀ * B ^ 2 * S := by
    rw [transpose_mul, hB.eq, sq]
    simp only [Matrix.mul_assoc]
  have htr : (B * S)ᵀ = Sᵀ * B := by
    rw [transpose_mul, hB.eq]
  calc sketchProj B S
      = (B * S) * ((B * S)ᵀ * (B * S)).pinv * (B * S)ᵀ := by
          rw [sketchProj_def, hgram, htr]
          simp only [Matrix.mul_assoc]
    _ = (B * S) * (B * S).pinv := mul_pinv_transpose_mul_self_mul_transpose_real (B * S)
    _ = (B * S).rangeProjector := (rangeProjector_def (B * S)).symm

/-- When `B` is symmetric, `sketchProj B S = (B * S) * (B * S).pinv`. -/
theorem sketchProj_eq_mul_pinv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    sketchProj B S = (B * S) * (B * S).pinv := by
  rw [sketchProj_eq_rangeProjector_mul hB S, rangeProjector_def]

/-- When `B` is symmetric, `1 - sketchProj B S = (B * S).complRangeProjector`. -/
theorem one_sub_sketchProj_eq_complRangeProjector {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    1 - sketchProj B S = (B * S).complRangeProjector := by
  rw [sketchProj_eq_rangeProjector_mul hB S, complRangeProjector_eq_one_sub]

/-- `sketchProj B S` is symmetric whenever `B` is symmetric. -/
theorem isSymm_sketchProj {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    (sketchProj B S).IsSymm := by
  rw [sketchProj_eq_rangeProjector_mul hB S]
  exact isSymm_rangeProjector (B * S)

/-- Transpose invariance `(sketchProj B S)ᵀ = sketchProj B S` for symmetric `B`. -/
theorem transpose_sketchProj {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    (sketchProj B S)ᵀ = sketchProj B S :=
  (isSymm_sketchProj hB S).eq

/-- `1 - sketchProj B S` is symmetric whenever `B` is symmetric. -/
theorem isSymm_one_sub_sketchProj {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    (1 - sketchProj B S).IsSymm :=
  isSymm_one.sub (isSymm_sketchProj hB S)

/-- Idempotence of `sketchProj B S` when `B` is symmetric:
`sketchProj B S * sketchProj B S = sketchProj B S`. -/
theorem sketchProj_mul_sketchProj {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    sketchProj B S * sketchProj B S = sketchProj B S := by
  rw [sketchProj_eq_rangeProjector_mul hB S, rangeProjector_mul_self]

/-- Idempotence of `1 - sketchProj B S` when `B` is symmetric. -/
theorem one_sub_sketchProj_mul_self {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    (1 - sketchProj B S) * (1 - sketchProj B S) = 1 - sketchProj B S := by
  rw [one_sub_sketchProj_eq_complRangeProjector hB S, complRangeProjector_mul_self]

/-- `sketchProj B S` is positive semidefinite when `B` is symmetric. -/
theorem posSemidef_sketchProj {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    (sketchProj B S).PosSemidef := by
  rw [sketchProj_eq_rangeProjector_mul hB S]
  exact posSemidef_rangeProjector (B * S)

/-- `1 - sketchProj B S` is positive semidefinite when `B` is symmetric. -/
theorem posSemidef_one_sub_sketchProj {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    (1 - sketchProj B S).PosSemidef := by
  rw [one_sub_sketchProj_eq_complRangeProjector hB S]
  exact posSemidef_complRangeProjector (B * S)

/-- Loewner nonnegativity `0 ≤ sketchProj B S` when `B` is symmetric. -/
theorem sketchProj_nonneg {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    0 ≤ sketchProj B S := by
  rw [Matrix.le_iff, sub_zero]
  exact posSemidef_sketchProj hB S

/-- Loewner upper bound `sketchProj B S ≤ 1` when `B` is symmetric. -/
theorem sketchProj_le_one {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    sketchProj B S ≤ 1 := by
  rw [sketchProj_eq_rangeProjector_mul hB S]
  exact rangeProjector_le_one (B * S)

/-- Loewner upper bound `1 - sketchProj B S ≤ 1` when `B` is symmetric. -/
theorem one_sub_sketchProj_le_one {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    1 - sketchProj B S ≤ 1 := by
  rw [one_sub_sketchProj_eq_complRangeProjector hB S]
  exact complRangeProjector_le_one (B * S)

private lemma norm_le_one_of_posSemidef_of_le_one {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosSemidef) (hP1 : P ≤ 1) : ‖P‖ ≤ 1 := by
  have heq : ‖P‖ = hP.isHermitian.isSymm.maxEigenvalue := hP.maxEigenvalue_eq_l2_opNorm.symm
  rw [heq]
  have hle : hP.isHermitian.isSymm.maxEigenvalue ≤ (isSymm_one (n := Fin d)).maxEigenvalue :=
    IsSymm.maxEigenvalue_le_of_le _ _ hP1
  refine hle.trans ?_
  by_cases hne : Nonempty (Fin d)
  · refine (isSymm_one (n := Fin d)).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [one_mulVec, one_mul]
  · have _ : IsEmpty (Fin d) := not_nonempty_iff.mp hne
    have h0 : (isSymm_one (n := Fin d)).maxEigenvalue = 0 := by
      rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    linarith

/-- Spectral operator norm bound `‖sketchProj B S‖ ≤ 1` when `B` is symmetric. -/
theorem norm_sketchProj_le_one {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    ‖sketchProj B S‖ ≤ 1 :=
  norm_le_one_of_posSemidef_of_le_one (posSemidef_sketchProj hB S) (sketchProj_le_one hB S)

/-- Spectral operator norm bound `‖1 - sketchProj B S‖ ≤ 1` when `B` is symmetric. -/
theorem norm_one_sub_sketchProj_le_one {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    (S : Matrix (Fin d) (Fin s) ℝ) :
    ‖1 - sketchProj B S‖ ≤ 1 :=
  norm_le_one_of_posSemidef_of_le_one (posSemidef_one_sub_sketchProj hB S)
    (one_sub_sketchProj_le_one hB S)

/-- Borel measurability of `S ↦ sketchProj B S`. -/
@[fun_prop]
theorem measurable_sketchProj (B : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (sketchProj B : Matrix (Fin d) (Fin s) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have htr_cont :
      Continuous (Matrix.transpose : Matrix (Fin d) (Fin s) ℝ → Matrix (Fin s) (Fin d) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have hgram :
      Continuous (fun S : Matrix (Fin d) (Fin s) ℝ ↦ Sᵀ * B ^ 2 * S) :=
    (htr_cont.matrix_mul continuous_const).matrix_mul continuous_id
  have hpinv :
      Measurable (fun S : Matrix (Fin d) (Fin s) ℝ ↦ (Sᵀ * B ^ 2 * S).pinv) :=
    measurable_pinv.comp hgram.measurable
  have hBS : Measurable (fun S : Matrix (Fin d) (Fin s) ℝ ↦ B * S) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have htr :
      Measurable (Matrix.transpose : Matrix (Fin d) (Fin s) ℝ → Matrix (Fin s) (Fin d) ℝ) :=
    htr_cont.measurable
  have hmul1 :
      Continuous (fun p : Matrix (Fin d) (Fin s) ℝ × Matrix (Fin s) (Fin s) ℝ ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hmul2 :
      Continuous (fun p : Matrix (Fin d) (Fin s) ℝ × Matrix (Fin s) (Fin d) ℝ ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hmul3 :
      Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M * B) :=
    continuous_id.matrix_mul continuous_const
  exact hmul3.measurable.comp (hmul2.measurable.comp ((hmul1.measurable.comp
    (hBS.prodMk hpinv)).prodMk htr))

/-- The **expected sketching projection matrix**
$Z = \mathbb{E}[\tilde{Z}(B, S)] = \int \tilde{Z}(B, S(\omega))\,d\mu(\omega)$ over a sketching
distribution `(Ω, μ)`. -/
noncomputable def expectedSketchProj {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Ω → Matrix (Fin d) (Fin s) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∫ ω, sketchProj B (S ω) ∂μ

/-- Definitional expansion of `expectedSketchProj`. -/
theorem expectedSketchProj_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Ω → Matrix (Fin d) (Fin s) ℝ) :
    expectedSketchProj μ B S = ∫ ω, sketchProj B (S ω) ∂μ :=
  rfl

/-- Under a finite measure `μ`, `ω ↦ sketchProj B (S ω)` is Bochner integrable for any measurable
random sketching matrix `S` and symmetric `B`. -/
theorem integrable_sketchProj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    {S : Ω → Matrix (Fin d) (Fin s) ℝ} (hS : AEStronglyMeasurable S μ) :
    Integrable (fun ω ↦ sketchProj B (S ω)) μ := by
  refine Integrable.of_bound
    ((measurable_sketchProj B).comp_aemeasurable hS.aemeasurable).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ norm_sketchProj_le_one hB (S ω)

end SketchProj

/-! ### 2. Spectral Parameters $(\mu, \nu)$ and Nesterov Parameters $(\alpha, \beta, \gamma)$ -/

section Parameters

variable {d s : ℕ}

/-- The **lower spectral parameter** $\mu(Z) = \lambda_{\min}(Z)$ of a symmetric expected sketching
projection matrix `Z : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def paramMu (Z : Matrix (Fin d) (Fin d) ℝ) (hZ : Z.IsSymm) : ℝ :=
  hZ.minEigenvalue

/-- Definitional expansion of `paramMu`. -/
theorem paramMu_def (Z : Matrix (Fin d) (Fin d) ℝ) (hZ : Z.IsSymm) :
    paramMu Z hZ = hZ.minEigenvalue :=
  rfl

/-- Rayleigh lower bound for `paramMu`:
`paramMu Z hZ * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Z *ᵥ a)` for every `a : Fin d → ℝ`. -/
theorem paramMu_mul_dotProduct_le {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm)
    (a : Fin d → ℝ) :
    paramMu Z hZ * dotProduct a a ≤ dotProduct a (Z *ᵥ a) :=
  hZ.minEigenvalue_mul_dotProduct_le a

/-- On `[Nonempty (Fin d)]`, any uniform Rayleigh lower bound `c * (a ⬝ᵥ a) ≤ a ⬝ᵥ (Z *ᵥ a)`
satisfies `c ≤ paramMu Z hZ`. -/
theorem le_paramMu_of_forall_dotProduct_le [Nonempty (Fin d)] {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsSymm) {c : ℝ} (hc : ∀ a : Fin d → ℝ, c * dotProduct a a ≤ dotProduct a (Z *ᵥ a)) :
    c ≤ paramMu Z hZ :=
  hZ.le_minEigenvalue_of_forall_dotProduct_le hc

/-- If `γ_S • 1 ≤ Z` on `[Nonempty (Fin d)]`, then `γ_S ≤ paramMu Z hZ`. -/
theorem le_paramMu_of_smul_one_le [Nonempty (Fin d)] {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsSymm) {γ_S : ℝ} (hγ : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Z) :
    γ_S ≤ paramMu Z hZ := by
  refine le_paramMu_of_forall_dotProduct_le hZ fun a ↦ ?_
  have h := (Matrix.le_iff.mp hγ).dotProduct_mulVec_nonneg a
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h
  exact h

/-- If `Z ≤ 1` on `[Nonempty (Fin d)]`, then `paramMu Z hZ ≤ 1`. -/
theorem paramMu_le_one [Nonempty (Fin d)] {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm)
    (hZ1 : Z ≤ 1) :
    paramMu Z hZ ≤ 1 := by
  obtain ⟨v, hv1, heig⟩ := hZ.exists_unit_eigenvector_minEigenvalue
  have h := (Matrix.le_iff.mp hZ1).dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, one_mulVec, heig, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hv1, mul_one, sub_nonneg] at h
  exact h

/-- For a positive definite matrix `Z` on `[Nonempty (Fin d)]`, `0 < paramMu Z _`. -/
theorem paramMu_pos [Nonempty (Fin d)] {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.PosDef) :
    0 < paramMu Z hZ.isHermitian.isSymm :=
  hZ.isSymm_minEigenvalue_pos

/-- For a positive definite matrix `Z` on `[Nonempty (Fin d)]`,
`(paramMu Z hZ.isHermitian.isSymm)⁻¹ = ‖Z⁻¹‖`. -/
theorem inv_paramMu_eq_norm_inv [Nonempty (Fin d)] {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.PosDef) :
    (paramMu Z hZ.isHermitian.isSymm)⁻¹ = ‖Z⁻¹‖ := by
  rw [paramMu_def, ← hZ.maxEigenvalue_inv, hZ.inv.posSemidef.maxEigenvalue_eq_l2_opNorm]
  rfl

/-- The **second-moment matrix**
$A = \mathbb{E}[\tilde{Z} Z^{-1} \tilde{Z}]$ of the sketching projection with respect to
$Z = \mathbb{E}[\tilde{Z}]$. -/
noncomputable def expectedSketchSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Ω → Matrix (Fin d) (Fin s) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let Z := expectedSketchProj μ B S
  ∫ ω, sketchProj B (S ω) * Z⁻¹ * sketchProj B (S ω) ∂μ

/-- Definitional expansion of `expectedSketchSecondMoment`. -/
theorem expectedSketchSecondMoment_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Ω → Matrix (Fin d) (Fin s) ℝ) :
    expectedSketchSecondMoment μ B S =
      ∫ ω, sketchProj B (S ω) * (expectedSketchProj μ B S)⁻¹ * sketchProj B (S ω) ∂μ :=
  rfl

/-- The **upper spectral parameter**
$\nu(Z, A) = \|Z^{-1/2} A Z^{-1/2}\|$ associated with the expected projection matrix `Z` and
second-moment matrix `A` (such as $A = \mathbb{E}[\tilde{Z} Z^{-1} \tilde{Z}]$). -/
noncomputable def paramNu (Z A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖(CFC.sqrt Z)⁻¹ * A * (CFC.sqrt Z)⁻¹‖

/-- Definitional expansion of `paramNu`. -/
theorem paramNu_def (Z A : Matrix (Fin d) (Fin d) ℝ) :
    paramNu Z A = ‖(CFC.sqrt Z)⁻¹ * A * (CFC.sqrt Z)⁻¹‖ :=
  rfl

/-- `paramNu Z A` is always nonnegative. -/
theorem paramNu_nonneg (Z A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ paramNu Z A :=
  norm_nonneg _

/-- When `A` is positive semidefinite, `paramNu Z A` equals the largest eigenvalue
$\lambda_{\max}(Z^{-1/2} A Z^{-1/2})$. -/
theorem paramNu_eq_maxEigenvalue (Z : Matrix (Fin d) (Fin d) ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    paramNu Z A = (hA.inv_sqrt_conj Z).isHermitian.isSymm.maxEigenvalue :=
  (hA.inv_sqrt_conj Z).maxEigenvalue_eq_l2_opNorm.symm

private lemma sqrt_symm_real (Z : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt Z)ᵀ = CFC.sqrt Z := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Z)).isHermitian.eq

private lemma inv_sqrt_symm_real (Z : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt Z)⁻¹ᵀ = (CFC.sqrt Z)⁻¹ := by
  rw [transpose_nonsing_inv, sqrt_symm_real]

private lemma dotProduct_mulVec_of_transpose_eq {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = M) (x y : Fin d → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (M *ᵥ y) := by
  rw [← hM, ← vecMul_transpose, ← dotProduct_mulVec, transpose_transpose, hM]

/-- **Rayleigh upper bound for `paramNu`**: for positive definite `Z`, positive semidefinite `A`,
and any vector `a : Fin d → ℝ`, `a ⬝ᵥ (A *ᵥ a) ≤ paramNu Z A * (a ⬝ᵥ (Z *ᵥ a))`. -/
theorem dotProduct_mulVec_le_paramNu_mul {Z A : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.PosDef) (hA : A.PosSemidef) (a : Fin d → ℝ) :
    dotProduct a (A *ᵥ a) ≤ paramNu Z A * dotProduct a (Z *ᵥ a) := by
  set S := CFC.sqrt Z
  have hS_unit : IsUnit S.det :=
    (isUnit_iff_isUnit_det _).mp (hZ.isStrictlyPositive.isUnit_cfcSqrt Z)
  have hSS : S * S = Z := CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg
  set b := S *ᵥ a
  have ha_eq : S⁻¹ *ᵥ b = a := by
    dsimp [b]
    rw [mulVec_mulVec, nonsing_inv_mul S hS_unit, one_mulVec]
  have hquad_A : dotProduct a (A *ᵥ a) = dotProduct b ((S⁻¹ * A * S⁻¹) *ᵥ b) := by
    rw [← ha_eq, dotProduct_mulVec_of_transpose_eq (inv_sqrt_symm_real Z), mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc]
  have hquad_Z : dotProduct b b = dotProduct a (Z *ᵥ a) := by
    dsimp [b]
    rw [dotProduct_mulVec_of_transpose_eq (sqrt_symm_real Z), mulVec_mulVec, hSS]
  rw [hquad_A, ← hquad_Z, paramNu_eq_maxEigenvalue Z hA]
  exact (hA.inv_sqrt_conj Z).isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul b

/-- **Rayleigh supremum characterization of `paramNu`**: on `[Nonempty (Fin d)]`, for positive
definite `Z` and positive semidefinite `A`, if `a ⬝ᵥ (A *ᵥ a) ≤ c * (a ⬝ᵥ (Z *ᵥ a))` for all `a`,
then `paramNu Z A ≤ c`. -/
theorem paramNu_le_of_forall_dotProduct_le [Nonempty (Fin d)] {Z A : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.PosDef) (hA : A.PosSemidef) {c : ℝ}
    (hc : ∀ a : Fin d → ℝ, dotProduct a (A *ᵥ a) ≤ c * dotProduct a (Z *ᵥ a)) :
    paramNu Z A ≤ c := by
  rw [paramNu_eq_maxEigenvalue Z hA]
  refine (hA.inv_sqrt_conj Z).isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun b ↦ ?_
  set S := CFC.sqrt Z
  have hS_unit : IsUnit S.det :=
    (isUnit_iff_isUnit_det _).mp (hZ.isStrictlyPositive.isUnit_cfcSqrt Z)
  have hSS : S * S = Z := CFC.sqrt_mul_sqrt_self Z hZ.posSemidef.nonneg
  set a := S⁻¹ *ᵥ b
  have hb_eq : S *ᵥ a = b := by
    dsimp [a]
    rw [mulVec_mulVec, mul_nonsing_inv S hS_unit, one_mulVec]
  have hquad_A : dotProduct b ((S⁻¹ * A * S⁻¹) *ᵥ b) = dotProduct a (A *ᵥ a) := by
    dsimp [a]
    rw [dotProduct_mulVec_of_transpose_eq (inv_sqrt_symm_real Z), mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc]
  have hquad_Z : dotProduct a (Z *ᵥ a) = dotProduct b b := by
    rw [← hSS, ← mulVec_mulVec, ← dotProduct_mulVec_of_transpose_eq (sqrt_symm_real Z), hb_eq]
  rw [hquad_A, ← hquad_Z]
  exact hc a

/-- If `Z ≤ A` with `Z` positive definite and `A` positive semidefinite on `[Nonempty (Fin d)]`,
then `1 ≤ paramNu Z A`. -/
theorem one_le_paramNu_of_le [Nonempty (Fin d)] {Z A : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.PosDef) (hA : A.PosSemidef) (hZA : Z ≤ A) :
    1 ≤ paramNu Z A := by
  obtain ⟨v, hv1, _⟩ := hZ.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hZpos : 0 < dotProduct v (Z *ᵥ v) := by
    simpa only [star_trivial] using hZ.dotProduct_mulVec_pos hv_ne
  have hle1 : dotProduct v (Z *ᵥ v) ≤ dotProduct v (A *ᵥ v) := by
    have h := (Matrix.le_iff.mp hZA).dotProduct_mulVec_nonneg v
    rwa [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at h
  have hle2 := dotProduct_mulVec_le_paramNu_mul hZ hA v
  exact (le_mul_iff_one_le_left hZpos).mp (hle1.trans hle2)

/-- If `A ≤ c • Z` with `Z` positive definite and `A` positive semidefinite on `[Nonempty (Fin d)]`,
then `paramNu Z A ≤ c`. -/
theorem paramNu_le_of_le_smul [Nonempty (Fin d)] {Z A : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.PosDef) (hA : A.PosSemidef) {c : ℝ} (hAZ : A ≤ c • Z) :
    paramNu Z A ≤ c := by
  refine paramNu_le_of_forall_dotProduct_le hZ hA fun a ↦ ?_
  have h := (Matrix.le_iff.mp hAZ).dotProduct_mulVec_nonneg a
  rwa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg] at h

/-- **Spectral parameter sandwich (`\eqref{prop_mu_nu}`)** for positive definite `Z` and positive
semidefinite `A` satisfying `Z ≤ A ≤ (paramMu Z _)⁻¹ • Z`:
`1 ≤ paramNu Z A ≤ (paramMu Z _)⁻¹ = ‖Z⁻¹‖`. -/
theorem one_le_paramNu_and_le_inv_paramMu [Nonempty (Fin d)] {Z A : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.PosDef) (hA : A.PosSemidef) (hZA : Z ≤ A)
    (hAZ : A ≤ (paramMu Z hZ.isHermitian.isSymm)⁻¹ • Z) :
    1 ≤ paramNu Z A ∧
      paramNu Z A ≤ (paramMu Z hZ.isHermitian.isSymm)⁻¹ ∧
      (paramMu Z hZ.isHermitian.isSymm)⁻¹ = ‖Z⁻¹‖ :=
  ⟨one_le_paramNu_of_le hZ hA hZA, paramNu_le_of_le_smul hZ hA hAZ, inv_paramMu_eq_norm_inv hZ⟩

/-- Pointwise Loewner upper bound for an orthogonal projector `P` (`Pᵀ = P`, `P * P = P`):
if `Z` is positive definite on `[Nonempty (Fin d)]`, then
`P * Z⁻¹ * P ≤ (paramMu Z hZ.isHermitian.isSymm)⁻¹ • P`. -/
theorem proj_mul_inv_mul_proj_le_inv_paramMu_smul [Nonempty (Fin d)]
    {Z P : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.PosDef) (hPsymm : P.IsSymm) (hPidem : P * P = P) :
    P * Z⁻¹ * P ≤ (paramMu Z hZ.isHermitian.isSymm)⁻¹ • P := by
  rw [Matrix.le_iff]
  have hinv_le : Z⁻¹ ≤ (paramMu Z hZ.isHermitian.isSymm)⁻¹ • 1 := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).sub hZ.inv.isHermitian.isSymm)) fun c ↦ ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg, paramMu_def, ← hZ.maxEigenvalue_inv]
    exact hZ.inv.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul c
  have hdiff :
      (paramMu Z hZ.isHermitian.isSymm)⁻¹ • P - P * Z⁻¹ * P =
        P * ((paramMu Z hZ.isHermitian.isSymm)⁻¹ • 1 - Z⁻¹) * Pᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, hPsymm.eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPidem]
  rw [hdiff]
  exact (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same P

/-- Pointwise Kiefer/Cauchy–Schwarz Loewner identity for a symmetric matrix `P` and invertible
symmetric `Z`: `(P - Z) * Z⁻¹ * (P - Z) = P * Z⁻¹ * P - P - P + Z`. -/
theorem sub_mul_inv_mul_sub_eq {Z P : Matrix (Fin d) (Fin d) ℝ} (hZ : IsUnit Z) :
    (P - Z) * Z⁻¹ * (P - Z) = P * Z⁻¹ * P - P - P + Z := by
  have hdet : IsUnit Z.det := (isUnit_iff_isUnit_det Z).mp hZ
  calc (P - Z) * Z⁻¹ * (P - Z)
      = (P * Z⁻¹ - Z * Z⁻¹) * (P - Z) := by rw [Matrix.sub_mul]
    _ = (P * Z⁻¹ - 1) * (P - Z) := by rw [mul_nonsing_inv Z hdet]
    _ = (P * Z⁻¹ * P - 1 * P) - (P * Z⁻¹ * Z - 1 * Z) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    _ = P * Z⁻¹ * P - P - P + Z := by
        rw [Matrix.mul_assoc P Z⁻¹ Z, nonsing_inv_mul Z hdet, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul]
        abel

/-- The **Nesterov momentum parameter $\gamma$**:
$\gamma(\mu, \nu) = 1 / \sqrt{\mu \nu}$. -/
noncomputable def paramGamma (μ ν : ℝ) : ℝ :=
  1 / Real.sqrt (μ * ν)

/-- Definitional expansion of `paramGamma`. -/
theorem paramGamma_def (μ ν : ℝ) : paramGamma μ ν = 1 / Real.sqrt (μ * ν) :=
  rfl

/-- The **Nesterov stepsize parameter $\alpha$**:
$\alpha(\mu, \nu) = 1 / (1 + \gamma(\mu, \nu) \nu)$. -/
noncomputable def paramAlpha (μ ν : ℝ) : ℝ :=
  1 / (1 + paramGamma μ ν * ν)

/-- Definitional expansion of `paramAlpha`. -/
theorem paramAlpha_def (μ ν : ℝ) : paramAlpha μ ν = 1 / (1 + paramGamma μ ν * ν) :=
  rfl

/-- The **Nesterov momentum parameter $\beta$**:
$\beta(\mu, \nu) = 1 - \sqrt{\mu / \nu}$. -/
noncomputable def paramBeta (μ ν : ℝ) : ℝ :=
  1 - Real.sqrt (μ / ν)

/-- Definitional expansion of `paramBeta`. -/
theorem paramBeta_def (μ ν : ℝ) : paramBeta μ ν = 1 - Real.sqrt (μ / ν) :=
  rfl

/-- For `0 < μ` and `0 < ν`, `paramGamma μ ν * ν = Real.sqrt (ν / μ)`. -/
theorem paramGamma_mul_right {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    paramGamma μ ν * ν = Real.sqrt (ν / μ) := by
  rw [paramGamma_def, Real.sqrt_mul hμ.le, Real.sqrt_div hν.le, one_div_mul_eq_div,
    div_mul_eq_div_div_swap, Real.div_sqrt]

/-- For `0 ≤ μ`, `paramGamma μ ν * μ = Real.sqrt (μ / ν)`. -/
theorem paramGamma_mul_left {μ ν : ℝ} (hμ : 0 ≤ μ) :
    paramGamma μ ν * μ = Real.sqrt (μ / ν) := by
  rw [paramGamma_def, Real.sqrt_mul hμ, Real.sqrt_div hμ, one_div_mul_eq_div,
    div_mul_eq_div_div, Real.div_sqrt]

/-- For `0 ≤ μ`, `1 - paramGamma μ ν * μ = paramBeta μ ν`. -/
theorem one_sub_paramGamma_mul {μ ν : ℝ} (hμ : 0 ≤ μ) :
    1 - paramGamma μ ν * μ = paramBeta μ ν := by
  rw [paramBeta_def, paramGamma_mul_left hμ]

/-- For `0 < μ` and `0 < ν`, `paramAlpha μ ν = 1 / (1 + Real.sqrt (ν / μ))`. -/
theorem paramAlpha_eq_one_div_one_add_sqrt {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    paramAlpha μ ν = 1 / (1 + Real.sqrt (ν / μ)) := by
  rw [paramAlpha_def, paramGamma_mul_right hμ hν]

/-- For `0 < μ` and `0 < ν`,
`paramAlpha μ ν = Real.sqrt (μ * ν) / (Real.sqrt (μ * ν) + ν)`. -/
theorem paramAlpha_eq_sqrt_mul_div {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    paramAlpha μ ν = Real.sqrt (μ * ν) / (Real.sqrt (μ * ν) + ν) := by
  have hs : 0 < Real.sqrt (μ * ν) := Real.sqrt_pos.mpr (mul_pos hμ hν)
  rw [paramAlpha_def, paramGamma_def]
  field_simp [hs.ne']

/-- For `0 < μ` and `0 < ν`,
`paramAlpha μ ν = Real.sqrt μ / (Real.sqrt μ + Real.sqrt ν)`. -/
theorem paramAlpha_eq_sqrt_div {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    paramAlpha μ ν = Real.sqrt μ / (Real.sqrt μ + Real.sqrt ν) := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [paramAlpha_eq_one_div_one_add_sqrt hμ hν, Real.sqrt_div hν.le]
  field_simp [hsμ.ne', (add_pos hsμ hsν).ne']

/-- For `0 < μ` and `0 < ν`,
`1 - paramAlpha μ ν = Real.sqrt ν / (Real.sqrt μ + Real.sqrt ν)`. -/
theorem one_sub_paramAlpha_eq_sqrt_div {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    1 - paramAlpha μ ν = Real.sqrt ν / (Real.sqrt μ + Real.sqrt ν) := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [paramAlpha_eq_sqrt_div hμ hν]
  field_simp [(add_pos hsμ hsν).ne']
  ring

/-- Algebraic identity `1 - paramAlpha μ ν = paramAlpha μ ν * paramGamma μ ν * ν` for `0 < μ` and
`0 < ν`. -/
theorem one_sub_paramAlpha {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    1 - paramAlpha μ ν = paramAlpha μ ν * paramGamma μ ν * ν := by
  have hpos : 0 < 1 + paramGamma μ ν * ν := by
    rw [paramGamma_mul_right hμ hν]
    positivity
  rw [paramAlpha_def]
  field_simp [hpos.ne']
  ring

/-- Algebraic identity `(1 - paramAlpha μ ν) * (1 - paramBeta μ ν) = paramAlpha μ ν` for `0 < μ`
and `0 < ν`. -/
theorem one_sub_paramAlpha_mul_one_sub_paramBeta {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    (1 - paramAlpha μ ν) * (1 - paramBeta μ ν) = paramAlpha μ ν := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [one_sub_paramAlpha_eq_sqrt_div hμ hν, paramAlpha_eq_sqrt_div hμ hν, paramBeta_def,
    Real.sqrt_div hμ.le]
  field_simp [hsν.ne', (add_pos hsμ hsν).ne']
  ring

/-- Algebraic identity
`(1 - paramAlpha μ ν) * (1 - paramGamma μ ν * μ) =
  (Real.sqrt ν - Real.sqrt μ) / (Real.sqrt μ + Real.sqrt ν)` for `0 < μ` and `0 < ν`. -/
theorem one_sub_paramAlpha_mul_one_sub_paramGamma_mul {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    (1 - paramAlpha μ ν) * (1 - paramGamma μ ν * μ) =
      (Real.sqrt ν - Real.sqrt μ) / (Real.sqrt μ + Real.sqrt ν) := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [one_sub_paramGamma_mul hμ.le, one_sub_paramAlpha_eq_sqrt_div hμ hν, paramBeta_def,
    Real.sqrt_div hμ.le]
  field_simp [hsν.ne', (add_pos hsμ hsν).ne']

/-- Algebraic identity
`(1 - paramAlpha μ ν) * paramBeta μ ν =
  (Real.sqrt ν - Real.sqrt μ) / (Real.sqrt ν + Real.sqrt μ)` for `0 < μ` and `0 < ν`. -/
theorem one_sub_paramAlpha_mul_paramBeta {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    (1 - paramAlpha μ ν) * paramBeta μ ν =
      (Real.sqrt ν - Real.sqrt μ) / (Real.sqrt ν + Real.sqrt μ) := by
  rw [← one_sub_paramGamma_mul hμ.le, one_sub_paramAlpha_mul_one_sub_paramGamma_mul hμ hν,
    add_comm (Real.sqrt μ) (Real.sqrt ν)]

/-- Algebraic identity
`paramAlpha μ ν * paramGamma μ ν = 1 / (Real.sqrt ν * (Real.sqrt μ + Real.sqrt ν))`
for `0 < μ` and `0 < ν`. -/
theorem paramAlpha_mul_paramGamma {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    paramAlpha μ ν * paramGamma μ ν = 1 / (Real.sqrt ν * (Real.sqrt μ + Real.sqrt ν)) := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [paramAlpha_eq_sqrt_div hμ hν, paramGamma_def, Real.sqrt_mul hμ.le]
  field_simp [hsμ.ne', hsν.ne', (add_pos hsμ hsν).ne']

/-- Range bounds for `paramAlpha` (`main.tex:249`): for `0 < μ` and `0 < ν`,
`0 < paramAlpha μ ν ∧ paramAlpha μ ν < 1`. -/
theorem paramAlpha_bounds {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    0 < paramAlpha μ ν ∧ paramAlpha μ ν < 1 := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  rw [paramAlpha_eq_sqrt_div hμ hν]
  exact ⟨div_pos hsμ (add_pos hsμ hsν), (div_lt_one (add_pos hsμ hsν)).mpr (by linarith)⟩

/-- Range bounds for `paramBeta` (`main.tex:249`): for `0 < μ ≤ ν`,
`0 ≤ paramBeta μ ν ∧ paramBeta μ ν < 1`. -/
theorem paramBeta_bounds {μ ν : ℝ} (hμ : 0 < μ) (hμν : μ ≤ ν) :
    0 ≤ paramBeta μ ν ∧ paramBeta μ ν < 1 := by
  have hν : 0 < ν := hμ.trans_le hμν
  have hdiv_pos : 0 < Real.sqrt (μ / ν) := Real.sqrt_pos.mpr (div_pos hμ hν)
  have hdiv_le : Real.sqrt (μ / ν) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hν).mpr hμν)
  rw [paramBeta_def]
  exact ⟨by linarith, by linarith⟩

/-- Range bounds for `paramGamma` (`\eqref{prop_gamma_t}`, `appendix.tex:243–248`):
for `0 < γ_S ≤ μ ≤ 1 ≤ ν` and `μ * ν ≤ 1`,
`1 ≤ paramGamma μ ν`, `paramGamma μ ν ≤ 1 / Real.sqrt μ`, and
`1 / Real.sqrt μ ≤ 1 / Real.sqrt γ_S`. -/
theorem paramGamma_bounds {γ_S μ ν : ℝ} (hγS : 0 < γ_S) (hγμ : γ_S ≤ μ)
    (hν1 : 1 ≤ ν) (hμν1 : μ * ν ≤ 1) :
    1 ≤ paramGamma μ ν ∧
      paramGamma μ ν ≤ 1 / Real.sqrt μ ∧
      1 / Real.sqrt μ ≤ 1 / Real.sqrt γ_S := by
  have hμ : 0 < μ := hγS.trans_le hγμ
  have hν : 0 < ν := zero_lt_one.trans_le hν1
  have hsμν : 0 < Real.sqrt (μ * ν) := Real.sqrt_pos.mpr (mul_pos hμ hν)
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsγS : 0 < Real.sqrt γ_S := Real.sqrt_pos.mpr hγS
  refine ⟨?_, ?_, ?_⟩
  · rw [paramGamma_def, one_le_div hsμν, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hμν1
  · rw [paramGamma_def]
    refine one_div_le_one_div_of_le hsμ ?_
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hμ.le hν1)
  · exact one_div_le_one_div_of_le hsγS (Real.sqrt_le_sqrt hγμ)

/-- Uniform contraction rate comparison (`\eqref{eq:spectral_radius_bound}`, `appendix.tex:248`):
for `0 < γ_S ≤ μ`, `1 ≤ ν ≤ 1 / μ`,
`1 - Real.sqrt (μ / ν) ≤ 1 - μ` and `1 - μ ≤ 1 - γ_S`. -/
theorem paramBeta_le_one_sub_mu_le_one_sub {γ_S μ ν : ℝ} (hγS : 0 < γ_S) (hγμ : γ_S ≤ μ)
    (hν1 : 1 ≤ ν) (hμν : ν ≤ 1 / μ) :
    paramBeta μ ν ≤ 1 - μ ∧ 1 - μ ≤ 1 - γ_S := by
  have hμ : 0 < μ := hγS.trans_le hγμ
  have hν : 0 < ν := zero_lt_one.trans_le hν1
  refine ⟨?_, by linarith⟩
  rw [paramBeta_def]
  have h1 : μ ^ 2 ≤ μ / ν := by
    have hμν' : μ * ν ≤ 1 := by
      have h := (le_div_iff₀ hμ).mp hμν
      rwa [mul_comm] at h
    have hinv : μ ≤ 1 / ν := (le_div_iff₀ hν).mpr hμν'
    calc μ ^ 2 = μ * μ := sq μ
      _ ≤ μ * (1 / ν) := mul_le_mul_of_nonneg_left hinv hμ.le
      _ = μ / ν := mul_one_div μ ν
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq hμ.le] at h2
  linarith

end Parameters

/-! ### 3. Algorithm 1: Nesterov's Accelerated Sketching Solver (`NASketch`) -/

section Algorithm1

variable {d s : ℕ}

/-- The Nesterov midpoint $\by_j = (1 - \alpha) \bz_j + \alpha \bv_j$ of Algorithm 1. -/
def naSketchMidpoint (α : ℝ) (z v : Fin d → ℝ) : Fin d → ℝ :=
  (1 - α) • z + α • v

/-- Definitional expansion of `naSketchMidpoint`. -/
theorem naSketchMidpoint_def (α : ℝ) (z v : Fin d → ℝ) :
    naSketchMidpoint α z v = (1 - α) • z + α • v :=
  rfl

/-- At `z = v`, `naSketchMidpoint α z z = z`. -/
@[simp, grind =]
theorem naSketchMidpoint_self (α : ℝ) (z : Fin d → ℝ) :
    naSketchMidpoint α z z = z := by
  ext i
  simp [naSketchMidpoint_def]
  ring

/-- The sketching direction
$\boldsymbol{\omega}_j = B S_j (S_j^\top B^2 S_j)^\dagger S_j^\top (B \by_j + g)$ of Algorithm 1. -/
noncomputable def naSketchDir (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin s) ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  (B * S * (Sᵀ * B ^ 2 * S).pinv * Sᵀ) *ᵥ (B *ᵥ y + g)

/-- Definitional expansion of `naSketchDir`. -/
theorem naSketchDir_def (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin s) ℝ) (y : Fin d → ℝ) :
    naSketchDir B g S y = (B * S * (Sᵀ * B ^ 2 * S).pinv * Sᵀ) *ᵥ (B *ᵥ y + g) :=
  rfl

/-- Single inner-loop step `naSketchStep` of Algorithm 1 (`NASketch`), mapping `(z_j, v_j)` to
`(z_{j+1}, v_{j+1})` with $y_j = (1 - \alpha) z_j + \alpha v_j$,
$z_{j+1} = y_j - \omega_j$, and $v_{j+1} = \beta v_j + (1 - \beta) y_j - \gamma \omega_j$. -/
noncomputable def naSketchStep (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : Matrix (Fin d) (Fin s) ℝ)
    (zv : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  let y := naSketchMidpoint α zv.1 zv.2
  let ω := naSketchDir B g S y
  (y - ω, β • zv.2 + (1 - β) • y - γ • ω)

/-- Definitional expansion of `naSketchStep`. -/
theorem naSketchStep_def (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : Matrix (Fin d) (Fin s) ℝ)
    (zv : (Fin d → ℝ) × (Fin d → ℝ)) :
    naSketchStep B g α β γ S zv =
      (naSketchMidpoint α zv.1 zv.2 - naSketchDir B g S (naSketchMidpoint α zv.1 zv.2),
        β • zv.2 + (1 - β) • naSketchMidpoint α zv.1 zv.2 -
          γ • naSketchDir B g S (naSketchMidpoint α zv.1 zv.2)) :=
  rfl

/-- Multi-step state sequence `(z_j, v_j)` of Algorithm 1 starting from `zv₀ = (z_0, v_0)`. -/
noncomputable def naSketchState (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : ℕ → Matrix (Fin d) (Fin s) ℝ)
    (zv₀ : (Fin d → ℝ) × (Fin d → ℝ)) : ℕ → (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => zv₀
  | j + 1 => naSketchStep B g α β γ (S j) (naSketchState B g α β γ S zv₀ j)

/-- Zero-step base case of `naSketchState`. -/
@[simp, grind =]
theorem naSketchState_zero (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : ℕ → Matrix (Fin d) (Fin s) ℝ)
    (zv₀ : (Fin d → ℝ) × (Fin d → ℝ)) :
    naSketchState B g α β γ S zv₀ 0 = zv₀ :=
  rfl

/-- Successor recurrence of `naSketchState`. -/
@[simp, grind =]
theorem naSketchState_succ (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : ℕ → Matrix (Fin d) (Fin s) ℝ)
    (zv₀ : (Fin d → ℝ) × (Fin d → ℝ)) (j : ℕ) :
    naSketchState B g α β γ S zv₀ (j + 1) =
      naSketchStep B g α β γ (S j) (naSketchState B g α β γ S zv₀ j) :=
  rfl

/-- The output $\bz_\tau = \texttt{NASketch}(B, -g; \alpha, \beta, \gamma, \tau)$ of Algorithm 1
after `τ` inner sketching steps initialized at `z_0 = v_0 = 0`. -/
noncomputable def naSketch (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (τ : ℕ) : Fin d → ℝ :=
  (naSketchState B g α β γ S (0, 0) τ).1

/-- Definitional expansion of `naSketch`. -/
theorem naSketch_def (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (τ : ℕ) :
    naSketch B g α β γ S τ = (naSketchState B g α β γ S (0, 0) τ).1 :=
  rfl

/-- At `τ = 0`, `naSketch B g α β γ S 0 = 0`. -/
@[simp, grind =]
theorem naSketch_zero (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α β γ : ℝ) (S : ℕ → Matrix (Fin d) (Fin s) ℝ) :
    naSketch B g α β γ S 0 = 0 :=
  rfl

/-- Midpoint residual decomposition:
`naSketchMidpoint α z v - dx = (1 - α) • (z - dx) + α • (v - dx)`. -/
theorem naSketchMidpoint_sub (α : ℝ) (z v dx : Fin d → ℝ) :
    naSketchMidpoint α z v - dx = (1 - α) • (z - dx) + α • (v - dx) := by
  ext i
  simp [naSketchMidpoint_def]
  ring

/-- When `B *ᵥ dx = -g`, the sketching direction `naSketchDir B g S y` equals
`sketchProj B S *ᵥ (y - dx)`. -/
theorem naSketchDir_eq_sketchProj_mulVec {B : Matrix (Fin d) (Fin d) ℝ} {g dx : Fin d → ℝ}
    (hdx : B *ᵥ dx = -g) (S : Matrix (Fin d) (Fin s) ℝ) (y : Fin d → ℝ) :
    naSketchDir B g S y = sketchProj B S *ᵥ (y - dx) := by
  have hBy : B *ᵥ y + g = B *ᵥ (y - dx) := by
    rw [mulVec_sub, hdx, sub_neg_eq_add]
  rw [naSketchDir_def, hBy, mulVec_mulVec, sketchProj_def]

/-- First-component residual recurrence (`appendix.tex:15–18`): when `B *ᵥ dx = -g`,
`z' - dx = (1 - sketchProj B S) *ᵥ (naSketchMidpoint α z v - dx)`. -/
theorem naSketchStep_fst_sub {B : Matrix (Fin d) (Fin d) ℝ} {g dx : Fin d → ℝ}
    (hdx : B *ᵥ dx = -g) (α β γ : ℝ) (S : Matrix (Fin d) (Fin s) ℝ)
    (zv : (Fin d → ℝ) × (Fin d → ℝ)) :
    (naSketchStep B g α β γ S zv).1 - dx =
      (1 - sketchProj B S) *ᵥ (naSketchMidpoint α zv.1 zv.2 - dx) := by
  rw [naSketchStep_def, naSketchDir_eq_sketchProj_mulVec hdx, sub_mulVec, one_mulVec,
    sub_right_comm]

/-- Second-component residual recurrence (`appendix.tex:21–24`): when `B *ᵥ dx = -g`,
`v' - dx = β • (v - dx) + ((1 - β) • 1 - γ • sketchProj B S) *ᵥ (y - dx)`. -/
theorem naSketchStep_snd_sub {B : Matrix (Fin d) (Fin d) ℝ} {g dx : Fin d → ℝ}
    (hdx : B *ᵥ dx = -g) (α β γ : ℝ) (S : Matrix (Fin d) (Fin s) ℝ)
    (zv : (Fin d → ℝ) × (Fin d → ℝ)) :
    (naSketchStep B g α β γ S zv).2 - dx =
      β • (zv.2 - dx) +
        ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - γ • sketchProj B S) *ᵥ
          (naSketchMidpoint α zv.1 zv.2 - dx) := by
  rw [naSketchStep_def, naSketchDir_eq_sketchProj_mulVec hdx, sub_mulVec, smul_mulVec,
    smul_mulVec, one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Unaccelerated sketching reduction (`\eqref{equ:unaccelerate}`, `main.tex:216, 233`)**:
when `β = 0` and `γ = 1` (in particular `(α, β, γ) = (1/2, 0, 1)`), starting from `z_0 = v_0`,
`z_j = v_j` for all `j` and `z_{j+1} = z_j - naSketchDir B g (S j) z_j`. -/
theorem naSketchState_unaccelerated (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ)
    (α : ℝ) (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (z₀ : Fin d → ℝ) (j : ℕ) :
    (naSketchState B g α 0 1 S (z₀, z₀) j).1 = (naSketchState B g α 0 1 S (z₀, z₀) j).2 ∧
      (naSketchState B g α 0 1 S (z₀, z₀) (j + 1)).1 =
        (naSketchState B g α 0 1 S (z₀, z₀) j).1 -
          naSketchDir B g (S j) (naSketchState B g α 0 1 S (z₀, z₀) j).1 := by
  have heq : ∀ k,
      (naSketchState B g α 0 1 S (z₀, z₀) k).1 = (naSketchState B g α 0 1 S (z₀, z₀) k).2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [naSketchState_succ, naSketchStep_def, ← ih, naSketchMidpoint_self, zero_smul,
        sub_zero, one_smul, zero_add]
  refine ⟨heq j, ?_⟩
  simp only [naSketchState_succ, naSketchStep_def, ← heq j, naSketchMidpoint_self]

end Algorithm1

/-! ### 4. Block Transition Matrices $\tilde{C}_{t,j}, \tilde{C}_t$, Marginal Operators
$\tilde{K}_t, K_t$, and Lemma 3.5 -/

section BlockTransition

variable {d s : ℕ}

/-- The **$2 \times 2$ block transition matrix** $\tilde{C}_{t,j}$ (`\eqref{equ:Cttilde}`,
`main.tex:320` and `appendix.tex:31–34`):
top blocks `(1 - α) • (1 - Z_tilde)` and `α • (1 - Z_tilde)`, bottom blocks
`(1 - α) • ((1 - β) • 1 - γ • Z_tilde)` and `(β + α * (1 - β)) • 1 - (α * γ) • Z_tilde`. -/
def sketchBlockStep (α β γ : ℝ) (Z_tilde : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    ((1 - α) • (1 - Z_tilde))
    (α • (1 - Z_tilde))
    ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - γ • Z_tilde))
    ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * γ) • Z_tilde)

/-- Definitional expansion of `sketchBlockStep`. -/
theorem sketchBlockStep_def (α β γ : ℝ) (Z_tilde : Matrix (Fin d) (Fin d) ℝ) :
    sketchBlockStep α β γ Z_tilde =
      Matrix.fromBlocks
        ((1 - α) • (1 - Z_tilde))
        (α • (1 - Z_tilde))
        ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - γ • Z_tilde))
        ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * γ) • Z_tilde) :=
  rfl

/-- The ordered product $\tilde{C}_t = \prod_{j=0}^{\tau-1} \tilde{C}_{t,j} =
\tilde{C}_{t,\tau-1} \cdots \tilde{C}_{t,0}$ over `τ` inner sketching steps. -/
def sketchBlockProd (α β γ : ℝ) (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ
  | 0 => 1
  | τ + 1 => sketchBlockStep α β γ (Z_seq τ) * sketchBlockProd α β γ Z_seq τ

/-- Zero-step base case of `sketchBlockProd`. -/
@[simp, grind =]
theorem sketchBlockProd_zero (α β γ : ℝ) (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    sketchBlockProd α β γ Z_seq 0 = 1 :=
  rfl

/-- Successor recurrence of `sketchBlockProd`. -/
@[simp, grind =]
theorem sketchBlockProd_succ (α β γ : ℝ) (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    sketchBlockProd α β γ Z_seq (τ + 1) =
      sketchBlockStep α β γ (Z_seq τ) * sketchBlockProd α β γ Z_seq τ :=
  rfl

/-- For a constant sequence `fun _ ↦ Z`, `sketchBlockProd` reduces to the matrix power
`(sketchBlockStep α β γ Z) ^ τ`. -/
theorem sketchBlockProd_const (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    sketchBlockProd α β γ (fun _ ↦ Z) τ = (sketchBlockStep α β γ Z) ^ τ := by
  induction τ with
  | zero => simp
  | succ τ ih => rw [sketchBlockProd_succ, ih, pow_succ']

/-- The **marginal state transition operator**
$\tilde{K}_t = [\tilde{C}_t]_{1,1} + [\tilde{C}_t]_{1,2} \in \mathbb{R}^{d \times d}$
(`\eqref{def:tilde_K_t}`, `main.tex:335`). -/
def sketchMarginalOp (α β γ : ℝ) (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (sketchBlockProd α β γ Z_seq τ).toBlocks₁₁ + (sketchBlockProd α β γ Z_seq τ).toBlocks₁₂

/-- Definitional expansion of `sketchMarginalOp`. -/
theorem sketchMarginalOp_def (α β γ : ℝ) (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    sketchMarginalOp α β γ Z_seq τ =
      (sketchBlockProd α β γ Z_seq τ).toBlocks₁₁ +
        (sketchBlockProd α β γ Z_seq τ).toBlocks₁₂ :=
  rfl

/-- At `τ = 0`, `sketchMarginalOp α β γ Z_seq 0 = 1`. -/
@[simp, grind =]
theorem sketchMarginalOp_zero (α β γ : ℝ) (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    sketchMarginalOp α β γ Z_seq 0 = 1 := by
  ext i j
  simp [sketchMarginalOp_def, toBlocks₁₁, toBlocks₁₂, Matrix.one_apply]

/-- The **expected single-step block matrix**
$M_t = \mathbb{E}[\tilde{C}_{t,j} \mid \mathcal{F}_{t-1}]$
(`\eqref{equ:def_M_t}`, `appendix.tex:324`). -/
def expectedBlockStep (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  sketchBlockStep α β γ Z

/-- Definitional expansion of `expectedBlockStep`. -/
theorem expectedBlockStep_def (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    expectedBlockStep α β γ Z = sketchBlockStep α β γ Z :=
  rfl

/-- The **expected marginal operator**
$K_t = \mathbb{E}[\tilde{K}_t \mid \mathcal{F}_{t-1}] = [M_t^\tau]_{1,1} + [M_t^\tau]_{1,2}$
under conditional independence of the `τ` inner sketches
(`main.tex:337`, `appendix.tex:322, 358`). -/
def expectedMarginalOp (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((sketchBlockStep α β γ Z) ^ τ).toBlocks₁₁ + ((sketchBlockStep α β γ Z) ^ τ).toBlocks₁₂

/-- Definitional expansion of `expectedMarginalOp`. -/
theorem expectedMarginalOp_def (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    expectedMarginalOp α β γ Z τ =
      ((sketchBlockStep α β γ Z) ^ τ).toBlocks₁₁ +
        ((sketchBlockStep α β γ Z) ^ τ).toBlocks₁₂ :=
  rfl

/-- `expectedMarginalOp α β γ Z τ` coincides with `sketchMarginalOp α β γ (fun _ ↦ Z) τ`. -/
theorem expectedMarginalOp_eq_sketchMarginalOp_const (α β γ : ℝ)
    (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    expectedMarginalOp α β γ Z τ = sketchMarginalOp α β γ (fun _ ↦ Z) τ := by
  rw [sketchMarginalOp_def, sketchBlockProd_const, expectedMarginalOp_def]

/-- At `τ = 0`, `expectedMarginalOp α β γ Z 0 = 1`. -/
@[simp, grind =]
theorem expectedMarginalOp_zero (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    expectedMarginalOp α β γ Z 0 = 1 := by
  rw [expectedMarginalOp_eq_sketchMarginalOp_const, sketchMarginalOp_zero]

/-- **Single-step block residual recursion (`\eqref{equ:7}`, `appendix.tex:27–38`)**:
when `B *ᵥ dx = -g`, the state-co-state residual `Sum.elim (z' - dx) (v' - dx)` after one step of
Algorithm 1 equals `sketchBlockStep α β γ (sketchProj B S) *ᵥ Sum.elim (z - dx) (v - dx)`. -/
theorem naSketchStep_sub_eq_sketchBlockStep_mulVec {B : Matrix (Fin d) (Fin d) ℝ}
    {g dx : Fin d → ℝ} (hdx : B *ᵥ dx = -g) (α β γ : ℝ) (S : Matrix (Fin d) (Fin s) ℝ)
    (zv : (Fin d → ℝ) × (Fin d → ℝ)) :
    Sum.elim ((naSketchStep B g α β γ S zv).1 - dx) ((naSketchStep B g α β γ S zv).2 - dx) =
      sketchBlockStep α β γ (sketchProj B S) *ᵥ Sum.elim (zv.1 - dx) (zv.2 - dx) := by
  rw [naSketchStep_fst_sub hdx, naSketchStep_snd_sub hdx, naSketchMidpoint_sub,
    sketchBlockStep_def, fromBlocks_mulVec]
  ext (i | i)
  · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_add, mulVec_smul,
      smul_mulVec, Pi.add_apply, Pi.smul_apply]
  · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_add, mulVec_smul,
      smul_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Multi-step block residual recursion (`appendix.tex:41–58`)**:
when `B *ᵥ dx = -g`, the state-co-state residual after `τ` steps of Algorithm 1 satisfies
`Sum.elim (z_τ - dx) (v_τ - dx) =
  sketchBlockProd α β γ (fun j ↦ sketchProj B (S j)) τ *ᵥ Sum.elim (z_0 - dx) (v_0 - dx)`. -/
theorem naSketchState_sub_eq_sketchBlockProd_mulVec {B : Matrix (Fin d) (Fin d) ℝ}
    {g dx : Fin d → ℝ} (hdx : B *ᵥ dx = -g) (α β γ : ℝ)
    (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (zv₀ : (Fin d → ℝ) × (Fin d → ℝ)) (τ : ℕ) :
    Sum.elim ((naSketchState B g α β γ S zv₀ τ).1 - dx)
        ((naSketchState B g α β γ S zv₀ τ).2 - dx) =
      sketchBlockProd α β γ (fun j ↦ sketchProj B (S j)) τ *ᵥ
        Sum.elim (zv₀.1 - dx) (zv₀.2 - dx) := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [naSketchState_succ, naSketchStep_sub_eq_sketchBlockStep_mulVec hdx, ih,
      sketchBlockProd_succ, mulVec_mulVec]

/-- For any $2 \times 2$ block matrix `M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ` and vector
`x : Fin d → ℝ`, the top block `(M *ᵥ Sum.elim x x) ∘ Sum.inl` equals
`((M.toBlocks₁₁ + M.toBlocks₁₂) *ᵥ x)`. -/
theorem mulVec_sum_elim_same_inl (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : Fin d → ℝ) :
    (M *ᵥ Sum.elim x x) ∘ Sum.inl = (M.toBlocks₁₁ + M.toBlocks₁₂) *ᵥ x := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec]

/-- **Lemma 3.5, Part 1 (`\label{lem:inner_transition}`, `main.tex:345`)**:
when `z_0 = v_0 = z₀` and `B *ᵥ dx = -g`, the marginal state residual after `τ` steps satisfies
`z_τ - dx = sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ *ᵥ (z₀ - dx)`. -/
theorem naSketchState_fst_sub_eq_sketchMarginalOp_mulVec {B : Matrix (Fin d) (Fin d) ℝ}
    {g dx : Fin d → ℝ} (hdx : B *ᵥ dx = -g) (α β γ : ℝ)
    (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (z₀ : Fin d → ℝ) (τ : ℕ) :
    (naSketchState B g α β γ S (z₀, z₀) τ).1 - dx =
      sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ *ᵥ (z₀ - dx) := by
  have h := congrArg (· ∘ Sum.inl)
    (naSketchState_sub_eq_sketchBlockProd_mulVec hdx α β γ S (z₀, z₀) τ)
  simpa only [Sum.elim_comp_inl, mulVec_sum_elim_same_inl, sketchMarginalOp_def] using h

/-- **Lemma 3.5, Part 2 (`appendix.tex:81`)**:
for Algorithm 1 initialized at `z_0 = v_0 = 0`, when `B *ᵥ dx = -g`,
`naSketch B g α β γ S τ = (1 - sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ) *ᵥ dx`. -/
theorem naSketch_eq_one_sub_sketchMarginalOp_mulVec {B : Matrix (Fin d) (Fin d) ℝ}
    {g dx : Fin d → ℝ} (hdx : B *ᵥ dx = -g) (α β γ : ℝ)
    (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (τ : ℕ) :
    naSketch B g α β γ S τ =
      (1 - sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ) *ᵥ dx := by
  have h := naSketchState_fst_sub_eq_sketchMarginalOp_mulVec hdx α β γ S 0 τ
  rw [zero_sub, mulVec_neg, sub_eq_iff_eq_add] at h
  rw [naSketch_def, h, sub_mulVec, one_mulVec, sub_eq_neg_add]

/-- **Lemma 3.5, Part 2 in inverse form (`main.tex:345`, `appendix.tex:81`)**:
when `B` is invertible (`IsUnit B`), with $\Delta x = -B^{-1} g$,
`naSketch B g α β γ S τ =
  - ((1 - sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ) *ᵥ (B⁻¹ *ᵥ g))`. -/
theorem naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B) (g : Fin d → ℝ) (α β γ : ℝ)
    (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (τ : ℕ) :
    naSketch B g α β γ S τ =
      - ((1 - sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ) *ᵥ (B⁻¹ *ᵥ g)) := by
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hdx : B *ᵥ (-(B⁻¹ *ᵥ g)) = -g := by
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv B hdet, one_mulVec]
  rw [naSketch_eq_one_sub_sketchMarginalOp_mulVec hdx, mulVec_neg]

/-- **Lemma 3.5, Part 3 residual identity (`main.tex:351`, `appendix.tex:91–95`)**:
for any deterministic marginal operator `K : Matrix (Fin d) (Fin d) ℝ` and `B *ᵥ dx = -g`,
`naSketch B g α β γ S τ - (1 - K) *ᵥ dx =
  (K - sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ) *ᵥ dx`,
and when `IsUnit B` (`dx = -(B⁻¹ *ᵥ g)`),
`naSketch B g α β γ S τ - (1 - K) *ᵥ (-(B⁻¹ *ᵥ g)) =
  (sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ - K) *ᵥ (B⁻¹ *ᵥ g)`. -/
theorem naSketch_sub_one_sub_expected_mulVec {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B) (g : Fin d → ℝ) (α β γ : ℝ)
    (S : ℕ → Matrix (Fin d) (Fin s) ℝ) (K : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    naSketch B g α β γ S τ - (1 - K) *ᵥ (-(B⁻¹ *ᵥ g)) =
      (sketchMarginalOp α β γ (fun j ↦ sketchProj B (S j)) τ - K) *ᵥ (B⁻¹ *ᵥ g) := by
  rw [naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec hB g α β γ S τ, mulVec_neg, sub_neg_eq_add,
    sub_mulVec, sub_mulVec, sub_mulVec, one_mulVec]
  abel

/-- **Lemma 3.5, Part 3 conditional expectation and martingale difference (`main.tex:349–351`,
`appendix.tex:86–96`)**:
if the random marginal operator $\tilde{K}(\omega)$ is Bochner integrable with
$\int \tilde{K}(\omega)\,d\mu(\omega) = K$, then for any `B` with `IsUnit B` and vector `g`:
1. $\int \bigl(-(I - \tilde{K}(\omega)) B^{-1} g\bigr)\,d\mu(\omega) = -(I - K) B^{-1} g$, and
2. $\int \bigl(\tilde{K}(\omega) - K\bigr) B^{-1} g\,d\mu(\omega) = 0$. -/
theorem integral_naSketch_and_martingale_residual {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K_tilde : Ω → Matrix (Fin d) (Fin d) ℝ} (hInt : Integrable K_tilde μ)
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : ∫ ω, K_tilde ω ∂μ = K)
    (B : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    (∫ ω, -((1 - K_tilde ω) *ᵥ (B⁻¹ *ᵥ g)) ∂μ) = -((1 - K) *ᵥ (B⁻¹ *ᵥ g)) ∧
      (∫ ω, (K_tilde ω - K) *ᵥ (B⁻¹ *ᵥ g) ∂μ) = 0 := by
  let evalCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ (B⁻¹ *ᵥ g)
        map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ _
        map_smul' := fun c M ↦ smul_mulVec c M _ }
  have h1 : Integrable (fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℝ) - K_tilde ω) μ :=
    (integrable_const _).sub hInt
  have h2 : Integrable (fun ω ↦ K_tilde ω - K) μ :=
    hInt.sub (integrable_const _)
  refine ⟨?_, ?_⟩
  · rw [integral_neg]
    congr 1
    calc (∫ ω, (1 - K_tilde ω) *ᵥ (B⁻¹ *ᵥ g) ∂μ)
        = evalCLM (∫ ω, (1 - K_tilde ω) ∂μ) := evalCLM.integral_comp_comm h1
      _ = (1 - K) *ᵥ (B⁻¹ *ᵥ g) := by
          rw [integral_sub (integrable_const _) hInt, integral_const, probReal_univ, one_smul, hK]
          rfl
  · calc (∫ ω, (K_tilde ω - K) *ᵥ (B⁻¹ *ᵥ g) ∂μ)
        = evalCLM (∫ ω, (K_tilde ω - K) ∂μ) := evalCLM.integral_comp_comm h2
      _ = 0 := by
          rw [integral_sub hInt (integrable_const _), integral_const, probReal_univ, one_smul, hK,
            sub_self, map_zero]

/-- Ordered product $\prod_{j=0}^{\tau-1} (I - \tilde{Z}_{t,j}) =
(I - \tilde{Z}_{t,\tau-1}) \cdots (I - \tilde{Z}_{t,0})$ of complementary sketching projection
matrices. -/
def sketchComplProd (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | τ + 1 => (1 - Z_seq τ) * sketchComplProd Z_seq τ

/-- Zero-step base case of `sketchComplProd`. -/
@[simp, grind =]
theorem sketchComplProd_zero (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    sketchComplProd Z_seq 0 = 1 :=
  rfl

/-- Successor recurrence of `sketchComplProd`. -/
@[simp, grind =]
theorem sketchComplProd_succ (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    sketchComplProd Z_seq (τ + 1) = (1 - Z_seq τ) * sketchComplProd Z_seq τ :=
  rfl

/-- For a constant sequence `fun _ ↦ Z`, `sketchComplProd` reduces to `(1 - Z) ^ τ`. -/
theorem sketchComplProd_const (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    sketchComplProd (fun _ ↦ Z) τ = (1 - Z) ^ τ := by
  induction τ with
  | zero => simp
  | succ τ ih => rw [sketchComplProd_succ, ih, pow_succ']

private lemma sketchBlockStep_gamma_one_row_sum (α β : ℝ)
    (Z_tilde : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (h1 : M.toBlocks₁₁ + M.toBlocks₁₂ = Y) (h2 : M.toBlocks₂₁ + M.toBlocks₂₂ = Y) :
    ((sketchBlockStep α β 1 Z_tilde * M).toBlocks₁₁ +
        (sketchBlockStep α β 1 Z_tilde * M).toBlocks₁₂ = (1 - Z_tilde) * Y) ∧
      ((sketchBlockStep α β 1 Z_tilde * M).toBlocks₂₁ +
        (sketchBlockStep α β 1 Z_tilde * M).toBlocks₂₂ = (1 - Z_tilde) * Y) := by
  have hmul :
      sketchBlockStep α β 1 Z_tilde * M =
        Matrix.fromBlocks
          ((1 - α) • (1 - Z_tilde) * M.toBlocks₁₁ + α • (1 - Z_tilde) * M.toBlocks₂₁)
          ((1 - α) • (1 - Z_tilde) * M.toBlocks₁₂ + α • (1 - Z_tilde) * M.toBlocks₂₂)
          ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) *
              M.toBlocks₁₁ +
            ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde) *
              M.toBlocks₂₁)
          ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) *
              M.toBlocks₁₂ +
            ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde) *
              M.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [sketchBlockStep_def, fromBlocks_multiply]
  rw [hmul]
  have htop :
      (1 - α) • (1 - Z_tilde) * M.toBlocks₁₁ + α • (1 - Z_tilde) * M.toBlocks₂₁ +
        ((1 - α) • (1 - Z_tilde) * M.toBlocks₁₂ + α • (1 - Z_tilde) * M.toBlocks₂₂) =
        (1 - Z_tilde) * Y := by
    calc (1 - α) • (1 - Z_tilde) * M.toBlocks₁₁ + α • (1 - Z_tilde) * M.toBlocks₂₁ +
          ((1 - α) • (1 - Z_tilde) * M.toBlocks₁₂ + α • (1 - Z_tilde) * M.toBlocks₂₂)
        = (1 - α) • ((1 - Z_tilde) * (M.toBlocks₁₁ + M.toBlocks₁₂)) +
            α • ((1 - Z_tilde) * (M.toBlocks₂₁ + M.toBlocks₂₂)) := by
            simp only [Matrix.smul_mul, Matrix.mul_add, smul_add]
            abel
      _ = ((1 - α) + α) • ((1 - Z_tilde) * Y) := by rw [h1, h2, ← add_smul]
      _ = (1 - Z_tilde) * Y := by rw [sub_add_cancel, one_smul]
  have hbot :
      (1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) * M.toBlocks₁₁ +
        ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde) * M.toBlocks₂₁ +
        ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) * M.toBlocks₁₂ +
          ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde) *
            M.toBlocks₂₂) =
        (1 - Z_tilde) * Y := by
    calc (1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) * M.toBlocks₁₁ +
          ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde) * M.toBlocks₂₁ +
          ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) * M.toBlocks₁₂ +
            ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde) *
              M.toBlocks₂₂)
        = (1 - α) • (((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) *
              (M.toBlocks₁₁ + M.toBlocks₁₂)) +
            (((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde) *
              (M.toBlocks₂₁ + M.toBlocks₂₂)) := by
            simp only [Matrix.smul_mul, Matrix.mul_add, smul_add]
            abel
      _ = ((1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 : ℝ) • Z_tilde) +
            ((β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * 1) • Z_tilde)) * Y := by
            rw [h1, h2, ← Matrix.smul_mul, ← Matrix.add_mul]
      _ = (1 - Z_tilde) * Y := by
            congr 1
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
  exact ⟨htop, hbot⟩

/-- **Lemma 3.5, Part 4 (`main.tex:351`, `appendix.tex:101–161`)**:
when $\gamma = 1$, for all $\alpha, \beta \in \mathbb{R}$,
$\tilde{K}_t = \prod_{j=0}^{\tau-1} (I - \tilde{Z}_{t,j})$. -/
theorem sketchMarginalOp_gamma_one (α β : ℝ)
    (Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    sketchMarginalOp α β 1 Z_seq τ = sketchComplProd Z_seq τ := by
  have hboth : ∀ k,
      (sketchBlockProd α β 1 Z_seq k).toBlocks₁₁ +
          (sketchBlockProd α β 1 Z_seq k).toBlocks₁₂ = sketchComplProd Z_seq k ∧
        (sketchBlockProd α β 1 Z_seq k).toBlocks₂₁ +
          (sketchBlockProd α β 1 Z_seq k).toBlocks₂₂ = sketchComplProd Z_seq k := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩ <;>
        (ext i j; simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.one_apply])
    | succ k ih =>
      rw [sketchBlockProd_succ, sketchComplProd_succ]
      exact sketchBlockStep_gamma_one_row_sum α β (Z_seq k) _ _ ih.1 ih.2
  exact (hboth τ).1

/-- **Lemma 3.5, Part 4 for expected marginal operator**:
when $\gamma = 1$, for all $\alpha, \beta \in \mathbb{R}$, $K_t = (I - Z_t)^\tau$. -/
theorem expectedMarginalOp_gamma_one (α β : ℝ)
    (Z : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) :
    expectedMarginalOp α β 1 Z τ = (1 - Z) ^ τ := by
  rw [expectedMarginalOp_eq_sketchMarginalOp_const, sketchMarginalOp_gamma_one,
    sketchComplProd_const]

end BlockTransition

end Papers.arxiv_2604_23436
