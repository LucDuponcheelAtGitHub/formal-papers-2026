module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Naomi Ehrich Leonard,
   "A Framework for Exploring Social Interactions in Multiagent Decision-Making for Two-Queue
   Systems", arXiv:2603.27972, https://arxiv.org/abs/2603.27972. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2603_27972.CongestionGame

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Nonlinear Opinion Dynamics ODE, Input Alignment, and Magnitude Bounds

This module formalizes the continuous-time nonlinear opinion dynamics (NOD) ODE (Section 2),
its global flow and forward invariance on $[-1, 1]^N$, the homogeneous bifurcation threshold
formulas (Sections 2 and 5), Lemma 1 (input sign alignment with the cheaper queue), and Lemma 2
(uniform opinion magnitude lower bound) from Gaspard and Leonard (`arXiv:2603.27972`).

## Main declarations

- `Papers.arxiv_2603_27972.matrixLinftyNorm`: matrix infinity norm $\|\boldsymbol{A}\|_\infty$
  via `Matrix.linftyOpNormedAddCommGroup`.
- `Papers.arxiv_2603_27972.NODParams`, `nodInput`, `nodVectorField`, `nodCompleteVectorField`,
  `nodFlow`: NOD parameter tuple, vector fields, and global continuous flow on `Fin N → ℝ` via
  `ODE.boundedLipschitzFlow`.
- `Papers.arxiv_2603_27972.IsBoxInvariantFor`, `isBoxInvariantFor_iff_abs_nodFlow_le_one`,
  `abs_nodFlow_le_one`: exact necessary-and-sufficient boundary condition for forward invariance of
  $[-1, 1]^N$ (covering both $\lambda_i \ge 1$ and small-input systems with
  $\tanh(\max |\text{input}|) \le \lambda_i < 1$).
- `Papers.arxiv_2603_27972.criticalBasalAttn`, `criticalAttnGain`, `coopMatrix`,
  `antiCoopMatrix`, `section5_critical_values`: homogeneous critical thresholds $u^*_{0_i}$ and
  $K^*$ and Section 5 numerical regime checks.
- `Papers.arxiv_2603_27972.cheaperQueueInput_ge_of_countW_eq_zero`,
  `cheaperQueueInput_ge_of_abs_basalAttn`, `lemma1_waitpool_counterexample`,
  `lemma1_neg_basalAttn_counterexample`: repaired Lemma 1 and counterexamples when $n_W > 0$ or
  $u_{0_i} < 0$.
- `Papers.arxiv_2603_27972.opinionLowerBound`, `uniformOpinionLowerBound`,
  `alignedOpinion_ge_opinionLowerBound`, `opinion_abs_ge_uniformLowerBound`,
  `lemma2_waitpool_counterexample`, `damping_lt_one_counterexample`: Lemma 2 and erratum
  counterexamples.

## Source correspondence

- Section 2, Eq. (1) (`conference_101719.tex:82-141`): `matrixLinftyNorm`, `NODParams`,
  `nodInput`, `nodVectorField`, `nodFlow`, `IsBoxInvariantFor`, `abs_nodFlow_le_one`,
  `hasDerivAt_nodFlow_coord`.
- Section 4, Lemma 1 (`conference_101719.tex:186-207`): `cheaperQueueDirection`, `alignedInput`,
  `cheaperQueueInput_ge_of_countW_eq_zero`, `cheaperQueueInput_ge_of_abs_basalAttn`,
  `lemma1_waitpool_counterexample`, `lemma1_neg_basalAttn_counterexample`.
- Section 4, Lemma 2 (`conference_101719.tex:209-239`): `opinionLowerBound`,
  `uniformOpinionLowerBound`, `opinionLowerBound_pos_of_dt_gt`, `opinionLowerBound_lt_one`,
  `alignedOpinion_ge_opinionLowerBound`, `opinion_abs_ge_uniformLowerBound`,
  `lemma2_waitpool_counterexample`, `damping_lt_one_counterexample`.
- Section 5 (`conference_101719.tex:295-315`): `criticalBasalAttn`, `criticalAttnGain`,
  `coopMatrix`, `antiCoopMatrix`, `section5_critical_values`.

## Formalization Notes

1. In Lemma 1 and Lemma 2 (`conference_101719.tex:186-239`),
   the statements quantify over all $\mathcal{X}_k \notin \mathcal{N}$ and assume
   $|b_k| \ge b_\# = 2$, which only holds once the waiting pool is empty ($n_W^k = 0$). When
   $n_W^k > 0$ (for example $\boldsymbol{\ell}_0 = \boldsymbol{0}$), $b_k = 0$ and $\sigma_k = 0$,
   refuting the lower bounds (`lemma1_waitpool_counterexample`, `lemma2_waitpool_counterexample`).
2. In Lemma 1 (`conference_101719.tex:186-207`), Section 2 allows $u_{0_i} \in \mathbb{R}$,
   but the bound $u_i \le u_{0_i} + K$ fails to control $|u_i z_i|$ when $u_{0_i} < 0$
   (`lemma1_neg_basalAttn_counterexample`). Requiring $u_{0_i} \ge 0$ (or replacing $u_{0_i} + K$
   by $|u_{0_i}| + K$) repairs the inequality.
3. In Section 2 (`conference_101719.tex:91,105,136`), $\lambda_i \in \mathbb{R}_{0,+}$ is assumed
   while stating $z_i(t) \in [-1, 1]$ and state space
   $\mathcal{S} = [-1, 1]^N \times \{0, \pm 1\}^N$.
   Forward invariance of $[-1, 1]^N$ fails for unrestricted inputs when $0 < \lambda_i < 1$
   (`damping_lt_one_counterexample`), and holds if and only if `IsBoxInvariantFor` is satisfied
   (`isBoxInvariantFor_iff_abs_nodFlow_le_one`), which holds both when $\lambda_i \ge 1$ and for
   small-input regimes with $\tanh(\max |\text{input}|) \le \lambda_i$.
-/

public section

open Finset
open scoped NNReal

namespace Papers.arxiv_2603_27972

/-! ### Hyperbolic Tangent Analytical Helpers -/

section TanhHelpers

private lemma one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  have hsq : 1 ≤ Real.cosh x ^ 2 := by
    rw [Real.cosh_sq']
    linarith [sq_nonneg (Real.sinh x)]
  nlinarith [Real.cosh_pos x]

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hdiv := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have h := Real.cosh_sq_sub_sinh_sq x
    linarith
  convert hdiv using 1
  rw [hnum, sq]

private lemma strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  exact div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos x))

private lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt) ?_
  intro x
  rw [(hasDerivAt_tanh x).deriv]
  have hcosh : 1 ≤ Real.cosh x ^ 2 := by nlinarith [one_le_cosh x]
  have hpos : 0 < 1 / Real.cosh x ^ 2 := by positivity
  have hle : 1 / Real.cosh x ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hcosh
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hpos.le, NNReal.coe_one]
  exact hle

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa only [Real.tanh_zero] using strictMono_tanh hx

end TanhHelpers

/-! ### Matrix Infinity Norm -/

section MatrixNorm

variable {N : ℕ}

/-- Matrix $\ell_\infty$ operator norm $\|\boldsymbol{A}\|_\infty = \max_i \sum_j |a_{ij}|$
defined using Mathlib's `Matrix.linftyOpNormedAddCommGroup`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matrixLinftyNorm (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  let := Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  ‖A‖

theorem matrixLinftyNorm_def (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixLinftyNorm A =
      (@NormedAddCommGroup.toNorm _
        (Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ))).norm A :=
  rfl

theorem matrixLinftyNorm_nonneg (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ matrixLinftyNorm A := by
  let := Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  exact norm_nonneg A

/-- Explicit row-sum supremum characterization of `matrixLinftyNorm`. -/
theorem matrixLinftyNorm_eq_sup (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixLinftyNorm A =
      ((Finset.univ : Finset (Fin N)).sup (fun i ↦ ∑ j : Fin N, ‖A i j‖₊) : ℝ≥0) := by
  let := Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  exact Matrix.linfty_opNorm_def A

/-- Each row's $\ell^1$ sum $\sum_j |a_{ij}|$ is bounded by `matrixLinftyNorm A`. -/
theorem sum_abs_row_le_matrixLinftyNorm (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, |A i j| ≤ matrixLinftyNorm A := by
  let := Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  have hle : ∑ j : Fin N, ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun k ↦ ∑ j : Fin N, ‖A k j‖₊) (Finset.mem_univ i)
  have hcast : ((∑ j : Fin N, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ ((‖A‖₊ : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  have hsum : ∑ j : Fin N, |A i j| = ((∑ j : Fin N, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
    simp [Real.norm_eq_abs]
  rw [hsum, matrixLinftyNorm_def]
  exact hcast

/-- Social interaction sum bound $|\sum_{j \ne i} a_{ij} \hat{z}_j| \le \|\boldsymbol{A}\|_\infty$
whenever $|\hat{z}_j| \le 1$ for all $j$. -/
theorem abs_sum_erase_mul_le_matrixLinftyNorm (A : Matrix (Fin N) (Fin N) ℝ) {zHat : Fin N → ℝ}
    (hz : ∀ j, |zHat j| ≤ 1) (i : Fin N) :
    |∑ j ∈ Finset.univ.erase i, A i j * zHat j| ≤ matrixLinftyNorm A := by
  calc
    |∑ j ∈ Finset.univ.erase i, A i j * zHat j|
      ≤ ∑ j ∈ Finset.univ.erase i, |A i j * zHat j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i, |A i j| * |zHat j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    _ = ∑ j ∈ Finset.univ.erase i, |A i j| := by simp only [mul_one]
    _ ≤ ∑ j : Fin N, |A i j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _
    _ ≤ matrixLinftyNorm A := sum_abs_row_le_matrixLinftyNorm A i

end MatrixNorm

/-! ### NOD Parameters, Vector Field, and Global Flow (Section 2) -/

/-- Parameter collection for the $N$-agent Nonlinear Opinion Dynamics (NOD) ODE: damping
$\lambda_i$, self-reinforcement $\omega_i$, basal
attention $u_{0_i}$, attention gain $K$, social weight $\alpha_i$, environmental weight $\gamma_i$,
and social network adjacency matrix $\boldsymbol{A}$. -/
@[ext]
structure NODParams (N : ℕ) : Type where
  /-- Damping coefficient $\lambda_i$ for each agent $i$. -/
  damping : Fin N → ℝ
  /-- Self-reinforcement weight $\omega_i$ for each agent $i$. -/
  selfWeight : Fin N → ℝ
  /-- Basal attention parameter $u_{0_i}$ for each agent $i$. -/
  basalAttn : Fin N → ℝ
  /-- Quadratic attention gain $K$. -/
  attnGain : ℝ
  /-- Social interaction weight $\alpha_i$ for each agent $i$. -/
  socialWeight : Fin N → ℝ
  /-- Environmental input sensitivity $\gamma_i$ for each agent $i$. -/
  envWeight : Fin N → ℝ
  /-- Social network adjacency matrix $\boldsymbol{A} = [a_{ij}]$. -/
  adj : Matrix (Fin N) (Fin N) ℝ

section VectorFieldAndFlow

variable {N : ℕ}

/-- Attention $u_i(z_i) = u_{0_i} + K z_i^2$ of agent $i$. -/
@[expose, nolint defsWithUnderscore]
def nodAttention (p : NODParams N) (i : Fin N) (zi : ℝ) : ℝ :=
  p.basalAttn i + p.attnGain * zi ^ 2

theorem nodAttention_def (p : NODParams N) (i : Fin N) (zi : ℝ) :
    nodAttention p i zi = p.basalAttn i + p.attnGain * zi ^ 2 := rfl

/-- Input to $\tanh(\cdot)$ in Eq. (1) (`conference_101719.tex:100-102`) for agent $i$:
$\omega_i (u_{0_i} + K z_i^2) z_i + \alpha_i \sum_{j \ne i} a_{ij} \hat{z}_j - \gamma_i b$. -/
@[expose, nolint defsWithUnderscore]
def nodInput (p : NODParams N) (b : ℝ) (z zHat : Fin N → ℝ) (i : Fin N) : ℝ :=
  p.selfWeight i * nodAttention p i (z i) * z i +
    p.socialWeight i * (∑ j ∈ Finset.univ.erase i, p.adj i j * zHat j) -
    p.envWeight i * b

theorem nodInput_def (p : NODParams N) (b : ℝ) (z zHat : Fin N → ℝ) (i : Fin N) :
    nodInput p b z zHat i =
      p.selfWeight i * (p.basalAttn i + p.attnGain * z i ^ 2) * z i +
        p.socialWeight i * (∑ j ∈ Finset.univ.erase i, p.adj i j * zHat j) -
        p.envWeight i * b := rfl

/-- Right-hand side of the NOD ODE (Eq. (1), `conference_101719.tex:100-102`) for agent $i$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nodVectorField (p : NODParams N) (b : ℝ) (z zHat : Fin N → ℝ) (i : Fin N) : ℝ :=
  -p.damping i * z i + Real.tanh (nodInput p b z zHat i)

theorem nodVectorField_def (p : NODParams N) (b : ℝ) (z zHat : Fin N → ℝ) (i : Fin N) :
    nodVectorField p b z zHat i = -p.damping i * z i + Real.tanh (nodInput p b z zHat i) := rfl

/-- Complete-information autonomous vector field ($\hat{z} = z$) for the NOD ODE. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nodCompleteVectorField (p : NODParams N) (b : ℝ) (z : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i ↦ nodVectorField p b z z i

theorem nodCompleteVectorField_apply (p : NODParams N) (b : ℝ) (z : Fin N → ℝ) (i : Fin N) :
    nodCompleteVectorField p b z i = -p.damping i * z i + Real.tanh (nodInput p b z z i) := rfl

/-- Clamping map $x \mapsto \max(-2, \min(2, x))$ onto $[-2, 2]$. -/
def clampTwo (x : ℝ) : ℝ := max (-2) (min 2 x)

private lemma abs_clampTwo_le_two (x : ℝ) : |clampTwo x| ≤ 2 := by
  rw [clampTwo, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma clampTwo_eq_self {x : ℝ} (hx : |x| ≤ 2) : clampTwo x = x := by
  rw [abs_le] at hx
  simp only [clampTwo, min_eq_right hx.2, max_eq_right hx.1]

private lemma lipschitzWith_clampTwo : LipschitzWith 1 clampTwo := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [clampTwo, NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |min 2 x - min 2 y| ≤ |x - y| := by
    rcases le_total 2 x with hx | hx <;> rcases le_total 2 y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy, abs_nonneg]
    · simp only [min_eq_left hx, min_eq_right hy]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp only [min_eq_right hx, min_eq_left hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  have h2 : |max (-2) (min 2 x) - max (-2) (min 2 y)| ≤ |min 2 x - min 2 y| := by
    rcases le_total (-2) (min 2 x) with hx | hx <;>
      rcases le_total (-2) (min 2 y) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · simp only [max_eq_right hx, max_eq_left hy]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp only [max_eq_left hx, max_eq_right hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hx, max_eq_left hy, abs_nonneg]
  exact h2.trans h1

/-- Clamped NOD vector field coinciding with `nodCompleteVectorField` on $[-2, 2]^N$ while being
globally Lipschitz and uniformly bounded on $\mathbb{R}^N$. -/
noncomputable def clampedNodVectorField (p : NODParams N) (b : ℝ) (z : Fin N → ℝ) :
    Fin N → ℝ :=
  nodCompleteVectorField p b (fun j ↦ clampTwo (z j))

lemma exists_lipschitzWith_clampedNodVectorField (p : NODParams N) (b : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (clampedNodVectorField p b) := by
  let supDamp : ℝ≥0 := Finset.univ.sup fun i ↦ ‖p.damping i‖₊
  let supSelfBasal : ℝ≥0 := Finset.univ.sup fun i ↦ ‖p.selfWeight i * p.basalAttn i‖₊
  let supSelf : ℝ≥0 := Finset.univ.sup fun i ↦ ‖p.selfWeight i‖₊
  let supSoc : ℝ≥0 := Finset.univ.sup fun i ↦ ‖p.socialWeight i‖₊
  let C : ℝ := (supDamp : ℝ) + (supSelfBasal : ℝ) + 12 * |p.attnGain| * (supSelf : ℝ) +
    (supSoc : ℝ) * matrixLinftyNorm p.adj
  have hC_nonneg : 0 ≤ C := by
    have := matrixLinftyNorm_nonneg p.adj
    positivity
  refine ⟨⟨C, hC_nonneg⟩, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  change dist (clampedNodVectorField p b x) (clampedNodVectorField p b y) ≤ C * dist x y
  rw [dist_pi_le_iff (mul_nonneg hC_nonneg dist_nonneg)]
  intro i
  simp only [clampedNodVectorField, nodCompleteVectorField_apply, Real.dist_eq]
  have hx_i : |clampTwo (x i)| ≤ 2 := abs_clampTwo_le_two (x i)
  have hy_i : |clampTwo (y i)| ≤ 2 := abs_clampTwo_le_two (y i)
  have hcl : ∀ j, |clampTwo (x j) - clampTwo (y j)| ≤ dist x y := fun j ↦ by
    have h1 : |clampTwo (x j) - clampTwo (y j)| ≤ |x j - y j| := by
      simpa [Real.dist_eq] using lipschitzWith_clampTwo.dist_le_mul (x j) (y j)
    exact h1.trans (by simpa [Real.dist_eq] using dist_le_pi_dist x y j)
  have hcubic : |clampTwo (x i) ^ 3 - clampTwo (y i) ^ 3| ≤ 12 * dist x y := by
    let cx := clampTwo (x i)
    let cy := clampTwo (y i)
    have heq : cx ^ 3 - cy ^ 3 = (cx - cy) * (cx ^ 2 + cx * cy + cy ^ 2) := by ring
    have hq : |cx ^ 2 + cx * cy + cy ^ 2| ≤ 12 := by
      have hq1 := abs_add_le (cx ^ 2 + cx * cy) (cy ^ 2)
      have hq2 := abs_add_le (cx ^ 2) (cx * cy)
      simp only [abs_mul, abs_pow] at hq1 hq2
      have hx2 : |cx| ^ 2 ≤ 4 := by nlinarith [abs_nonneg cx]
      have hy2 : |cy| ^ 2 ≤ 4 := by nlinarith [abs_nonneg cy]
      have hxy : |cx| * |cy| ≤ 4 := (mul_le_mul hx_i hy_i (abs_nonneg _) (by norm_num)).trans_eq
        (by norm_num)
      linarith
    change |cx ^ 3 - cy ^ 3| ≤ 12 * dist x y
    rw [heq, abs_mul]
    nlinarith [hcl i, abs_nonneg (cx - cy)]
  have hsocial : |∑ j ∈ Finset.univ.erase i, p.adj i j * (clampTwo (x j) - clampTwo (y j))| ≤
      matrixLinftyNorm p.adj * dist x y := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i, |p.adj i j * (clampTwo (x j) - clampTwo (y j))|
        ≤ ∑ j ∈ Finset.univ.erase i, |p.adj i j| * dist x y :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcl j) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |p.adj i j|) * dist x y := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ j : Fin N, |p.adj i j|) * dist x y := mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _)
          dist_nonneg
      _ ≤ matrixLinftyNorm p.adj * dist x y :=
          mul_le_mul_of_nonneg_right (sum_abs_row_le_matrixLinftyNorm p.adj i) dist_nonneg
  have hsup : ∀ {f : Fin N → ℝ} {s : ℝ≥0}, s = Finset.univ.sup (fun k ↦ ‖f k‖₊) → |f i| ≤ (s : ℝ) :=
    fun {f s} hs ↦ by
      simpa [coe_nnNorm, Real.norm_eq_abs, hs] using
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ ‖f k‖₊) (Finset.mem_univ i))
  have hωu := hsup (f := fun k ↦ p.selfWeight k * p.basalAttn k) rfl
  have hω := hsup (f := p.selfWeight) rfl
  have hα := hsup (f := p.socialWeight) rfl
  have hlam := hsup (f := p.damping) rfl
  have hinput_diff :
      |nodInput p b (fun j ↦ clampTwo (x j)) (fun j ↦ clampTwo (x j)) i -
        nodInput p b (fun j ↦ clampTwo (y j)) (fun j ↦ clampTwo (y j)) i| ≤
        ((supSelfBasal : ℝ) + 12 * |p.attnGain| * (supSelf : ℝ) +
          (supSoc : ℝ) * matrixLinftyNorm p.adj) * dist x y := by
    have hrw :
        nodInput p b (fun j ↦ clampTwo (x j)) (fun j ↦ clampTwo (x j)) i -
          nodInput p b (fun j ↦ clampTwo (y j)) (fun j ↦ clampTwo (y j)) i =
          (p.selfWeight i * p.basalAttn i) * (clampTwo (x i) - clampTwo (y i)) +
            (p.selfWeight i * p.attnGain) * (clampTwo (x i) ^ 3 - clampTwo (y i) ^ 3) +
            p.socialWeight i *
              ∑ j ∈ Finset.univ.erase i, p.adj i j * (clampTwo (x j) - clampTwo (y j)) := by
      have hsum : ∑ j ∈ Finset.univ.erase i, p.adj i j * clampTwo (x j) -
          ∑ j ∈ Finset.univ.erase i, p.adj i j * clampTwo (y j) =
          ∑ j ∈ Finset.univ.erase i, p.adj i j * (clampTwo (x j) - clampTwo (y j)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc nodInput p b (fun j ↦ clampTwo (x j)) (fun j ↦ clampTwo (x j)) i -
            nodInput p b (fun j ↦ clampTwo (y j)) (fun j ↦ clampTwo (y j)) i
          = (p.selfWeight i * p.basalAttn i) * (clampTwo (x i) - clampTwo (y i)) +
              (p.selfWeight i * p.attnGain) * (clampTwo (x i) ^ 3 - clampTwo (y i) ^ 3) +
              p.socialWeight i * (∑ j ∈ Finset.univ.erase i, p.adj i j * clampTwo (x j) -
                ∑ j ∈ Finset.univ.erase i, p.adj i j * clampTwo (y j)) := by
            simp only [nodInput_def]; ring
        _ = _ := by rw [hsum]
    rw [hrw]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul]
    have hA_nn : 0 ≤ matrixLinftyNorm p.adj := matrixLinftyNorm_nonneg p.adj
    have h1 := mul_le_mul hωu (hcl i) (abs_nonneg _) (by positivity)
    rw [abs_mul] at h1
    have h2 : |p.selfWeight i| * |p.attnGain| * |clampTwo (x i) ^ 3 - clampTwo (y i) ^ 3| ≤
        (supSelf : ℝ) * |p.attnGain| * (12 * dist x y) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hω (abs_nonneg _)) hcubic
        (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul hα hsocial (abs_nonneg _) (by positivity)
    dsimp only [supSelfBasal, supSoc]
    linarith
  let ix : ℝ := nodInput p b (fun j ↦ clampTwo (x j)) (fun j ↦ clampTwo (x j)) i
  let iy : ℝ := nodInput p b (fun j ↦ clampTwo (y j)) (fun j ↦ clampTwo (y j)) i
  have htanh : |Real.tanh ix - Real.tanh iy| ≤ |ix - iy| := by
    simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul ix iy
  have hsplit : (-p.damping i * clampTwo (x i) + Real.tanh ix) -
      (-p.damping i * clampTwo (y i) + Real.tanh iy) =
      -p.damping i * (clampTwo (x i) - clampTwo (y i)) + (Real.tanh ix - Real.tanh iy) := by ring
  rw [hsplit]
  have htri := abs_add_le (-p.damping i * (clampTwo (x i) - clampTwo (y i)))
    (Real.tanh ix - Real.tanh iy)
  rw [abs_mul, abs_neg] at htri
  have hlamd := mul_le_mul hlam (hcl i) (abs_nonneg _) (by positivity)
  exact (htri.trans (add_le_add hlamd (htanh.trans hinput_diff))).trans_eq (by dsimp only [C]; ring)

lemma exists_bound_clampedNodVectorField (p : NODParams N) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖clampedNodVectorField p b z‖ ≤ M := by
  let supDamp : ℝ≥0 := Finset.univ.sup fun i ↦ ‖p.damping i‖₊
  let Mnn : ℝ≥0 := supDamp * 2 + 1
  refine ⟨(Mnn : ℝ), Mnn.coe_nonneg, fun z ↦ ?_⟩
  rw [Pi.norm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have hM : (Mnn : ℝ) = (supDamp : ℝ) * 2 + 1 := by simp [Mnn]
  rw [hM]
  simp only [clampedNodVectorField, nodCompleteVectorField_apply]
  have hlam : |p.damping i| ≤ (supDamp : ℝ) := by
    have h := NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k ↦ ‖p.damping k‖₊) (Finset.mem_univ i))
    simpa only [coe_nnNorm, Real.norm_eq_abs] using h
  calc
    |-p.damping i * clampTwo (z i) + Real.tanh _|
      ≤ |-p.damping i * clampTwo (z i)| + |Real.tanh _| := abs_add_le _ _
    _ ≤ |p.damping i| * |clampTwo (z i)| + 1 := by
        rw [abs_mul, abs_neg]
        exact add_le_add_right (abs_tanh_lt_one _).le _
    _ ≤ (supDamp : ℝ) * 2 + 1 :=
        add_le_add_left (mul_le_mul hlam (abs_clampTwo_le_two _) (abs_nonneg _) (by positivity)) 1

lemma clampedNodVectorField_locallyLipschitz (p : NODParams N) (b : ℝ) :
    ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (clampedNodVectorField p b) (Metric.ball x r) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_clampedNodVectorField p b
  exact fun _ ↦ ⟨1, zero_lt_one, L, hL.lipschitzOnWith⟩

/-- Global autonomous flow of the complete-information NOD ODE
constructed via `ODE.boundedLipschitzFlow` from `PaperLib.Analysis.ODE.BoundedLipschitzFlow`.
Whenever `IsBoxInvariantFor p b` holds and $z_0 \in [-1, 1]^N$, this coincides with the exact
unclamped NOD ODE solution for all $t \ge 0$. -/
noncomputable def nodFlow (p : NODParams N) (b : ℝ) (z₀ : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  ODE.boundedLipschitzFlow (clampedNodVectorField p b)
    (clampedNodVectorField_locallyLipschitz p b)
    (exists_bound_clampedNodVectorField p b) z₀ t

@[simp, grind =]
theorem nodFlow_zero (p : NODParams N) (b : ℝ) (z₀ : Fin N → ℝ) :
    nodFlow p b z₀ 0 = z₀ :=
  ODE.boundedLipschitzFlow_zero (clampedNodVectorField p b)
    (clampedNodVectorField_locallyLipschitz p b) (exists_bound_clampedNodVectorField p b) z₀

/-- Joint continuity of `nodFlow p b` in the initial opinion vector and time. -/
theorem continuous_nodFlow (p : NODParams N) (b : ℝ) :
    Continuous (fun q : (Fin N → ℝ) × ℝ ↦ nodFlow p b q.1 q.2) :=
  ODE.continuous_boundedLipschitzFlow (clampedNodVectorField p b)
    (clampedNodVectorField_locallyLipschitz p b) (exists_bound_clampedNodVectorField p b)

private lemma hasDerivAt_clampedNodFlow_coord (p : NODParams N) (b : ℝ) (z₀ : Fin N → ℝ)
    (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ nodFlow p b z₀ s i)
      (clampedNodVectorField p b (nodFlow p b z₀ t) i) t := by
  have h := ODE.hasDerivAt_boundedLipschitzFlow (clampedNodVectorField p b)
    (clampedNodVectorField_locallyLipschitz p b) (exists_bound_clampedNodVectorField p b) z₀ t
  exact hasDerivAt_pi.mp h i

/-- Exact inward-drift condition on $[-1, 1]^N$ for the complete-information NOD ODE with
environmental input $b$: at boundary points $z_i = 1$ (resp. $z_i = -1$),
$\tanh(\text{nodInput}) \le \lambda_i$ (resp. $-\lambda_i \le \tanh(\text{nodInput})$). -/
@[expose, nolint defsWithUnderscore]
def IsBoxInvariantFor (p : NODParams N) (b : ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (∀ j, |z j| ≤ 1) → ∀ i : Fin N,
    (z i = 1 → Real.tanh (nodInput p b z z i) ≤ p.damping i) ∧
    (z i = -1 → -p.damping i ≤ Real.tanh (nodInput p b z z i))

theorem isBoxInvariantFor_def (p : NODParams N) (b : ℝ) :
    IsBoxInvariantFor p b =
      (∀ z : Fin N → ℝ, (∀ j, |z j| ≤ 1) → ∀ i : Fin N,
        (z i = 1 → Real.tanh (nodInput p b z z i) ≤ p.damping i) ∧
        (z i = -1 → -p.damping i ≤ Real.tanh (nodInput p b z z i))) := rfl

/-- Sufficient damping $\lambda_i \ge 1$ implies `IsBoxInvariantFor p b` for every $b$. -/
theorem isBoxInvariantFor_of_one_le_damping (p : NODParams N) (b : ℝ)
    (hlam : ∀ i, 1 ≤ p.damping i) : IsBoxInvariantFor p b := by
  intro z _ i
  refine ⟨fun _ ↦ (Real.tanh_lt_one _).le.trans (hlam i), fun _ ↦ ?_⟩
  linarith [Real.neg_one_lt_tanh (nodInput p b z z i), hlam i]

/-- Uniform small-input condition $|\tanh(\text{nodInput})| \le \lambda_i$ on $[-1, 1]^N$ implies
`IsBoxInvariantFor p b`, including regimes with $0 < \lambda_i < 1$. -/
theorem isBoxInvariantFor_of_abs_tanh_le (p : NODParams N) (b : ℝ)
    (htanh : ∀ z : Fin N → ℝ, (∀ j, |z j| ≤ 1) → ∀ i : Fin N,
      |Real.tanh (nodInput p b z z i)| ≤ p.damping i) :
    IsBoxInvariantFor p b := by
  intro z hz i
  have h := abs_le.mp (htanh z hz i)
  exact ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩

/-- Parameter-level small-input condition $\tanh(\max_{[-1, 1]^N} |\text{input}_i|) \le \lambda_i$
implies `IsBoxInvariantFor p b`. -/
theorem isBoxInvariantFor_of_tanh_maxInput_le (p : NODParams N) (b : ℝ)
    (hle : ∀ i, Real.tanh (|p.selfWeight i| * (|p.basalAttn i| + |p.attnGain|) +
      |p.socialWeight i| * matrixLinftyNorm p.adj + |p.envWeight i| * |b|) ≤ p.damping i) :
    IsBoxInvariantFor p b := by
  refine isBoxInvariantFor_of_abs_tanh_le p b fun z hz i ↦ ?_
  have hsq : |z i ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hz i)
  have h1 : |p.selfWeight i * (p.basalAttn i + p.attnGain * z i ^ 2) * z i| ≤
      |p.selfWeight i| * (|p.basalAttn i| + |p.attnGain|) := by
    rw [abs_mul, abs_mul]
    have ha : |p.basalAttn i + p.attnGain * z i ^ 2| ≤ |p.basalAttn i| + |p.attnGain| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hsq
    calc |p.selfWeight i| * |p.basalAttn i + p.attnGain * z i ^ 2| * |z i|
        ≤ |p.selfWeight i| * (|p.basalAttn i| + |p.attnGain|) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (hz i)
            (abs_nonneg _) (by positivity)
      _ = |p.selfWeight i| * (|p.basalAttn i| + |p.attnGain|) := mul_one _
  have h2 : |p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * z j| ≤
      |p.socialWeight i| * matrixLinftyNorm p.adj := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_sum_erase_mul_le_matrixLinftyNorm p.adj hz i) (abs_nonneg _)
  have hin : |nodInput p b z z i| ≤
      |p.selfWeight i| * (|p.basalAttn i| + |p.attnGain|) +
        |p.socialWeight i| * matrixLinftyNorm p.adj + |p.envWeight i| * |b| := by
    rw [nodInput_def, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    exact add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) le_rfl
  have htanh_abs : |Real.tanh (nodInput p b z z i)| = Real.tanh |nodInput p b z z i| := by
    rcases le_total 0 (nodInput p b z z i) with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (by
        simpa only [Real.tanh_zero] using strictMono_tanh.monotone hx)]
    · have htanh_le0 : Real.tanh (nodInput p b z z i) ≤ 0 := by
        simpa only [Real.tanh_zero] using strictMono_tanh.monotone hx
      simp only [abs_of_nonpos hx, abs_of_nonpos htanh_le0, Real.tanh_neg]
  rw [htanh_abs]
  exact (strictMono_tanh.monotone hin).trans (hle i)

private noncomputable def clampOne (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma abs_clampOne_le_one (x : ℝ) : |clampOne x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampOne_eq_self {x : ℝ} (hx : |x| ≤ 1) : clampOne x = x := by
  rw [abs_le] at hx
  simp [clampOne, min_eq_right hx.2, max_eq_right hx.1]

private lemma clampOne_of_one_lt {x : ℝ} (hx : 1 < x) : clampOne x = 1 := by
  simp [clampOne, min_eq_left hx.le]

private lemma clampOne_of_lt_neg_one {x : ℝ} (hx : x < -1) : clampOne x = -1 := by
  simp [clampOne, min_eq_right (by linarith : x ≤ 1), max_eq_left (by linarith : x ≤ -1)]

private noncomputable def boxExcess (x : ℝ) : ℝ := (x - clampOne x) ^ 2 / 2

private lemma boxExcess_nonneg (x : ℝ) : 0 ≤ boxExcess x := by
  dsimp only [boxExcess]; positivity

private lemma boxExcess_eq_zero_iff (x : ℝ) : boxExcess x = 0 ↔ |x| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [boxExcess, clampOne_eq_self h]⟩
  have hsq : (x - clampOne x) ^ 2 = 0 := by
    dsimp only [boxExcess] at h; linarith
  have heq : x = clampOne x := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [heq]
  exact abs_clampOne_le_one x

private lemma clampOne_neg (x : ℝ) : clampOne (-x) = -clampOne x := by
  simp only [clampOne, min_def, max_def]
  split_ifs <;> linarith

private lemma boxExcess_neg (x : ℝ) : boxExcess (-x) = boxExcess x := by
  simp only [boxExcess, clampOne_neg]; ring

private lemma hasDerivAt_sub_one_sq_div_two (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 2) (x - 1) x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  convert (hd1.mul hd1).div_const 2 using 1
  · ext y; simp [Pi.mul_apply]; ring
  · ring

private lemma hasDerivAt_boxExcess_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt boxExcess (x - clampOne x) x := by
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hfg : boxExcess =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -1 < x) hx1] with y hy
      simp [boxExcess, clampOne_eq_self (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)]
    rw [clampOne_eq_self (abs_le.mpr ⟨by linarith, hx1.le⟩), sub_self]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfg
  · rw [clampOne_eq_self (by norm_num), sub_self, hasDerivAt_iff_tendsto]
    have h0 : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (nhds (1 : ℝ)) (nhds 0) := tendsto_const_nhds
    have hup : Filter.Tendsto (fun y : ℝ ↦ ‖y - 1‖⁻¹ * ‖(y - 1) ^ 2 / 2‖)
        (nhds (1 : ℝ)) (nhds 0) := by
      have hd := hasDerivAt_iff_tendsto.mp (by
        simpa [sub_self] using hasDerivAt_sub_one_sq_div_two 1)
      simpa only [sub_self, zero_div, zero_pow (by norm_num : 2 ≠ 0), sub_zero, smul_zero] using hd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hup
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)] with y hy
    have hbd : boxExcess y ≤ (y - 1) ^ 2 / 2 := by
      rcases le_or_gt 1 y with hy1 | hy1
      · have hcl : clampOne y = 1 := by simp [clampOne, min_eq_left hy1]
        simp [boxExcess, hcl]
      · simp only [boxExcess, clampOne_eq_self (abs_le.mpr ⟨hy.le, hy1.le⟩), sub_self]
        norm_num; positivity
    have hb1 : boxExcess 1 = 0 := by
      simp [boxExcess, clampOne_eq_self (by norm_num : |(1 : ℝ)| ≤ 1)]
    rw [hb1, smul_zero, sub_zero, sub_zero, Real.norm_of_nonneg (boxExcess_nonneg y)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbd
  · have hfg : boxExcess =ᶠ[nhds x] fun y ↦ (y - 1) ^ 2 / 2 := by
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      simp [boxExcess, clampOne_of_one_lt hy]
    rw [clampOne_of_one_lt hx1]
    exact (hasDerivAt_sub_one_sq_div_two x).congr_of_eventuallyEq hfg

private lemma hasDerivAt_boxExcess (x : ℝ) : HasDerivAt boxExcess (x - clampOne x) x := by
  rcases le_total 0 x with hx | hx
  · exact hasDerivAt_boxExcess_of_nonneg hx
  · have hd := (hasDerivAt_boxExcess_of_nonneg (neg_nonneg.mpr hx)).comp x (hasDerivAt_neg x)
    have hfn : (boxExcess ∘ fun y : ℝ ↦ -y) = boxExcess := funext boxExcess_neg
    rw [hfn, clampOne_neg] at hd
    convert hd using 1; ring

/-- Forward invariance of $[-1, 1]^N$ under `nodFlow` whenever `IsBoxInvariantFor p b` holds. -/
theorem abs_nodFlow_le_one (p : NODParams N) (b : ℝ) (hinv : IsBoxInvariantFor p b)
    {z₀ : Fin N → ℝ} (hz₀ : ∀ i, |z₀ i| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |nodFlow p b z₀ t i| ≤ 1 := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_clampedNodVectorField p b
  let C : ℝ := (L : ℝ) * ((N : ℝ) + 1)
  let V : ℝ → ℝ := fun s ↦ ∑ j : Fin N, boxExcess (nodFlow p b z₀ s j)
  let V' : ℝ → ℝ := fun s ↦ ∑ j : Fin N,
    (nodFlow p b z₀ s j - clampOne (nodFlow p b z₀ s j)) *
      clampedNodVectorField p b (nodFlow p b z₀ s) j
  have hV_deriv : ∀ s, HasDerivAt V (V' s) s := fun s ↦
    HasDerivAt.fun_sum fun j _ ↦ by
      have hd := (hasDerivAt_boxExcess (nodFlow p b z₀ s j)).comp s
        (hasDerivAt_clampedNodFlow_coord p b z₀ s j)
      exact hd
  have hV_ineq : ∀ s, V' s ≤ C * V s := fun s ↦ by
    let z : Fin N → ℝ := nodFlow p b z₀ s
    let zTilde : Fin N → ℝ := fun j ↦ clampOne (z j)
    have hzT_bd : ∀ j, |zTilde j| ≤ 1 := fun j ↦ abs_clampOne_le_one (z j)
    have hcl_eq : clampedNodVectorField p b zTilde = nodCompleteVectorField p b zTilde := by
      ext j
      simp only [clampedNodVectorField]
      congr 2
      ext k
      exact clampTwo_eq_self ((hzT_bd k).trans (by norm_num))
    have hnorm_sq : ‖z - zTilde‖ ^ 2 ≤ 2 * V s := by
      have hVnn : 0 ≤ 2 * V s :=
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ boxExcess_nonneg _)
      have hle_sqrt : ‖z - zTilde‖ ≤ Real.sqrt (2 * V s) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro j
        have hex : (z j - zTilde j) ^ 2 = 2 * boxExcess (z j) := by dsimp [boxExcess]; ring
        have hle := Finset.single_le_sum (f := fun k ↦ boxExcess (z k))
          (fun k _ ↦ boxExcess_nonneg _) (Finset.mem_univ j)
        rw [Real.norm_eq_abs, Pi.sub_apply, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [show ∑ k, boxExcess (z k) = V s from rfl])
      calc ‖z - zTilde‖ ^ 2 ≤ Real.sqrt (2 * V s) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (z - zTilde)]) hle_sqrt
        _ = 2 * V s := Real.sq_sqrt hVnn
    have hterm : ∀ j : Fin N,
        (z j - zTilde j) * clampedNodVectorField p b z j ≤
          (L : ℝ) * (boxExcess (z j) + V s) := fun j ↦ by
      have hinward : (z j - zTilde j) * clampedNodVectorField p b zTilde j ≤ 0 := by
        rw [hcl_eq, nodCompleteVectorField_apply]
        rcases lt_or_ge 1 (z j) with hgt | hle1
        · have hzTj : zTilde j = 1 := clampOne_of_one_lt hgt
          have hvf : -p.damping j * zTilde j + Real.tanh (nodInput p b zTilde zTilde j) ≤ 0 := by
            have := (hinv zTilde hzT_bd j).1 hzTj
            rw [hzTj]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hzTj]) hvf
        · rcases lt_or_ge (z j) (-1) with hltm1 | hgem1
          · have hzTj : zTilde j = -1 := clampOne_of_lt_neg_one hltm1
            have hvf :
                0 ≤ -p.damping j * zTilde j + Real.tanh (nodInput p b zTilde zTilde j) := by
              have := (hinv zTilde hzT_bd j).2 hzTj
              rw [hzTj]; linarith
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hzTj]) hvf
          · have hzTj : zTilde j = z j := clampOne_eq_self (abs_le.mpr ⟨hgem1, hle1⟩)
            simp [hzTj]
      have hdiff : (z j - zTilde j) *
          (clampedNodVectorField p b z j - clampedNodVectorField p b zTilde j) ≤
          (L : ℝ) * (boxExcess (z j) + V s) := by
        let fj : ℝ := clampedNodVectorField p b z j - clampedNodVectorField p b zTilde j
        have h1 : (z j - zTilde j) * fj ≤ |z j - zTilde j| * |fj| := by
          simpa [abs_mul] using le_abs_self ((z j - zTilde j) * fj)
        have hlip : |fj| ≤ (L : ℝ) * ‖z - zTilde‖ :=
          (norm_le_pi_norm (clampedNodVectorField p b z - clampedNodVectorField p b zTilde) j).trans
            (by simpa [dist_eq_norm] using hL.dist_le_mul z zTilde)
        have h2 : |z j - zTilde j| * |fj| ≤ (L : ℝ) * (|z j - zTilde j| * ‖z - zTilde‖) := by
          nlinarith [abs_nonneg (z j - zTilde j), hlip]
        have h3 : |z j - zTilde j| * ‖z - zTilde‖ ≤ boxExcess (z j) + V s := by
          have hex : boxExcess (z j) = (z j - zTilde j) ^ 2 / 2 := rfl
          nlinarith [sq_nonneg (|z j - zTilde j| - ‖z - zTilde‖), sq_abs (z j - zTilde j),
            hnorm_sq, hex]
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg))
      calc (z j - zTilde j) * clampedNodVectorField p b z j
          = (z j - zTilde j) * clampedNodVectorField p b zTilde j + (z j - zTilde j) *
              (clampedNodVectorField p b z j - clampedNodVectorField p b zTilde j) := by ring
        _ ≤ (L : ℝ) * (boxExcess (z j) + V s) := by linarith [hinward, hdiff]
    calc V' s
        ≤ ∑ j : Fin N, (L : ℝ) * (boxExcess (z j) + V s) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (L : ℝ) * (∑ j : Fin N, boxExcess (z j) + ∑ _j : Fin N, V s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = C * V s := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, V, C, z]
          ring
  let W : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * V s
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (Real.exp (-C * s) * (V' s - C * V s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-C * u)) (-C * Real.exp (-C * s)) s := by
      have hlin : HasDerivAt (fun u ↦ -C * u) (-C) s := by
        simpa using (hasDerivAt_id s).const_mul (-C)
      simpa [mul_comm] using hlin.exp
    convert hexp.mul (hV_deriv s) using 1
    ring
  have hW_anti : AntitoneOn W (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hW_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hW_deriv s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
        rw [(hW_deriv s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hV_ineq s))
  have hW_t : W t ≤ W 0 := hW_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hW0 : W 0 = 0 := by
    have hV0 : V 0 = 0 := Finset.sum_eq_zero fun j _ ↦
      (boxExcess_eq_zero_iff _).mpr (by simpa [nodFlow_zero] using hz₀ j)
    simp [W, hV0]
  have hVt_le : V t ≤ 0 := nonpos_of_mul_nonpos_right (hW0 ▸ hW_t) (Real.exp_pos _)
  have hVt_eq : V t = 0 := le_antisymm hVt_le (Finset.sum_nonneg fun j _ ↦ boxExcess_nonneg _)
  exact (boxExcess_eq_zero_iff _).mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ boxExcess_nonneg _).mp hVt_eq i (Finset.mem_univ i))

/-- Necessary and sufficient characterization of $[-1, 1]^N$ forward invariance under `nodFlow`:
`IsBoxInvariantFor p b` holds if and only if every trajectory starting in $[-1, 1]^N$ remains in
$[-1, 1]^N$ for all $t \ge 0$. -/
theorem isBoxInvariantFor_iff_abs_nodFlow_le_one (p : NODParams N) (b : ℝ) :
    IsBoxInvariantFor p b ↔
      ∀ z₀ : Fin N → ℝ, (∀ j, |z₀ j| ≤ 1) → ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
        |nodFlow p b z₀ t i| ≤ 1 := by
  refine ⟨fun hinv _ hz₀ _ ht i ↦ abs_nodFlow_le_one p b hinv hz₀ ht i, fun h z hz i ↦ ?_⟩
  have hcl : clampedNodVectorField p b z i = nodCompleteVectorField p b z i := by
    simp only [clampedNodVectorField]
    congr 2; ext j; exact clampTwo_eq_self ((hz j).trans (by norm_num))
  have hd : HasDerivAt (fun s ↦ nodFlow p b z s i) (nodCompleteVectorField p b z i) 0 := by
    simpa [nodFlow_zero, hcl] using hasDerivAt_clampedNodFlow_coord p b z 0 i
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ hs.ne'))
  refine ⟨fun hzi ↦ ?_, fun hzi ↦ ?_⟩
  · have hslope_eq : (fun s : ℝ ↦ (nodFlow p b z s i - 1) / s) =
        slope (fun s ↦ nodFlow p b z s i) 0 := by
      ext s; simp [slope_def_field, nodFlow_zero, hzi]
    have hnonpos : nodCompleteVectorField p b z i ≤ 0 :=
      le_of_tendsto (hslope_eq ▸ hslope) (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp (h z hz s hs.le i)).2) hs.le)
    rw [nodCompleteVectorField_apply, hzi] at hnonpos; linarith
  · have hslope_eq : (fun s : ℝ ↦ (nodFlow p b z s i - (-1)) / s) =
        slope (fun s ↦ nodFlow p b z s i) 0 := by
      ext s; simp [slope_def_field, nodFlow_zero, hzi]
    have hnonneg : 0 ≤ nodCompleteVectorField p b z i :=
      ge_of_tendsto (hslope_eq ▸ hslope) (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦
        div_nonneg (sub_nonneg.mpr (abs_le.mp (h z hz s hs.le i)).1) hs.le)
    rw [nodCompleteVectorField_apply, hzi] at hnonneg; linarith

/-- Along any trajectory starting in $[-1, 1]^N$ with `IsBoxInvariantFor p b`, `nodFlow` solves
the exact unclamped NOD ODE (Eq. (1), `conference_101719.tex:100-102`) for all $t \ge 0$. -/
theorem hasDerivAt_nodFlow_coord (p : NODParams N) (b : ℝ) (hinv : IsBoxInvariantFor p b)
    {z₀ : Fin N → ℝ} (hz₀ : ∀ i, |z₀ i| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    HasDerivAt (fun s ↦ nodFlow p b z₀ s i)
      (nodCompleteVectorField p b (nodFlow p b z₀ t) i) t := by
  have h := hasDerivAt_clampedNodFlow_coord p b z₀ t i
  have heq : clampedNodVectorField p b (nodFlow p b z₀ t) i =
      nodCompleteVectorField p b (nodFlow p b z₀ t) i := by
    simp only [clampedNodVectorField]
    congr 2
    ext j
    exact clampTwo_eq_self ((abs_nodFlow_le_one p b hinv hz₀ ht j).trans (by norm_num))
  exact heq ▸ h

end VectorFieldAndFlow

/-! ### Homogeneous Bifurcation Thresholds (Sections 2 and 5) -/

section HomogeneousThresholds

/-- Critical basal attention
$u^*_{0_i} := \frac{\lambda - \alpha \overline{\sigma}(\boldsymbol{A})}{\omega}$
for homogeneous NOD populations (Section 2). -/
noncomputable def criticalBasalAttn (lam α eigMax ω : ℝ) : ℝ :=
  (lam - α * eigMax) / ω

/-- Critical attention gain $K^* := \frac{\lambda^3}{3 \omega}$ separating supercritical and
subcritical pitchfork regimes for homogeneous NOD populations (Section 2). -/
noncomputable def criticalAttnGain (lam ω : ℝ) : ℝ :=
  lam ^ 3 / (3 * ω)

/-- Fully cooperative adjacency matrix $\boldsymbol{A}_+ := \mathbf{1}\mathbf{1}^T$. -/
def coopMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Anti-cooperative adjacency matrix $\boldsymbol{A}_- := -\mathbf{1}\mathbf{1}^T$. -/
def antiCoopMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ -1

/-- Every eigenvalue of $\boldsymbol{A}_- = -\mathbf{1}\mathbf{1}^T$ is $0$ or $-N$, so $0$ is
its largest eigenvalue when $2 \le N$. -/
theorem antiCoopMatrix_eigenvalue_le_zero {N : ℕ} {μ : ℝ} {v : Fin N → ℝ} (hv : v ≠ 0)
    (heig : (antiCoopMatrix N).mulVec v = μ • v) : μ ≤ 0 := by
  have hv_sum : (antiCoopMatrix N).mulVec v = (fun _ ↦ -(∑ j : Fin N, v j)) := by
    ext i
    simp [antiCoopMatrix, Matrix.mulVec, dotProduct]
  have hcoord : ∀ i : Fin N, -(∑ j : Fin N, v j) = μ * v i := fun i ↦ by
    have := congrFun heig i
    rw [hv_sum] at this
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have hsum_eq : -((N : ℝ) * ∑ j : Fin N, v j) = μ * ∑ i : Fin N, v i := by
    calc
      -((N : ℝ) * ∑ j : Fin N, v j) = ∑ _i : Fin N, -(∑ j : Fin N, v j) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin N, μ * v i := Finset.sum_congr rfl fun i _ ↦ hcoord i
      _ = μ * ∑ i : Fin N, v i := (Finset.mul_sum _ _ _).symm
  by_cases hsum0 : ∑ i : Fin N, v i = 0
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    have h0 := hcoord i₀
    rw [hsum0, neg_zero] at h0
    rcases mul_eq_zero.mp h0.symm with hμ | hv0
    · exact hμ.le
    · exact absurd hv0 hi₀
  · have hμ : μ = -(N : ℝ) := by
      have : (μ + (N : ℝ)) * ∑ i : Fin N, v i = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hsum0
    rw [hμ]
    linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Section 5 parameter-regime verification: for $\lambda = 1$, $\omega = 1$, $\alpha = 0.2$, and
$\overline{\sigma}(\boldsymbol{A}_-) = 0$, the critical thresholds are $K^* = 1/3$ and
$u^*_{0_i} = 1$. -/
theorem section5_critical_values :
    criticalAttnGain 1 1 = 1 / 3 ∧ criticalBasalAttn 1 0.2 0 1 = 1 := by
  simp only [criticalAttnGain, criticalBasalAttn]
  norm_num

end HomogeneousThresholds

/-! ### Lemma 1: Input Sign Alignment with the Cheaper Queue -/

section Lemma1

variable {N : ℕ}

/-- Sign direction $\sigma(\boldsymbol{\ell}) := -\mathrm{sgn}(\Delta Q(\boldsymbol{\ell}))$
pointing toward the cheaper queue. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cheaperQueueDirection (ℓ : Fin N → QueueLoc) : ℝ :=
  -(Real.sign (queueImbalance ℓ : ℝ))

theorem cheaperQueueDirection_def (ℓ : Fin N → QueueLoc) :
    cheaperQueueDirection ℓ = -(Real.sign (queueImbalance ℓ : ℝ)) := rfl

/-- When $n_W = 0$ and $\boldsymbol{\ell} \notin \mathcal{N}$, $|\sigma(\boldsymbol{\ell})| = 1$
and $\sigma(\boldsymbol{\ell}) (-\gamma_i b) = \gamma_i |b|$. -/
theorem cheaperQueueDirection_mul_neg_imbalance {ℓ : Fin N → QueueLoc}
    (hW : countW ℓ = 0) (hN : ¬ inNashBand ℓ) (γi : ℝ) :
    cheaperQueueDirection ℓ * (-γi * (queueImbalance ℓ : ℝ)) =
      γi * |(queueImbalance ℓ : ℝ)| := by
  have h2 : 2 ≤ |queueImbalance ℓ| :=
    two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand hW hN
  rw [cheaperQueueDirection_def]
  have hsign : Real.sign (queueImbalance ℓ : ℝ) * (queueImbalance ℓ : ℝ) =
      |(queueImbalance ℓ : ℝ)| := by
    rcases lt_trichotomy (queueImbalance ℓ : ℝ) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · have : queueImbalance ℓ = 0 := Int.cast_eq_zero.mp heq
      rw [this] at h2
      norm_num at h2
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  calc
    -(Real.sign (queueImbalance ℓ : ℝ)) * (-γi * (queueImbalance ℓ : ℝ))
      = γi * (Real.sign (queueImbalance ℓ : ℝ) * (queueImbalance ℓ : ℝ)) := by ring
    _ = γi * |(queueImbalance ℓ : ℝ)| := by rw [hsign]

/-- Aligned input $\eta_i := \sigma_k \cdot (\text{input to } \tanh(\cdot))$ for agent $i$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alignedInput (p : NODParams N) (ℓ : Fin N → QueueLoc)
    (z zHat : Fin N → ℝ) (i : Fin N) : ℝ :=
  cheaperQueueDirection ℓ * nodInput p (queueImbalance ℓ : ℝ) z zHat i

theorem alignedInput_def (p : NODParams N) (ℓ : Fin N → QueueLoc)
    (z zHat : Fin N → ℝ) (i : Fin N) :
    alignedInput p ℓ z zHat i =
      cheaperQueueDirection ℓ * nodInput p (queueImbalance ℓ : ℝ) z zHat i := rfl

/-- General repaired Lemma 1 permitting arbitrary
$u_{0_i} \in \mathbb{R}$ via $|u_{0_i}| + K$: when $n_W = 0$,
$\boldsymbol{\ell} \notin \mathcal{N}$, and
$\gamma_i \cdot 2 \ge \omega_i(|u_{0_i}| + K) + \alpha_i \|\boldsymbol{A}\|_\infty +
\overline{m}$,
we have $\eta_i(t) \ge \overline{m}$ whenever $|z_j(t)| \le 1$ and $|\hat{z}_j(t)| \le 1$. -/
theorem cheaperQueueInput_ge_of_abs_basalAttn {p : NODParams N} {ℓ : Fin N → QueueLoc}
    (hW : countW ℓ = 0) (hN : ¬ inNashBand ℓ)
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    {mBar : ℝ}
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    {z zHat : Fin N → ℝ} (hz : ∀ i, |z i| ≤ 1) (hzHat : ∀ i, |zHat i| ≤ 1) (i : Fin N) :
    mBar ≤ alignedInput p ℓ z zHat i := by
  have h2 : (2 : ℝ) ≤ |(queueImbalance ℓ : ℝ)| := by
    exact_mod_cast two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand hW hN
  have hσ_abs : |cheaperQueueDirection ℓ| ≤ 1 := by
    rw [cheaperQueueDirection_def, abs_neg]
    rcases Real.sign_apply_eq (queueImbalance ℓ : ℝ) with h | h | h <;> rw [h] <;> norm_num
  have hself : |p.selfWeight i * nodAttention p i (z i) * z i| ≤
      p.selfWeight i * (|p.basalAttn i| + p.attnGain) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hω i)]
    have hu : |nodAttention p i (z i)| ≤ |p.basalAttn i| + p.attnGain := by
      rw [nodAttention_def]
      calc
        |p.basalAttn i + p.attnGain * z i ^ 2|
          ≤ |p.basalAttn i| + |p.attnGain * z i ^ 2| := abs_add_le _ _
        _ = |p.basalAttn i| + p.attnGain * |z i| ^ 2 := by
            rw [abs_mul, abs_of_nonneg hK, abs_pow]
        _ ≤ |p.basalAttn i| + p.attnGain * 1 ^ 2 := by gcongr; exact hz i
        _ = |p.basalAttn i| + p.attnGain := by ring
    calc
      p.selfWeight i * |nodAttention p i (z i)| * |z i|
        ≤ p.selfWeight i * (|p.basalAttn i| + p.attnGain) * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hu (hω i)) (hz i) (abs_nonneg _)
            (mul_nonneg (hω i) (by positivity))
      _ = p.selfWeight i * (|p.basalAttn i| + p.attnGain) := mul_one _
  have hsoc : |p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * zHat j| ≤
      p.socialWeight i * matrixLinftyNorm p.adj := by
    rw [abs_mul, abs_of_nonneg (hα i)]
    exact mul_le_mul_of_nonneg_left (abs_sum_erase_mul_le_matrixLinftyNorm p.adj hzHat i) (hα i)
  have hsplit : alignedInput p ℓ z zHat i =
      cheaperQueueDirection ℓ * (-p.envWeight i * (queueImbalance ℓ : ℝ)) +
        cheaperQueueDirection ℓ * (p.selfWeight i * nodAttention p i (z i) * z i +
          p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * zHat j) := by
    rw [alignedInput_def, nodInput_def, nodAttention_def]
    ring
  rw [hsplit, cheaperQueueDirection_mul_neg_imbalance hW hN]
  have hpert :
      |cheaperQueueDirection ℓ * (p.selfWeight i * nodAttention p i (z i) * z i +
        p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * zHat j)| ≤
        p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
          p.socialWeight i * matrixLinftyNorm p.adj := by
    rw [abs_mul]
    calc
      |cheaperQueueDirection ℓ| * |p.selfWeight i * nodAttention p i (z i) * z i +
          p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * zHat j|
        ≤ 1 * (|p.selfWeight i * nodAttention p i (z i) * z i| +
            |p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * zHat j|) :=
          mul_le_mul hσ_abs (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ ≤ p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
            p.socialWeight i * matrixLinftyNorm p.adj := by
          rw [one_mul]; exact add_le_add hself hsoc
  have hpert_lb := (abs_le.mp hpert).1
  have hγb : p.envWeight i * 2 ≤ p.envWeight i * |(queueImbalance ℓ : ℝ)| :=
    mul_le_mul_of_nonneg_left h2 (hγ i)
  linarith [hsuff i]

/-- Repaired Lemma 1 with nonnegative basal
attention $u_{0_i} \ge 0$ and empty waiting pool $n_W = 0$. -/
theorem cheaperQueueInput_ge_of_countW_eq_zero {p : NODParams N} {ℓ : Fin N → QueueLoc}
    (hW : countW ℓ = 0) (hN : ¬ inNashBand ℓ)
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hu₀ : ∀ i, 0 ≤ p.basalAttn i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    {mBar : ℝ}
    (hsuff : ∀ i, p.selfWeight i * (p.basalAttn i + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    {z zHat : Fin N → ℝ} (hz : ∀ i, |z i| ≤ 1) (hzHat : ∀ i, |zHat i| ≤ 1) (i : Fin N) :
    mBar ≤ alignedInput p ℓ z zHat i := by
  refine cheaperQueueInput_ge_of_abs_basalAttn hW hN hω hK hα hγ (fun j ↦ ?_) hz hzHat i
  simpa only [abs_of_nonneg (hu₀ j)] using hsuff j

private noncomputable def pureEnvParams (lam : ℝ) : NODParams 2 :=
  { damping := fun _ ↦ lam
    selfWeight := fun _ ↦ 0
    basalAttn := fun _ ↦ 0
    attnGain := 0
    socialWeight := fun _ ↦ 0
    envWeight := fun _ ↦ 1
    adj := 0 }

/-- Erratum counterexample 1 for Lemma 1:
when $n_W > 0$ (e.g. $N = 2$ agents both in $W$), $\boldsymbol{\ell} \notin \mathcal{N}$ holds
and every parameter inequality of Lemma 1 is satisfied for $\overline{m} = 1$, yet $b_k = 0$,
$\sigma_k = 0$, and $\eta_i = 0 < \overline{m}$. -/
theorem lemma1_waitpool_counterexample :
    ∃ (p : NODParams 2) (ℓ : Fin 2 → QueueLoc) (z : Fin 2 → ℝ) (mBar : ℝ),
      ¬ inNashBand ℓ ∧ 0 < mBar ∧
      (∀ i, 0 ≤ p.selfWeight i ∧ 0 ≤ p.basalAttn i ∧ 0 ≤ p.socialWeight i ∧ 0 ≤ p.envWeight i) ∧
      0 ≤ p.attnGain ∧
      (∀ i, p.selfWeight i * (p.basalAttn i + p.attnGain) +
        p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2) ∧
      (∀ i, |z i| ≤ 1) ∧ alignedInput p ℓ z z 0 < mBar := by
  let p : NODParams 2 := pureEnvParams 1
  let ℓ : Fin 2 → QueueLoc := fun _ ↦ .W
  refine ⟨p, ℓ, fun _ ↦ 0, 1, ?_, one_pos, fun _ ↦ by simp [p, pureEnvParams], le_rfl,
    fun _ ↦ ?_, fun _ ↦ by norm_num, ?_⟩
  · intro hband; have hW : countW ℓ = 2 := by simp [countW_def, ℓ]
    have := hband.1; omega
  · have hA : matrixLinftyNorm p.adj = 0 := by rw [matrixLinftyNorm_eq_sup]; simp [p, pureEnvParams]
    rw [hA]; simp [p, pureEnvParams]
  · have hA : countA ℓ = 0 := by simp [countA_def, ℓ]
    have hB : countB ℓ = 0 := by simp [countB_def, ℓ]
    have himb : queueImbalance ℓ = 0 := by rw [queueImbalance_def, hA, hB]; simp
    simp [alignedInput_def, cheaperQueueDirection_def, himb]

/-- Erratum counterexample 2 for Lemma 1:
when basal attention is negative ($u_{0_i} = -10$), all hypotheses with $n_W = 0$ and
$\gamma_i b_\# \ge \omega_i (u_{0_i} + K) + \alpha_i \|\boldsymbol{A}\|_\infty + \overline{m}$
hold, yet at $z = (-1, -1)$ and $\boldsymbol{\ell} = (A, A)$ we have $\eta_0 = -8 < 1$. -/
theorem lemma1_neg_basalAttn_counterexample :
    ∃ (p : NODParams 2) (ℓ : Fin 2 → QueueLoc) (z : Fin 2 → ℝ) (mBar : ℝ),
      countW ℓ = 0 ∧ ¬ inNashBand ℓ ∧ 0 < mBar ∧
      (∀ i, 0 ≤ p.selfWeight i ∧ 0 ≤ p.socialWeight i ∧ 0 ≤ p.envWeight i) ∧
      0 ≤ p.attnGain ∧
      (∀ i, p.selfWeight i * (p.basalAttn i + p.attnGain) +
        p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2) ∧
      (∀ i, |z i| ≤ 1) ∧ alignedInput p ℓ z z 0 < mBar := by
  let p : NODParams 2 :=
    { damping := fun _ ↦ 1, selfWeight := fun _ ↦ 1, basalAttn := fun _ ↦ -10, attnGain := 0,
      socialWeight := fun _ ↦ 0, envWeight := fun _ ↦ 1, adj := 0 }
  let ℓ : Fin 2 → QueueLoc := fun _ ↦ .A
  let z : Fin 2 → ℝ := fun _ ↦ -1
  have himb : queueImbalance ℓ = 2 := by
    have hA : countA ℓ = 2 := by simp [countA_def, ℓ]
    have hB : countB ℓ = 0 := by simp [countB_def, ℓ]
    rw [queueImbalance_def, hA, hB]; simp
  refine ⟨p, ℓ, z, 1, by simp [countW_def, ℓ], ?_, one_pos, fun _ ↦ by simp [p], le_rfl,
    fun _ ↦ ?_, fun _ ↦ by simp [z], ?_⟩
  · intro hband; have hle := hband.2; rw [himb, nashImbalanceBound_of_even ⟨1, rfl⟩] at hle
    norm_num at hle
  · have hA : matrixLinftyNorm p.adj = 0 := by rw [matrixLinftyNorm_eq_sup]; simp [p]
    simp [p, hA]; norm_num
  · have hsign : Real.sign (2 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
    rw [alignedInput_def, cheaperQueueDirection_def, nodInput_def, himb]
    simp only [Int.cast_ofNat, hsign, p, z]; norm_num

end Lemma1

/-! ### Lemma 2: Uniform Opinion Magnitude Bound -/

section Lemma2

variable {N : ℕ}

/-- Agent-wise lower bound
$\beta_i := -e^{-\lambda_i \Delta t_D} + \frac{\tanh(\overline{m})}{\lambda_i}
(1 - e^{-\lambda_i \Delta t_D})$ from Lemma 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def opinionLowerBound (lam mBar Δt_D : ℝ) : ℝ :=
  -Real.exp (-lam * Δt_D) + (Real.tanh mBar / lam) * (1 - Real.exp (-lam * Δt_D))

theorem opinionLowerBound_def (lam mBar Δt_D : ℝ) :
    opinionLowerBound lam mBar Δt_D =
      -Real.exp (-lam * Δt_D) + (Real.tanh mBar / lam) * (1 - Real.exp (-lam * Δt_D)) := rfl

/-- Minimum uniform opinion bound $\beta := \min_i \beta_i$ across all $N > 0$ agents. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformOpinionLowerBound (p : NODParams N) (hN : 0 < N)
    (mBar Δt_D : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
    fun i ↦ opinionLowerBound (p.damping i) mBar Δt_D

/-- When $\Delta t_D > \frac{1}{\lambda_i} \ln\left(\frac{\lambda_i + \tanh(\overline{m})}
{\tanh(\overline{m})}\right)$ with $\lambda_i > 0$ and $\overline{m} > 0$, $\beta_i > 0$. -/
theorem opinionLowerBound_pos_of_dt_gt {lam mBar Δt_D : ℝ} (hlam : 0 < lam) (hm : 0 < mBar)
    (hdt : (1 / lam) * Real.log ((lam + Real.tanh mBar) / Real.tanh mBar) < Δt_D) :
    0 < opinionLowerBound lam mBar Δt_D := by
  have hν : 0 < Real.tanh mBar := tanh_pos_of_pos hm
  have hratio : 1 < (lam + Real.tanh mBar) / Real.tanh mBar := by
    rw [one_lt_div hν]
    linarith
  have hmul : Real.log ((lam + Real.tanh mBar) / Real.tanh mBar) < lam * Δt_D := by
    have h1 := mul_lt_mul_of_pos_left hdt hlam
    rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at h1
  have hexp : (lam + Real.tanh mBar) / Real.tanh mBar < Real.exp (lam * Δt_D) := by
    have := Real.exp_lt_exp.mpr hmul
    rwa [Real.exp_log (by positivity)] at this
  have hinv : Real.exp (-lam * Δt_D) < Real.tanh mBar / (lam + Real.tanh mBar) := by
    rw [show -lam * Δt_D = -(lam * Δt_D) by ring, Real.exp_neg]
    have hexp_pos : 0 < (lam + Real.tanh mBar) / Real.tanh mBar := by positivity
    have h := inv_strictAnti₀ hexp_pos hexp
    rwa [inv_div] at h
  have hcalc : opinionLowerBound lam mBar Δt_D =
      Real.tanh mBar / lam - (1 + Real.tanh mBar / lam) * Real.exp (-lam * Δt_D) := by
    rw [opinionLowerBound_def]; ring
  have hpos_coeff : 0 < 1 + Real.tanh mBar / lam := by positivity
  have hbound : (1 + Real.tanh mBar / lam) * Real.exp (-lam * Δt_D) <
      (1 + Real.tanh mBar / lam) * (Real.tanh mBar / (lam + Real.tanh mBar)) :=
    mul_lt_mul_of_pos_left hinv hpos_coeff
  have heq : (1 + Real.tanh mBar / lam) * (Real.tanh mBar / (lam + Real.tanh mBar)) =
      Real.tanh mBar / lam := by
    field_simp [hlam.ne', (show lam + Real.tanh mBar ≠ 0 by positivity)]
  rw [hcalc]
  linarith

/-- Whenever $0 < \lambda_i$, $\tanh(\overline{m}) \le \lambda_i$, and $\Delta t_D > 0$,
$\beta_i < 1$. -/
theorem opinionLowerBound_lt_one {lam mBar Δt_D : ℝ} (hlam : 0 < lam)
    (hm : Real.tanh mBar ≤ lam) (hdt : 0 < Δt_D) :
    opinionLowerBound lam mBar Δt_D < 1 := by
  rw [opinionLowerBound_def]
  have hexp_pos : 0 < Real.exp (-lam * Δt_D) := Real.exp_pos _
  have hexp_lt : Real.exp (-lam * Δt_D) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have htanh_le : Real.tanh mBar / lam ≤ 1 := (div_le_one hlam).mpr hm
  have hmul_le : (Real.tanh mBar / lam) * (1 - Real.exp (-lam * Δt_D)) ≤
      1 * (1 - Real.exp (-lam * Δt_D)) :=
    mul_le_mul_of_nonneg_right htanh_le (by linarith)
  linarith

/-- Componentwise bound $\beta \le \beta_i$ for each agent $i$. -/
theorem uniformOpinionLowerBound_le (p : NODParams N) (hN : 0 < N)
    (mBar Δt_D : ℝ) (i : Fin N) :
    uniformOpinionLowerBound p hN mBar Δt_D ≤
      opinionLowerBound (p.damping i) mBar Δt_D :=
  Finset.inf'_le (fun j ↦ opinionLowerBound (p.damping j) mBar Δt_D) (Finset.mem_univ i)

/-- Positivity $\beta > 0$ of the uniform opinion magnitude lower bound under the Lemma 2 duration
condition. -/
theorem uniformOpinionLowerBound_pos (p : NODParams N) (hN : 0 < N) {mBar Δt_D : ℝ}
    (hlam : ∀ i, 0 < p.damping i) (hm : 0 < mBar)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D) :
    0 < uniformOpinionLowerBound p hN mBar Δt_D := by
  change 0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
    fun i ↦ opinionLowerBound (p.damping i) mBar Δt_D
  rw [Finset.lt_inf'_iff]
  intro i _
  exact opinionLowerBound_pos_of_dt_gt (hlam i) hm (hdt i)

/-- Strict upper bound $\beta < 1$ whenever $0 < \lambda_i$, $\tanh(\overline{m}) \le \lambda_i$,
and $\Delta t_D > 0$. -/
theorem uniformOpinionLowerBound_lt_one (p : NODParams N) (hN : 0 < N) {mBar Δt_D : ℝ}
    (hlam : ∀ i, 0 < p.damping i) (hm : ∀ i, Real.tanh mBar ≤ p.damping i) (hdt : 0 < Δt_D) :
    uniformOpinionLowerBound p hN mBar Δt_D < 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let i₀ : Fin N := Classical.arbitrary (Fin N)
  exact lt_of_le_of_lt (uniformOpinionLowerBound_le p hN mBar Δt_D i₀)
    (opinionLowerBound_lt_one (hlam i₀) (hm i₀) hdt)

/-- Integrating factor differential inequality for $\dot{y} + \lambda y \ge \nu$ on $[t_0, t_1]$.
-/
theorem integratingFactor_lower_bound {lam ν t₀ t₁ : ℝ} (hlam : 0 < lam) (ht : t₀ ≤ t₁)
    {y y' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Set.Icc t₀ t₁, ν ≤ y' t + lam * y t) :
    Real.exp (-lam * (t₁ - t₀)) * y t₀ + (ν / lam) * (1 - Real.exp (-lam * (t₁ - t₀))) ≤
      y t₁ := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * y t - (ν / lam) * Real.exp (lam * t)
  have hg_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt g (Real.exp (lam * t) * (y' t + lam * y t - ν)) t := by
    intro t ht_mem
    have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      have hlin : HasDerivAt (fun s ↦ lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      simpa [mul_comm] using hlin.exp
    have hprod := hexp.mul (hderiv t ht_mem)
    have hsub := hprod.sub (hexp.const_mul (ν / lam))
    convert hsub using 1
    field_simp [hlam.ne']
    ring
  have hg_nonneg : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ Real.exp (lam * t) * (y' t + lam * y t - ν) :=
    fun t ht_mem ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hineq t ht_mem))
  have hg_mono : g t₀ ≤ g t₁ := by
    have hcont : ContinuousOn g (Set.Icc t₀ t₁) := fun t ht_mem ↦
      (hg_deriv t ht_mem).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo t₀ t₁, 0 ≤ deriv g t := fun t ht_mem ↦ by
      rw [(hg_deriv t (Set.Ioo_subset_Icc_self ht_mem)).deriv]
      exact hg_nonneg t (Set.Ioo_subset_Icc_self ht_mem)
    exact monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁) hcont
      (fun t ht_mem ↦ (hg_deriv t (interior_subset ht_mem)).differentiableAt.differentiableWithinAt)
      (by simpa [interior_Icc] using hd) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hexp_t₁ : 0 < Real.exp (lam * t₁) := Real.exp_pos _
  have hdiv : Real.exp (-(lam * t₁)) * g t₀ ≤ Real.exp (-(lam * t₁)) * g t₁ :=
    mul_le_mul_of_nonneg_left hg_mono (Real.exp_pos _).le
  have hlhs : Real.exp (-(lam * t₁)) * g t₀ =
      Real.exp (-lam * (t₁ - t₀)) * y t₀ - (ν / lam) * Real.exp (-lam * (t₁ - t₀)) := by
    dsimp only [g]
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, ← mul_assoc,
      mul_comm (Real.exp (-(lam * t₁))) (ν / lam), mul_assoc, ← Real.exp_add]
    have hexp_eq : Real.exp (-(lam * t₁) + lam * t₀) = Real.exp (-lam * (t₁ - t₀)) := by
      congr 1; ring
    rw [hexp_eq]
  have hrhs : Real.exp (-(lam * t₁)) * g t₁ = y t₁ - ν / lam := by
    dsimp only [g]
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← mul_assoc, mul_comm (Real.exp (-(lam * t₁))) (ν / lam), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  linarith

private lemma abs_cheaperQueueDirection_eq_one {ℓ : Fin N → QueueLoc}
    (hW : countW ℓ = 0) (hN : ¬ inNashBand ℓ) : |cheaperQueueDirection ℓ| = 1 := by
  have h2 : 2 ≤ |queueImbalance ℓ| :=
    two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand hW hN
  have hne : (queueImbalance ℓ : ℝ) ≠ 0 := fun h0 ↦ by
    have : queueImbalance ℓ = 0 := Int.cast_eq_zero.mp h0
    rw [this] at h2
    norm_num at h2
  rcases Real.sign_apply_eq_of_ne_zero _ hne with h | h <;> simp [cheaperQueueDirection_def, h]

/-- Integrating factor inequality for `nodFlow` (Lemma 2, `conference_101719.tex:209-239`):
if $n_W = 0$, $\boldsymbol{\ell} \notin \mathcal{N}$, $\lambda_i > 0$, `IsBoxInvariantFor` holds,
and Lemma 1's input lower bound holds with $\overline{m}$, then for every $\Delta t_D \ge 0$ and
agent $i$, $\sigma_k z_i(\Delta t_D) \ge \beta_i$. -/
theorem alignedOpinion_ge_opinionLowerBound {p : NODParams N} {ℓ : Fin N → QueueLoc}
    (hW : countW ℓ = 0) (hN : ¬ inNashBand ℓ)
    (hlam : ∀ i, 0 < p.damping i) (hinv : IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    {mBar Δt_D : ℝ} (hΔt : 0 ≤ Δt_D)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    {z₀ : Fin N → ℝ} (hz₀ : ∀ i, |z₀ i| ≤ 1) (i : Fin N) :
    opinionLowerBound (p.damping i) mBar Δt_D ≤
      cheaperQueueDirection ℓ * nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i := by
  let b : ℝ := (queueImbalance ℓ : ℝ)
  let σ : ℝ := cheaperQueueDirection ℓ
  let y : ℝ → ℝ := fun t ↦ σ * nodFlow p b z₀ t i
  let y' : ℝ → ℝ := fun t ↦ σ * nodCompleteVectorField p b (nodFlow p b z₀ t) i
  have hderiv : ∀ t ∈ Set.Icc 0 Δt_D, HasDerivAt y (y' t) t := fun t ht ↦
    (hasDerivAt_nodFlow_coord p b hinv hz₀ ht.1 i).const_mul σ
  have hσ_abs : |σ| = 1 := abs_cheaperQueueDirection_eq_one hW hN
  have hσ_tanh : ∀ x : ℝ, σ * Real.tanh x = Real.tanh (σ * x) := fun x ↦ by
    rcases (abs_eq zero_le_one).mp hσ_abs with h1 | hm1
    · simp [h1]
    · simp [hm1, Real.tanh_neg]
  have hineq : ∀ t ∈ Set.Icc 0 Δt_D, Real.tanh mBar ≤ y' t + p.damping i * y t := by
    intro t ht
    have hzt : ∀ j, |nodFlow p b z₀ t j| ≤ 1 :=
      fun j ↦ abs_nodFlow_le_one p b hinv hz₀ ht.1 j
    have halign : mBar ≤ alignedInput p ℓ (nodFlow p b z₀ t) (nodFlow p b z₀ t) i :=
      cheaperQueueInput_ge_of_abs_basalAttn hW hN hω hK hα hγ hsuff hzt hzt i
    have htanh : Real.tanh mBar ≤
        Real.tanh (σ * nodInput p b (nodFlow p b z₀ t) (nodFlow p b z₀ t) i) :=
      strictMono_tanh.monotone halign
    have heq : y' t + p.damping i * y t =
        Real.tanh (σ * nodInput p b (nodFlow p b z₀ t) (nodFlow p b z₀ t) i) := by
      dsimp only [y, y', nodCompleteVectorField_apply, nodVectorField_def]
      rw [mul_add, ← hσ_tanh]
      ring
    rw [heq]
    exact htanh
  have hint := integratingFactor_lower_bound (hlam i) hΔt hderiv hineq
  have hy0 : -1 ≤ y 0 := by
    have hσ0 : |y 0| ≤ 1 := by
      dsimp only [y]
      rw [nodFlow_zero, abs_mul, hσ_abs, one_mul]
      exact hz₀ i
    exact (abs_le.mp hσ0).1
  have hlb : opinionLowerBound (p.damping i) mBar Δt_D ≤
      Real.exp (-p.damping i * (Δt_D - 0)) * y 0 +
        (Real.tanh mBar / p.damping i) * (1 - Real.exp (-p.damping i * (Δt_D - 0))) := by
    rw [opinionLowerBound_def, sub_zero]
    have hmul : Real.exp (-p.damping i * Δt_D) * (-1) ≤ Real.exp (-p.damping i * Δt_D) * y 0 :=
      mul_le_mul_of_nonneg_left hy0 (Real.exp_pos _).le
    linarith
  exact hlb.trans hint

/-- Uniform opinion magnitude lower bound (Lemma 2, `conference_101719.tex:209-239`):
when $N > 0$, $n_W = 0$, $\boldsymbol{\ell} \notin \mathcal{N}$, $\lambda_i > 0$,
`IsBoxInvariantFor` holds, Lemma 1's condition holds with $\overline{m} > 0$, and $\Delta t_D$
exceeds the logarithmic threshold, $\beta = \min_i \beta_i \in (0, 1)$ satisfies
$\sigma_k z_i^{k+1} \ge \beta$ and $|z_i^{k+1}| \ge \beta$ for every agent $i$. -/
theorem opinion_abs_ge_uniformLowerBound {p : NODParams N} (hN_pos : 0 < N)
    {ℓ : Fin N → QueueLoc} (hW : countW ℓ = 0) (hN : ¬ inNashBand ℓ)
    (hlam : ∀ i, 0 < p.damping i) (hinv : IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    {mBar Δt_D : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    {z₀ : Fin N → ℝ} (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    0 < uniformOpinionLowerBound p hN_pos mBar Δt_D ∧
      uniformOpinionLowerBound p hN_pos mBar Δt_D < 1 ∧
      ∀ i, uniformOpinionLowerBound p hN_pos mBar Δt_D ≤
        cheaperQueueDirection ℓ * nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i ∧
      uniformOpinionLowerBound p hN_pos mBar Δt_D ≤
        |nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i| := by
  have hdt_pos : 0 < Δt_D := by
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    let i₀ : Fin N := Classical.arbitrary (Fin N)
    have hν : 0 < Real.tanh mBar := tanh_pos_of_pos hm
    have hlog_pos : 0 < Real.log ((p.damping i₀ + Real.tanh mBar) / Real.tanh mBar) :=
      Real.log_pos (by rw [one_lt_div hν]; linarith [hlam i₀])
    exact lt_trans (mul_pos (one_div_pos.mpr (hlam i₀)) hlog_pos) (hdt i₀)
  have hσ_abs : |cheaperQueueDirection ℓ| = 1 := abs_cheaperQueueDirection_eq_one hW hN
  have htanh_le : ∀ i, Real.tanh mBar ≤ p.damping i := fun i ↦ by
    classical
    let z : Fin N → ℝ := fun j ↦ if j = i then cheaperQueueDirection ℓ else 0
    have hz : ∀ j, |z j| ≤ 1 := fun j ↦ by
      by_cases h : j = i
      · simp [z, h, hσ_abs.le]
      · simp [z, h]
    have halign := cheaperQueueInput_ge_of_abs_basalAttn hW hN hω hK hα hγ hsuff hz hz i
    rw [alignedInput_def] at halign
    rcases (abs_eq zero_le_one).mp hσ_abs with h1 | hm1
    · have hzi : z i = 1 := by simp [z, h1]
      have hin : mBar ≤ nodInput p (queueImbalance ℓ : ℝ) z z i := by
        simpa [h1] using halign
      exact (strictMono_tanh.monotone hin).trans ((hinv z hz i).1 hzi)
    · have hzi : z i = -1 := by simp [z, hm1]
      have hin : nodInput p (queueImbalance ℓ : ℝ) z z i ≤ -mBar := by
        rw [hm1] at halign; linarith
      have ht1 : Real.tanh (nodInput p (queueImbalance ℓ : ℝ) z z i) ≤ -Real.tanh mBar := by
        simpa [Real.tanh_neg] using strictMono_tanh.monotone hin
      linarith [(hinv z hz i).2 hzi]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · exact uniformOpinionLowerBound_pos p hN_pos hlam hm hdt
  · exact uniformOpinionLowerBound_lt_one p hN_pos hlam htanh_le hdt_pos
  · have hβi : uniformOpinionLowerBound p hN_pos mBar Δt_D ≤
        opinionLowerBound (p.damping i) mBar Δt_D :=
      uniformOpinionLowerBound_le p hN_pos mBar Δt_D i
    have halign :=
      alignedOpinion_ge_opinionLowerBound hW hN hlam hinv hω hK hα hγ hdt_pos.le hsuff hz₀ i
    have hσz : uniformOpinionLowerBound p hN_pos mBar Δt_D ≤
        cheaperQueueDirection ℓ * nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i :=
      hβi.trans halign
    have habs : |cheaperQueueDirection ℓ * nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i| =
        |nodFlow p (queueImbalance ℓ : ℝ) z₀ Δt_D i| := by
      rw [abs_mul, hσ_abs, one_mul]
    exact ⟨hσz, hσz.trans (habs ▸ le_abs_self _)⟩

/-- Erratum counterexample for Lemma 2: when
$n_W > 0$ ($\boldsymbol{\ell} = (W, W)$) and $\boldsymbol{z}_0 = \boldsymbol{0}$, $\mathcal{X}_0
\notin \mathcal{N}$ and every parameter and duration condition of Lemmas 1–2 holds, yet the
unique ODE solution remains $\boldsymbol{z}(t) \equiv \boldsymbol{0}$, violating $|z^{k+1}_i| \ge
\beta > 0$. -/
theorem lemma2_waitpool_counterexample :
    ∃ (p : NODParams 2) (ℓ : Fin 2 → QueueLoc) (mBar Δt_D : ℝ),
      ¬ inNashBand ℓ ∧ 0 < mBar ∧ (∀ i, 1 ≤ p.damping i) ∧
      (∀ i, 0 ≤ p.selfWeight i ∧ 0 ≤ p.basalAttn i ∧ 0 ≤ p.socialWeight i ∧ 0 ≤ p.envWeight i) ∧
      0 ≤ p.attnGain ∧
      (∀ i, p.selfWeight i * (p.basalAttn i + p.attnGain) +
        p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2) ∧
      (∀ i, (1 / p.damping i) *
        Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D) ∧
      0 < uniformOpinionLowerBound p (by decide) mBar Δt_D ∧
      |nodFlow p (queueImbalance ℓ : ℝ) 0 Δt_D 0| <
        uniformOpinionLowerBound p (by decide) mBar Δt_D := by
  let p : NODParams 2 := pureEnvParams 1
  let ℓ : Fin 2 → QueueLoc := fun _ ↦ .W
  let Δt_D : ℝ := (1 / (1 : ℝ)) * Real.log (((1 : ℝ) + Real.tanh 1) / Real.tanh 1) + 1
  have hdt0 : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh 1) / Real.tanh 1) < Δt_D :=
    fun i ↦ by simp [p, pureEnvParams, Δt_D]
  have hβpos : 0 < uniformOpinionLowerBound p (by decide) 1 Δt_D :=
    uniformOpinionLowerBound_pos p (by decide) (fun _ ↦ by simp [p, pureEnvParams]) one_pos hdt0
  refine ⟨p, ℓ, 1, Δt_D, ?_, one_pos, fun _ ↦ le_rfl, fun _ ↦ by simp [p, pureEnvParams],
    le_rfl, fun i ↦ ?_, hdt0, hβpos, ?_⟩
  · intro hband; have hW : countW ℓ = 2 := by simp [countW_def, ℓ]
    have := hband.1; omega
  · have hA : matrixLinftyNorm p.adj = 0 := by rw [matrixLinftyNorm_eq_sup]; simp [p, pureEnvParams]
    rw [hA]; simp [p, pureEnvParams]
  · have hA : countA ℓ = 0 := by simp [countA_def, ℓ]
    have hB : countB ℓ = 0 := by simp [countB_def, ℓ]
    have himb : (queueImbalance ℓ : ℝ) = 0 := by rw [queueImbalance_def, hA, hB]; simp
    have hzero : clampedNodVectorField p 0 0 = 0 := by
      ext i; simp [clampedNodVectorField, nodCompleteVectorField_apply, nodInput_def, clampTwo,
        p, pureEnvParams]
    have hflow0 : nodFlow p (queueImbalance ℓ : ℝ) 0 Δt_D = 0 := by
      rw [himb, nodFlow]; exact ODE.boundedLipschitzFlow_eq_self_of_zero _ _ _ hzero Δt_D
    simpa [hflow0] using hβpos

/-- Erratum counterexample for opinion-box invariance ($z_i(t) \in [-1, 1]$) under Section 2's
unrestricted damping $\lambda_i \in \mathbb{R}_{0,+}$ (`conference_101719.tex:105`): when
$\lambda_i = 1/2 \in (0, 1)$, $\omega_i = K = \alpha_i = 0$, $\gamma_i = 1$, $b = \Delta Q = 2$
(from $N = 2$ agents in $(A, A) \notin \mathcal{N}$), and $\boldsymbol{z}_0 = (-1, -1)$, the
exact unclamped ODE solution `nodCompleteVectorField` escapes $[-1, 1]^N$ (`|nodFlow p b z₀ t 0|
> 1`), violating the state-space restriction $\mathcal{S} = [-1, 1]^N \times \{0, \pm 1\}^N$. -/
theorem damping_lt_one_counterexample :
    ∃ (p : NODParams 2) (ℓ : Fin 2 → QueueLoc) (z₀ : Fin 2 → ℝ) (t : ℝ),
      countW ℓ = 0 ∧ ¬ inNashBand ℓ ∧ 0 < t ∧
      (∀ i, 0 < p.damping i) ∧ (∀ i, 0 ≤ p.selfWeight i) ∧
      (∀ i, 0 ≤ p.basalAttn i) ∧ 0 ≤ p.attnGain ∧
      (∀ i, 0 ≤ p.socialWeight i) ∧ (∀ i, 0 ≤ p.envWeight i) ∧
      (∀ i, |z₀ i| ≤ 1) ∧
      (∀ s ∈ Set.Icc 0 t, ∀ i,
        HasDerivAt (fun u ↦ nodFlow p (queueImbalance ℓ : ℝ) z₀ u i)
          (nodCompleteVectorField p (queueImbalance ℓ : ℝ)
            (nodFlow p (queueImbalance ℓ : ℝ) z₀ s) i) s) ∧
      1 < |nodFlow p (queueImbalance ℓ : ℝ) z₀ t 0| := by
  let p : NODParams 2 := pureEnvParams (1 / 2)
  let ℓ : Fin 2 → QueueLoc := fun _ ↦ .A
  let z₀ : Fin 2 → ℝ := fun _ ↦ -1
  let b : ℝ := (queueImbalance ℓ : ℝ)
  have himbZ : queueImbalance ℓ = 2 := by
    have hA : countA ℓ = 2 := by simp [countA_def, ℓ]
    have hB : countB ℓ = 0 := by simp [countB_def, ℓ]
    rw [queueImbalance_def, hA, hB]; norm_num
  have hb_eq : b = 2 := by simp [b, himbZ]
  have hcont : ∀ j, Continuous (fun u ↦ nodFlow p b z₀ u j) := fun j ↦
    (continuous_apply j).comp
      ((continuous_nodFlow p b).comp (continuous_const.prodMk continuous_id))
  have hz₀_val : ∀ j, nodFlow p b z₀ 0 j = -1 := fun j ↦ by simp [z₀]
  have hnhds : ∀ j, ∀ᶠ u in nhds (0 : ℝ),
      -3 / 2 < nodFlow p b z₀ u j ∧ nodFlow p b z₀ u j < -1 / 2 := fun j ↦
    ((hcont j).continuousAt.eventually (Ioi_mem_nhds (by simp [hz₀_val j]; norm_num))).and
      ((hcont j).continuousAt.eventually (Iio_mem_nhds (by simp [hz₀_val j]; norm_num)))
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp ((hnhds 0).and (hnhds 1))
  let t : ℝ := min (r / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) one_pos
  have hball_Icc : ∀ u ∈ Set.Icc 0 t, ∀ j,
      -3 / 2 ≤ nodFlow p b z₀ u j ∧ nodFlow p b z₀ u j ≤ -1 / 2 := fun u hu j ↦ by
    have hd : dist u 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact (hu.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr_pos)
    fin_cases j
    · exact ⟨(hball hd).1.1.le, (hball hd).1.2.le⟩
    · exact ⟨(hball hd).2.1.le, (hball hd).2.2.le⟩
  have hderiv_unclamped : ∀ s ∈ Set.Icc 0 t, ∀ i,
      HasDerivAt (fun u ↦ nodFlow p b z₀ u i)
        (nodCompleteVectorField p b (nodFlow p b z₀ s) i) s := fun s hs i ↦ by
    have habs : ∀ j, |nodFlow p b z₀ s j| ≤ 2 := fun j ↦
      abs_le.mpr ⟨by linarith [(hball_Icc s hs j).1], by linarith [(hball_Icc s hs j).2]⟩
    have heq : clampedNodVectorField p b (nodFlow p b z₀ s) i =
        nodCompleteVectorField p b (nodFlow p b z₀ s) i := by
      simp only [clampedNodVectorField]; congr 2; ext j; exact clampTwo_eq_self (habs j)
    exact heq ▸ hasDerivAt_clampedNodFlow_coord p b z₀ s i
  have htanh : Real.tanh (-2) < -4 / 5 := by
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp4 : (9 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
    have hlt : 4 / 5 < Real.tanh 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
        lt_div_iff₀ (by positivity)]
      have h2pos : 0 < Real.exp 2 := Real.exp_pos 2
      have hsq : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
      nlinarith [mul_le_mul_of_nonneg_right hexp4.le h2pos.le, inv_mul_cancel₀ h2pos.ne']
    linarith [Real.tanh_neg 2]
  have hneg_upper : nodFlow p b z₀ t 0 < -1 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ nodFlow p b z₀ u 0)
      (fun u ↦ nodCompleteVectorField p b (nodFlow p b z₀ u) 0) ht_pos
      (hcont 0).continuousOn (fun u hu ↦ hderiv_unclamped u (Set.Ioo_subset_Icc_self hu) 0)
    have hderiv_c : nodCompleteVectorField p b (nodFlow p b z₀ c) 0 < 0 := by
      have hbd1 : -3 / 2 ≤ nodFlow p 2 z₀ c 0 :=
        hb_eq ▸ (hball_Icc c (Set.Ioo_subset_Icc_self hc) 0).1
      rw [nodCompleteVectorField_apply, nodInput_def, hb_eq]
      change -(1 / 2 : ℝ) * nodFlow p 2 z₀ c 0 +
        Real.tanh (0 * _ * _ + 0 * _ - 1 * 2) < 0
      simp only [zero_mul, add_zero, one_mul, zero_sub]
      linarith [htanh, hbd1]
    have hlt_0 : (nodFlow p b z₀ t 0 - nodFlow p b z₀ 0 0) / (t - 0) < 0 := hslope ▸ hderiv_c
    rcases div_neg_iff.mp hlt_0 with ⟨_, _⟩ | ⟨hnum, _⟩
    · linarith
    · linarith [hz₀_val 0]
  refine ⟨p, ℓ, z₀, t, by simp [countW_def, ℓ], fun hband ↦ ?_, ht_pos,
    fun _ ↦ by norm_num [p, pureEnvParams], fun _ ↦ by simp [p, pureEnvParams],
    fun _ ↦ by simp [p, pureEnvParams], by simp [p, pureEnvParams],
    fun _ ↦ by simp [p, pureEnvParams], fun _ ↦ by simp [p, pureEnvParams],
    fun _ ↦ by simp [z₀], hderiv_unclamped, ?_⟩
  · have := hband.2; rw [himbZ, nashImbalanceBound_of_even (by decide)] at this; norm_num at this
  · rw [abs_of_neg (by linarith)]; linarith

end Lemma2

attribute [nolint defsWithUnderscore] NODParams.damping NODParams.selfWeight NODParams.basalAttn
  NODParams.attnGain NODParams.socialWeight NODParams.envWeight NODParams.adj clampTwo
  clampedNodVectorField nodFlow criticalBasalAttn criticalAttnGain coopMatrix antiCoopMatrix

end Papers.arxiv_2603_27972
