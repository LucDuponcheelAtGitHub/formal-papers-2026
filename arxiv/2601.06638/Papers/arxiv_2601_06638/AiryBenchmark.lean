module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Segura, "A Conservative Log-Size
   Master Equation for Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD
   Inference", arXiv:2601.06638 (v2), https://arxiv.org/abs/2601.06638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.AirySpectral
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2601_06638.InverseAndDictionary

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Airy Half-Line Benchmark and Validation Metrics

This module formalizes Section 11 and Section 10
of Juan J. Segura, *"A Conservative Log-Size Master Equation for Fragmentation PBEs: Jump
Transport, Drift--Diffusion Asymptotics, and PSD Inference"* (`arXiv:2601.06638v2`).

## Main declarations

- `Papers.arxiv_2601_06638.airyScale` and `Papers.arxiv_2601_06638.airyZero`: Airy scale
  parameter `a = (2\mu F / \hbar^2)^{1/3}` and positive roots `a_n > 0` of `\mathrm{Ai}(-a_n) = 0`
  (Section 11.1, lines 456–461).
- `Papers.arxiv_2601_06638.airyHalfLineHamiltonian`,
  `Papers.arxiv_2601_06638.airyHalfLineEigenfun`, and
  `Papers.arxiv_2601_06638.airyHalfLineEigenvalue`: half-line Airy Schrödinger operator
  `H = -(\hbar^2 / (2\mu)) \mathrm{d}^2/\mathrm{d}\xi^2 + F(\xi - \xi_{\min})`
  (`\eqref{eq:airy-halfline}`), shifted Airy eigenfunctions
  `\phi_n(\xi) = \mathcal{N}_n \mathrm{Ai}(a(\xi - \xi_{\min}) - a_n)`,
  and eigenvalues `E_n = (F / a) a_n`.
- `Papers.arxiv_2601_06638.airyHalfLineEigenfun_boundary`,
  `Papers.arxiv_2601_06638.airyHalfLineHamiltonian_eigenfun`,
  `Papers.arxiv_2601_06638.integral_airyHalfLineEigenfun_mul`,
  `Papers.arxiv_2601_06638.airyHalfLineHamiltonian_symmetric`, and
  `Papers.arxiv_2601_06638.airyHalfLineHamiltonian_symmetric_eigenfun`: Dirichlet boundary
  `\phi_n(\xi_{\min}) = 0`, eigenvalue equation `H \phi_n = E_n \phi_n`, full
  `L^2(\xi_{\min}, \infty)` orthonormality, and Hamiltonian symmetry (`\eqref{eq:airy-halfline}`).
- `Papers.arxiv_2601_06638.airyHalfLineEigenfun_groundState_pos`: strict positivity of the
  ground state `\phi_0(\xi) > 0` on `\xi > \xi_{\min}` (Section 11.1, line 461).
- `Papers.arxiv_2601_06638.airyHalfLineNormConst`,
  `Papers.arxiv_2601_06638.airyHalfLinePsd`,
  `Papers.arxiv_2601_06638.airyHalfLinePsd_pos`, and
  `Papers.arxiv_2601_06638.integral_airyHalfLinePsd_eq_one`: normalized ground-state PSD
  `p(\xi) = \phi_0(\xi)^2` satisfying `\int_{\xi_{\min}}^\infty p(\xi) \mathrm{d}\xi = 1`
  (`\eqref{eq:airy-psd}`).
- `Papers.arxiv_2601_06638.reconstructedPotentialPsd_airyHalfLinePsd`: exact recovery of the
  half-line linear confining potential `F(\xi - \xi_{\min})` from `airyHalfLinePsd` via the
  Route II steady inversion formula `\eqref{eq:directV}` (Section 9.2).
- `Papers.arxiv_2601_06638.IsConservativeCtmcGenerator`,
  `Papers.arxiv_2601_06638.ctmcFlow`,
  `Papers.arxiv_2601_06638.triangularJumpCtmcGenerator`,
  `Papers.arxiv_2601_06638.l1Discrepancy`,
  `Papers.arxiv_2601_06638.meanLogSizeDiscrepancy`, and
  `Papers.arxiv_2601_06638.renormalizeMultiplicativeNoise`: Section 10 CTMC discretization,
  exponential semigroup flow, upper-triangular jump generator, discrepancy metrics, and
  multiplicative noise renormalization.

## Source correspondence

- Section 10.1, 10.3–10.5 (, compiled `.tex` lines 361–440)
- Section 11.1 (, compiled `.tex` lines 442–469,
  `\eqref{eq:airy-halfline}`–`\eqref{eq:airy-psd}`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_06638

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 11: Worked synthetic example: Airy-type half-line model -/

/-- Characteristic Airy inverse-length scale `a = (2\mu F / \hbar^2)^{1/3}` (Section 11.1,
line 459). -/
noncomputable def airyScale (ℏ μ F : ℝ) : ℝ := (2 * μ * F / ℏ ^ 2) ^ (1 / 3 : ℝ)

theorem airyScale_def (ℏ μ F : ℝ) :
    airyScale ℏ μ F = (2 * μ * F / ℏ ^ 2) ^ (1 / 3 : ℝ) := by rfl

@[simp, grind =]
theorem airyScale_apply (ℏ μ F : ℝ) :
    airyScale ℏ μ F = (2 * μ * F / ℏ ^ 2) ^ (1 / 3 : ℝ) := by rfl

/-- Strict positivity `a > 0` of the Airy scale parameter for `\hbar > 0`, `\mu > 0`, `F > 0`. -/
theorem airyScale_pos {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F) : 0 < airyScale ℏ μ F :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos zero_lt_two hμ) hF) (pow_pos hℏ 2)) _

/-- Cube identity `a^3 = 2\mu F / \hbar^2` for `\hbar > 0`, `\mu > 0`, `F > 0`. -/
theorem airyScale_cube {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F) :
    (airyScale ℏ μ F) ^ 3 = 2 * μ * F / ℏ ^ 2 := by
  have hpos : 0 ≤ 2 * μ * F / ℏ ^ 2 :=
    (div_pos (mul_pos (mul_pos zero_lt_two hμ) hF) (pow_pos hℏ 2)).le
  rw [airyScale_apply, ← Real.rpow_natCast, ← Real.rpow_mul hpos]; norm_num

/-- `0`-indexed sequence `a_n > 0` (`n \ge 0`) of the positive negated zeros of `\mathrm{Ai}`,
so `\mathrm{Ai}(-a_n) = 0` with ground-state root `a_0 = \mathrm{airyAiNegZero}\ 1`
(Section 11.1, line 461). -/
noncomputable def airyZero (n : ℕ) : ℝ := Real.airyAiNegZero (n + 1)

theorem airyZero_def (n : ℕ) : airyZero n = Real.airyAiNegZero (n + 1) := by rfl

@[simp, grind =]
theorem airyZero_apply (n : ℕ) : airyZero n = Real.airyAiNegZero (n + 1) := by rfl

/-- Strict positivity `a_n > 0` of every Airy zero `airyZero n`. -/
theorem airyZero_pos (n : ℕ) : 0 < airyZero n := Real.airyAiNegZero_pos (Nat.le_add_left 1 n)

/-- Every `a_n = airyZero n` satisfies `\mathrm{Ai}(-a_n) = 0`. -/
theorem airyAi_neg_airyZero (n : ℕ) : Real.airyAi (-airyZero n) = 0 :=
  Real.airyAi_neg_airyAiNegZero (Nat.le_add_left 1 n)

/-- `airyZero` is strictly increasing in the mode index `n`. -/
theorem strictMono_airyZero : StrictMono airyZero :=
  fun _ _ h ↦ Real.strictMono_airyAiNegZero (Nat.add_lt_add_right h 1)

/-- The Airy function `\mathrm{Ai}(z)` has no zeros in the open half-line `(-a_0, \infty)` above
its first negative root `-a_0 = -\mathrm{airyZero}\ 0`. -/
theorem airyAi_ne_zero_of_gt_neg_airyZero_zero {z : ℝ} (hz : -airyZero 0 < z) :
    Real.airyAi z ≠ 0 := by
  intro hzero
  obtain ⟨m, hm1, hm_eq⟩ := (Real.airyAi_neg_eq_zero_iff (-z)).mp (by simpa using hzero)
  have hle : airyZero 0 ≤ Real.airyAiNegZero m := Real.strictMono_airyAiNegZero.monotone hm1
  linarith

/-- Strict positivity `\mathrm{Ai}(z) > 0` on the open half-line `z > -a_0` above the first
negative root `-a_0 = -\mathrm{airyZero}\ 0`. -/
theorem airyAi_pos_of_gt_neg_airyZero_zero {z : ℝ} (hz : -airyZero 0 < z) :
    0 < Real.airyAi z := by
  by_contra! hle
  have hlt : Real.airyAi z < 0 := lt_of_le_of_ne hle (airyAi_ne_zero_of_gt_neg_airyZero_zero hz)
  have hmem : (0 : ℝ) ∈ uIcc (Real.airyAi z) (Real.airyAi 0) :=
    Icc_subset_uIcc ⟨hlt.le, (Real.airyAi_pos_of_nonneg le_rfl).le⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc Real.continuous_airyAi.continuousOn hmem
  exact airyAi_ne_zero_of_gt_neg_airyZero_zero
    (lt_of_lt_of_le (lt_min hz (neg_lt_zero.mpr (airyZero_pos 0))) hu.1) hu0

/-- Half-line Airy Schrödinger operator
`(H \phi)(\xi) = -(\hbar^2 / (2\mu)) \phi''(\xi) + F(\xi - \xi_{\min}) \phi(\xi)`
(`\eqref{eq:airy-halfline}`). -/
noncomputable def airyHalfLineHamiltonian (ℏ μ F ξ_min : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(ℏ ^ 2 / (2 * μ)) * deriv (deriv φ) ξ + F * (ξ - ξ_min) * φ ξ

theorem airyHalfLineHamiltonian_def (ℏ μ F ξ_min : ℝ) (φ : ℝ → ℝ) :
    airyHalfLineHamiltonian ℏ μ F ξ_min φ =
      fun ξ ↦ -(ℏ ^ 2 / (2 * μ)) * deriv (deriv φ) ξ + F * (ξ - ξ_min) * φ ξ := by rfl

@[simp, grind =]
theorem airyHalfLineHamiltonian_apply (ℏ μ F ξ_min : ℝ) (φ : ℝ → ℝ) (ξ : ℝ) :
    airyHalfLineHamiltonian ℏ μ F ξ_min φ ξ =
      -(ℏ ^ 2 / (2 * μ)) * deriv (deriv φ) ξ + F * (ξ - ξ_min) * φ ξ := by rfl

/-- Shifted Airy eigenfunction
`\phi_n(\xi) = \mathcal{N}_n \mathrm{Ai}(a(\xi - \xi_{\min}) - a_n)` on `[\xi_{\min}, \infty)`
(Section 11.1, line 457). -/
noncomputable def airyHalfLineEigenfun (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ) (ξ : ℝ) : ℝ :=
  N_n * Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n)

theorem airyHalfLineEigenfun_def (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ) :
    airyHalfLineEigenfun ℏ μ F ξ_min n N_n =
      fun ξ ↦ N_n * Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n) := by rfl

@[simp, grind =]
theorem airyHalfLineEigenfun_apply (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ) (ξ : ℝ) :
    airyHalfLineEigenfun ℏ μ F ξ_min n N_n ξ =
      N_n * Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n) := by rfl

/-- Eigenvalue `E_n = (F / a) a_n` of the `n`-th half-line Airy eigenfunction
`airyHalfLineEigenfun` under `airyHalfLineHamiltonian`. -/
noncomputable def airyHalfLineEigenvalue (ℏ μ F : ℝ) (n : ℕ) : ℝ :=
    (F / airyScale ℏ μ F) * airyZero n

theorem airyHalfLineEigenvalue_def (ℏ μ F : ℝ) (n : ℕ) :
    airyHalfLineEigenvalue ℏ μ F n = (F / airyScale ℏ μ F) * airyZero n := by rfl

@[simp, grind =]
theorem airyHalfLineEigenvalue_apply (ℏ μ F : ℝ) (n : ℕ) :
    airyHalfLineEigenvalue ℏ μ F n = (F / airyScale ℏ μ F) * airyZero n := by rfl

/-- Strict positivity `E_n > 0` of the half-line Airy eigenvalues for `\hbar, \mu, F > 0`. -/
theorem airyHalfLineEigenvalue_pos {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F) (n : ℕ) :
    0 < airyHalfLineEigenvalue ℏ μ F n :=
  mul_pos (div_pos hF (airyScale_pos hℏ hμ hF)) (airyZero_pos n)

/-- Dirichlet boundary condition `\phi_n(\xi_{\min}) = 0` (Section 11.1, line 454). -/
theorem airyHalfLineEigenfun_boundary (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ) :
    airyHalfLineEigenfun ℏ μ F ξ_min n N_n ξ_min = 0 := by simp [airyHalfLineEigenfun_apply]

private lemma hasDerivAt_airyHalfLineEigenfun (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ) (ξ : ℝ) :
    HasDerivAt (airyHalfLineEigenfun ℏ μ F ξ_min n N_n)
      (N_n * airyScale ℏ μ F *
        deriv Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n)) ξ := by
  set a : ℝ := airyScale ℏ μ F
  have haff : HasDerivAt (fun η : ℝ ↦ a * (η - ξ_min) - airyZero n) a ξ := by
    simpa using (((hasDerivAt_id ξ).sub_const ξ_min).const_mul a).sub_const (airyZero n)
  exact (((Real.differentiable_airyAi _).hasDerivAt.comp ξ haff).const_mul N_n).congr_deriv
    (by ring)

/-- Differentiability of `airyHalfLineEigenfun ℏ μ F ξ_min n N_n` on `\mathbb{R}`. -/
theorem differentiable_airyHalfLineEigenfun (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ) :
    Differentiable ℝ (airyHalfLineEigenfun ℏ μ F ξ_min n N_n) :=
  fun ξ ↦ (hasDerivAt_airyHalfLineEigenfun ℏ μ F ξ_min n N_n ξ).differentiableAt

private lemma differentiable_deriv_airyAi_local : Differentiable ℝ (deriv Real.airyAi) := by
  simpa only [iteratedDeriv_one] using
    Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

private lemma hasDerivAt_deriv_airyHalfLineEigenfun (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ)
    (ξ : ℝ) :
    HasDerivAt (deriv (airyHalfLineEigenfun ℏ μ F ξ_min n N_n))
      (N_n * (airyScale ℏ μ F) ^ 2 *
        (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n) *
        Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n)) ξ := by
  set a : ℝ := airyScale ℏ μ F
  have hd1 : deriv (airyHalfLineEigenfun ℏ μ F ξ_min n N_n) =
      fun η ↦ (N_n * a) * deriv Real.airyAi (a * (η - ξ_min) - airyZero n) := by
    ext η; rw [(hasDerivAt_airyHalfLineEigenfun ℏ μ F ξ_min n N_n η).deriv]
  rw [hd1]
  have haff : HasDerivAt (fun η : ℝ ↦ a * (η - ξ_min) - airyZero n) a ξ := by
    simpa using (((hasDerivAt_id ξ).sub_const ξ_min).const_mul a).sub_const (airyZero n)
  refine (((differentiable_deriv_airyAi_local _).hasDerivAt.comp ξ haff).const_mul
    (N_n * a)).congr_deriv ?_
  rw [Real.deriv_deriv_airyAi]; ring

/-- Differentiability of `deriv (airyHalfLineEigenfun ℏ μ F ξ_min n N_n)` on `\mathbb{R}`. -/
theorem differentiable_deriv_airyHalfLineEigenfun (ℏ μ F ξ_min : ℝ) (n : ℕ) (N_n : ℝ) :
    Differentiable ℝ (deriv (airyHalfLineEigenfun ℏ μ F ξ_min n N_n)) :=
  fun ξ ↦ (hasDerivAt_deriv_airyHalfLineEigenfun ℏ μ F ξ_min n N_n ξ).differentiableAt

/-- Each shifted Airy function `\phi_n(\xi) = \mathcal{N}_n \mathrm{Ai}(a(\xi - \xi_{\min}) - a_n)`
is an exact eigenfunction of the half-line Airy Hamiltonian `\eqref{eq:airy-halfline}` with
eigenvalue `E_n = (F / a) a_n` (Section 11.1, lines 449–460). -/
theorem airyHalfLineHamiltonian_eigenfun {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F)
    (ξ_min : ℝ) (n : ℕ) (N_n : ℝ) (ξ : ℝ) :
    airyHalfLineHamiltonian ℏ μ F ξ_min (airyHalfLineEigenfun ℏ μ F ξ_min n N_n) ξ =
      airyHalfLineEigenvalue ℏ μ F n * airyHalfLineEigenfun ℏ μ F ξ_min n N_n ξ := by
  simp only [airyHalfLineHamiltonian_apply, airyHalfLineEigenvalue_apply]
  rw [(hasDerivAt_deriv_airyHalfLineEigenfun ℏ μ F ξ_min n N_n ξ).deriv]
  simp only [airyHalfLineEigenfun_apply]
  set a : ℝ := airyScale ℏ μ F
  have ha_pos : 0 < a := airyScale_pos hℏ hμ hF
  have ha_cube : a ^ 3 = 2 * μ * F / ℏ ^ 2 := airyScale_cube hℏ hμ hF
  have hcoeff1 : (ℏ ^ 2 / (2 * μ)) * a ^ 3 = F := by
    rw [ha_cube]; field_simp [(mul_pos zero_lt_two hμ).ne', (pow_pos hℏ 2).ne']
  have hcoeff2 : (ℏ ^ 2 / (2 * μ)) * a ^ 2 = F / a := by
    rw [eq_div_iff ha_pos.ne']; linear_combination hcoeff1
  linear_combination -(N_n * Real.airyAi (a * (ξ - ξ_min) - airyZero n) * (ξ - ξ_min)) * hcoeff1 +
    (N_n * Real.airyAi (a * (ξ - ξ_min) - airyZero n) * airyZero n) * hcoeff2

/-- Strict positivity of the ground-state eigenfunction `\phi_0(\xi) > 0` for all `\xi > \xi_{\min}`
when `\mathcal{N}_0 > 0` (Section 11.1, line 461). -/
theorem airyHalfLineEigenfun_groundState_pos {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F)
    (ξ_min : ℝ) {N₀ : ℝ} (hN₀ : 0 < N₀) {ξ : ℝ} (hξ : ξ_min < ξ) :
    0 < airyHalfLineEigenfun ℏ μ F ξ_min 0 N₀ ξ := by
  rw [airyHalfLineEigenfun_apply]
  refine mul_pos hN₀ (airyAi_pos_of_gt_neg_airyZero_zero ?_)
  linarith [mul_pos (airyScale_pos hℏ hμ hF) (sub_pos.mpr hξ)]

/-- Unnormalized half-line Airy mode `u_n(\xi) = \mathrm{Ai}(a(\xi - \xi_{\min}) - a_n)`. -/
noncomputable def airyHalfLineUnnormMode (ℏ μ F ξ_min : ℝ) (n : ℕ) (ξ : ℝ) : ℝ :=
  Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n)

theorem airyHalfLineUnnormMode_def (ℏ μ F ξ_min : ℝ) (n : ℕ) :
    airyHalfLineUnnormMode ℏ μ F ξ_min n =
      fun ξ ↦ Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n) := by rfl

@[simp, grind =]
theorem airyHalfLineUnnormMode_apply (ℏ μ F ξ_min : ℝ) (n : ℕ) (ξ : ℝ) :
    airyHalfLineUnnormMode ℏ μ F ξ_min n ξ =
      Real.airyAi (airyScale ℏ μ F * (ξ - ξ_min) - airyZero n) := by rfl

/-- Normalization constant `\mathcal{N}_n` for the `n`-th half-line Airy mode on
`(\xi_{\min}, \infty)`:
`(\int_{\xi_{\min}}^\infty \mathrm{Ai}(a(\xi - \xi_{\min}) - a_n)^2 \mathrm{d}\xi)^{-1/2}`
(Section 11.1, lines 457–465). -/
noncomputable def airyHalfLineNormConst (ℏ μ F ξ_min : ℝ) (n : ℕ) : ℝ :=
  (∫ ξ in Ioi ξ_min, (airyHalfLineUnnormMode ℏ μ F ξ_min n ξ) ^ 2) ^ (-1 / 2 : ℝ)

theorem airyHalfLineNormConst_def (ℏ μ F ξ_min : ℝ) (n : ℕ) :
    airyHalfLineNormConst ℏ μ F ξ_min n =
      (∫ ξ in Ioi ξ_min, (airyHalfLineUnnormMode ℏ μ F ξ_min n ξ) ^ 2) ^ (-1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem airyHalfLineNormConst_apply (ℏ μ F ξ_min : ℝ) (n : ℕ) :
    airyHalfLineNormConst ℏ μ F ξ_min n =
      (∫ ξ in Ioi ξ_min, (airyHalfLineUnnormMode ℏ μ F ξ_min n ξ) ^ 2) ^ (-1 / 2 : ℝ) := by rfl

private lemma setIntegral_Ioi_add_left (f : ℝ → ℝ) (ξ_min : ℝ) :
    (∫ ξ in Ioi ξ_min, f ξ) = ∫ ζ in Ioi (0 : ℝ), f (ξ_min + ζ) := by
  have himg_set : (fun ζ : ℝ ↦ ξ_min + ζ) '' Ioi 0 = Ioi ξ_min := by
    ext ξ; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨ζ, hζ, h⟩ ↦ by linarith, fun hξ ↦ ⟨ξ - ξ_min, sub_pos.mpr hξ, by ring⟩⟩
  have hmono : MonotoneOn (fun ζ : ℝ ↦ ξ_min + ζ) (Ioi 0) := fun _ _ _ _ hab ↦ by linarith
  have hderiv : ∀ ζ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ ξ_min + t) 1 (Ioi 0) ζ :=
    fun ζ _ ↦ ((hasDerivAt_id ζ).const_add ξ_min).hasDerivWithinAt
  have himg := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hderiv hmono f
  rw [himg_set] at himg; simpa only [one_smul] using himg

private lemma integral_airyHalfLineUnnormMode_sq_eq (ℏ μ F ξ_min : ℝ) (n : ℕ) :
    (∫ ξ in Ioi ξ_min, (airyHalfLineUnnormMode ℏ μ F ξ_min n ξ) ^ 2) =
      (1 / 2 : ℝ) *
        ∫ ζ : ℝ, (Real.airySchrodingerUnnormEigenfun (2 * μ * F / ℏ ^ 2) (2 * n + 2) ζ) ^ 2 := by
  set κ : ℝ := 2 * μ * F / ℏ ^ 2
  rw [setIntegral_Ioi_add_left]
  have hcongr : (∫ ζ in Ioi (0 : ℝ), (airyHalfLineUnnormMode ℏ μ F ξ_min n (ξ_min + ζ)) ^ 2) =
      ∫ ζ in Ioi (0 : ℝ), (Real.airyHalfProfile κ (2 * n + 2) ζ) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun ζ _ ↦ by
      simp only [airyHalfLineUnnormMode_apply, Real.airyHalfProfile_def, add_sub_cancel_left,
        airyScale_apply, airyZero_apply, Real.airySpectralZero_two_mul_add_two, κ]
  have hfun : (fun ζ : ℝ ↦ (Real.airySchrodingerUnnormEigenfun κ (2 * n + 2) ζ) ^ 2) =
      fun ζ : ℝ ↦ (Real.airyHalfProfile κ (2 * n + 2) |ζ|) ^ 2 := by
    ext ζ; rw [Real.airySchrodingerUnnormEigenfun_def]
    by_cases hζ : 0 ≤ ζ
    · simp [hζ, abs_of_nonneg hζ]
    · simp [hζ, abs_of_neg (not_le.mp hζ)]
  rw [hcongr, hfun, integral_comp_abs (f := fun t ↦ (Real.airyHalfProfile κ (2 * n + 2) t) ^ 2)]
  ring

/-- Strict positivity of the half-line `L^2(\xi_{\min}, \infty)` energy
`\int_{\xi_{\min}}^\infty \mathrm{Ai}(a(\xi - \xi_{\min}) - a_n)^2 \mathrm{d}\xi > 0` for
`\hbar, \mu, F > 0`. -/
theorem integral_airyHalfLineUnnormMode_sq_pos {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ)
    (hF : 0 < F) (ξ_min : ℝ) (n : ℕ) :
    0 < ∫ ξ in Ioi ξ_min, (airyHalfLineUnnormMode ℏ μ F ξ_min n ξ) ^ 2 := by
  rw [integral_airyHalfLineUnnormMode_sq_eq]
  exact mul_pos (by norm_num) (Real.integral_airySchrodingerUnnormEigenfun_sq_pos
    (div_pos (mul_pos (mul_pos zero_lt_two hμ) hF) (pow_pos hℏ 2)) (by omega))

/-- Strict positivity `\mathcal{N}_n > 0` of the half-line Airy normalization constant for
`\hbar, \mu, F > 0`. -/
theorem airyHalfLineNormConst_pos {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F)
    (ξ_min : ℝ) (n : ℕ) : 0 < airyHalfLineNormConst ℏ μ F ξ_min n := by
  rw [airyHalfLineNormConst_apply]
  exact Real.rpow_pos_of_pos (integral_airyHalfLineUnnormMode_sq_pos hℏ hμ hF ξ_min n) _

/-- Ground-state Airy half-line particle size distribution `p(\xi) = \phi_0(\xi)^2` on
`(\xi_{\min}, \infty)` (`\eqref{eq:airy-psd}`, lines 462–465). -/
noncomputable def airyHalfLinePsd (ℏ μ F ξ_min : ℝ) (ξ : ℝ) : ℝ :=
  (airyHalfLineEigenfun ℏ μ F ξ_min 0 (airyHalfLineNormConst ℏ μ F ξ_min 0) ξ) ^ 2

theorem airyHalfLinePsd_def (ℏ μ F ξ_min : ℝ) :
    airyHalfLinePsd ℏ μ F ξ_min = fun ξ ↦
      (airyHalfLineEigenfun ℏ μ F ξ_min 0 (airyHalfLineNormConst ℏ μ F ξ_min 0) ξ) ^ 2 := by rfl

@[simp, grind =]
theorem airyHalfLinePsd_apply (ℏ μ F ξ_min : ℝ) (ξ : ℝ) :
    airyHalfLinePsd ℏ μ F ξ_min ξ =
      (airyHalfLineEigenfun ℏ μ F ξ_min 0 (airyHalfLineNormConst ℏ μ F ξ_min 0) ξ) ^ 2 := by rfl

/-- Strict positivity `p(\xi) > 0` of the Airy half-line ground-state PSD for all
`\xi > \xi_{\min}` (`\hbar, \mu, F > 0`). -/
theorem airyHalfLinePsd_pos {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F)
    (ξ_min : ℝ) {ξ : ℝ} (hξ : ξ_min < ξ) : 0 < airyHalfLinePsd ℏ μ F ξ_min ξ := by
  rw [airyHalfLinePsd_apply]
  exact sq_pos_of_pos (airyHalfLineEigenfun_groundState_pos hℏ hμ hF ξ_min
    (airyHalfLineNormConst_pos hℏ hμ hF ξ_min 0) hξ)

/-- Unit normalization `\int_{\xi_{\min}}^\infty p(\xi) \mathrm{d}\xi = 1` of the Airy half-line
ground-state PSD `p(\xi) = \phi_0(\xi)^2` (`\eqref{eq:airy-psd}`, lines 462–465). -/
theorem integral_airyHalfLinePsd_eq_one {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ) (hF : 0 < F)
    (ξ_min : ℝ) :
    (∫ ξ in Ioi ξ_min, airyHalfLinePsd ℏ μ F ξ_min ξ) = 1 := by
  set I : ℝ := ∫ ξ in Ioi ξ_min, (airyHalfLineUnnormMode ℏ μ F ξ_min 0 ξ) ^ 2
  have hI : 0 < I := integral_airyHalfLineUnnormMode_sq_pos hℏ hμ hF ξ_min 0
  have hfun : (fun ξ ↦ airyHalfLinePsd ℏ μ F ξ_min ξ) =
      fun ξ ↦ (airyHalfLineNormConst ℏ μ F ξ_min 0) ^ 2 *
        (airyHalfLineUnnormMode ℏ μ F ξ_min 0 ξ) ^ 2 := by
    ext ξ; simp only [airyHalfLinePsd_apply, airyHalfLineEigenfun_apply,
      airyHalfLineUnnormMode_apply]
    ring
  rw [hfun, integral_const_mul]
  change (I ^ (-1 / 2 : ℝ)) ^ 2 * I = 1
  rw [← Real.rpow_natCast (I ^ (-1 / 2 : ℝ)), ← Real.rpow_mul hI.le,
    show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ hI.ne']

/-- Exact Route II inverse recovery on the Airy half-line benchmark (connecting Section 9.2
`\eqref{eq:directV}` and Section 11.1 `\eqref{eq:airy-halfline}`–`\eqref{eq:airy-psd}`): for every
`\xi > \xi_{\min}`, applying `reconstructedPotentialPsd` to the ground-state PSD
`airyHalfLinePsd ℏ μ F ξ_min` with ground-state energy `E_0 = airyHalfLineEigenvalue ℏ μ F 0`
reconstructs the linear confining potential `F(\xi - \xi_{\min})`. -/
theorem reconstructedPotentialPsd_airyHalfLinePsd {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ)
    (hF : 0 < F) (ξ_min : ℝ) {ξ : ℝ} (hξ : ξ_min < ξ) :
    reconstructedPotentialPsd ℏ μ (airyHalfLineEigenvalue ℏ μ F 0)
        (airyHalfLinePsd ℏ μ F ξ_min) ξ =
      F * (ξ - ξ_min) := by
  set N₀ : ℝ := airyHalfLineNormConst ℏ μ F ξ_min 0
  set φ₀ : ℝ → ℝ := airyHalfLineEigenfun ℏ μ F ξ_min 0 N₀
  have hφ₀_pos : 0 < φ₀ ξ :=
    airyHalfLineEigenfun_groundState_pos hℏ hμ hF ξ_min
      (airyHalfLineNormConst_pos hℏ hμ hF ξ_min 0) hξ
  have hpsd_eq : airyHalfLinePsd ℏ μ F ξ_min = fun η ↦ 1 * (φ₀ η) ^ 2 := by
    ext η; simp [airyHalfLinePsd_apply, φ₀, N₀]
  rw [hpsd_eq]
  exact (eq_reconstructedPotentialPsd_of_schrodinger ℏ μ (airyHalfLineEigenvalue ℏ μ F 0) 1
    one_ne_zero (fun η ↦ F * (η - ξ_min))
    (differentiable_airyHalfLineEigenfun ℏ μ F ξ_min 0 N₀) hφ₀_pos.ne'
    (differentiable_deriv_airyHalfLineEigenfun ℏ μ F ξ_min 0 N₀ ξ)
    (airyHalfLineHamiltonian_eigenfun hℏ hμ hF ξ_min 0 N₀ ξ)).symm

/-- Identification of the half-line normalization constant `\mathcal{N}_n` with
`\sqrt{2}` times the full-line Airy Schrödinger normalization constant for mode `2n + 2`
at `\kappa = 2\mu F / \hbar^2` (Section 11.1). -/
theorem airyHalfLineNormConst_eq_sqrt_two_mul (ℏ μ F ξ_min : ℝ) (n : ℕ) :
    airyHalfLineNormConst ℏ μ F ξ_min n =
      Real.sqrt 2 * Real.airySchrodingerNormConst (2 * μ * F / ℏ ^ 2) (2 * n + 2) := by
  set I_full : ℝ :=
    ∫ ζ : ℝ, (Real.airySchrodingerUnnormEigenfun (2 * μ * F / ℏ ^ 2) (2 * n + 2) ζ) ^ 2
  rw [airyHalfLineNormConst_apply, Real.airySchrodingerNormConst_def,
    integral_airyHalfLineUnnormMode_sq_eq]
  change ((1 / 2 : ℝ) * I_full) ^ (-1 / 2 : ℝ) = Real.sqrt 2 * I_full ^ (-1 / 2 : ℝ)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (integral_nonneg fun _ ↦ sq_nonneg _),
    one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num),
    show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

/-- Identification of the shifted half-line eigenfunction `\phi_n(\xi_{\min} + \zeta)` on
`\zeta \ge 0` with `\sqrt{2}` times the odd-parity full-line Airy Schrödinger eigenfunction
`w_{2n+2}(\zeta)` at `\kappa = 2\mu F / \hbar^2` (Section 11.1). -/
theorem airyHalfLineEigenfun_add_eq_sqrt_two_mul (ℏ μ F ξ_min : ℝ) (n : ℕ) {ζ : ℝ}
    (hζ : 0 ≤ ζ) :
    airyHalfLineEigenfun ℏ μ F ξ_min n (airyHalfLineNormConst ℏ μ F ξ_min n) (ξ_min + ζ) =
      Real.sqrt 2 * Real.airySchrodingerEigenfun (2 * μ * F / ℏ ^ 2) (2 * n + 2) ζ := by
  rw [airyHalfLineEigenfun_apply, airyHalfLineNormConst_eq_sqrt_two_mul,
    Real.airySchrodingerEigenfun_def, Real.airySchrodingerUnnormEigenfun_def]
  simp only [hζ, ↓reduceIte, Real.airyHalfProfile_def, add_sub_cancel_left, airyScale_apply,
    airyZero_apply, Real.airySpectralZero_two_mul_add_two]
  ring

/-- `L^2(\xi_{\min}, \infty)` integrability of products of normalized half-line Airy
eigenfunctions `\phi_j \phi_k` for `\hbar, \mu, F > 0` (Section 11.1). -/
theorem integrableOn_airyHalfLineEigenfun_mul {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ)
    (hF : 0 < F) (ξ_min : ℝ) (j k : ℕ) :
    IntegrableOn
      (fun ξ ↦
        airyHalfLineEigenfun ℏ μ F ξ_min j (airyHalfLineNormConst ℏ μ F ξ_min j) ξ *
          airyHalfLineEigenfun ℏ μ F ξ_min k (airyHalfLineNormConst ℏ μ F ξ_min k) ξ)
      (Ioi ξ_min) := by
  set κ : ℝ := 2 * μ * F / ℏ ^ 2
  have hκ : 0 < κ := div_pos (mul_pos (mul_pos zero_lt_two hμ) hF) (pow_pos hℏ 2)
  have hpre : ((fun ζ : ℝ ↦ ξ_min + ζ) ⁻¹' Ioi ξ_min) = Ioi 0 := by ext ζ; simp
  rw [← (measurePreserving_add_left volume ξ_min).integrableOn_comp_preimage
    (Homeomorph.addLeft ξ_min).measurableEmbedding, hpre]
  refine (((Real.integrable_airySchrodingerEigenfun_mul hκ (by omega : 1 ≤ 2 * j + 2)
    (by omega : 1 ≤ 2 * k + 2)).const_mul 2).integrableOn).congr_fun (fun ζ hζ ↦ ?_)
    measurableSet_Ioi
  dsimp only [Function.comp_apply]
  rw [airyHalfLineEigenfun_add_eq_sqrt_two_mul ℏ μ F ξ_min j (mem_Ioi.mp hζ).le,
    airyHalfLineEigenfun_add_eq_sqrt_two_mul ℏ μ F ξ_min k (mem_Ioi.mp hζ).le]
  calc
    2 * (Real.airySchrodingerEigenfun κ (2 * j + 2) ζ *
        Real.airySchrodingerEigenfun κ (2 * k + 2) ζ) =
      (Real.sqrt 2 * Real.sqrt 2) * (Real.airySchrodingerEigenfun κ (2 * j + 2) ζ *
        Real.airySchrodingerEigenfun κ (2 * k + 2) ζ) := by rw [Real.mul_self_sqrt (by norm_num)]
    _ = _ := by ring

/-- Full `L^2(\xi_{\min}, \infty)` orthonormality
`\int_{\xi_{\min}}^\infty \phi_j(\xi) \phi_k(\xi) \mathrm{d}\xi = \delta_{j k}`
for normalized half-line Airy eigenfunctions with `\hbar, \mu, F > 0` (Section 11.1). -/
theorem integral_airyHalfLineEigenfun_mul {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ)
    (hF : 0 < F) (ξ_min : ℝ) (j k : ℕ) :
    (∫ ξ in Ioi ξ_min,
      airyHalfLineEigenfun ℏ μ F ξ_min j (airyHalfLineNormConst ℏ μ F ξ_min j) ξ *
        airyHalfLineEigenfun ℏ μ F ξ_min k (airyHalfLineNormConst ℏ μ F ξ_min k) ξ) =
      if j = k then 1 else 0 := by
  set κ : ℝ := 2 * μ * F / ℏ ^ 2
  have hκ : 0 < κ := div_pos (mul_pos (mul_pos zero_lt_two hμ) hF) (pow_pos hℏ 2)
  set g : ℝ → ℝ := fun ζ ↦
    Real.airySchrodingerEigenfun κ (2 * j + 2) ζ * Real.airySchrodingerEigenfun κ (2 * k + 2) ζ
  rw [setIntegral_Ioi_add_left]
  have hcongr : (∫ ζ in Ioi (0 : ℝ),
        airyHalfLineEigenfun ℏ μ F ξ_min j (airyHalfLineNormConst ℏ μ F ξ_min j) (ξ_min + ζ) *
          airyHalfLineEigenfun ℏ μ F ξ_min k
            (airyHalfLineNormConst ℏ μ F ξ_min k) (ξ_min + ζ)) =
      2 * ∫ ζ in Ioi (0 : ℝ), g ζ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ ?_
    rw [airyHalfLineEigenfun_add_eq_sqrt_two_mul ℏ μ F ξ_min j (mem_Ioi.mp hζ).le,
      airyHalfLineEigenfun_add_eq_sqrt_two_mul ℏ μ F ξ_min k (mem_Ioi.mp hζ).le]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc _ = (Real.sqrt 2 * Real.sqrt 2) * g ζ := by dsimp only [g]; ring
      _ = 2 * g ζ := by rw [hsq]
  have hg_even : ∀ ζ : ℝ, g (-ζ) = g ζ := fun ζ ↦ by
    simp only [g, Real.airySchrodingerEigenfun_odd_of_even κ (by omega : 1 ≤ 2 * j + 2)
      ⟨j + 1, by omega⟩, Real.airySchrodingerEigenfun_odd_of_even κ (by omega : 1 ≤ 2 * k + 2)
      ⟨k + 1, by omega⟩]; ring
  have hg_int : Integrable g := Real.integrable_airySchrodingerEigenfun_mul hκ
    (by omega : 1 ≤ 2 * j + 2) (by omega : 1 ≤ 2 * k + 2)
  have hsplit : (∫ ζ in Iic (0 : ℝ), g ζ) + (∫ ζ in Ioi (0 : ℝ), g ζ) = ∫ ζ : ℝ, g ζ :=
    intervalIntegral.integral_Iic_add_Ioi hg_int.integrableOn hg_int.integrableOn
  have hiic : (∫ ζ in Iic (0 : ℝ), g ζ) = ∫ ζ in Ioi (0 : ℝ), g ζ := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) g
    rw [neg_zero] at h1
    exact h1.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun ζ _ ↦ hg_even ζ)
  have hfull : (∫ ζ : ℝ, g ζ) = if j = k then 1 else 0 := by
    simpa only [g, show (2 * j + 2 = 2 * k + 2) ↔ (j = k) by omega] using
      Real.integral_airySchrodingerEigenfun_mul hκ (by omega : 1 ≤ 2 * j + 2)
        (by omega : 1 ≤ 2 * k + 2)
  linarith

/-- Symmetry of the half-line Airy Hamiltonian `H` on `C^2` functions satisfying the Dirichlet
boundary condition `u(\xi_{\min}) = v(\xi_{\min}) = 0` and Wronskian decay at `+\infty`
(Section 11.1, `\eqref{eq:airy-halfline}`). -/
theorem airyHalfLineHamiltonian_symmetric (ℏ μ F ξ_min : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hu0 : u ξ_min = 0) (hv0 : v ξ_min = 0)
    (hdecay : Tendsto (fun ξ ↦ u ξ * deriv v ξ - deriv u ξ * v ξ) atTop (𝓝 0))
    (hint_uv : IntegrableOn (fun ξ ↦ airyHalfLineHamiltonian ℏ μ F ξ_min u ξ * v ξ) (Ioi ξ_min))
    (hint_vu : IntegrableOn (fun ξ ↦ u ξ * airyHalfLineHamiltonian ℏ μ F ξ_min v ξ) (Ioi ξ_min))
    (hint_W :
      IntegrableOn (fun ξ ↦ deriv (fun t ↦ u t * deriv v t - deriv u t * v t) ξ) (Ioi ξ_min)) :
    (∫ ξ in Ioi ξ_min, airyHalfLineHamiltonian ℏ μ F ξ_min u ξ * v ξ) =
      ∫ ξ in Ioi ξ_min, u ξ * airyHalfLineHamiltonian ℏ μ F ξ_min v ξ := by
  set W : ℝ → ℝ := fun t ↦ u t * deriv v t - deriv u t * v t
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hu.differentiable_iteratedDeriv 1 (by norm_num)
  have hv2 : Differentiable ℝ (deriv v) := by
    simpa only [iteratedDeriv_one] using hv.differentiable_iteratedDeriv 1 (by norm_num)
  have hW_deriv : ∀ ξ : ℝ, HasDerivAt W (u ξ * deriv (deriv v) ξ - deriv (deriv u) ξ * v ξ) ξ :=
    fun ξ ↦ (((hu.differentiable (by norm_num) ξ).hasDerivAt.mul (hv2 ξ).hasDerivAt).sub
      ((hu2 ξ).hasDerivAt.mul (hv.differentiable (by norm_num) ξ).hasDerivAt)).congr_deriv
      (by ring)
  have hint_W' : IntegrableOn (fun ξ ↦ u ξ * deriv (deriv v) ξ - deriv (deriv u) ξ * v ξ)
      (Ioi ξ_min) := hint_W.congr_fun (fun ξ _ ↦ (hW_deriv ξ).deriv) measurableSet_Ioi
  have hW_int : (∫ ξ in Ioi ξ_min, u ξ * deriv (deriv v) ξ - deriv (deriv u) ξ * v ξ) = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun ξ _ ↦ hW_deriv ξ) hint_W' hdecay]
    simp [W, hu0, hv0]
  have hpt : (fun ξ ↦ airyHalfLineHamiltonian ℏ μ F ξ_min u ξ * v ξ -
        u ξ * airyHalfLineHamiltonian ℏ μ F ξ_min v ξ) =
      fun ξ ↦ (ℏ ^ 2 / (2 * μ)) * (u ξ * deriv (deriv v) ξ - deriv (deriv u) ξ * v ξ) := by
    ext ξ; simp only [airyHalfLineHamiltonian_apply]; ring
  have hsub := congr_arg (fun f ↦ ∫ ξ in Ioi ξ_min, f ξ) hpt
  rw [integral_sub hint_uv hint_vu, integral_const_mul, hW_int, mul_zero] at hsub; linarith

/-- Symmetry of `airyHalfLineHamiltonian` on the normalized half-line Airy eigenfunctions
`\phi_j, \phi_k` for `\hbar, \mu, F > 0` (Section 11.1, `\eqref{eq:airy-halfline}`). -/
theorem airyHalfLineHamiltonian_symmetric_eigenfun {ℏ μ F : ℝ} (hℏ : 0 < ℏ) (hμ : 0 < μ)
    (hF : 0 < F) (ξ_min : ℝ) (j k : ℕ) :
    (∫ ξ in Ioi ξ_min,
      airyHalfLineHamiltonian ℏ μ F ξ_min
        (airyHalfLineEigenfun ℏ μ F ξ_min j (airyHalfLineNormConst ℏ μ F ξ_min j)) ξ *
        airyHalfLineEigenfun ℏ μ F ξ_min k (airyHalfLineNormConst ℏ μ F ξ_min k) ξ) =
      ∫ ξ in Ioi ξ_min,
        airyHalfLineEigenfun ℏ μ F ξ_min j (airyHalfLineNormConst ℏ μ F ξ_min j) ξ *
          airyHalfLineHamiltonian ℏ μ F ξ_min
            (airyHalfLineEigenfun ℏ μ F ξ_min k (airyHalfLineNormConst ℏ μ F ξ_min k)) ξ := by
  set φ := fun m ξ ↦
    airyHalfLineEigenfun ℏ μ F ξ_min m (airyHalfLineNormConst ℏ μ F ξ_min m) ξ
  have hlhs : (∫ ξ in Ioi ξ_min, airyHalfLineHamiltonian ℏ μ F ξ_min (φ j) ξ * φ k ξ) =
      airyHalfLineEigenvalue ℏ μ F j * ∫ ξ in Ioi ξ_min, φ j ξ * φ k ξ := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ by
      rw [airyHalfLineHamiltonian_eigenfun hℏ hμ hF ξ_min j _ ξ]; ring
  have hrhs : (∫ ξ in Ioi ξ_min, φ j ξ * airyHalfLineHamiltonian ℏ μ F ξ_min (φ k) ξ) =
      airyHalfLineEigenvalue ℏ μ F k * ∫ ξ in Ioi ξ_min, φ j ξ * φ k ξ := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ by
      rw [airyHalfLineHamiltonian_eigenfun hℏ hμ hF ξ_min k _ ξ]; ring
  rw [hlhs, hrhs, integral_airyHalfLineEigenfun_mul hℏ hμ hF ξ_min j k]
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [hjk]

/-! ### Section 10: CTMC discretization and discrepancy metrics -/

/-- Conservative continuous-time Markov chain (CTMC) generator matrix `Q` on a finite log-size
grid: column sums vanish (`\sum_i Q_{i j} = 0`) and off-diagonal rates are nonnegative
(`Q_{i j} \ge 0` for `i \ne j`, Section 10.1, lines 366–368). -/
def IsConservativeCtmcGenerator {m : Type*} [Fintype m] (Q : Matrix m m ℝ) : Prop :=
  (∀ j : m, ∑ i : m, Q i j = 0) ∧ ∀ i j : m, i ≠ j → 0 ≤ Q i j

theorem isConservativeCtmcGenerator_def {m : Type*} [Fintype m] (Q : Matrix m m ℝ) :
    IsConservativeCtmcGenerator Q ↔
      (∀ j : m, ∑ i : m, Q i j = 0) ∧ ∀ i j : m, i ≠ j → 0 ≤ Q i j := by rfl

@[simp, grind =]
theorem isConservativeCtmcGenerator_iff {m : Type*} [Fintype m] (Q : Matrix m m ℝ) :
    IsConservativeCtmcGenerator Q ↔
      (∀ j : m, ∑ i : m, Q i j = 0) ∧ ∀ i j : m, i ≠ j → 0 ≤ Q i j := by rfl

/-- Discrete mass conservation for any CTMC generator `Q` with zero column sums:
`\sum_i (Q p)_i = 0` for every bin-mass vector `p` (Section 10.1, line 368). -/
theorem sum_mulVec_eq_zero_of_isConservativeCtmcGenerator {m : Type*} [Fintype m]
    {Q : Matrix m m ℝ} (hQ : IsConservativeCtmcGenerator Q) (p : m → ℝ) :
    ∑ i : m, Q.mulVec p i = 0 := by
  simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hQ.1 j, zero_mul]

/-- A matrix `Q` is a column-conservative CTMC generator iff `Qᵀ` is a row-stochastic
`Matrix.IsMarkovGenerator` (Section 10.1, lines 366–368). -/
theorem isConservativeCtmcGenerator_iff_transpose_isMarkovGenerator {m : Type*} [Fintype m]
    (Q : Matrix m m ℝ) :
    IsConservativeCtmcGenerator Q ↔ Q.transpose.IsMarkovGenerator := by
  rw [isConservativeCtmcGenerator_iff, Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact ⟨fun ⟨hc, ho⟩ ↦ ⟨fun i j hij ↦ ho j i hij.symm, hc⟩,
    fun ⟨hm, hr⟩ ↦ ⟨hr, fun i j hij ↦ hm j i hij.symm⟩⟩

/-- Continuous-time Markov chain (CTMC) probability flow `p(t) = \exp(t Q) p_0` solving
`\mathrm{d}p/\mathrm{d}t = Q p` (Section 10.1 & 10.5, lines 366–374, 439). -/
noncomputable def ctmcFlow {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ)
    (p₀ : m → ℝ) (t : ℝ) : m → ℝ := (NormedSpace.exp (t • Q)).mulVec p₀

theorem ctmcFlow_def {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ)
    (p₀ : m → ℝ) (t : ℝ) :
    ctmcFlow Q p₀ t = (NormedSpace.exp (t • Q)).mulVec p₀ := ctmcFlow.eq_1 Q p₀ t

@[simp, grind =]
theorem ctmcFlow_apply {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ)
    (p₀ : m → ℝ) (t : ℝ) (i : m) :
    ctmcFlow Q p₀ t i = (NormedSpace.exp (t • Q)).mulVec p₀ i := congr_fun (ctmcFlow.eq_1 Q p₀ t) i

/-- Exact Kolmogorov forward ODE `\frac{\mathrm{d}}{\mathrm{d}t} \mathrm{ctmcFlow}(Q, p_0, t) =
Q \cdot \mathrm{ctmcFlow}(Q, p_0, t)` (Section 10.1). -/
theorem hasDerivAt_ctmcFlow {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ)
    (p₀ : m → ℝ) (t : ℝ) :
    HasDerivAt (ctmcFlow Q p₀) (Q.mulVec (ctmcFlow Q p₀ t)) t := by
  have hij : ∀ i j : m, HasDerivAt (fun u ↦ NormedSpace.exp (u • Q) i j)
      ((Q * NormedSpace.exp (t • Q)) i j) t := fun i j ↦
    HasFDerivAtFilter.of_isLittleOTVS
      (((Matrix.hasDerivAt_exp_smul_left Q t).isLittleOTVS.proj i).proj j)
  have hcoord : ∀ i : m,
      HasDerivAt (fun u ↦ ctmcFlow Q p₀ u i) (Q.mulVec (ctmcFlow Q p₀ t) i) t := fun i ↦
    ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hij i j).mul_const (p₀ j)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        simp only [ctmcFlow_apply, Matrix.mulVec, dotProduct])).congr_deriv
      (by simp only [ctmcFlow_def, Matrix.mulVec_mulVec]; rfl)
  exact ((hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt).congr_deriv (by
    ext i; simp)

/-- Nonnegativity preservation along the CTMC flow `p(t) = \exp(t Q) p_0` for `t \ge 0` and
`p_0 \ge 0` when `Q` is a conservative CTMC generator (Section 10.1, line 367). -/
theorem ctmcFlow_nonneg {m : Type*} [Fintype m] [DecidableEq m] {Q : Matrix m m ℝ}
    (hQ : IsConservativeCtmcGenerator Q) (p₀ : m → ℝ) (hp₀ : ∀ i, 0 ≤ p₀ i)
    {t : ℝ} (ht : 0 ≤ t) (i : m) :
    0 ≤ ctmcFlow Q p₀ t i := by
  have hstoch := Matrix.isStochasticMatrix_exp_smul
    ((isConservativeCtmcGenerator_iff_transpose_isMarkovGenerator Q).mp hQ) ht
  rw [ctmcFlow_apply]; dsimp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hp₀ j)
  rw [show (NormedSpace.exp (t • Q)) i j = NormedSpace.exp (t • Q.transpose) j i by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]]
  exact hstoch.nonneg j i

/-- Total-mass conservation `\sum_i (\exp(t Q) p_0)_i = \sum_i p_{0, i}` along the CTMC flow
for any conservative CTMC generator `Q` (Section 10.1, line 367). -/
theorem sum_ctmcFlow_eq {m : Type*} [Fintype m] [DecidableEq m] {Q : Matrix m m ℝ}
    (hQ : IsConservativeCtmcGenerator Q) (p₀ : m → ℝ) (t : ℝ) :
    ∑ i : m, ctmcFlow Q p₀ t i = ∑ i : m, p₀ i := by
  simp only [ctmcFlow_apply, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  have hexp : ∀ i : m, NormedSpace.exp (t • Q) i j = NormedSpace.exp (t • Q.transpose) j i :=
    fun i ↦ by rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]
  have h1 : (∑ i : m, NormedSpace.exp (t • Q.transpose) j i) = 1 :=
    Matrix.sum_exp_smul_row_eq_one (fun i ↦ hQ.1 i) t j
  simp_rw [hexp]; rw [h1, one_mul]

/-- Discretized one-sided downward fragmentation jump CTMC generator on `Fin N`
(`i \le j` transitions `j \to i`, Section 10.5, line 439). -/
def triangularJumpCtmcGenerator {N : ℕ} (lam : Fin N → ℝ) (K : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i < j then lam j * K i j
    else if i = j then -(lam j * ∑ k : Fin N, if k < j then K k j else 0) else 0

theorem triangularJumpCtmcGenerator_def {N : ℕ} (lam : Fin N → ℝ) (K : Fin N → Fin N → ℝ) :
    triangularJumpCtmcGenerator lam K = fun i j ↦ if i < j then lam j * K i j
      else if i = j then -(lam j * ∑ k : Fin N, if k < j then K k j else 0) else 0 :=
  Matrix.ext fun i j ↦ triangularJumpCtmcGenerator.eq_1 lam K i j

@[simp, grind =]
theorem triangularJumpCtmcGenerator_apply {N : ℕ} (lam : Fin N → ℝ) (K : Fin N → Fin N → ℝ)
    (i j : Fin N) :
    triangularJumpCtmcGenerator lam K i j = if i < j then lam j * K i j
      else if i = j then -(lam j * ∑ k : Fin N, if k < j then K k j else 0) else 0 :=
  triangularJumpCtmcGenerator.eq_1 lam K i j

/-- Upper-triangular sparsity: strictly lower-triangular entries `j < i` of
`triangularJumpCtmcGenerator` vanish identically (Section 10.5, line 439). -/
theorem triangularJumpCtmcGenerator_lower_eq_zero {N : ℕ} (lam : Fin N → ℝ)
    (K : Fin N → Fin N → ℝ) {i j : Fin N} (hji : j < i) :
    triangularJumpCtmcGenerator lam K i j = 0 := by
  simp [triangularJumpCtmcGenerator_apply, not_lt.mpr hji.le, hji.ne']

/-- Every one-sided downward jump generator `triangularJumpCtmcGenerator` with nonnegative
rates `lam \ge 0` and kernel weights `K \ge 0` is a conservative CTMC generator (Section 10.5). -/
theorem isConservativeCtmcGenerator_triangularJumpCtmcGenerator {N : ℕ} {lam : Fin N → ℝ}
    {K : Fin N → Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hK : ∀ i j, 0 ≤ K i j) :
    IsConservativeCtmcGenerator (triangularJumpCtmcGenerator lam K) := by
  rw [isConservativeCtmcGenerator_iff]
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsplit : ∀ i : Fin N, triangularJumpCtmcGenerator lam K i j =
        (if i < j then lam j * K i j else 0) +
          (if i = j then -(lam j * ∑ k : Fin N, if k < j then K k j else 0) else 0) := by
      intro i; rw [triangularJumpCtmcGenerator_apply]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, hlt.ne]
      · simp
      · simp [hgt.ne', not_lt.mpr hgt.le]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hmul : (∑ i : Fin N, if i < j then lam j * K i j else 0) =
        lam j * ∑ k : Fin N, if k < j then K k j else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    linarith
  · rw [triangularJumpCtmcGenerator_apply]; split_ifs
    · exact mul_nonneg (hlam j) (hK i j)
    · exact le_rfl

/-- The `L^1` discrepancy metric `\|p_{\mathrm{jump}} - p_{\mathrm{FP}}\|_1` between the jump
transport density and its Fokker--Planck reduction (Section 10.3, line 389). -/
noncomputable def l1Discrepancy (p_jump p_fp : ℝ → ℝ) : ℝ := ∫ ξ : ℝ, |p_jump ξ - p_fp ξ|

theorem l1Discrepancy_def (p_jump p_fp : ℝ → ℝ) :
    l1Discrepancy p_jump p_fp = ∫ ξ : ℝ, |p_jump ξ - p_fp ξ| := by rfl

@[simp, grind =]
theorem l1Discrepancy_apply (p_jump p_fp : ℝ → ℝ) :
    l1Discrepancy p_jump p_fp = ∫ ξ : ℝ, |p_jump ξ - p_fp ξ| := by rfl

/-- Nonnegativity `0 \le \|p_{\mathrm{jump}} - p_{\mathrm{FP}}\|_1` of the `L^1` discrepancy. -/
theorem l1Discrepancy_nonneg (p_jump p_fp : ℝ → ℝ) : 0 ≤ l1Discrepancy p_jump p_fp :=
  integral_nonneg fun ξ ↦ abs_nonneg (p_jump ξ - p_fp ξ)

/-- Vanishing `\|p - p\|_1 = 0` of the `L^1` discrepancy on identical profiles. -/
theorem l1Discrepancy_self (p : ℝ → ℝ) : l1Discrepancy p p = 0 := by simp [l1Discrepancy_apply]

/-- Symmetry `\|p_1 - p_2\|_1 = \|p_2 - p_1\|_1` of the `L^1` discrepancy metric. -/
theorem l1Discrepancy_comm (p₁ p₂ : ℝ → ℝ) : l1Discrepancy p₁ p₂ = l1Discrepancy p₂ p₁ := by
  simp only [l1Discrepancy_apply]; congr 1; ext ξ; exact abs_sub_comm (p₁ ξ) (p₂ ξ)

/-- Triangle inequality `\|p_1 - p_3\|_1 \le \|p_1 - p_2\|_1 + \|p_2 - p_3\|_1` for
integrable density differences (Section 10.3). -/
theorem l1Discrepancy_triangle {p₁ p₂ p₃ : ℝ → ℝ}
    (h₁₂ : Integrable (fun ξ ↦ p₁ ξ - p₂ ξ)) (h₂₃ : Integrable (fun ξ ↦ p₂ ξ - p₃ ξ)) :
    l1Discrepancy p₁ p₃ ≤ l1Discrepancy p₁ p₂ + l1Discrepancy p₂ p₃ := by
  have h₁₃ : Integrable (fun ξ ↦ p₁ ξ - p₃ ξ) :=
    (h₁₂.add h₂₃).congr (Eventually.of_forall fun ξ ↦ by simp only [Pi.add_apply]; ring)
  simp only [l1Discrepancy_apply]
  have h12n : Integrable (fun ξ ↦ |p₁ ξ - p₂ ξ|) := by simpa only [Real.norm_eq_abs] using h₁₂.norm
  have h23n : Integrable (fun ξ ↦ |p₂ ξ - p₃ ξ|) := by simpa only [Real.norm_eq_abs] using h₂₃.norm
  have h13n : Integrable (fun ξ ↦ |p₁ ξ - p₃ ξ|) := by simpa only [Real.norm_eq_abs] using h₁₃.norm
  rw [← integral_add h12n h23n]
  exact integral_mono h13n (h12n.add h23n) fun ξ ↦ abs_sub_le (p₁ ξ) (p₂ ξ) (p₃ ξ)

/-- Mean log-size moment `\langle\xi\rangle_p = \int_{-\infty}^\infty \xi p(\xi) \mathrm{d}\xi`
(Section 10.3, line 390). -/
noncomputable def meanLogSize (p : ℝ → ℝ) : ℝ := ∫ ξ : ℝ, ξ * p ξ

theorem meanLogSize_def (p : ℝ → ℝ) : meanLogSize p = ∫ ξ : ℝ, ξ * p ξ := by rfl

@[simp, grind =]
theorem meanLogSize_apply (p : ℝ → ℝ) : meanLogSize p = ∫ ξ : ℝ, ξ * p ξ := by rfl

/-- Mean log-size discrepancy
`|\langle\xi\rangle_{\mathrm{jump}} - \langle\xi\rangle_{\mathrm{FP}}|`
between the jump transport solution and the Fokker--Planck reduction (Section 10.3, line 390). -/
noncomputable def meanLogSizeDiscrepancy (p_jump p_fp : ℝ → ℝ) : ℝ :=
  |meanLogSize p_jump - meanLogSize p_fp|

theorem meanLogSizeDiscrepancy_def (p_jump p_fp : ℝ → ℝ) :
    meanLogSizeDiscrepancy p_jump p_fp = |meanLogSize p_jump - meanLogSize p_fp| := by rfl

@[simp, grind =]
theorem meanLogSizeDiscrepancy_apply (p_jump p_fp : ℝ → ℝ) :
    meanLogSizeDiscrepancy p_jump p_fp = |meanLogSize p_jump - meanLogSize p_fp| := by rfl

/-- Nonnegativity of `meanLogSizeDiscrepancy`. -/
theorem meanLogSizeDiscrepancy_nonneg (p_jump p_fp : ℝ → ℝ) :
    0 ≤ meanLogSizeDiscrepancy p_jump p_fp := abs_nonneg _

/-- Vanishing of `meanLogSizeDiscrepancy` on identical profiles. -/
theorem meanLogSizeDiscrepancy_self (p : ℝ → ℝ) : meanLogSizeDiscrepancy p p = 0 := by
  simp [meanLogSizeDiscrepancy_apply]

/-- Renormalized multiplicative-noise PSD
`\tilde{p}(\xi) = \eta(\xi) p(\xi) / \int_{-\infty}^\infty \eta(\zeta) p(\zeta) \mathrm{d}\zeta`
(Section 10.4, line 411). -/
noncomputable def renormalizeMultiplicativeNoise (η p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (η ξ * p ξ) / ∫ ζ : ℝ, η ζ * p ζ

theorem renormalizeMultiplicativeNoise_def (η p : ℝ → ℝ) :
    renormalizeMultiplicativeNoise η p = fun ξ ↦ (η ξ * p ξ) / ∫ ζ : ℝ, η ζ * p ζ := by rfl

@[simp, grind =]
theorem renormalizeMultiplicativeNoise_apply (η p : ℝ → ℝ) (ξ : ℝ) :
    renormalizeMultiplicativeNoise η p ξ = (η ξ * p ξ) / ∫ ζ : ℝ, η ζ * p ζ := by rfl

/-- Nonnegativity of `renormalizeMultiplicativeNoise` for `\eta, p, \int \eta p \ge 0`. -/
theorem renormalizeMultiplicativeNoise_nonneg {η p : ℝ → ℝ} {ξ : ℝ} (hη : 0 ≤ η ξ) (hp : 0 ≤ p ξ)
    (hint : 0 ≤ ∫ ζ : ℝ, η ζ * p ζ) : 0 ≤ renormalizeMultiplicativeNoise η p ξ :=
  div_nonneg (mul_nonneg hη hp) hint

/-- Positivity of `renormalizeMultiplicativeNoise` for `\eta(\xi), p(\xi), \int \eta p > 0`. -/
theorem renormalizeMultiplicativeNoise_pos {η p : ℝ → ℝ} {ξ : ℝ} (hη : 0 < η ξ) (hp : 0 < p ξ)
    (hint : 0 < ∫ ζ : ℝ, η ζ * p ζ) : 0 < renormalizeMultiplicativeNoise η p ξ :=
  div_pos (mul_pos hη hp) hint

/-- Integrability of `renormalizeMultiplicativeNoise` when `\eta p` is integrable. -/
theorem integrable_renormalizeMultiplicativeNoise {η p : ℝ → ℝ}
    (hint : Integrable (fun ζ : ℝ ↦ η ζ * p ζ)) :
    Integrable (renormalizeMultiplicativeNoise η p) := hint.div_const _

/-- Unit integral `\int \tilde{p}(\xi) \mathrm{d}\xi = 1` of `renormalizeMultiplicativeNoise`
when `0 < \int \eta p` (Section 10.4, line 411). -/
theorem integral_renormalizeMultiplicativeNoise_eq_one {η p : ℝ → ℝ}
    (hint_pos : 0 < ∫ ζ : ℝ, η ζ * p ζ) :
    (∫ ξ : ℝ, renormalizeMultiplicativeNoise η p ξ) = 1 := by
  simp only [renormalizeMultiplicativeNoise_apply]
  rw [MeasureTheory.integral_div, div_self hint_pos.ne']

/-- Concrete non-vacuity witness instantiating the Section 11.1 Airy half-line benchmark
(`\hbar = 1`, `\mu = 1`, `F = 1.3`, `\xi_{\min} = -4.5`) and a `Fin 2` upper-triangular CTMC
generator `Q` with `ctmcFlow` nonnegativity and mass conservation (Sections 10.1, 10.4, 11.1). -/
theorem airyBenchmark_witness {ξ t : ℝ} (hξ : (-4.5 : ℝ) < ξ) (ht : 0 ≤ t)
    {p₀ : Fin 2 → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) :
    let N₀ := airyHalfLineNormConst 1 1 1.3 (-4.5) 0
    let φ₀ := airyHalfLineEigenfun 1 1 1.3 (-4.5) 0 N₀
    let Q := triangularJumpCtmcGenerator (fun _ : Fin 2 ↦ (1 : ℝ)) (Matrix.of ![![0, 1], ![0, 0]])
    φ₀ (-4.5) = 0 ∧
      airyHalfLineHamiltonian 1 1 1.3 (-4.5) φ₀ ξ = airyHalfLineEigenvalue 1 1 1.3 0 * φ₀ ξ ∧
      0 < airyHalfLinePsd 1 1 1.3 (-4.5) ξ ∧
      (∫ ζ in Ioi (-4.5 : ℝ), airyHalfLinePsd 1 1 1.3 (-4.5) ζ) = 1 ∧
      reconstructedPotentialPsd 1 1 (airyHalfLineEigenvalue 1 1 1.3 0)
        (airyHalfLinePsd 1 1 1.3 (-4.5)) ξ = 1.3 * (ξ - (-4.5)) ∧
      Q 1 0 = 0 ∧ IsConservativeCtmcGenerator Q ∧
      ((∀ i : Fin 2, 0 ≤ ctmcFlow Q p₀ t i) ∧
        ∑ i : Fin 2, ctmcFlow Q p₀ t i = ∑ i : Fin 2, p₀ i) := by
  have hF : (0 : ℝ) < 1.3 := by norm_num
  have hQ : IsConservativeCtmcGenerator (triangularJumpCtmcGenerator (fun _ : Fin 2 ↦ (1 : ℝ))
      (Matrix.of ![![0, 1], ![0, 0]])) :=
    isConservativeCtmcGenerator_triangularJumpCtmcGenerator (fun _ ↦ zero_le_one) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨airyHalfLineEigenfun_boundary 1 1 1.3 (-4.5) 0 _,
    airyHalfLineHamiltonian_eigenfun one_pos one_pos hF (-4.5) 0 _ ξ,
    airyHalfLinePsd_pos one_pos one_pos hF (-4.5) hξ,
    integral_airyHalfLinePsd_eq_one one_pos one_pos hF (-4.5),
    reconstructedPotentialPsd_airyHalfLinePsd one_pos one_pos hF (-4.5) hξ,
    triangularJumpCtmcGenerator_lower_eq_zero _ _ (by decide : (0 : Fin 2) < 1), hQ,
    fun i ↦ ctmcFlow_nonneg hQ p₀ hp₀ ht i, sum_ctmcFlow_eq hQ p₀ t⟩

end Papers.arxiv_2601_06638
