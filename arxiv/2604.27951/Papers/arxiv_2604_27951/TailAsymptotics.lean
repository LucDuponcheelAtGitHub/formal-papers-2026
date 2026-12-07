module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27951.SymmetricCase

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.Conformal.Removability.Basic

/-!
# Boundary Tail Asymptotics and Phase Transitions

This module formalizes Section 4.2 (Theorem 4.4 and Remark 4.5) of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951v2`):

1. **Critical reflection thresholds $r_\pm^\star$ and geometry (Remark 4.5)**:
   * $r_\pm^\star = \rho \mp \sqrt{\rho^2 + 1}$ ($\rho = \mu_1 / \mu_2$), satisfying
     $r_+^\star r_-^\star = -1$ and $r_+^\star < \mu_1 / \mu_2 < r_-^\star$.
   * Orthogonality $\langle R_+^\star, R_-^\star \rangle = 0$ and angle-bisector property of
     $R_+^\star = (r_+^\star, 1)^\intercal$.
2. **Meromorphic continuation and singular regimes**:
   * Ordering $p \le x_+$ between the pole candidate $p = 2\frac{r_+\mu_2 - \mu_1}{1 + r_+^2}$ and
     the discriminant branch point $x_+ = \sqrt{\mu_1^2 + \mu_2^2} - \mu_1$, with equality iff
     $r_+ = r_+^\star$.
   * Exact local singular limits of $\Phi_+^{\mathrm{cont}}(x) = -\frac{k_-(x, Y^-(x))}
     {k_+(x, Y^-(x))}\phi_-(x)$ as $x \to \gamma^-$ across all three regimes:
     - Subcritical ($r_+ < r_+^\star$): $\gamma = x_+$, $\kappa = 3/2$;
     - Critical ($r_+ = r_+^\star$): $\gamma = x_+ = p = \mu_2 / r_+^\star$, $\kappa = 1/2$;
     - Supercritical ($r_+ > r_+^\star$): $\gamma = p$, $\kappa = 0$.
   * Verification that the symmetric case $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$ is doubly
     critical ($r_+ = r_+^\star$ and $r_- = r_-^\star$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Critical Reflection Thresholds and Bisector Geometry (Remark 4.5) -/

section CriticalThresholds

/-- Critical right reflection parameter $r_+^\star := \rho - \sqrt{\rho^2 + 1}$ with
$\rho = \mu_1 / \mu_2$ (`main.tex`, line 553). -/
def critReflPos (mu1 mu2 : ℝ) : ℝ :=
  (mu1 / mu2) - Real.sqrt ((mu1 / mu2) ^ 2 + 1)

/-- Critical left reflection parameter $r_-^\star := \rho + \sqrt{\rho^2 + 1}$ with
$\rho = \mu_1 / \mu_2$ (`main.tex`, line 553). -/
def critReflNeg (mu1 mu2 : ℝ) : ℝ :=
  (mu1 / mu2) + Real.sqrt ((mu1 / mu2) ^ 2 + 1)

lemma critReflPos_def (mu1 mu2 : ℝ) :
    critReflPos mu1 mu2 = (mu1 / mu2) - Real.sqrt ((mu1 / mu2) ^ 2 + 1) := by rfl

lemma critReflNeg_def (mu1 mu2 : ℝ) :
    critReflNeg mu1 mu2 = (mu1 / mu2) + Real.sqrt ((mu1 / mu2) ^ 2 + 1) := by rfl

/-- Critical right reflection vector $R_+^\star = (r_+^\star, 1)^\intercal$ pointing into
$\mathbb{H}_+$ (matching $R_\pm = (r_\pm, 1)^\intercal$ from `main.tex`, line 62; correcting the
coordinate-swap typo $(1, r_\pm^\star)^\intercal$ printed in Remark 4.5, line 592). -/
def critReflVecPos (mu1 mu2 : ℝ) : Fin 2 → ℝ :=
  ![critReflPos mu1 mu2, 1]

/-- Critical left reflection vector $R_-^\star = (r_-^\star, 1)^\intercal$ pointing into
$\mathbb{H}_+$. -/
def critReflVecNeg (mu1 mu2 : ℝ) : Fin 2 → ℝ :=
  ![critReflNeg mu1 mu2, 1]

lemma critReflVecPos_def (mu1 mu2 : ℝ) :
    critReflVecPos mu1 mu2 = ![critReflPos mu1 mu2, 1] := by rfl

lemma critReflVecNeg_def (mu1 mu2 : ℝ) :
    critReflVecNeg mu1 mu2 = ![critReflNeg mu1 mu2, 1] := by rfl

/-- Basic algebraic properties of the critical thresholds $r_\pm^\star$:
$r_+^\star r_-^\star = -1$, $r_+^\star < 0 < r_-^\star$, and
$r_+^\star < \mu_1/\mu_2 < r_-^\star$. -/
theorem critRefl_props (mu1 mu2 : ℝ) :
    critReflPos mu1 mu2 * critReflNeg mu1 mu2 = -1 ∧
    critReflPos mu1 mu2 < 0 ∧
    0 < critReflNeg mu1 mu2 ∧
    critReflPos mu1 mu2 < mu1 / mu2 ∧
    mu1 / mu2 < critReflNeg mu1 mu2 := by
  set ρ : ℝ := mu1 / mu2
  have hsq : Real.sqrt (ρ ^ 2 + 1) ^ 2 = ρ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hpos_sq : 0 < Real.sqrt (ρ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have habs_lt : |ρ| < Real.sqrt (ρ ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ρ) (by linarith)
  have hprod : critReflPos mu1 mu2 * critReflNeg mu1 mu2 = -1 := by
    dsimp [critReflPos, critReflNeg]
    calc (ρ - Real.sqrt (ρ ^ 2 + 1)) * (ρ + Real.sqrt (ρ ^ 2 + 1))
      _ = ρ ^ 2 - Real.sqrt (ρ ^ 2 + 1) ^ 2 := by ring
      _ = ρ ^ 2 - (ρ ^ 2 + 1) := by rw [hsq]
      _ = -1 := by ring
  refine ⟨hprod, ?_, ?_, ?_, ?_⟩
  · dsimp [critReflPos]; linarith [(le_abs_self ρ).trans_lt habs_lt]
  · dsimp [critReflNeg]; linarith [(neg_le_abs ρ).trans_lt habs_lt]
  · dsimp [critReflPos]; linarith
  · dsimp [critReflNeg]; linarith

/-- Coordinate-swapped vector $(1, r_+^\star)^\intercal$ literally printed in Remark 4.5
(`main.tex`, line 592). -/
def printedCritReflVecPos (mu1 mu2 : ℝ) : Fin 2 → ℝ := ![1, critReflPos mu1 mu2]

/-- Counterexample to the coordinate-swapped vector printed at `main.tex`, line 592:
for all $(\mu_1, \mu_2) \in \mathbb{R}^2$, its vertical component $r_+^\star < 0$, so it always
points into the lower half-plane $\{y < 0\}$ rather than $\mathbb{H}_+$. -/
theorem printedCritReflVecPos_second_neg (mu1 mu2 : ℝ) :
    printedCritReflVecPos mu1 mu2 1 < 0 := (critRefl_props mu1 mu2).2.1

/-- Remark 4.5 (Geometric interpretation, lines 592--593):
1. The critical reflection vectors $R_\pm^\star = (r_\pm^\star, 1)^\intercal$ are orthogonal:
   $\langle R_+^\star, R_-^\star \rangle = 0$.
2. The direction of $R_+^\star$ (at angle $\pi - \delta_+(r_+^\star)$ from $(-1, 0)$) bisects the
   angle $\frac{\pi}{2} + \arctan(\mu_1/\mu_2)$ between $-\mu$ (with $\mu_2 < 0$, equivalently
   between $\mu$ and $(+1, 0)$) and the negative horizontal axis $(-1, 0)$. -/
theorem critReflVec_orthogonal_and_bisector (mu1 mu2 : ℝ) :
    (critReflVecPos mu1 mu2 0 * critReflVecNeg mu1 mu2 0 +
      critReflVecPos mu1 mu2 1 * critReflVecNeg mu1 mu2 1 = 0) ∧
    2 * (Real.pi - deltaPos (critReflPos mu1 mu2)) =
      Real.pi / 2 + Real.arctan (mu1 / mu2) := by
  obtain ⟨hprod, _, hneg_pos, _, _⟩ := critRefl_props mu1 mu2
  refine ⟨?_, ?_⟩
  · simp [critReflVecPos, critReflVecNeg, hprod]
  · set ρ : ℝ := mu1 / mu2
    set ψ : ℝ := -Real.pi / 4 + Real.arctan ρ / 2
    have harctan_bds := Real.arctan_mem_Ioo ρ
    have hψ_mem : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      dsimp [ψ]
      constructor <;> linarith [harctan_bds.1, harctan_bds.2, Real.pi_pos]
    have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ_mem
    have hsq_eq : Real.sqrt (1 + ρ ^ 2) = Real.sqrt (ρ ^ 2 + 1) := by ring_nf
    have hsq_pos : 0 < Real.sqrt (ρ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsin2 : Real.sin (2 * ψ) = -(Real.sqrt (ρ ^ 2 + 1))⁻¹ := by
      have h2ψ : 2 * ψ = Real.arctan ρ - Real.pi / 2 := by dsimp [ψ]; ring
      rw [h2ψ, Real.sin_sub_pi_div_two, Real.cos_arctan, hsq_eq, one_div]
    have hcos2 : Real.cos (2 * ψ) = ρ / Real.sqrt (ρ ^ 2 + 1) := by
      have h2ψ : 2 * ψ = Real.arctan ρ - Real.pi / 2 := by dsimp [ψ]; ring
      rw [h2ψ, Real.cos_sub_pi_div_two, Real.sin_arctan, hsq_eq]
    have h1_plus : 1 + Real.cos (2 * ψ) = critReflNeg mu1 mu2 / Real.sqrt (ρ ^ 2 + 1) := by
      rw [hcos2]; dsimp [critReflNeg, ρ]; field_simp [hsq_pos.ne']; ring
    have htan_eq : Real.tan ψ = critReflPos mu1 mu2 := by
      rw [Real.tan_eq_sin_div_cos]
      have hsin_sq : Real.sin ψ * (2 * Real.cos ψ) = Real.sin (2 * ψ) := by
        rw [Real.sin_two_mul]; ring
      have hcos_sq : 2 * Real.cos ψ ^ 2 = 1 + Real.cos (2 * ψ) := by
        rw [Real.cos_two_mul]; ring
      have h2cos_ne : 2 * Real.cos ψ ≠ 0 := by linarith
      calc Real.sin ψ / Real.cos ψ
        _ = (Real.sin ψ * (2 * Real.cos ψ)) / (2 * Real.cos ψ ^ 2) := by
            field_simp [hcos_pos.ne']
        _ = Real.sin (2 * ψ) / (1 + Real.cos (2 * ψ)) := by rw [hsin_sq, hcos_sq]
        _ = -(Real.sqrt (ρ ^ 2 + 1))⁻¹ / (critReflNeg mu1 mu2 / Real.sqrt (ρ ^ 2 + 1)) := by
            rw [hsin2, h1_plus]
        _ = -(critReflNeg mu1 mu2)⁻¹ := by field_simp [hsq_pos.ne', hneg_pos.ne']
        _ = critReflPos mu1 mu2 := by
            field_simp [hneg_pos.ne']
            linear_combination -hprod
    have harctan_eq : Real.arctan (critReflPos mu1 mu2) = ψ := by
      rw [← htan_eq, Real.arctan_tan hψ_mem.1 hψ_mem.2]
    rw [deltaPos_def, harctan_eq]
    dsimp [ψ]
    ring

end CriticalThresholds

/-! ### 2. Branch Point vs. Pole Ordering and Singular Tail Regimes (Theorem 4.4) -/

section TailRegimes

/-- Positive root $x_+ := \sqrt{\mu_1^2 + \mu_2^2} - \mu_1$ of the kernel discriminant
$\mu_2^2 - 2\mu_1 x - x^2 = 0$ (`main.tex`, line 580). -/
def discriminantBranchPointPos (mu1 mu2 : ℝ) : ℝ :=
  Real.sqrt (mu1 ^ 2 + mu2 ^ 2) - mu1

/-- Negative-root magnitude $x_- := \sqrt{\mu_1^2 + \mu_2^2} + \mu_1$ of the kernel discriminant
$\mu_2^2 - 2\mu_1 x - x^2 = (x_+ - x)(x + x_-)$. -/
def discriminantBranchPointNeg (mu1 mu2 : ℝ) : ℝ :=
  Real.sqrt (mu1 ^ 2 + mu2 ^ 2) + mu1

/-- Pole candidate $p := 2\frac{r_+ \mu_2 - \mu_1}{1 + r_+^2}$ of the meromorphic continuation
of $\phi_+(x)$ (`main.tex`, line 582). -/
def continuationPolePos (rPos mu1 mu2 : ℝ) : ℝ :=
  2 * (rPos * mu2 - mu1) / (1 + rPos ^ 2)

/-- Exponential tail decay rate $\gamma$ of $\pi_+(u)$ as $u \to +\infty$ across the three
regimes $r_+ < r_+^\star$, $r_+ = r_+^\star$, and $r_+ > r_+^\star$ (Theorem 4.4,
line 566). -/
def tailDecayRatePos (rPos mu1 mu2 : ℝ) : ℝ :=
  if rPos < critReflPos mu1 mu2 then discriminantBranchPointPos mu1 mu2
  else if rPos = critReflPos mu1 mu2 then mu2 / rPos
  else continuationPolePos rPos mu1 mu2

/-- Polynomial tail exponent $\kappa$ of $\pi_+(u)$ as $u \to +\infty$ across the three
regimes $r_+ < r_+^\star$, $r_+ = r_+^\star$, and $r_+ > r_+^\star$ (Theorem 4.4,
line 568). -/
def tailPolyExponentPos (rPos mu1 mu2 : ℝ) : ℝ :=
  if rPos < critReflPos mu1 mu2 then 3 / 2
  else if rPos = critReflPos mu1 mu2 then 1 / 2
  else 0

lemma discriminantBranchPointPos_def (mu1 mu2 : ℝ) :
    discriminantBranchPointPos mu1 mu2 = Real.sqrt (mu1 ^ 2 + mu2 ^ 2) - mu1 := by rfl

lemma discriminantBranchPointNeg_def (mu1 mu2 : ℝ) :
    discriminantBranchPointNeg mu1 mu2 = Real.sqrt (mu1 ^ 2 + mu2 ^ 2) + mu1 := by rfl

lemma continuationPolePos_def (rPos mu1 mu2 : ℝ) :
    continuationPolePos rPos mu1 mu2 = 2 * (rPos * mu2 - mu1) / (1 + rPos ^ 2) := by rfl

lemma tailDecayRatePos_def (rPos mu1 mu2 : ℝ) :
    tailDecayRatePos rPos mu1 mu2 =
      if rPos < critReflPos mu1 mu2 then discriminantBranchPointPos mu1 mu2
      else if rPos = critReflPos mu1 mu2 then mu2 / rPos
      else continuationPolePos rPos mu1 mu2 := by rfl

lemma tailPolyExponentPos_def (rPos mu1 mu2 : ℝ) :
    tailPolyExponentPos rPos mu1 mu2 =
      if rPos < critReflPos mu1 mu2 then 3 / 2
      else if rPos = critReflPos mu1 mu2 then 1 / 2
      else 0 := by rfl

/-- Discriminant factorization $\mu_2^2 - 2\mu_1 x - x^2 = (x_+ - x)(x + x_-)$, positivity
$x_+ > 0, x_- > 0, p > 0$, and the exact ordering identity
$$p - x_+ = -\frac{x_+(r_+ - r_+^\star)^2}{1 + r_+^2} \le 0$$
showing that $p$ never exceeds $x_+$ and coincides with $x_+ = \mu_2 / r_+^\star$ if and only
if $r_+ = r_+^\star$. -/
theorem branchPoint_and_pole_ordering {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    let xPos := discriminantBranchPointPos mu1 mu2
    let xNeg := discriminantBranchPointNeg mu1 mu2
    let p := continuationPolePos rPos mu1 mu2
    let rStar := critReflPos mu1 mu2
    (∀ x : ℝ, mu2 ^ 2 - 2 * mu1 * x - x ^ 2 = (xPos - x) * (x + xNeg)) ∧
    0 < xPos ∧ 0 < xNeg ∧ 0 < p ∧
    xPos = mu2 / rStar ∧
    p - xPos = -xPos * (rPos - rStar) ^ 2 / (1 + rPos ^ 2) ∧
    p ≤ xPos ∧
    (p = xPos ↔ rPos = rStar) ∧
    rPos * xPos - mu2 = xPos * (rPos - rStar) ∧
    rPos * p - mu2 = mu2 * (rPos - rStar) * (rPos - critReflNeg mu1 mu2) / (1 + rPos ^ 2) := by
  intro xPos xNeg p rStar
  have hmu2_neg : mu2 < 0 := hrec.1
  have hnorm_sq : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ^ 2 = mu1 ^ 2 + mu2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have habs_lt : |mu1| < Real.sqrt (mu1 ^ 2 + mu2 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg mu1) (by nlinarith [sq_pos_of_neg hmu2_neg])
  have hxPos_pos : 0 < xPos := by
    dsimp [xPos, discriminantBranchPointPos]; linarith [(le_abs_self mu1).trans_lt habs_lt]
  have hxNeg_pos : 0 < xNeg := by
    dsimp [xNeg, discriminantBranchPointNeg]; linarith [(neg_le_abs mu1).trans_lt habs_lt]
  have hp_pos : 0 < p := by
    dsimp [p, continuationPolePos]
    exact div_pos (by linarith [hrec.rPos_mul_mu2_sub_mu1_pos]) (by positivity)
  have hdisc : ∀ x : ℝ, mu2 ^ 2 - 2 * mu1 * x - x ^ 2 = (xPos - x) * (x + xNeg) := by
    intro x
    dsimp [xPos, xNeg, discriminantBranchPointPos, discriminantBranchPointNeg]
    calc mu2 ^ 2 - 2 * mu1 * x - x ^ 2
      _ = (mu1 ^ 2 + mu2 ^ 2) - mu1 ^ 2 - 2 * mu1 * x - x ^ 2 := by ring
      _ = Real.sqrt (mu1 ^ 2 + mu2 ^ 2) ^ 2 - mu1 ^ 2 - 2 * mu1 * x - x ^ 2 := by rw [hnorm_sq]
      _ = (Real.sqrt (mu1 ^ 2 + mu2 ^ 2) - mu1 - x) *
            (x + (Real.sqrt (mu1 ^ 2 + mu2 ^ 2) + mu1)) := by ring
  obtain ⟨hrStar_prod, hrStar_neg, _, _, _⟩ := critRefl_props mu1 mu2
  have hrStar_ne : rStar ≠ 0 := hrStar_neg.ne
  have hnorm_rho : Real.sqrt (mu1 ^ 2 + mu2 ^ 2) = -mu2 * Real.sqrt ((mu1 / mu2) ^ 2 + 1) := by
    have h1 : mu1 ^ 2 + mu2 ^ 2 = (-mu2) ^ 2 * ((mu1 / mu2) ^ 2 + 1) := by
      field_simp [hmu2_neg.ne]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hxPos_eq : xPos = mu2 / rStar := by
    have hx_neg_rStar : xPos = -mu2 * critReflNeg mu1 mu2 := by
      dsimp [xPos, discriminantBranchPointPos, critReflNeg]
      rw [hnorm_rho]
      field_simp [hmu2_neg.ne]
      ring
    rw [hx_neg_rStar, eq_div_iff hrStar_ne]
    calc -mu2 * critReflNeg mu1 mu2 * rStar
      _ = -mu2 * (rStar * critReflNeg mu1 mu2) := by ring
      _ = -mu2 * (-1) := by rw [hrStar_prod]
      _ = mu2 := by ring
  have hrStar_quad : rStar ^ 2 - 2 * (mu1 / mu2) * rStar - 1 = 0 := by
    dsimp [rStar, critReflPos]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (mu1 / mu2) ^ 2 + 1)
    linear_combination hsq
  have hrStar_quad_mu2 : mu2 * rStar ^ 2 - 2 * mu1 * rStar - mu2 = 0 := by
    have hmul : mu2 * (mu1 / mu2) = mu1 := mul_div_cancel₀ mu1 hmu2_neg.ne
    calc mu2 * rStar ^ 2 - 2 * mu1 * rStar - mu2
      _ = mu2 * rStar ^ 2 - 2 * (mu2 * (mu1 / mu2)) * rStar - mu2 := by rw [hmul]
      _ = mu2 * (rStar ^ 2 - 2 * (mu1 / mu2) * rStar - 1) := by ring
      _ = 0 := by rw [hrStar_quad, mul_zero]
  have hrStar_sum : rStar + critReflNeg mu1 mu2 = 2 * (mu1 / mu2) := by
    dsimp [rStar, critReflPos, critReflNeg]; ring
  have hp_sub_xPos : p - xPos = -xPos * (rPos - rStar) ^ 2 / (1 + rPos ^ 2) := by
    have h1 : 1 + rPos ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff h1]
    dsimp [p, continuationPolePos]
    rw [hxPos_eq]
    field_simp [hrStar_ne]
    have hzero : -(rPos ^ 2 + 1) * (mu2 * rStar ^ 2 - 2 * mu1 * rStar - mu2) = 0 := by
      rw [hrStar_quad_mu2, mul_zero]
    linarith
  have hp_le_xPos : p ≤ xPos := by
    have hnonpos : -xPos * (rPos - rStar) ^ 2 / (1 + rPos ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hxPos_pos.le) (sq_nonneg _))
        (by positivity)
    linarith
  have hp_eq_iff : p = xPos ↔ rPos = rStar := by
    constructor
    · intro hpeq
      have h0 : -xPos * (rPos - rStar) ^ 2 / (1 + rPos ^ 2) = 0 := by linarith
      have h1 : xPos * (rPos - rStar) ^ 2 = 0 := by
        have hden : (1 + rPos ^ 2) ≠ 0 := by positivity
        have := (div_eq_zero_iff.mp h0).resolve_right hden
        linarith
      have hsq0 : (rPos - rStar) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hxPos_pos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hr
      have h0 : p - xPos = 0 := by rw [hp_sub_xPos, hr]; ring
      linarith
  have hdenom_xPos : rPos * xPos - mu2 = xPos * (rPos - rStar) := by
    rw [hxPos_eq]; field_simp [hrStar_ne]
  have hdenom_p : rPos * p - mu2 =
      mu2 * (rPos - rStar) * (rPos - critReflNeg mu1 mu2) / (1 + rPos ^ 2) := by
    dsimp [p, continuationPolePos]
    have h1 : 1 + rPos ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff h1]
    have h2mu1 : 2 * mu1 = mu2 * (rStar + critReflNeg mu1 mu2) := by
      calc 2 * mu1 = 2 * (mu2 * (mu1 / mu2)) := by rw [mul_div_cancel₀ mu1 hmu2_neg.ne]
        _ = mu2 * (2 * (mu1 / mu2)) := by ring
        _ = mu2 * (rStar + critReflNeg mu1 mu2) := by rw [hrStar_sum]
    calc (rPos * (2 * (rPos * mu2 - mu1) / (1 + rPos ^ 2)) - mu2) * (1 + rPos ^ 2)
      _ = rPos * (2 * (rPos * mu2 - mu1) / (1 + rPos ^ 2) * (1 + rPos ^ 2)) -
            mu2 * (1 + rPos ^ 2) := by ring
      _ = rPos * (2 * (rPos * mu2 - mu1)) - mu2 * (1 + rPos ^ 2) := by
            rw [div_mul_cancel₀ _ h1]
      _ = mu2 * rPos ^ 2 - rPos * (2 * mu1) - mu2 := by ring
      _ = mu2 * rPos ^ 2 - rPos * (mu2 * (rStar + critReflNeg mu1 mu2)) - mu2 := by
            rw [h2mu1]
      _ = mu2 * (rPos ^ 2 - (rStar + critReflNeg mu1 mu2) * rPos +
            rStar * critReflNeg mu1 mu2) := by
            rw [hrStar_prod]; ring
      _ = mu2 * (rPos - rStar) * (rPos - critReflNeg mu1 mu2) := by ring
  exact ⟨hdisc, hxPos_pos, hxNeg_pos, hp_pos, hxPos_eq, hp_sub_xPos, hp_le_xPos,
    hp_eq_iff, hdenom_xPos, hdenom_p⟩

/-- Real meromorphic continuation formula for $\phi_+(x)$ on $x \in (0, x_+)$ (`main.tex`,
line 578):
$$\Phi_+^{\mathrm{cont}}(x) = -\frac{k_-(x, Y^-(x))}{k_+(x, Y^-(x))}\phi_-(x) =
-\frac{r_- x - \mu_2 - \sqrt{\mu_2^2 - 2\mu_1 x - x^2}}{r_+ x - \mu_2 -
\sqrt{\mu_2^2 - 2\mu_1 x - x^2}}\phi_-(x).$$ -/
def meromorphicContinuationPos (rPos rNeg mu1 mu2 : ℝ) (φNeg : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) /
      (rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2))) * φNeg x

lemma meromorphicContinuationPos_def (rPos rNeg mu1 mu2 : ℝ) (φNeg : ℝ → ℝ) (x : ℝ) :
    meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg x =
      -((rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) /
          (rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2))) * φNeg x := by rfl

private lemma denom_conjugate_identity (rPos mu1 mu2 x : ℝ)
    (hdisc_nonneg : 0 ≤ mu2 ^ 2 - 2 * mu1 * x - x ^ 2) :
    (rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) *
      (rPos * x - mu2 + Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) =
    -(1 + rPos ^ 2) * x * (continuationPolePos rPos mu1 mu2 - x) := by
  have hsq := Real.sq_sqrt hdisc_nonneg
  dsimp [continuationPolePos]
  have h1 : 1 + rPos ^ 2 ≠ 0 := by positivity
  field_simp [h1]
  ring_nf at hsq ⊢
  linear_combination -hsq

private lemma xPos_add_xNeg_eq (mu1 mu2 : ℝ) :
    discriminantBranchPointPos mu1 mu2 + discriminantBranchPointNeg mu1 mu2 =
      2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2) := by
  dsimp [discriminantBranchPointPos, discriminantBranchPointNeg]; ring

/-- Theorem 4.4 (Subcritical regime $r_+ < r_+^\star$, line 585):
$\gamma = x_+ = \sqrt{\mu_1^2 + \mu_2^2} - \mu_1$, $\kappa = 3/2$, and as $x \to x_+^-$,
$$\frac{\Phi_+^{\mathrm{cont}}(x) - \Phi_+^{\mathrm{cont}}(x_+)}{\sqrt{x_+ - x}} \longrightarrow
-\frac{(r_- - r_+) x_+ \sqrt{2\sqrt{\mu_1^2 + \mu_2^2}}\,\phi_-(x_+)}{(r_+ x_+ - \mu_2)^2}.$$ -/
theorem meromorphicContinuationPos_asymp_subcritical {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (hsub : rPos < critReflPos mu1 mu2)
    {φNeg : ℝ → ℝ} (hφ_diff : DifferentiableAt ℝ φNeg (discriminantBranchPointPos mu1 mu2)) :
    let xPos := discriminantBranchPointPos mu1 mu2
    tailDecayRatePos rPos mu1 mu2 = xPos ∧
    tailPolyExponentPos rPos mu1 mu2 = 3 / 2 ∧
    Tendsto (fun x : ℝ ↦
      (meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg x -
        meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg xPos) / Real.sqrt (xPos - x))
      (𝓝[<] xPos)
      (𝓝 (-((rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) * φNeg xPos /
        (rPos * xPos - mu2) ^ 2))) := by
  intro xPos
  have hdecay : tailDecayRatePos rPos mu1 mu2 = xPos := by
    simp [tailDecayRatePos, hsub, xPos]
  have hexp : tailPolyExponentPos rPos mu1 mu2 = 3 / 2 := by
    simp [tailPolyExponentPos, hsub]
  refine ⟨hdecay, hexp, ?_⟩
  obtain ⟨hdisc, hxPos_pos, hxNeg_pos, _, _, _, _, _, hdenom_xPos, _⟩ :=
    branchPoint_and_pole_ordering hrec
  set xNeg := discriminantBranchPointNeg mu1 mu2
  have hden_xPos_neg : rPos * xPos - mu2 < 0 := by
    rw [hdenom_xPos]; exact mul_neg_of_pos_of_neg hxPos_pos (sub_neg.mpr hsub)
  have hval_xPos : meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg xPos =
      -((rNeg * xPos - mu2) / (rPos * xPos - mu2)) * φNeg xPos := by
    simp [meromorphicContinuationPos, hdisc xPos, xPos]
  have hnear : ∀ᶠ x : ℝ in 𝓝[<] xPos,
      0 < x ∧ x < xPos ∧ rPos * x - mu2 < 0 := by
    have h1 : Ioo 0 xPos ∈ 𝓝[<] xPos := Ioo_mem_nhdsLT hxPos_pos
    have hcont_den : Continuous (fun x : ℝ ↦ rPos * x - mu2) := by fun_prop
    have h2 : {x : ℝ | rPos * x - mu2 < 0} ∈ 𝓝[<] xPos :=
      nhdsWithin_le_nhds (hcont_den.continuousAt.preimage_mem_nhds (Iio_mem_nhds hden_xPos_neg))
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1.1, hx1.2, hx2⟩
  have hev_eq : (fun x : ℝ ↦
      (meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg x -
        meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg xPos) /
          Real.sqrt (xPos - x)) =ᶠ[𝓝[<] xPos]
      fun x : ℝ ↦
        -((rNeg - rPos) * x * Real.sqrt (x + xNeg) * φNeg x /
          ((rPos * x - mu2) * (rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg))))) -
        Real.sqrt (xPos - x) *
          ((rNeg - rPos) * mu2 / ((rPos * x - mu2) * (rPos * xPos - mu2))) * φNeg x +
        ((rNeg * xPos - mu2) / (rPos * xPos - mu2)) * Real.sqrt (xPos - x) *
          slope φNeg xPos x := by
    filter_upwards [hnear] with x ⟨hx_pos, hx_lt, hden_neg⟩
    have hsub_pos : 0 < xPos - x := sub_pos.mpr hx_lt
    have hsum_pos : 0 < x + xNeg := by linarith
    have hsq_sub_ne : Real.sqrt (xPos - x) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
    have hsq_factor : Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2) =
        Real.sqrt (xPos - x) * Real.sqrt (x + xNeg) := by
      rw [hdisc x, Real.sqrt_mul hsub_pos.le]
    have hden2_neg : rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg)) < 0 := by
      have : 0 ≤ Real.sqrt ((xPos - x) * (x + xNeg)) := Real.sqrt_nonneg _
      linarith
    rw [hval_xPos]
    dsimp [meromorphicContinuationPos]
    rw [hsq_factor]
    set S : ℝ := Real.sqrt (xPos - x) * Real.sqrt (x + xNeg)
    have hden2' : rPos * x - mu2 - S ≠ 0 := by
      simpa [S, Real.sqrt_mul hsub_pos.le] using hden2_neg.ne
    have hsplit_quot :
        -((rNeg * x - mu2 - S) / (rPos * x - mu2 - S)) =
        -((rNeg * x - mu2) / (rPos * x - mu2)) -
          (rNeg - rPos) * x * S / ((rPos * x - mu2) * (rPos * x - mu2 - S)) := by
      apply mul_right_cancel₀ (mul_ne_zero hden_neg.ne hden2')
      calc -((rNeg * x - mu2 - S) / (rPos * x - mu2 - S)) *
            ((rPos * x - mu2) * (rPos * x - mu2 - S))
        _ = -((rNeg * x - mu2 - S) / (rPos * x - mu2 - S) * (rPos * x - mu2 - S)) *
              (rPos * x - mu2) := by ring
        _ = -(rNeg * x - mu2 - S) * (rPos * x - mu2) := by rw [div_mul_cancel₀ _ hden2']
        _ = -(rNeg * x - mu2) * (rPos * x - mu2 - S) - (rNeg - rPos) * x * S := by ring
        _ = -((rNeg * x - mu2) / (rPos * x - mu2) * (rPos * x - mu2)) *
              (rPos * x - mu2 - S) -
            ((rNeg - rPos) * x * S / ((rPos * x - mu2) * (rPos * x - mu2 - S)) *
              ((rPos * x - mu2) * (rPos * x - mu2 - S))) := by
            rw [div_mul_cancel₀ _ hden_neg.ne,
              div_mul_cancel₀ _ (mul_ne_zero hden_neg.ne hden2')]
        _ = (-((rNeg * x - mu2) / (rPos * x - mu2)) -
              (rNeg - rPos) * x * S / ((rPos * x - mu2) * (rPos * x - mu2 - S))) *
              ((rPos * x - mu2) * (rPos * x - mu2 - S)) := by ring
    have hrat_diff :
        -((rNeg * x - mu2) / (rPos * x - mu2)) - -((rNeg * xPos - mu2) / (rPos * xPos - mu2)) =
        -(xPos - x) * ((rNeg - rPos) * mu2 / ((rPos * x - mu2) * (rPos * xPos - mu2))) := by
      have h1 : (rPos * x - mu2) * (rPos * xPos - mu2) ≠ 0 :=
        mul_ne_zero hden_neg.ne hden_xPos_neg.ne
      rw [← mul_div_assoc, eq_div_iff h1]
      calc (-((rNeg * x - mu2) / (rPos * x - mu2)) -
              -((rNeg * xPos - mu2) / (rPos * xPos - mu2))) *
            ((rPos * x - mu2) * (rPos * xPos - mu2))
        _ = -((rNeg * x - mu2) / (rPos * x - mu2) * (rPos * x - mu2)) * (rPos * xPos - mu2) +
              ((rNeg * xPos - mu2) / (rPos * xPos - mu2) * (rPos * xPos - mu2)) *
                (rPos * x - mu2) := by ring
        _ = -(rNeg * x - mu2) * (rPos * xPos - mu2) +
              (rNeg * xPos - mu2) * (rPos * x - mu2) := by
            rw [div_mul_cancel₀ _ hden_neg.ne, div_mul_cancel₀ _ hden_xPos_neg.ne]
        _ = -(xPos - x) * ((rNeg - rPos) * mu2) := by ring
    have hsq_div : (xPos - x) / Real.sqrt (xPos - x) = Real.sqrt (xPos - x) := by
      rw [div_eq_iff hsq_sub_ne, Real.mul_self_sqrt hsub_pos.le]
    have hslope_eq : -(φNeg x - φNeg xPos) / Real.sqrt (xPos - x) =
        Real.sqrt (xPos - x) * slope φNeg xPos x := by
      rw [slope_def_field, div_eq_iff hsq_sub_ne]
      have hmul_sq : Real.sqrt (xPos - x) * Real.sqrt (xPos - x) = xPos - x :=
        Real.mul_self_sqrt hsub_pos.le
      calc -(φNeg x - φNeg xPos)
        _ = (xPos - x) * ((φNeg x - φNeg xPos) / (x - xPos)) := by
            have hne : x - xPos ≠ 0 := by linarith
            field_simp [hne]; ring
        _ = (Real.sqrt (xPos - x) * Real.sqrt (xPos - x)) *
              ((φNeg x - φNeg xPos) / (x - xPos)) := by rw [hmul_sq]
        _ = Real.sqrt (xPos - x) * ((φNeg x - φNeg xPos) / (x - xPos)) *
              Real.sqrt (xPos - x) := by ring
    rw [hsplit_quot]
    calc ((-((rNeg * x - mu2) / (rPos * x - mu2)) -
            (rNeg - rPos) * x * S / ((rPos * x - mu2) * (rPos * x - mu2 - S))) * φNeg x -
          -((rNeg * xPos - mu2) / (rPos * xPos - mu2)) * φNeg xPos) / Real.sqrt (xPos - x)
      _ = -(((rNeg - rPos) * x * S / ((rPos * x - mu2) * (rPos * x - mu2 - S))) * φNeg x /
              Real.sqrt (xPos - x)) +
          (-((rNeg * x - mu2) / (rPos * x - mu2)) -
            -((rNeg * xPos - mu2) / (rPos * xPos - mu2))) / Real.sqrt (xPos - x) * φNeg x +
          ((rNeg * xPos - mu2) / (rPos * xPos - mu2)) *
            (-(φNeg x - φNeg xPos) / Real.sqrt (xPos - x)) := by ring
      _ = -((rNeg - rPos) * x * Real.sqrt (x + xNeg) * φNeg x /
            ((rPos * x - mu2) *
              (rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg))))) -
          Real.sqrt (xPos - x) *
            ((rNeg - rPos) * mu2 / ((rPos * x - mu2) * (rPos * xPos - mu2))) * φNeg x +
          ((rNeg * xPos - mu2) / (rPos * xPos - mu2)) * Real.sqrt (xPos - x) *
            slope φNeg xPos x := by
          have hmid : (xPos - x) *
                ((rNeg - rPos) * mu2 / ((rPos * x - mu2) * (rPos * xPos - mu2))) /
                Real.sqrt (xPos - x) =
              Real.sqrt (xPos - x) *
                ((rNeg - rPos) * mu2 / ((rPos * x - mu2) * (rPos * xPos - mu2))) := by
            rw [mul_div_right_comm, hsq_div]
          rw [hrat_diff, neg_mul, neg_div, hmid, hslope_eq]
          dsimp [S]
          rw [← Real.sqrt_mul hsub_pos.le]
          have hcancel : (rNeg - rPos) * x * Real.sqrt ((xPos - x) * (x + xNeg)) /
                ((rPos * x - mu2) * (rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg)))) *
                φNeg x / Real.sqrt (xPos - x) =
              (rNeg - rPos) * x * Real.sqrt (x + xNeg) * φNeg x /
                ((rPos * x - mu2) * (rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg)))) := by
            rw [Real.sqrt_mul hsub_pos.le]
            apply mul_right_cancel₀ hsq_sub_ne
            rw [div_mul_cancel₀ _ hsq_sub_ne]
            ring
          rw [hcancel]
          ring
  rw [tendsto_congr' hev_eq]
  have hcont_sqrt_sub : Tendsto (fun x : ℝ ↦ Real.sqrt (xPos - x)) (𝓝[<] xPos) (𝓝 0) := by
    have h1 : Continuous (fun x : ℝ ↦ Real.sqrt (xPos - x)) := by fun_prop
    simpa using (h1.continuousAt (x := xPos)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ_tend : Tendsto φNeg (𝓝[<] xPos) (𝓝 (φNeg xPos)) :=
    hφ_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun x : ℝ ↦
      (rNeg - rPos) * x * Real.sqrt (x + xNeg) * φNeg x /
        ((rPos * x - mu2) * (rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg)))))
      (𝓝[<] xPos)
      (𝓝 ((rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) * φNeg xPos /
        (rPos * xPos - mu2) ^ 2)) := by
    have hnum : Tendsto (fun x : ℝ ↦ (rNeg - rPos) * x * Real.sqrt (x + xNeg) * φNeg x)
        (𝓝[<] xPos)
        (𝓝 ((rNeg - rPos) * xPos * Real.sqrt (xPos + xNeg) * φNeg xPos)) := by
      have hc : Continuous (fun x : ℝ ↦ (rNeg - rPos) * x * Real.sqrt (x + xNeg)) := by fun_prop
      exact ((hc.continuousAt (x := xPos)).tendsto.mono_left nhdsWithin_le_nhds).mul hφ_tend
    have hden : Tendsto (fun x : ℝ ↦
        (rPos * x - mu2) * (rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg))))
        (𝓝[<] xPos) (𝓝 ((rPos * xPos - mu2) * (rPos * xPos - mu2 - 0))) := by
      have hc : Continuous (fun x : ℝ ↦
          (rPos * x - mu2) * (rPos * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg)))) := by
        fun_prop
      simpa using (hc.continuousAt (x := xPos)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_eq :
        ((rNeg - rPos) * xPos * Real.sqrt (xPos + xNeg) * φNeg xPos) /
          ((rPos * xPos - mu2) * (rPos * xPos - mu2 - 0)) =
        (rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) * φNeg xPos /
          (rPos * xPos - mu2) ^ 2 := by
      rw [xPos_add_xNeg_eq]; ring
    rw [← hlim_eq]
    exact hnum.div hden (by simp [hden_xPos_neg.ne])
  have ht2 : Tendsto (fun x : ℝ ↦
      Real.sqrt (xPos - x) *
        ((rNeg - rPos) * mu2 / ((rPos * x - mu2) * (rPos * xPos - mu2))) * φNeg x)
      (𝓝[<] xPos) (𝓝 0) := by
    have hcat : ContinuousAt (fun x : ℝ ↦
        (rNeg - rPos) * mu2 / ((rPos * x - mu2) * (rPos * xPos - mu2))) xPos :=
      ContinuousAt.div continuousAt_const
        (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).mul continuousAt_const)
        (mul_ne_zero hden_xPos_neg.ne hden_xPos_neg.ne)
    simpa using (hcont_sqrt_sub.mul (hcat.tendsto.mono_left nhdsWithin_le_nhds)).mul hφ_tend
  have ht3 : Tendsto (fun x : ℝ ↦
      ((rNeg * xPos - mu2) / (rPos * xPos - mu2)) * Real.sqrt (xPos - x) *
        slope φNeg xPos x)
      (𝓝[<] xPos) (𝓝 0) := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hφ_diff.hasDerivAt).mono_left
      (nhdsWithin_mono (s := Iio xPos) xPos (fun _ hx ↦ ne_of_lt hx))
    simpa using (tendsto_const_nhds.mul hcont_sqrt_sub).mul hsl
  simpa using (ht1.neg.sub ht2).add ht3

/-- Theorem 4.4 (Critical regime $r_+ = r_+^\star$, line 587):
$\gamma = x_+ = p = \mu_2 / r_+^\star$, $\kappa = 1/2$, and as $x \to x_+^-$,
$$\sqrt{x_+ - x}\,\Phi_+^{\mathrm{cont}}(x) \longrightarrow
\frac{(r_- - r_+) x_+ \phi_-(x_+)}{\sqrt{2\sqrt{\mu_1^2 + \mu_2^2}}}.$$ -/
theorem meromorphicContinuationPos_asymp_critical {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (hcrit : rPos = critReflPos mu1 mu2)
    {φNeg : ℝ → ℝ} (hφ_cont : ContinuousAt φNeg (discriminantBranchPointPos mu1 mu2)) :
    let xPos := discriminantBranchPointPos mu1 mu2
    tailDecayRatePos rPos mu1 mu2 = xPos ∧
    tailPolyExponentPos rPos mu1 mu2 = 1 / 2 ∧
    Tendsto (fun x : ℝ ↦
      Real.sqrt (xPos - x) * meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg x)
      (𝓝[<] xPos)
      (𝓝 ((rNeg - rPos) * xPos * φNeg xPos / Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)))) := by
  intro xPos
  obtain ⟨hdisc, hxPos_pos, hxNeg_pos, _, hxPos_eq, _, _, hp_eq_iff, hdenom_xPos, _⟩ :=
    branchPoint_and_pole_ordering hrec
  have hdecay : tailDecayRatePos rPos mu1 mu2 = xPos := by
    simp [tailDecayRatePos, hcrit, hxPos_eq, xPos]
  have hexp : tailPolyExponentPos rPos mu1 mu2 = 1 / 2 := by
    simp [tailPolyExponentPos, hcrit]
  refine ⟨hdecay, hexp, ?_⟩
  set xNeg := discriminantBranchPointNeg mu1 mu2
  have hden_zero : rPos * xPos - mu2 = 0 := by
    rw [hdenom_xPos, hcrit, sub_self, mul_zero]
  have hp_eq : continuationPolePos rPos mu1 mu2 = xPos := hp_eq_iff.mpr hcrit
  have hev_eq : (fun x : ℝ ↦
      Real.sqrt (xPos - x) * meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg x) =ᶠ[𝓝[<] xPos]
      fun x : ℝ ↦
        (rNeg * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg))) * φNeg x /
          (Real.sqrt (x + xNeg) + rPos * Real.sqrt (xPos - x)) := by
    filter_upwards [Ioo_mem_nhdsLT hxPos_pos] with x ⟨hx_pos, hx_lt⟩
    have hsub_pos : 0 < xPos - x := sub_pos.mpr hx_lt
    have hsum_pos : 0 < x + xNeg := by linarith
    have hsq_sub_ne : Real.sqrt (xPos - x) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
    have hden_factor : rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2) =
        -Real.sqrt (xPos - x) * (Real.sqrt (x + xNeg) + rPos * Real.sqrt (xPos - x)) := by
      rw [hdisc x, Real.sqrt_mul hsub_pos.le]
      have hlin : rPos * x - mu2 = -rPos * (Real.sqrt (xPos - x) * Real.sqrt (xPos - x)) := by
        rw [Real.mul_self_sqrt hsub_pos.le]
        linear_combination hden_zero
      rw [hlin]
      ring
    have hden_ne : Real.sqrt (x + xNeg) + rPos * Real.sqrt (xPos - x) ≠ 0 := by
      intro h0
      have h1 : Real.sqrt (xPos - x) *
          (Real.sqrt (x + xNeg) + rPos * Real.sqrt (xPos - x)) = 0 := by
        rw [h0, mul_zero]
      have h2 : rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2) = 0 := by
        rw [hden_factor]; linarith
      have hconj := denom_conjugate_identity rPos mu1 mu2 x
        (by rw [hdisc x]; exact mul_nonneg hsub_pos.le hsum_pos.le)
      rw [h2, zero_mul, hp_eq] at hconj
      have hpos_prod : 0 < (1 + rPos ^ 2) * x * (xPos - x) := by positivity
      linarith
    dsimp [meromorphicContinuationPos]
    rw [hden_factor, hdisc x]
    field_simp [hsq_sub_ne, hden_ne]
    ring
  rw [tendsto_congr' hev_eq]
  have hnum_lim : rNeg * xPos - mu2 - 0 = (rNeg - rPos) * xPos := by
    linear_combination hden_zero
  have hnum : Tendsto (fun x : ℝ ↦
      (rNeg * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg))) * φNeg x)
      (𝓝[<] xPos) (𝓝 ((rNeg - rPos) * xPos * φNeg xPos)) := by
    have hc : Continuous (fun x : ℝ ↦
        rNeg * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg))) := by fun_prop
    have h1 : Tendsto (fun x : ℝ ↦
        rNeg * x - mu2 - Real.sqrt ((xPos - x) * (x + xNeg)))
        (𝓝[<] xPos) (𝓝 (rNeg * xPos - mu2 - 0)) := by
      simpa using (hc.continuousAt (x := xPos)).tendsto.mono_left nhdsWithin_le_nhds
    rw [hnum_lim] at h1
    exact h1.mul (hφ_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hden : Tendsto (fun x : ℝ ↦ Real.sqrt (x + xNeg) + rPos * Real.sqrt (xPos - x))
      (𝓝[<] xPos) (𝓝 (Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)))) := by
    have hc : Continuous (fun x : ℝ ↦ Real.sqrt (x + xNeg) + rPos * Real.sqrt (xPos - x)) := by
      fun_prop
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt (x + xNeg) + rPos * Real.sqrt (xPos - x))
        (𝓝[<] xPos) (𝓝 (Real.sqrt (xPos + xNeg) + rPos * 0)) := by
      simpa using (hc.continuousAt (x := xPos)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_eq : Real.sqrt (xPos + xNeg) + rPos * 0 =
        Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) := by
      rw [xPos_add_xNeg_eq]; ring
    rwa [hlim_eq] at h1
  have hden_pos : 0 < Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) :=
    Real.sqrt_pos.mpr
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_neg hrec.1])))
  exact hnum.div hden hden_pos.ne'

/-- Theorem 4.4 (Supercritical regime $r_+ > r_+^\star$, line 586):
$\gamma = p = 2\frac{r_+ \mu_2 - \mu_1}{1 + r_+^2}$, $\kappa = 0$, and as $x \to p^-$,
$$(p - x)\,\Phi_+^{\mathrm{cont}}(x) \longrightarrow
\frac{2(r_- - r_+)(r_+ p - \mu_2)\,\phi_-(p)}{1 + r_+^2}.$$ -/
theorem meromorphicContinuationPos_asymp_supercritical {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (hsup : critReflPos mu1 mu2 < rPos)
    {φNeg : ℝ → ℝ} (hφ_cont : ContinuousAt φNeg (continuationPolePos rPos mu1 mu2)) :
    let p := continuationPolePos rPos mu1 mu2
    tailDecayRatePos rPos mu1 mu2 = p ∧
    tailPolyExponentPos rPos mu1 mu2 = 0 ∧
    Tendsto (fun x : ℝ ↦ (p - x) * meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg x)
      (𝓝[<] p)
      (𝓝 (2 * (rNeg - rPos) * (rPos * p - mu2) * φNeg p / (1 + rPos ^ 2))) := by
  intro p
  have hnot_lt : ¬ (rPos < critReflPos mu1 mu2) := not_lt.mpr hsup.le
  have hnot_eq : rPos ≠ critReflPos mu1 mu2 := hsup.ne'
  have hdecay : tailDecayRatePos rPos mu1 mu2 = p := by
    simp [tailDecayRatePos, hnot_lt, hnot_eq, p]
  have hexp : tailPolyExponentPos rPos mu1 mu2 = 0 := by
    simp [tailPolyExponentPos, hnot_lt, hnot_eq]
  refine ⟨hdecay, hexp, ?_⟩
  obtain ⟨hdisc, _, hxNeg_pos, hp_pos, _, _, hp_le_xPos, hp_eq_iff, _, hdenom_p⟩ :=
    branchPoint_and_pole_ordering hrec
  set xPos := discriminantBranchPointPos mu1 mu2
  set xNeg := discriminantBranchPointNeg mu1 mu2
  have hp_lt_xPos : p < xPos := lt_of_le_of_ne hp_le_xPos (mt hp_eq_iff.mp hnot_eq)
  have hrPos_lt_critNeg : rPos < critReflNeg mu1 mu2 :=
    lt_trans hrec.2.1 (critRefl_props mu1 mu2).2.2.2.2
  have hden_p_pos : 0 < rPos * p - mu2 := by
    rw [hdenom_p]
    have hnum_pos : 0 < mu2 * (rPos - critReflPos mu1 mu2) * (rPos - critReflNeg mu1 mu2) :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hrec.1 (sub_pos.mpr hsup))
        (sub_neg.mpr hrPos_lt_critNeg)
    exact div_pos hnum_pos (by positivity)
  have hdisc_p_pos : 0 < mu2 ^ 2 - 2 * mu1 * p - p ^ 2 := by
    rw [hdisc p]
    exact mul_pos (sub_pos.mpr hp_lt_xPos) (by linarith)
  have hsqrt_p_eq : Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2) = rPos * p - mu2 := by
    have hconj := denom_conjugate_identity rPos mu1 mu2 p hdisc_p_pos.le
    change (rPos * p - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2)) *
        (rPos * p - mu2 + Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2)) =
      -(1 + rPos ^ 2) * p * (p - p) at hconj
    simp only [sub_self, mul_zero] at hconj
    rcases mul_eq_zero.mp hconj with h1 | h2
    · linarith
    · exfalso
      have : 0 < Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2) := Real.sqrt_pos.mpr hdisc_p_pos
      linarith
  have hev_eq : (fun x : ℝ ↦
      (p - x) * meromorphicContinuationPos rPos rNeg mu1 mu2 φNeg x) =ᶠ[𝓝[<] p]
      fun x : ℝ ↦
        (rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) *
          (rPos * x - mu2 + Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) * φNeg x /
          ((1 + rPos ^ 2) * x) := by
    filter_upwards [Ioo_mem_nhdsLT hp_pos] with x ⟨hx_pos, hx_lt⟩
    have hdisc_x_pos : 0 < mu2 ^ 2 - 2 * mu1 * x - x ^ 2 := by
      rw [hdisc x]
      exact mul_pos (by linarith) (by linarith)
    have hconj := denom_conjugate_identity rPos mu1 mu2 x hdisc_x_pos.le
    have hden_ne : rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hconj
      have : 0 < (1 + rPos ^ 2) * x * (p - x) := by positivity
      linarith
    have h1_ne : (1 + rPos ^ 2) * x ≠ 0 := by positivity
    dsimp [meromorphicContinuationPos]
    rw [eq_div_iff h1_ne,
      show (p - x) * (-((rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) /
          (rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2))) * φNeg x) *
          ((1 + rPos ^ 2) * x) =
        ((rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) /
          (rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2))) *
          (-(1 + rPos ^ 2) * x * (p - x)) * φNeg x by ring,
      ← hconj, ← mul_assoc, div_mul_cancel₀ _ hden_ne]
  rw [tendsto_congr' hev_eq]
  have hnum : Tendsto (fun x : ℝ ↦
      (rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) *
        (rPos * x - mu2 + Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) * φNeg x)
      (𝓝[<] p) (𝓝 (((rNeg - rPos) * p) * (2 * (rPos * p - mu2)) * φNeg p)) := by
    have h1 := ((show Continuous (fun x : ℝ ↦
        (rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) *
          (rPos * x - mu2 + Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2))) by
      fun_prop).continuousAt (x := p)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio p))
    rw [show (rNeg * p - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2)) *
        (rPos * p - mu2 + Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2)) =
        ((rNeg - rPos) * p) * (2 * (rPos * p - mu2)) by rw [hsqrt_p_eq]; ring] at h1
    exact h1.mul (hφ_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hden : Tendsto (fun x : ℝ ↦ (1 + rPos ^ 2) * x) (𝓝[<] p) (𝓝 ((1 + rPos ^ 2) * p)) :=
    ((show Continuous (fun x : ℝ ↦ (1 + rPos ^ 2) * x) by fun_prop).continuousAt
      (x := p)).tendsto.mono_left nhdsWithin_le_nhds
  rw [show 2 * (rNeg - rPos) * (rPos * p - mu2) * φNeg p / (1 + rPos ^ 2) =
      (((rNeg - rPos) * p) * (2 * (rPos * p - mu2)) * φNeg p) / ((1 + rPos ^ 2) * p) by
    rw [show (((rNeg - rPos) * p) * (2 * (rPos * p - mu2)) * φNeg p) =
      (2 * (rNeg - rPos) * (rPos * p - mu2) * φNeg p) * p by ring,
      mul_div_mul_right _ _ hp_pos.ne']]
  exact hnum.div hden (by positivity)

/-- Doubly critical property of the symmetric model (`main.tex`, line 603):
for $(\mu_1, \mu_2, r_-, r_+) = (0, -1, 1, -1)$, $r_+ = r_+^\star = -1$ and $r_- = r_-^\star = 1$,
giving exponential decay rate $\gamma = 1$ and polynomial exponent $\kappa = 1/2$, matching
$\pi_\pm(u) = \frac{1}{2\sqrt{\pi}} |u|^{-1/2} e^{-|u|}$ from Proposition 3.7. -/
theorem symmetric_is_doubly_critical :
    critReflPos 0 (-1) = -1 ∧
    critReflNeg 0 (-1) = 1 ∧
    tailDecayRatePos (-1) 0 (-1) = 1 ∧
    tailPolyExponentPos (-1) 0 (-1) = 1 / 2 := by
  have hpos : critReflPos 0 (-1) = -1 := by simp [critReflPos]
  exact ⟨hpos, by simp [critReflNeg], by simp [tailDecayRatePos, hpos],
    by simp [tailPolyExponentPos, hpos]⟩

private lemma not_exists_tendsto_div_sqrt_of_centered {f : ℝ → ℝ} {a c Lc : ℝ} (hc : 0 < c)
    (htend : Tendsto (fun x : ℝ ↦ (f x - c) / Real.sqrt (a - x)) (𝓝[<] a) (𝓝 Lc)) :
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ f x / Real.sqrt (a - x)) (𝓝[<] a) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hsub : Tendsto (fun x : ℝ ↦ c / Real.sqrt (a - x)) (𝓝[<] a) (𝓝 (L - Lc)) :=
    (hL.sub htend).congr fun x ↦ by ring
  have hsqrt0 : Tendsto (fun x : ℝ ↦ Real.sqrt (a - x)) (𝓝[<] a) (𝓝 0) := by
    simpa using ((show Continuous (fun x : ℝ ↦ Real.sqrt (a - x)) by fun_prop).continuousAt
      (x := a)).tendsto.mono_left nhdsWithin_le_nhds
  have hmul0 : Tendsto (fun _ : ℝ ↦ c) (𝓝[<] a) (𝓝 0) := by
    have h1 := (hsub.mul hsqrt0).congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
      exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hx)))
    rwa [mul_zero] at h1
  linarith [tendsto_nhds_unique hmul0 tendsto_const_nhds]

/-- Explicit subcritical parameter witness for the discrepancy in `main.tex`, line 585:
for the recurrent subcritical tuple $(\mu_1, \mu_2, r_+, r_-) = (0, -1, -2, 1)$
($r_+ = -2 < -1 = r_+^\star$, $x_+ = 1$) and any $\phi_-$ differentiable at $1$ with
$\phi_-(1) > 0$ (in particular any stationary BAR lateral transform),
$\Phi_+^{\mathrm{cont}}(1) = 2\phi_-(1) > 0$, the uncentered ratio has no finite limit as
$x \to 1^-$, and the centered ratio tends to $-3\sqrt{2}\,\phi_-(1) < 0$ (opposite in sign to
$+3\sqrt{2}\,\phi_-(1)$; see `bar_subcritical_printed_asymptotic_false` for the universal BAR
refutation across all recurrent subcritical parameters). -/
theorem meromorphicContinuationPos_subcritical_printed_rhs_ne {φNeg : ℝ → ℝ}
    (hφ_diff : DifferentiableAt ℝ φNeg 1) (hφ_pos : 0 < φNeg 1) :
    IsRecurrent (-2) 1 0 (-1) ∧ (-2 : ℝ) < critReflPos 0 (-1) ∧
    discriminantBranchPointPos 0 (-1) = 1 ∧
    meromorphicContinuationPos (-2) 1 0 (-1) φNeg 1 = 2 * φNeg 1 ∧
    Tendsto (fun x : ℝ ↦
      (meromorphicContinuationPos (-2) 1 0 (-1) φNeg x - 2 * φNeg 1) / Real.sqrt (1 - x))
      (𝓝[<] 1) (𝓝 (-(3 * Real.sqrt 2 * φNeg 1))) ∧
    ¬ ∃ L : ℝ, Tendsto (fun x : ℝ ↦
      meromorphicContinuationPos (-2) 1 0 (-1) φNeg x / Real.sqrt (1 - x))
      (𝓝[<] 1) (𝓝 L) := by
  have hrec : IsRecurrent (-2) 1 0 (-1) := by rw [IsRecurrent_iff]; norm_num
  have hcrit : critReflPos 0 (-1) = -1 := by simp [critReflPos]
  have hxPos : discriminantBranchPointPos 0 (-1) = 1 := by simp [discriminantBranchPointPos]
  have hval1 : meromorphicContinuationPos (-2) 1 0 (-1) φNeg 1 = 2 * φNeg 1 := by
    simp only [meromorphicContinuationPos]; norm_num
  obtain ⟨_, _, htend⟩ := meromorphicContinuationPos_asymp_subcritical
    hrec (by linarith) (by simpa [hxPos] using hφ_diff)
  rw [hxPos, hval1] at htend
  have hlim : -((1 - (-2 : ℝ)) * 1 * Real.sqrt (2 * Real.sqrt (0 ^ 2 + (-1) ^ 2)) * φNeg 1 /
      ((-2) * 1 - (-1)) ^ 2) = -(3 * Real.sqrt 2 * φNeg 1) := by norm_num
  rw [hlim] at htend
  exact ⟨hrec, by linarith, hxPos, hval1, htend,
    not_exists_tendsto_div_sqrt_of_centered (by positivity) htend⟩

end TailRegimes

/-! ### 3. Complex Meromorphic Continuation, BAR Positivity, and Negative-Axis Symmetry -/

section BarMeromorphicContinuation

/-- Complex meromorphic continuation of $\phi_+(x)$ across $\mathrm{Re}(x) = 0$ (`main.tex`,
line 578): equal to `lateralLaplacePos πPos x` on $\{\mathrm{Re}(x) \le 0\}$ and continued to
$\{\mathrm{Re}(x) > 0\}$ via $-\frac{k_-(x, Y^-(x))}{k_+(x, Y^-(x))}\phi_-(x)$. -/
def complexMeromorphicContinuationPos (rPos rNeg mu1 mu2 : ℝ)
    (πPos πNeg : Measure ℝ) (x : ℂ) : ℂ :=
  if x.re ≤ 0 then lateralLaplacePos πPos x
  else -(boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) /
    boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x)) * lateralLaplaceNeg πNeg x

lemma complexMeromorphicContinuationPos_def (rPos rNeg mu1 mu2 : ℝ)
    (πPos πNeg : Measure ℝ) (x : ℂ) :
    complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg x =
      if x.re ≤ 0 then lateralLaplacePos πPos x
      else -(boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) /
        boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x)) * lateralLaplaceNeg πNeg x := by rfl

lemma complexMeromorphicContinuationPos_eq_of_re_nonpos (rPos rNeg mu1 mu2 : ℝ)
    (πPos πNeg : Measure ℝ) {x : ℂ} (hx : x.re ≤ 0) :
    complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg x =
      lateralLaplacePos πPos x := by
  simp [complexMeromorphicContinuationPos, hx]

lemma complexMeromorphicContinuationPos_eq_of_re_pos (rPos rNeg mu1 mu2 : ℝ)
    (πPos πNeg : Measure ℝ) {x : ℂ} (hx : 0 < x.re) :
    complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg x =
      -(boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) /
        boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x)) * lateralLaplaceNeg πNeg x := by
  simp [complexMeromorphicContinuationPos, not_le.mpr hx]

/-- Strict positivity and branch-point bound $0 < \gamma \le x_+$ for `tailDecayRatePos`. -/
theorem tailDecayRatePos_pos_and_le_branchPoint {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    0 < tailDecayRatePos rPos mu1 mu2 ∧
      tailDecayRatePos rPos mu1 mu2 ≤ discriminantBranchPointPos mu1 mu2 := by
  obtain ⟨_, hxPos_pos, _, hp_pos, hxPos_eq, _, hp_le_xPos, _, _, _⟩ :=
    branchPoint_and_pole_ordering hrec
  dsimp [tailDecayRatePos]
  split_ifs with hlt heq
  · exact ⟨hxPos_pos, le_rfl⟩
  · rw [← heq] at hxPos_eq
    exact ⟨hxPos_eq ▸ hxPos_pos, hxPos_eq.symm.le⟩
  · exact ⟨hp_pos, hp_le_xPos⟩

private lemma complex_sqrt_ofReal_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Complex.sqrt (t : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.ofReal_re,
    Complex.ofReal_im, le_rfl, ↓reduceIte, sub_self, Real.sqrt_zero, Complex.ofReal_zero,
    zero_div, one_mul, zero_mul, add_zero, add_self_div_two]

private lemma complex_sq_sqrt_all (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, Complex.sqrt, ← Complex.cpow_add _ _ hz]
    norm_num

/-- Complex conjugate factorization of the denominator $k_+(x, Y^-(x))$ on all of $\mathbb{C}$:
$$(r_+ x - \mu_2 - \sqrt{\Delta(x)})(r_+ x - \mu_2 + \sqrt{\Delta(x)})
  = (1 + r_+^2) x (x - p).$$ -/
lemma complex_denom_conjugate_identity (rPos mu1 mu2 : ℝ) (x : ℂ) :
    boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x) *
      ((rPos : ℂ) * x - (mu2 : ℂ) +
        Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2)) =
      ((1 + rPos ^ 2 : ℝ) : ℂ) * x * (x - (continuationPolePos rPos mu1 mu2 : ℂ)) := by
  rw [boundaryPolyPos_def, kernelRootNeg_def]
  set S : ℂ := Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2)
  have hsq : S ^ 2 = (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2 := complex_sq_sqrt_all _
  have h1 : ((1 + rPos ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  dsimp [continuationPolePos]
  push_cast at h1 ⊢
  field_simp [h1]
  linear_combination -hsq

/-- For every $x \in \mathbb{C}$ with $\mathrm{Re}(x) > -x_-$ and
$x_+ - x \in \mathbb{C} \setminus (-\infty, 0]$, the complex discriminant
$\mu_2^2 - 2\mu_1 x - x^2$ lies in $\mathbb{C} \setminus (-\infty, 0]$. -/
lemma discriminant_mem_slitPlane_of_re_gt {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) {x : ℂ}
    (hre : -discriminantBranchPointNeg mu1 mu2 < x.re)
    (hslit : (discriminantBranchPointPos mu1 mu2 : ℂ) - x ∈ Complex.slitPlane) :
    (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2 ∈ Complex.slitPlane := by
  obtain ⟨hdisc, _, _, _, _, _, _, _, _, _⟩ := branchPoint_and_pole_ordering hrec
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  rw [not_or, not_lt, ne_eq, not_not] at hnot
  rcases hnot with ⟨hΔ_re, hΔ_im⟩
  have him_eq : ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2).im =
      -2 * x.im * (x.re + mu1) := by
    simp [sq]; ring
  rw [him_eq] at hΔ_im
  have hzero : x.im = 0 ∨ x.re + mu1 = 0 := by
    rcases mul_eq_zero.mp hΔ_im with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr h2
  rcases hzero with him0 | hre_mu1
  · have hre_eq : ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2).re =
        (discriminantBranchPointPos mu1 mu2 - x.re) *
          (x.re + discriminantBranchPointNeg mu1 mu2) := by
      have h1 : ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2).re =
          mu2 ^ 2 - 2 * mu1 * x.re - x.re ^ 2 := by
        simp [sq, him0]
      rw [h1, hdisc x.re]
    rw [hre_eq] at hΔ_re
    have hsum_pos : 0 < x.re + discriminantBranchPointNeg mu1 mu2 := by linarith
    have hsub_nonpos : discriminantBranchPointPos mu1 mu2 - x.re ≤ 0 :=
      nonpos_of_mul_nonpos_left hΔ_re hsum_pos
    rcases Complex.mem_slitPlane_iff.mp hslit with hpos | hne
    · simp only [sub_re, ofReal_re] at hpos; linarith
    · simp [him0] at hne
  · have hre_eq : ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2).re =
        mu1 ^ 2 + mu2 ^ 2 + x.im ^ 2 - (x.re + mu1) ^ 2 := by
      simp [sq]; ring
    rw [hre_eq, hre_mu1] at hΔ_re
    nlinarith [sq_pos_of_neg hrec.1, sq_nonneg mu1, sq_nonneg x.im]

/-- Nonvanishing of $k_+(x, Y^-(x))$ across the entire slit domain
$\{x \ne 0 \mid \gamma - x \in \mathbb{C} \setminus (-\infty, 0]\}$ in all three regimes. -/
lemma boundaryPolyPos_kernelRootNeg_ne_zero_of_slit {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) {x : ℂ} (hx0 : x ≠ 0)
    (hslit : (tailDecayRatePos rPos mu1 mu2 : ℂ) - x ∈ Complex.slitPlane) :
    boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x) ≠ 0 := by
  intro hk0
  by_cases hxp : x = (continuationPolePos rPos mu1 mu2 : ℂ)
  · subst hxp
    obtain ⟨hdisc, hxPos_pos, hxNeg_pos, hp_pos, hxPos_eq, _, _, hp_eq_iff, _, hdenom_p⟩ :=
      branchPoint_and_pole_ordering hrec
    have hsub : rPos < critReflPos mu1 mu2 := by
      by_contra hge
      have hrate_eq : tailDecayRatePos rPos mu1 mu2 = continuationPolePos rPos mu1 mu2 := by
        dsimp [tailDecayRatePos]
        rw [ite_eq_right hge]
        split_ifs with heq
        · have hp_eq := hp_eq_iff.mpr heq
          rw [hp_eq, hxPos_eq, heq]
        · rfl
      rw [hrate_eq, sub_self] at hslit
      exact Complex.slitPlane_ne_zero hslit rfl
    have hrPos_lt_critNeg : rPos < critReflNeg mu1 mu2 :=
      lt_trans hrec.2.1 (critRefl_props mu1 mu2).2.2.2.2
    have hden_p_neg : rPos * continuationPolePos rPos mu1 mu2 - mu2 < 0 := by
      rw [hdenom_p]
      have hnum_neg : mu2 * (rPos - critReflPos mu1 mu2) * (rPos - critReflNeg mu1 mu2) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hrec.1 (sub_neg.mpr hsub))
          (sub_neg.mpr hrPos_lt_critNeg)
      exact div_neg_of_neg_of_pos hnum_neg (by positivity)
    set p := continuationPolePos rPos mu1 mu2
    have hp_le : p ≤ discriminantBranchPointPos mu1 mu2 :=
      (branchPoint_and_pole_ordering hrec).2.2.2.2.2.2.1
    have hdisc_nn : 0 ≤ mu2 ^ 2 - 2 * mu1 * p - p ^ 2 := by
      rw [hdisc p]; exact mul_nonneg (by linarith) (by linarith)
    have harg_eq : (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (p : ℂ) - (p : ℂ) ^ 2 =
        ((mu2 ^ 2 - 2 * mu1 * p - p ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [boundaryPolyPos_def, kernelRootNeg_def, harg_eq,
      complex_sqrt_ofReal_nonneg hdisc_nn] at hk0
    have hre := congrArg Complex.re hk0
    simp only [add_re, mul_re, sub_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      zero_re] at hre
    linarith [Real.sqrt_nonneg (mu2 ^ 2 - 2 * mu1 * p - p ^ 2)]
  · have hconj := complex_denom_conjugate_identity rPos mu1 mu2 x
    rw [hk0, zero_mul] at hconj
    have h1 : ((1 + rPos ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero h1 hx0) (sub_ne_zero.mpr hxp) hconj.symm

/-- Complex removable limit at the origin:
$$-\frac{k_-(x, Y^-(x))}{k_+(x, Y^-(x))} \longrightarrow G(0)
  = -\frac{\mu_1 - r_- \mu_2}{\mu_1 - r_+ \mu_2} \quad \text{as } x \to 0, \; x \ne 0.$$ -/
lemma tendsto_continuationRatio_zero {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Tendsto (fun x : ℂ ↦ -(boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) /
        boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (bvpCoeffG rPos rNeg mu1 mu2 0)) := by
  let Δ : ℂ → ℂ := fun x ↦ (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2
  have hΔ0 : Δ 0 = ((mu2 ^ 2 : ℝ) : ℂ) := by dsimp [Δ]; push_cast; ring
  have hΔ0_slit : Δ 0 ∈ Complex.slitPlane := by
    rw [hΔ0, Complex.mem_slitPlane_iff]
    exact Or.inl (by rw [Complex.ofReal_re]; exact sq_pos_of_neg hrec.1)
  have hΔ_diff : DifferentiableAt ℂ Δ 0 := by
    dsimp [Δ]
    exact (((differentiableAt_const _).sub
      ((differentiableAt_const _).mul differentiableAt_fun_id)).sub
      (differentiableAt_fun_id.pow 2))
  have hsqrt_cont : ContinuousAt (fun x : ℂ ↦ Complex.sqrt (Δ x)) 0 :=
    (hΔ_diff.cpow_const (c := (2⁻¹ : ℂ)) hΔ0_slit).continuousAt
  have hsqrt0 : Complex.sqrt (Δ 0) = ((-mu2 : ℝ) : ℂ) := by
    rw [hΔ0, complex_sqrt_ofReal_nonneg (sq_nonneg mu2), Real.sqrt_sq_eq_abs, abs_of_neg hrec.1]
  let q : ℂ → ℂ := fun x ↦ (2 * (mu1 : ℂ) + x) / (Complex.sqrt (Δ x) - (mu2 : ℂ))
  have hden0_ne : Complex.sqrt (Δ 0) - (mu2 : ℂ) ≠ 0 := by
    rw [hsqrt0]; exact_mod_cast (by linarith [hrec.1] : -mu2 - mu2 ≠ 0)
  have hq_cont : ContinuousAt q 0 :=
    ((continuousAt_const.add continuousAt_id).div (hsqrt_cont.sub continuousAt_const) hden0_ne)
  have hq0 : q 0 = ((-(mu1 / mu2) : ℝ) : ℂ) := by
    dsimp [q]
    rw [hsqrt0]
    have hmu2_ne : (mu2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrec.1.ne
    push_cast
    field_simp [hmu2_ne]
    ring
  have hrat_cont : ContinuousAt (fun x : ℂ ↦ -(((rNeg : ℂ) + q x) / ((rPos : ℂ) + q x))) 0 := by
    refine ContinuousAt.neg (ContinuousAt.div (continuousAt_const.add hq_cont)
      (continuousAt_const.add hq_cont) ?_)
    rw [hq0]
    exact_mod_cast (by linarith [hrec.2.1] : rPos + -(mu1 / mu2) ≠ 0)
  have hrat0 : -(((rNeg : ℂ) + q 0) / ((rPos : ℂ) + q 0)) = bvpCoeffG rPos rNeg mu1 mu2 0 := by
    rw [hq0, (bvpCoeffG_zero hrec).1]
    have hreal_id : -((rNeg + -(mu1 / mu2)) / (rPos + -(mu1 / mu2))) =
        -((mu1 - rNeg * mu2) / (mu1 - rPos * mu2)) := by
      have hmu2 : mu2 ≠ 0 := hrec.1.ne
      have hd1 : rPos + -(mu1 / mu2) ≠ 0 := by linarith [hrec.2.1]
      have hd2 : mu1 - rPos * mu2 ≠ 0 := by linarith [hrec.rPos_mul_mu2_sub_mu1_pos]
      rw [neg_inj, div_eq_div_iff hd1 hd2]
      field_simp [hmu2]
      ring
    exact_mod_cast hreal_id
  have htend := (hrat0 ▸ hrat_cont.tendsto).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  refine htend.congr' ?_
  have hden_ev : ∀ᶠ x : ℂ in 𝓝[≠] (0 : ℂ), Complex.sqrt (Δ x) - (mu2 : ℂ) ≠ 0 :=
    nhdsWithin_le_nhds ((hsqrt_cont.sub continuousAt_const).eventually_ne hden0_ne)
  filter_upwards [self_mem_nhdsWithin, hden_ev] with x (hx : x ≠ 0) hden_x
  have hY_id : kernelRootNeg mu1 mu2 x = x * q x := by
    dsimp [q]
    rw [kernelRootNeg_def, mul_div_assoc', eq_div_iff hden_x]
    have hsq := complex_sq_sqrt_all (Δ x)
    dsimp [Δ] at hsq ⊢
    linear_combination -hsq
  rw [boundaryPolyNeg_def, boundaryPolyPos_def, hY_id]
  have h1 : (rNeg : ℂ) * x + x * q x = x * ((rNeg : ℂ) + q x) := by ring
  have h2 : (rPos : ℂ) * x + x * q x = x * ((rPos : ℂ) + q x) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hx]

/-- Realness, strict positivity $\phi_-(x) > 0$, and real differentiability of $x \mapsto \phi_-(x)$
at every $x > 0$ for any recurrent BAR probability triple (`main.tex`, line 589). -/
theorem lateralLaplaceNeg_real_pos_and_differentiable {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    DifferentiableOn ℂ (lateralLaplaceNeg πNeg) {z : ℂ | 0 < z.re} ∧
    ∀ x : ℝ, 0 < x →
      lateralLaplaceNeg πNeg (x : ℂ) = (((lateralLaplaceNeg πNeg (x : ℂ)).re : ℝ) : ℂ) ∧
      (lateralLaplaceNeg πNeg (x : ℂ)).re = (∫ u : ℝ, Real.exp (x * u) ∂πNeg) ∧
      0 < (lateralLaplaceNeg πNeg (x : ℂ)).re ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ (lateralLaplaceNeg πNeg (t : ℂ)).re) x := by
  have hdiff_c : DifferentiableOn ℂ (lateralLaplaceNeg πNeg) {z : ℂ | 0 < z.re} := by
    have heq : lateralLaplaceNeg πNeg = fun z : ℂ ↦ varphiNeg πNeg (-Complex.I * z) := by
      ext z
      rw [varphiNeg_def, show Complex.I * (-Complex.I * z) = z by
        calc Complex.I * (-Complex.I * z) = -(Complex.I ^ 2) * z := by ring
          _ = z := by rw [Complex.I_sq]; ring]
    rw [heq]
    refine (differentiableOn_varphiNeg hsuppNeg).comp
      ((differentiable_const (-Complex.I)).mul differentiable_id).differentiableOn ?_
    intro z (hz : 0 < z.re)
    change (-Complex.I * z).im < 0
    simp [hz]
  refine ⟨hdiff_c, fun x hx ↦ ?_⟩
  have hint_c := integrable_exp_negAxis hsuppNeg (x := (x : ℂ)) (by simp [hx.le])
  have hint_real : Integrable (fun u : ℝ ↦ Real.exp (x * u)) πNeg := by
    have heq : (fun u : ℝ ↦ Real.exp (x * u)) =
        fun u : ℝ ↦ (Complex.exp ((x : ℂ) * (u : ℂ))).re := by
      ext u; rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [heq]
    exact Complex.reCLM.integrable_comp hint_c
  have hlat_eq : lateralLaplaceNeg πNeg (x : ℂ) =
      (((∫ u : ℝ, Real.exp (x * u) ∂πNeg) : ℝ) : ℂ) := by
    rw [lateralLaplaceNeg_def]
    have h1 : (fun u : ℝ ↦ Complex.exp ((x : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ Complex.ofRealCLM (Real.exp (x * u)) := by
      ext u; simp [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [h1, Complex.ofRealCLM.integral_comp_comm hint_real]
    rfl
  have hre_eq : (lateralLaplaceNeg πNeg (x : ℂ)).re = ∫ u : ℝ, Real.exp (x * u) ∂πNeg := by
    rw [hlat_eq, Complex.ofReal_re]
  have hreal : lateralLaplaceNeg πNeg (x : ℂ) =
      (((lateralLaplaceNeg πNeg (x : ℂ)).re : ℝ) : ℂ) := by
    rw [hre_eq, ← hlat_eq]
  have hmass_pos : 0 < πNeg univ := by
    by_contra h0
    have hzero : πNeg univ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hπ0 : πNeg = 0 := Measure.measure_univ_eq_zero.mp hzero
    obtain ⟨_, _, _, hneg0_pos⟩ := lateral_mass_system hrec hsupp hsuppPos hsuppNeg hbar
    rw [hπ0, lateralLaplaceNeg_def, integral_zero_measure, zero_re] at hneg0_pos
    exact lt_irrefl 0 hneg0_pos
  have hpos : 0 < (lateralLaplaceNeg πNeg (x : ℂ)).re := by
    rw [hre_eq, integral_pos_iff_support_of_nonneg (fun u ↦ (Real.exp_pos _).le) hint_real]
    have hsupp_univ : Function.support (fun u : ℝ ↦ Real.exp (x * u)) = univ :=
      Set.eq_univ_of_forall fun u ↦ (Real.exp_pos _).ne'
    rwa [hsupp_univ]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hda_c : DifferentiableAt ℂ (lateralLaplaceNeg πNeg) (x : ℂ) :=
    (hdiff_c (x : ℂ) (by simp [hx])).differentiableAt (hopen.mem_nhds (by simp [hx]))
  have hda_r : DifferentiableAt ℝ (fun t : ℝ ↦ (lateralLaplaceNeg πNeg (t : ℂ)).re) x := by
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ lateralLaplaceNeg πNeg (t : ℂ)) x :=
      (hda_c.restrictScalars ℝ).comp x Complex.ofRealCLM.differentiableAt
    exact Complex.reCLM.differentiableAt.comp x hcomp
  exact ⟨hreal, hre_eq, hpos, hda_r⟩

/-- Holomorphic meromorphic continuation of $\phi_+(x)$ across $\mathrm{Re}(x) = 0$ onto the full
slit plane $\{x \in \mathbb{C} \mid \gamma - x \in \mathbb{C} \setminus (-\infty, 0]\}$ via the
kernel functional equation and Morera's theorem (`main.tex`, lines 577--579). -/
theorem differentiableOn_complexMeromorphicContinuationPos {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    let γ := tailDecayRatePos rPos mu1 mu2
    DifferentiableOn ℂ (complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg)
      {x : ℂ | (γ : ℂ) - x ∈ Complex.slitPlane} := by
  intro γ
  set Ω : Set ℂ := {x : ℂ | (γ : ℂ) - x ∈ Complex.slitPlane}
  set F : ℂ → ℂ := complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg
  obtain ⟨hγ_pos, hγ_le_xPos⟩ := tailDecayRatePos_pos_and_le_branchPoint hrec
  obtain ⟨_, _, hxNeg_pos, _, _, _, _, _, _, _⟩ := branchPoint_and_pole_ordering hrec
  have hΩ_open : IsOpen Ω :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hΩ_sub_xPos : ∀ {x : ℂ}, x ∈ Ω →
      (discriminantBranchPointPos mu1 mu2 : ℂ) - x ∈ Complex.slitPlane := by
    intro x hx
    change (γ : ℂ) - x ∈ Complex.slitPlane at hx
    rw [Complex.mem_slitPlane_iff] at hx ⊢
    rcases hx with hre | him
    · left
      simp only [sub_re, ofReal_re] at hre ⊢
      linarith
    · right
      simpa using him
  have hlatPos_eq : lateralLaplacePos πPos = fun x : ℂ ↦ varphiPos πPos (-Complex.I * x) := by
    ext x
    rw [varphiPos_def, show Complex.I * (-Complex.I * x) = x by
      calc Complex.I * (-Complex.I * x) = -(Complex.I ^ 2) * x := by ring
        _ = x := by rw [Complex.I_sq]; ring]
  have hlatNeg_eq : lateralLaplaceNeg πNeg = fun x : ℂ ↦ varphiNeg πNeg (-Complex.I * x) := by
    ext x
    rw [varphiNeg_def, show Complex.I * (-Complex.I * x) = x by
      calc Complex.I * (-Complex.I * x) = -(Complex.I ^ 2) * x := by ring
        _ = x := by rw [Complex.I_sq]; ring]
  have hcont_left : ContinuousOn (lateralLaplacePos πPos) {x : ℂ | x.re ≤ 0} := by
    rw [hlatPos_eq]
    exact (continuousOn_varphiPos hsuppPos).comp
      ((continuous_const.mul continuous_id).continuousOn) fun x (hx : x.re ≤ 0) ↦ by
        change 0 ≤ (-Complex.I * x).im; simp [hx]
  have hcont_neg_right : ContinuousOn (lateralLaplaceNeg πNeg) {x : ℂ | 0 ≤ x.re} := by
    rw [hlatNeg_eq]
    exact (continuousOn_varphiNeg hsuppNeg).comp
      ((continuous_const.mul continuous_id).continuousOn) fun x (hx : 0 ≤ x.re) ↦ by
        change (-Complex.I * x).im ≤ 0; simp [hx]
  have hdiff_left : DifferentiableOn ℂ (lateralLaplacePos πPos) {x : ℂ | x.re < 0} := by
    rw [hlatPos_eq]
    exact (differentiableOn_varphiPos hsuppPos).comp
      ((differentiable_const (-Complex.I)).mul differentiable_id).differentiableOn
      fun x (hx : x.re < 0) ↦ by change 0 < (-Complex.I * x).im; simp [hx]
  obtain ⟨hdiff_neg_right, _⟩ :=
    lateralLaplaceNeg_real_pos_and_differentiable hrec hsupp hsuppPos hsuppNeg hbar
  let R : ℂ → ℂ := fun x ↦ -(boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) /
    boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x))
  have hR_diff_at : ∀ x ∈ Ω, -discriminantBranchPointNeg mu1 mu2 < x.re → x ≠ 0 →
      DifferentiableAt ℂ R x := by
    intro x hxΩ hxre hx0
    have hΔ_slit : (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2 ∈ Complex.slitPlane :=
      discriminant_mem_slitPlane_of_re_gt hrec hxre (hΩ_sub_xPos hxΩ)
    have hΔ_da : DifferentiableAt ℂ
        (fun z : ℂ ↦ (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * z - z ^ 2) x :=
      (((differentiableAt_const _).sub
        ((differentiableAt_const _).mul differentiableAt_fun_id)).sub
        (differentiableAt_fun_id.pow 2))
    have hY_da : DifferentiableAt ℂ (kernelRootNeg mu1 mu2) x := by
      have heq : kernelRootNeg mu1 mu2 = fun z : ℂ ↦
          -(mu2 : ℂ) - Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * z - z ^ 2) := by
        ext z; exact kernelRootNeg_def mu1 mu2 z
      rw [heq]
      exact (differentiableAt_const _).sub (hΔ_da.cpow_const (c := (2⁻¹ : ℂ)) hΔ_slit)
    have hnum_da : DifferentiableAt ℂ
        (fun z : ℂ ↦ boundaryPolyNeg rNeg z (kernelRootNeg mu1 mu2 z)) x := by
      simp only [boundaryPolyNeg_def]
      exact ((differentiableAt_const _).mul differentiableAt_fun_id).add hY_da
    have hden_da : DifferentiableAt ℂ
        (fun z : ℂ ↦ boundaryPolyPos rPos z (kernelRootNeg mu1 mu2 z)) x := by
      simp only [boundaryPolyPos_def]
      exact ((differentiableAt_const _).mul differentiableAt_fun_id).add hY_da
    exact (hnum_da.div hden_da (boundaryPolyPos_kernelRootNeg_ne_zero_of_slit hrec hx0 hxΩ)).neg
  have hF_diff_off : DifferentiableOn ℂ F (Ω \ {x : ℂ | x.re = 0}) := by
    have hsplit : Ω \ {x : ℂ | x.re = 0} =
        (Ω ∩ {x : ℂ | x.re < 0}) ∪ (Ω ∩ {x : ℂ | 0 < x.re}) := by
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_union, mem_ofPred_eq]
      exact ⟨fun ⟨hx, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.ne⟩) (fun ⟨hx, hgt⟩ ↦ ⟨hx, hgt.ne'⟩)⟩
    rw [hsplit]
    have ho1 : IsOpen (Ω ∩ {x : ℂ | x.re < 0}) :=
      hΩ_open.inter (isOpen_lt Complex.continuous_re continuous_const)
    have ho2 : IsOpen (Ω ∩ {x : ℂ | 0 < x.re}) :=
      hΩ_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    refine DifferentiableOn.union_of_isOpen ?_ ?_ ho1 ho2
    · intro x ⟨hxΩ, hlt⟩
      refine ((hdiff_left x hlt).differentiableAt
        ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
          hlt)).differentiableWithinAt.congr_of_eventuallyEq ?_
        (complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ hlt.le)
      filter_upwards [nhdsWithin_le_nhds (ho1.mem_nhds ⟨hxΩ, hlt⟩)] with z ⟨_, hzlt⟩
      exact complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ hzlt.le
    · intro x ⟨hxΩ, hgt⟩
      have hgt' : 0 < x.re := hgt
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hgt'
      have hda : DifferentiableAt ℂ (fun z : ℂ ↦ R z * lateralLaplaceNeg πNeg z) x :=
        (hR_diff_at x hxΩ (by linarith) hx0).mul
          ((hdiff_neg_right x hgt').differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hgt'))
      refine hda.differentiableWithinAt.congr_of_eventuallyEq ?_
        (complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hgt')
      filter_upwards [nhdsWithin_le_nhds (ho2.mem_nhds ⟨hxΩ, hgt⟩)] with z ⟨_, hzgt⟩
      exact complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hzgt
  have hF_cont : ContinuousOn F Ω := by
    intro x₀ hx₀
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy x₀.re 0 with hlt | hre0 | hgt
    · have ho : IsOpen {x : ℂ | x.re < 0} := isOpen_lt Complex.continuous_re continuous_const
      exact (((hdiff_left x₀ hlt).differentiableAt (ho.mem_nhds hlt)).continuousAt).congr
        (Filter.eventuallyEq_of_mem (ho.mem_nhds hlt) fun z hz ↦
          (complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ hz.le).symm)
    · have hunion : {x : ℂ | x.re ≤ 0} ∪ {x : ℂ | 0 < x.re} = univ := by
        ext z; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt z.re 0
      have hFx₀ : F x₀ = lateralLaplacePos πPos x₀ :=
        complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ hre0.le
      rw [ContinuousAt, hFx₀, ← nhdsWithin_univ, ← hunion, nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · exact (hcont_left x₀ hre0.le).tendsto.congr' (by
          filter_upwards [self_mem_nhdsWithin] with z (hz : z.re ≤ 0)
          exact (complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ hz).symm)
      · set t₀ : ℝ := x₀.im
        have hx₀_eq : x₀ = Complex.I * (t₀ : ℂ) := by
          apply Complex.ext <;> simp [t₀, hre0]
        have hjump := discontinuous_bvp hrec hsupp hsuppPos hsuppNeg hbar t₀
        rw [varphiPos_def, varphiNeg_def, ← hx₀_eq] at hjump
        have hneg_lim : Tendsto (lateralLaplaceNeg πNeg) (𝓝[{x : ℂ | 0 < x.re}] x₀)
            (𝓝 (lateralLaplaceNeg πNeg x₀)) :=
          (hcont_neg_right x₀ hre0.ge).tendsto.mono_left
            (nhdsWithin_mono x₀ fun _ (hz : 0 < _) ↦ hz.le)
        have hR_lim : Tendsto R (𝓝[{x : ℂ | 0 < x.re}] x₀)
            (𝓝 (bvpCoeffG rPos rNeg mu1 mu2 t₀)) := by
          by_cases ht₀ : t₀ = 0
          · have hx₀_zero : x₀ = 0 := by rw [hx₀_eq, ht₀]; simp
            rw [hx₀_zero, ht₀]
            exact (tendsto_continuationRatio_zero hrec).mono_left
              (nhdsWithin_mono 0 fun z (hz : 0 < z.re) ↦
                Set.mem_compl_singleton_iff.mpr fun h0 ↦ by
                  rw [h0, zero_re] at hz; exact lt_irrefl 0 hz)
          · have hx₀_ne : x₀ ≠ 0 := by rw [hx₀_eq]; simp [ht₀, Complex.I_ne_zero]
            have hR_ca : ContinuousAt R x₀ :=
              (hR_diff_at x₀ hx₀ (by linarith) hx₀_ne).continuousAt
            have hR_val : R x₀ = bvpCoeffG rPos rNeg mu1 mu2 t₀ := by
              rw [hx₀_eq, bvpCoeffG_def, ite_eq_right ht₀]
            exact (hR_val ▸ hR_ca.tendsto).mono_left nhdsWithin_le_nhds
        rw [hjump]
        refine (hR_lim.mul hneg_lim).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.re)
        exact (complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hz).symm
    · have ho : IsOpen (Ω ∩ {x : ℂ | 0 < x.re}) :=
        hΩ_open.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hx0 : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      have hca : ContinuousAt (fun z : ℂ ↦ R z * lateralLaplaceNeg πNeg z) x₀ :=
        ((hR_diff_at x₀ hx₀ (by linarith) hx0).mul
          ((hdiff_neg_right x₀ hgt).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hgt))).continuousAt
      exact hca.congr (Filter.eventuallyEq_of_mem (ho.mem_nhds ⟨hx₀, hgt⟩) fun z ⟨_, hz⟩ ↦
        (complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hz).symm)
  exact TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_re_eq (c := 0)
    hΩ_open hF_cont hF_diff_off

/-- Agreement of `complexMeromorphicContinuationPos` with the real continuation formula
`meromorphicContinuationPos` on $(0, x_+]$. -/
theorem complexMeromorphicContinuationPos_ofReal_eq {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) {πPos πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis) {x : ℝ}
    (hx_pos : 0 < x) (hx_le : x ≤ discriminantBranchPointPos mu1 mu2) :
    complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg (x : ℂ) =
      ((meromorphicContinuationPos rPos rNeg mu1 mu2
        (fun t : ℝ ↦ (lateralLaplaceNeg πNeg (t : ℂ)).re) x : ℝ) : ℂ) := by
  obtain ⟨hdisc, _, hxNeg_pos, _, _, _, _, _, _, _⟩ := branchPoint_and_pole_ordering hrec
  have hdisc_nn : 0 ≤ mu2 ^ 2 - 2 * mu1 * x - x ^ 2 := by
    rw [hdisc x]; exact mul_nonneg (by linarith) (by linarith)
  have hint_c := integrable_exp_negAxis hsuppNeg (x := (x : ℂ)) (by simp [hx_pos.le])
  have hint_real : Integrable (fun u : ℝ ↦ Real.exp (x * u)) πNeg := by
    convert Complex.reCLM.integrable_comp hint_c using 1
    ext u; simp [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  have hlat_eq : lateralLaplaceNeg πNeg (x : ℂ) =
      (((∫ u : ℝ, Real.exp (x * u) ∂πNeg) : ℝ) : ℂ) := by
    rw [lateralLaplaceNeg_def, show (fun u : ℝ ↦ Complex.exp ((x : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ Complex.ofRealCLM (Real.exp (x * u)) by
      ext u; simp [← Complex.ofReal_mul, Complex.ofReal_exp]]
    exact Complex.ofRealCLM.integral_comp_comm hint_real
  rw [complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ (by simpa using hx_pos),
    boundaryPolyNeg_def, boundaryPolyPos_def, kernelRootNeg_def,
    show (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (x : ℂ) - (x : ℂ) ^ 2 =
      ((mu2 ^ 2 - 2 * mu1 * x - x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    complex_sqrt_ofReal_nonneg hdisc_nn, meromorphicContinuationPos, hlat_eq, Complex.ofReal_re]
  push_cast; ring

/-- BAR-grounded local singular expansion of the meromorphic continuation of $\phi_+(x)$ across all
three regimes (Theorem 4.4, lines 584--589), with strict positivity $\phi_-(\gamma) > 0$
and without any detached external function parameter. -/
theorem bar_lateralLaplacePos_singular_asymptotics {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    let F := complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg
    let γ := tailDecayRatePos rPos mu1 mu2
    let xPos := discriminantBranchPointPos mu1 mu2
    let p := continuationPolePos rPos mu1 mu2
    DifferentiableOn ℂ F {x : ℂ | (γ : ℂ) - x ∈ Complex.slitPlane} ∧
    (∀ x : ℂ, x.re ≤ 0 → F x = lateralLaplacePos πPos x) ∧
    0 < (lateralLaplaceNeg πNeg (γ : ℂ)).re ∧
    (rPos < critReflPos mu1 mu2 →
      ∃ C_sub : ℝ, 0 < C_sub ∧
        C_sub = (rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) *
          (lateralLaplaceNeg πNeg (xPos : ℂ)).re / (rPos * xPos - mu2) ^ 2 ∧
        Tendsto (fun x : ℝ ↦ ((F (x : ℂ) - F (xPos : ℂ)).re) / Real.sqrt (xPos - x))
          (𝓝[<] xPos) (𝓝 (-C_sub))) ∧
    (rPos = critReflPos mu1 mu2 →
      ∃ C_crit : ℝ, 0 < C_crit ∧
        C_crit = (rNeg - rPos) * xPos * (lateralLaplaceNeg πNeg (xPos : ℂ)).re /
          Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) ∧
        Tendsto (fun x : ℝ ↦ Real.sqrt (xPos - x) * (F (x : ℂ)).re)
          (𝓝[<] xPos) (𝓝 C_crit)) ∧
    (critReflPos mu1 mu2 < rPos →
      ∃ C_sup : ℝ, 0 < C_sup ∧
        C_sup = 2 * (rNeg - rPos) * (rPos * p - mu2) *
          (lateralLaplaceNeg πNeg (p : ℂ)).re / (1 + rPos ^ 2) ∧
        Tendsto (fun x : ℝ ↦ (p - x) * (F (x : ℂ)).re)
          (𝓝[<] p) (𝓝 C_sup)) := by
  intro F γ xPos p
  obtain ⟨hγ_pos, _⟩ := tailDecayRatePos_pos_and_le_branchPoint hrec
  obtain ⟨_, hxPos_pos, _, hp_pos, _, _, hp_le_xPos, _, hdenom_xPos, hdenom_p⟩ :=
    branchPoint_and_pole_ordering hrec
  obtain ⟨_, hneg_props⟩ :=
    lateralLaplaceNeg_real_pos_and_differentiable hrec hsupp hsuppPos hsuppNeg hbar
  have hdiff_r := sub_pos.mpr hrec.rPos_lt_rNeg
  have hnorm_pos : 0 < Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) :=
    Real.sqrt_pos.mpr
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_neg hrec.1])))
  refine ⟨differentiableOn_complexMeromorphicContinuationPos hrec hsupp hsuppPos hsuppNeg hbar,
    fun x hx ↦ complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ hx,
    (hneg_props γ hγ_pos).2.2.1, ?_, ?_, ?_⟩
  · intro hsub
    obtain ⟨_, _, hφ_pos, hφ_da⟩ := hneg_props xPos hxPos_pos
    have hden_ne : rPos * xPos - mu2 ≠ 0 := by
      rw [hdenom_xPos]; exact mul_ne_zero hxPos_pos.ne' (sub_neg.mpr hsub).ne
    obtain ⟨_, _, htend⟩ := meromorphicContinuationPos_asymp_subcritical hrec hsub hφ_da
    refine ⟨_, div_pos (mul_pos (mul_pos (mul_pos hdiff_r hxPos_pos) hnorm_pos) hφ_pos)
      (sq_pos_of_ne_zero hden_ne), rfl, htend.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hxPos_pos] with x ⟨hx_pos, hx_lt⟩
    dsimp only [F]
    rw [complexMeromorphicContinuationPos_ofReal_eq hrec hsuppNeg hx_pos hx_lt.le,
      complexMeromorphicContinuationPos_ofReal_eq hrec hsuppNeg hxPos_pos le_rfl,
      ← Complex.ofReal_sub, Complex.ofReal_re]
  · intro hcrit
    obtain ⟨_, _, hφ_pos, hφ_da⟩ := hneg_props xPos hxPos_pos
    obtain ⟨_, _, htend⟩ := meromorphicContinuationPos_asymp_critical hrec hcrit hφ_da.continuousAt
    refine ⟨_, div_pos (mul_pos (mul_pos hdiff_r hxPos_pos) hφ_pos) hnorm_pos, rfl,
      htend.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hxPos_pos] with x ⟨hx_pos, hx_lt⟩
    dsimp only [F]
    rw [complexMeromorphicContinuationPos_ofReal_eq hrec hsuppNeg hx_pos hx_lt.le,
      Complex.ofReal_re]
  · intro hsup
    obtain ⟨_, _, hφ_pos, hφ_da⟩ := hneg_props p hp_pos
    have hrPos_lt_critNeg : rPos < critReflNeg mu1 mu2 :=
      lt_trans hrec.2.1 (critRefl_props mu1 mu2).2.2.2.2
    have hden_p_pos : 0 < rPos * p - mu2 := by
      rw [hdenom_p]
      exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hrec.1 (sub_pos.mpr hsup))
        (sub_neg.mpr hrPos_lt_critNeg)) (by positivity)
    obtain ⟨_, _, htend⟩ :=
      meromorphicContinuationPos_asymp_supercritical hrec hsup hφ_da.continuousAt
    refine ⟨_, div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hdiff_r) hden_p_pos) hφ_pos)
      (by positivity), rfl, htend.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hp_pos] with x ⟨hx_pos, hx_lt⟩
    dsimp only [F]
    have hx_le : x ≤ xPos := hx_lt.le.trans hp_le_xPos
    rw [complexMeromorphicContinuationPos_ofReal_eq hrec hsuppNeg hx_pos hx_le,
      Complex.ofReal_re]

/-- Universal BAR-grounded refutation of the uncentered positive-sign subcritical local formula
printed in `main.tex`, line 585: for every recurrent subcritical BAR probability triple,
$\mathrm{Re}\,\Phi_+^{\mathrm{cont}}(x_+) > 0$ and $C_{\mathrm{sub}} > 0$, so the uncentered
ratio $\mathrm{Re}\,\Phi_+^{\mathrm{cont}}(x)/\sqrt{x_+ - x}$ has no finite limit as
$x \to x_+^-$, and the centered ratio does not tend to $+C_{\mathrm{sub}}$. -/
theorem bar_subcritical_printed_asymptotic_false {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (hsub : rPos < critReflPos mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis) (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    let F := complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg
    let xPos := discriminantBranchPointPos mu1 mu2
    let C_sub := (rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) *
      (lateralLaplaceNeg πNeg (xPos : ℂ)).re / (rPos * xPos - mu2) ^ 2
    0 < (F (xPos : ℂ)).re ∧ 0 < C_sub ∧
    (¬ ∃ L : ℝ, Tendsto (fun x : ℝ ↦ (F (x : ℂ)).re / Real.sqrt (xPos - x))
      (𝓝[<] xPos) (𝓝 L)) ∧
    ¬ Tendsto (fun x : ℝ ↦ ((F (x : ℂ) - F (xPos : ℂ)).re) / Real.sqrt (xPos - x))
      (𝓝[<] xPos) (𝓝 C_sub) := by
  intro F xPos C_sub
  obtain ⟨hdisc, hxPos_pos, _, _, _, _, _, _, hdenom_xPos, _⟩ := branchPoint_and_pole_ordering hrec
  obtain ⟨_, _, _, hsub_res, _, _⟩ :=
    bar_lateralLaplacePos_singular_asymptotics hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨_, hC_pos, hC_eq, htend_cent⟩ := hsub_res hsub
  rw [hC_eq] at hC_pos htend_cent
  obtain ⟨_, hneg_props⟩ :=
    lateralLaplaceNeg_real_pos_and_differentiable hrec hsupp hsuppPos hsuppNeg hbar
  have hFx_pos : 0 < (F (xPos : ℂ)).re := by
    have hre : (F (xPos : ℂ)).re = -((rNeg * xPos - mu2) / (rPos * xPos - mu2)) *
        (lateralLaplaceNeg πNeg (xPos : ℂ)).re := by
      dsimp only [F]
      rw [complexMeromorphicContinuationPos_ofReal_eq hrec hsuppNeg hxPos_pos le_rfl,
        Complex.ofReal_re, meromorphicContinuationPos, hdisc xPos, sub_self, zero_mul,
        Real.sqrt_zero, sub_zero, sub_zero]
    have hden_neg : rPos * xPos - mu2 < 0 := by
      rw [hdenom_xPos]; exact mul_neg_of_pos_of_neg hxPos_pos (sub_neg.mpr hsub)
    have hnum_pos : 0 < rNeg * xPos - mu2 := by
      have hlt : critReflPos mu1 mu2 < rNeg := lt_trans (critRefl_props mu1 mu2).2.2.2.1 hrec.2.2
      have hmu2 : mu2 = xPos * critReflPos mu1 mu2 := by linarith [hdenom_xPos]
      rw [hmu2]; nlinarith [mul_pos hxPos_pos (sub_pos.mpr hlt)]
    rw [hre, ← div_neg]
    exact mul_pos (div_pos hnum_pos (neg_pos.mpr hden_neg)) (hneg_props xPos hxPos_pos).2.2.1
  exact ⟨hFx_pos, hC_pos,
    not_exists_tendsto_div_sqrt_of_centered hFx_pos (by simpa [Complex.sub_re] using htend_cent),
    fun hpos ↦ by linarith [tendsto_nhds_unique hpos htend_cent]⟩

end BarMeromorphicContinuation

end Papers.arxiv_2604_27951
