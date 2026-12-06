module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Archimedian Terms, Prime Kernel Series, and Calculus Criteria

This module formalizes the archimedian contributions $\Delta_{\mathbb{R}}$ and
$\Delta_{\mathbb{C}}$, the pole contribution $\Delta_O$, and the prime-ideal kernel
$\Xi_{\boldsymbol{\sigma}, h, \eta}$ from Section 5 of Trudgian and Zuniga-Alterman
(`arXiv:2610.16010v2`), together with the power-series expansion in terms of $W_\theta$, the
calculus sign analysis of $W_\theta$, the prime-sum positivity and truncation criteria, and the
convergent series identity and explicit tail lower bound for $\Delta_{\mathbb{C}}$.

## Main declarations

* `Papers.«arxiv-2610.16010».deltaR`, `Papers.«arxiv-2610.16010».deltaC`,
  `Papers.«arxiv-2610.16010».deltaO`: archimedian and pole contributions
  $\Delta_{\mathbb{R}}$, $\Delta_{\mathbb{C}}$, and $\Delta_O$, with
  `deltaR_eq_deltaC_half`.
* `Papers.«arxiv-2610.16010».primeTermXi`, `Papers.«arxiv-2610.16010».primeTermXiStar`,
  `Papers.«arxiv-2610.16010».thetaParam`, `Papers.«arxiv-2610.16010».wTheta`: prime-ideal kernel
  $\Xi_{\boldsymbol{\sigma}, h, \eta}$, its exponential pullback
  $\Xi^*_{\boldsymbol{\sigma}, h, \eta}$, parameter $\theta(\boldsymbol{\sigma})$, and auxiliary
  function $W_\theta$.
* `Papers.«arxiv-2610.16010».primeTermXiStar_hasSum`, `primeTermXiStar_eq_tsum`: power-series
  expansion of $\Xi^*_{\boldsymbol{\sigma}, h, \eta}(t)$ in terms of $W_\theta$.
* `Papers.«arxiv-2610.16010».wTheta_pos_of_one_third_le`,
  `existsUnique_pos_wTheta_eq_zero`, `xTheta`, `wTheta_neg_of_lt_xTheta`,
  `wTheta_pos_of_xTheta_lt`, `xTheta_lt_of_wTheta_pos`: complete sign analysis and unique positive
  zero $x_\theta$ of $W_\theta$.
* `Papers.«arxiv-2610.16010».primeTermXiStar_nonneg_of_one_third_le`,
  `primeTermXiStar_nonneg_of_ge_div`, `primeTruncIdx`, `partialPrimeSum`,
  `partialPrimeSum_le_primeTermXiStar`: prime-sum positivity criteria and finite-sum lower bound.
* `Papers.«arxiv-2610.16010».deltaCUnshiftedTerm`, `deltaC_unshifted_hasSum`,
  `deltaC_hasSum`, `deltaC_tail_lower_bound`: convergent Hurwitz-type series representation and
  explicit tail lower bound for $\Delta_{\mathbb{C}}$.

## Source correspondence

* §5 `\label{def:Delta_R}`, `\label{def:Delta_C}`, `\label{def:Delta_O}`, `\label{E:def}`:
  `deltaR`, `deltaC`, `deltaR_eq_deltaC_half`, `deltaO`, `primeTermXi`, `primeTermXiStar`,
  `primeTermXiStar_eq`, `thetaParam`, `wTheta`.
* §5.2 `\label{Stechkin}`: `primeTermXiStar_hasSum`, `primeTermXiStar_eq_tsum`.
* §5.2 Lemma `\label{calculus}`: `wTheta_pos_of_one_third_le`,
  `existsUnique_pos_wTheta_eq_zero`, `xTheta`, `xTheta_pos`, `wTheta_xTheta`,
  `xTheta_eq_of_wTheta_eq_zero`, `wTheta_neg_of_lt_xTheta`, `wTheta_pos_of_xTheta_lt`,
  `wTheta_nonneg_of_xTheta_le`, `xTheta_lt_of_wTheta_pos`.
* §5.2 `\label{positive:1}`, `\label{positive:2}`, `\label{S_Kv:}`:
  `primeTermXiStar_nonneg_of_one_third_le`, `primeTermXiStar_nonneg_of_ge_div`,
  `primeTruncIdx`, `partialPrimeSum`, `partialPrimeSum_le_primeTermXiStar`.
* §6 ($\Delta_{\mathbb{C}}$ and $\Delta_{\mathbb{R}}$ evaluation):
  `deltaCUnshiftedTerm`, `deltaC_unshifted_hasSum`, `deltaC_hasSum`, `deltaC_tail_lower_bound`.

## Formalization notes

In the proof of Lemma `\label{calculus}` in `arXiv:2610.16010v2`, the statement holds as written;
the intermediate derivative step writes $(-\log I)'(0) = 0$ whereas $(-\log I)'(0) = 1/3$, so
strict decrease of $\Theta(x) = -\log(I(x))/x$ on $(0, \infty)$ is proved here directly from
strict concavity of $g(x) = -\log I(x)$ and $\lim_{x \to 0^+} (x g'(x) - g(x)) = 0$.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2610_16010

/-! ### Archimedian, pole, and prime kernel functions -/

/-- The real-place archimedian contribution $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta)$. -/
def deltaR (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  -(1 / 2) * (σ.2.1 - σ.1) * (Real.digamma (σ.1 / 2) - η * Real.digamma ((σ.1 + h) / 2)) +
    Real.log (Real.Gamma (σ.2.1 / 2) / Real.Gamma (σ.1 / 2)) -
    η * Real.log (Real.Gamma ((σ.2.1 + h) / 2) / Real.Gamma ((σ.1 + h) / 2)) -
    (1 / 8) * (σ.2.1 - σ.1) ^ 2 *
      (Real.polygamma 1 (σ.2.2 / 2) - η * Real.polygamma 1 ((σ.2.2 + h) / 2))

/-- Unfolding equation for `deltaR`. -/
theorem deltaR_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    deltaR σ h η =
      -(1 / 2) * (σ.2.1 - σ.1) * (Real.digamma (σ.1 / 2) - η * Real.digamma ((σ.1 + h) / 2)) +
        Real.log (Real.Gamma (σ.2.1 / 2) / Real.Gamma (σ.1 / 2)) -
        η * Real.log (Real.Gamma ((σ.2.1 + h) / 2) / Real.Gamma ((σ.1 + h) / 2)) -
        (1 / 8) * (σ.2.1 - σ.1) ^ 2 *
          (Real.polygamma 1 (σ.2.2 / 2) - η * Real.polygamma 1 ((σ.2.2 + h) / 2)) := by rfl

/-- The complex-place archimedian contribution
$\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta)$. -/
def deltaC (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  -(σ.2.1 - σ.1) * (Real.digamma σ.1 - η * Real.digamma (σ.1 + h)) +
    Real.log (Real.Gamma σ.2.1 / Real.Gamma σ.1) -
    η * Real.log (Real.Gamma (σ.2.1 + h) / Real.Gamma (σ.1 + h)) -
    (1 / 2) * (σ.2.1 - σ.1) ^ 2 * (Real.polygamma 1 σ.2.2 - η * Real.polygamma 1 (σ.2.2 + h))

/-- Unfolding equation for `deltaC`. -/
theorem deltaC_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    deltaC σ h η =
      -(σ.2.1 - σ.1) * (Real.digamma σ.1 - η * Real.digamma (σ.1 + h)) +
        Real.log (Real.Gamma σ.2.1 / Real.Gamma σ.1) -
        η * Real.log (Real.Gamma (σ.2.1 + h) / Real.Gamma (σ.1 + h)) -
        (1 / 2) * (σ.2.1 - σ.1) ^ 2 *
          (Real.polygamma 1 σ.2.2 - η * Real.polygamma 1 (σ.2.2 + h)) := by rfl

/-- Scaling identity relating the real and complex archimedian terms:
$\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) =
\Delta_{\mathbb{C}}(\boldsymbol{\sigma}/2; h/2, \eta)$. -/
theorem deltaR_eq_deltaC_half (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    deltaR σ h η = deltaC (σ.1 / 2, σ.2.1 / 2, σ.2.2 / 2) (h / 2) η := by
  rw [deltaR_def, deltaC_def]
  rw [show σ.1 / 2 + h / 2 = (σ.1 + h) / 2 by ring,
    show σ.2.1 / 2 + h / 2 = (σ.2.1 + h) / 2 by ring,
    show σ.2.2 / 2 + h / 2 = (σ.2.2 + h) / 2 by ring]
  ring

/-- The pole contribution $\Delta_O(\boldsymbol{\sigma}; h, \eta)$ independent of the field
degree. -/
def deltaO (σ : ℝ × ℝ × ℝ) (h η : ℝ) : ℝ :=
  -(σ.2.1 - σ.1) * (1 / σ.1 + 1 / (σ.1 - 1) - η / (σ.1 + h) - η / (σ.1 + h - 1)) +
    (1 / 2) * (σ.2.1 - σ.1) ^ 2 *
      (1 / σ.2.2 ^ 2 + 1 / (σ.2.2 - 1) ^ 2 -
        η / (σ.2.2 + h) ^ 2 - η / (σ.2.2 + h - 1) ^ 2) +
    Real.log (σ.2.1 * (σ.2.1 - 1) / (σ.1 * (σ.1 - 1))) -
    η * Real.log ((σ.2.1 + h) * (σ.2.1 + h - 1) / ((σ.1 + h) * (σ.1 + h - 1)))

/-- Unfolding equation for `deltaO`. -/
theorem deltaO_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) :
    deltaO σ h η =
      -(σ.2.1 - σ.1) * (1 / σ.1 + 1 / (σ.1 - 1) - η / (σ.1 + h) - η / (σ.1 + h - 1)) +
        (1 / 2) * (σ.2.1 - σ.1) ^ 2 *
          (1 / σ.2.2 ^ 2 + 1 / (σ.2.2 - 1) ^ 2 -
            η / (σ.2.2 + h) ^ 2 - η / (σ.2.2 + h - 1) ^ 2) +
        Real.log (σ.2.1 * (σ.2.1 - 1) / (σ.1 * (σ.1 - 1))) -
        η * Real.log ((σ.2.1 + h) * (σ.2.1 + h - 1) / ((σ.1 + h) * (σ.1 + h - 1))) := by rfl

/-- The prime-ideal summand kernel $\Xi_{\boldsymbol{\sigma}, h, \eta}(u)$. -/
def primeTermXi (σ : ℝ × ℝ × ℝ) (h η u : ℝ) : ℝ :=
  (σ.2.1 - σ.1) * (Real.log u / (u ^ σ.1 - 1) - η * Real.log u / (u ^ (σ.1 + h) - 1)) +
    Real.log ((1 - u ^ (-σ.1)) / (1 - u ^ (-σ.2.1))) -
    η * Real.log ((1 - u ^ (-(σ.1 + h))) / (1 - u ^ (-(σ.2.1 + h)))) -
    (σ.2.1 - σ.1) ^ 2 / 2 *
      (u ^ σ.2.2 * Real.log u ^ 2 / (u ^ σ.2.2 - 1) ^ 2 -
        η * u ^ (σ.2.2 + h) * Real.log u ^ 2 / (u ^ (σ.2.2 + h) - 1) ^ 2)

/-- Unfolding equation for `primeTermXi`. -/
theorem primeTermXi_def (σ : ℝ × ℝ × ℝ) (h η u : ℝ) :
    primeTermXi σ h η u =
      (σ.2.1 - σ.1) * (Real.log u / (u ^ σ.1 - 1) - η * Real.log u / (u ^ (σ.1 + h) - 1)) +
        Real.log ((1 - u ^ (-σ.1)) / (1 - u ^ (-σ.2.1))) -
        η * Real.log ((1 - u ^ (-(σ.1 + h))) / (1 - u ^ (-(σ.2.1 + h)))) -
        (σ.2.1 - σ.1) ^ 2 / 2 *
          (u ^ σ.2.2 * Real.log u ^ 2 / (u ^ σ.2.2 - 1) ^ 2 -
            η * u ^ (σ.2.2 + h) * Real.log u ^ 2 / (u ^ (σ.2.2 + h) - 1) ^ 2) := by rfl

/-- The exponential pullback $\Xi^*_{\boldsymbol{\sigma}, h, \eta}(t) =
\Xi_{\boldsymbol{\sigma}, h, \eta}(e^t)$. -/
def primeTermXiStar (σ : ℝ × ℝ × ℝ) (h η t : ℝ) : ℝ :=
  primeTermXi σ h η (Real.exp t)

/-- Unfolding equation for `primeTermXiStar`. -/
theorem primeTermXiStar_def (σ : ℝ × ℝ × ℝ) (h η t : ℝ) :
    primeTermXiStar σ h η t = primeTermXi σ h η (Real.exp t) := by rfl

/-- Recovery of `primeTermXi` from `primeTermXiStar` via `Real.log` for `u > 0`. -/
theorem primeTermXiStar_log {σ : ℝ × ℝ × ℝ} {h η u : ℝ} (hu : 0 < u) :
    primeTermXiStar σ h η (Real.log u) = primeTermXi σ h η u := by
  rw [primeTermXiStar_def, Real.exp_log hu]

/-- Explicit exponential formula for $\Xi^*_{\boldsymbol{\sigma}, h, \eta}(t)$. -/
theorem primeTermXiStar_eq (σ : ℝ × ℝ × ℝ) (h η t : ℝ) :
    primeTermXiStar σ h η t =
      (σ.2.1 - σ.1) *
          (t / (Real.exp (σ.1 * t) - 1) - η * t / (Real.exp ((σ.1 + h) * t) - 1)) +
        Real.log ((1 - Real.exp (-σ.1 * t)) / (1 - Real.exp (-σ.2.1 * t))) -
        η * Real.log ((1 - Real.exp (-(σ.1 + h) * t)) / (1 - Real.exp (-(σ.2.1 + h) * t))) -
        (σ.2.1 - σ.1) ^ 2 / 2 *
          (t ^ 2 * Real.exp (σ.2.2 * t) / (Real.exp (σ.2.2 * t) - 1) ^ 2 -
            η * t ^ 2 * Real.exp ((σ.2.2 + h) * t) / (Real.exp ((σ.2.2 + h) * t) - 1) ^ 2) := by
  have hexp (a : ℝ) : (Real.exp t) ^ a = Real.exp (a * t) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]
  rw [primeTermXiStar_def, primeTermXi_def, Real.log_exp]; simp only [hexp]; ring

/-- The relative interpolation parameter
$\theta(\boldsymbol{\sigma}) = (\sigma_2 - \sigma_0) / (\sigma_1 - \sigma_0)$. -/
def thetaParam (σ : ℝ × ℝ × ℝ) : ℝ :=
  (σ.2.2 - σ.1) / (σ.2.1 - σ.1)

/-- Unfolding equation for `thetaParam`. -/
theorem thetaParam_def (σ : ℝ × ℝ × ℝ) :
    thetaParam σ = (σ.2.2 - σ.1) / (σ.2.1 - σ.1) := by rfl

/-- The auxiliary kernel function
$W_\theta(x) = x - 1 + e^{-x} - \frac{1}{2} x^2 e^{-\theta x}$. -/
def wTheta (θ x : ℝ) : ℝ :=
  x - 1 + Real.exp (-x) - (1 / 2) * x ^ 2 * Real.exp (-θ * x)

/-- Unfolding equation for `wTheta`. -/
theorem wTheta_def (θ x : ℝ) :
    wTheta θ x = x - 1 + Real.exp (-x) - (1 / 2) * x ^ 2 * Real.exp (-θ * x) := by rfl

/-- Evaluation of $W_\theta$ at $0$: $W_\theta(0) = 0$. -/
@[simp]
theorem wTheta_zero (θ : ℝ) : wTheta θ 0 = 0 := by rw [wTheta_def]; simp

/-! ### Power-series identity for $\Xi^*_{\boldsymbol{\sigma}, h, \eta}$ -/

private lemma one_sub_exp_neg_eq (u : ℝ) :
    1 - Real.exp (-u) = (Real.exp u - 1) / Real.exp u := by
  rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']

private lemma hasSum_exp_neg_succ {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ Real.exp (-a * ((m : ℝ) + 1) * t)) (1 / (Real.exp (a * t) - 1)) := by
  set r : ℝ := Real.exp (-(a * t))
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht))
  have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left r
  have hval : r * (1 - r)⁻¹ = 1 / (Real.exp (a * t) - 1) := by
    have hgt : 1 < Real.exp (a * t) := Real.one_lt_exp_iff.mpr (mul_pos ha ht)
    rw [one_sub_exp_neg_eq (a * t), show r = (Real.exp (a * t))⁻¹ from Real.exp_neg (a * t)]
    field_simp [(Real.exp_pos (a * t)).ne', (sub_pos.mpr hgt).ne']
  rw [hval] at hgeom
  refine hgeom.congr_fun fun m ↦ ?_
  rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma hasSum_exp_neg_succ_div {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ Real.exp (-a * ((m : ℝ) + 1) * t) / ((m : ℝ) + 1))
      (-Real.log (1 - Real.exp (-a * t))) := by
  have habs : |Real.exp (-a * t)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
  refine (Real.hasSum_pow_div_log_of_abs_lt_one habs).congr_fun fun m ↦ ?_
  rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma hasSum_succ_mul_exp_neg_succ {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((m : ℝ) + 1) * Real.exp (-a * ((m : ℝ) + 1) * t))
      (Real.exp (a * t) / (Real.exp (a * t) - 1) ^ 2) := by
  set r : ℝ := Real.exp (-(a * t))
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht))
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsum := (hasSum_nat_add_iff' 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hnorm)
  simp only [Finset.sum_range_one, Nat.cast_zero, pow_zero, mul_one, sub_zero] at hsum
  have hval : r / (1 - r) ^ 2 = Real.exp (a * t) / (Real.exp (a * t) - 1) ^ 2 := by
    have hgt : 1 < Real.exp (a * t) := Real.one_lt_exp_iff.mpr (mul_pos ha ht)
    rw [one_sub_exp_neg_eq (a * t), show r = (Real.exp (a * t))⁻¹ from Real.exp_neg (a * t)]
    field_simp [(Real.exp_pos (a * t)).ne', (sub_pos.mpr hgt).ne']
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [← Real.exp_nat_mul]; push_cast; congr 2; ring

private lemma primeTermXiStar_unshifted_hasSum {a₀ a₁ a₂ t : ℝ}
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (ha₂ : 0 < a₂) (ht : 0 < t) :
    HasSum
      (fun m : ℕ ↦
        Real.exp (-a₀ * ((m : ℝ) + 1) * t) / ((m : ℝ) + 1) *
          wTheta ((a₂ - a₀) / (a₁ - a₀)) ((a₁ - a₀) * ((m : ℝ) + 1) * t))
      ((a₁ - a₀) * (t / (Real.exp (a₀ * t) - 1)) +
        Real.log ((1 - Real.exp (-a₀ * t)) / (1 - Real.exp (-a₁ * t))) -
        (a₁ - a₀) ^ 2 / 2 * (t ^ 2 * Real.exp (a₂ * t) / (Real.exp (a₂ * t) - 1) ^ 2)) := by
  have ha₁ : 0 < a₁ := lt_trans ha₀ ha₀₁
  have hd : a₁ - a₀ ≠ 0 := (sub_pos.mpr ha₀₁).ne'
  have hcomb := ((((hasSum_exp_neg_succ ha₀ ht).mul_left ((a₁ - a₀) * t)).add
    (hasSum_exp_neg_succ_div ha₀ ht).neg).add (hasSum_exp_neg_succ_div ha₁ ht)).sub
      ((hasSum_succ_mul_exp_neg_succ ha₂ ht).mul_left ((a₁ - a₀) ^ 2 / 2 * t ^ 2))
  have hpos0 : 0 < 1 - Real.exp (-a₀ * t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hpos1 : 0 < 1 - Real.exp (-a₁ * t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hrhs :
      (a₁ - a₀) * t * (1 / (Real.exp (a₀ * t) - 1)) + - -Real.log (1 - Real.exp (-a₀ * t)) +
        -Real.log (1 - Real.exp (-a₁ * t)) -
        (a₁ - a₀) ^ 2 / 2 * t ^ 2 * (Real.exp (a₂ * t) / (Real.exp (a₂ * t) - 1) ^ 2) =
      (a₁ - a₀) * (t / (Real.exp (a₀ * t) - 1)) +
        Real.log ((1 - Real.exp (-a₀ * t)) / (1 - Real.exp (-a₁ * t))) -
        (a₁ - a₀) ^ 2 / 2 * (t ^ 2 * Real.exp (a₂ * t) / (Real.exp (a₂ * t) - 1) ^ 2) := by
    rw [Real.log_div hpos0.ne' hpos1.ne']; ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hexp1 :
      Real.exp (-a₀ * ((m : ℝ) + 1) * t) * Real.exp (-((a₁ - a₀) * ((m : ℝ) + 1) * t)) =
        Real.exp (-a₁ * ((m : ℝ) + 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 :
      Real.exp (-a₀ * ((m : ℝ) + 1) * t) *
          Real.exp (-((a₂ - a₀) / (a₁ - a₀)) * ((a₁ - a₀) * ((m : ℝ) + 1) * t)) =
        Real.exp (-a₂ * ((m : ℝ) + 1) * t) := by
    rw [← Real.exp_add]; congr 1; field_simp [hd]; ring
  rw [wTheta_def, ← hexp1, ← hexp2]
  field_simp [hm]
  ring

/-- Power-series identity (`\label{Stechkin}`) expressing $\Xi^*_{\boldsymbol{\sigma}, h, \eta}(t)$
as an infinite series in $W_{\theta(\boldsymbol{\sigma})}((\sigma_1 - \sigma_0)(m + 1)t)$. -/
theorem primeTermXiStar_hasSum {σ : ℝ × ℝ × ℝ} {h η t : ℝ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 0 < σ.2.2) (hh : 0 ≤ h) (ht : 0 < t) :
    HasSum
      (fun m : ℕ ↦
        Real.exp (-σ.1 * ((m : ℝ) + 1) * t) * (1 - η * Real.exp (-h * ((m : ℝ) + 1) * t)) /
          ((m : ℝ) + 1) * wTheta (thetaParam σ) ((σ.2.1 - σ.1) * ((m : ℝ) + 1) * t))
      (primeTermXiStar σ h η t) := by
  have hbase := primeTermXiStar_unshifted_hasSum h0 h01 h2 ht
  have hshift := (primeTermXiStar_unshifted_hasSum (by linarith : 0 < σ.1 + h)
    (by linarith : σ.1 + h < σ.2.1 + h) (by linarith : 0 < σ.2.2 + h) ht).mul_left η
  have hsub := hbase.sub hshift
  have hrhs :
      (σ.2.1 - σ.1) * (t / (Real.exp (σ.1 * t) - 1)) +
          Real.log ((1 - Real.exp (-σ.1 * t)) / (1 - Real.exp (-σ.2.1 * t))) -
          (σ.2.1 - σ.1) ^ 2 / 2 *
            (t ^ 2 * Real.exp (σ.2.2 * t) / (Real.exp (σ.2.2 * t) - 1) ^ 2) -
        η * ((σ.2.1 + h - (σ.1 + h)) * (t / (Real.exp ((σ.1 + h) * t) - 1)) +
          Real.log ((1 - Real.exp (-(σ.1 + h) * t)) / (1 - Real.exp (-(σ.2.1 + h) * t))) -
          (σ.2.1 + h - (σ.1 + h)) ^ 2 / 2 *
            (t ^ 2 * Real.exp ((σ.2.2 + h) * t) / (Real.exp ((σ.2.2 + h) * t) - 1) ^ 2)) =
      primeTermXiStar σ h η t := by
    rw [primeTermXiStar_eq]; ring
  rw [hrhs] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  have hθ2 : (σ.2.2 + h - (σ.1 + h)) / (σ.2.1 + h - (σ.1 + h)) = thetaParam σ := by
    rw [thetaParam_def]; congr 1 <;> ring
  have hd : σ.2.1 + h - (σ.1 + h) = σ.2.1 - σ.1 := by ring
  have hexp :
      Real.exp (-(σ.1 + h) * ((m : ℝ) + 1) * t) =
        Real.exp (-σ.1 * ((m : ℝ) + 1) * t) * Real.exp (-h * ((m : ℝ) + 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  change _ = _
  rw [show (σ.2.2 - σ.1) / (σ.2.1 - σ.1) = thetaParam σ from rfl, hθ2, hd, hexp]
  ring

/-- `tsum` form of the power-series identity `\label{Stechkin}` for
$\Xi^*_{\boldsymbol{\sigma}, h, \eta}(t)$. -/
theorem primeTermXiStar_eq_tsum {σ : ℝ × ℝ × ℝ} {h η t : ℝ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 0 < σ.2.2) (hh : 0 ≤ h) (ht : 0 < t) :
    primeTermXiStar σ h η t =
      ∑' m : ℕ,
        Real.exp (-σ.1 * ((m : ℝ) + 1) * t) * (1 - η * Real.exp (-h * ((m : ℝ) + 1) * t)) /
          ((m : ℝ) + 1) * wTheta (thetaParam σ) ((σ.2.1 - σ.1) * ((m : ℝ) + 1) * t) :=
  (primeTermXiStar_hasSum h0 h01 h2 hh ht).tsum_eq.symm

/-! ### Calculus sign analysis of $W_\theta$ (Lemma `\label{calculus}`) -/

private def kernelA (x : ℝ) : ℝ := x - 1 + Real.exp (-x)

private def kernelI (x : ℝ) : ℝ := 2 * kernelA x / x ^ 2

private def kernelG (x : ℝ) : ℝ := -Real.log (kernelI x)

private def kernelTheta (x : ℝ) : ℝ := kernelG x / x

private lemma kernelA_pos {x : ℝ} (hx : 0 < x) : 0 < kernelA x := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  dsimp [kernelA]; linarith

private lemma kernelI_pos {x : ℝ} (hx : 0 < x) : 0 < kernelI x :=
  div_pos (mul_pos two_pos (kernelA_pos hx)) (sq_pos_of_pos hx)

private lemma wTheta_eq_kernelTheta {θ x : ℝ} (hx : 0 < x) :
    wTheta θ x = (x ^ 2 / 2) * (Real.exp (-x * kernelTheta x) - Real.exp (-θ * x)) := by
  have hexp : Real.exp (-x * kernelTheta x) = kernelI x := by
    have hmul : -x * kernelTheta x = Real.log (kernelI x) := by
      dsimp [kernelTheta, kernelG]; field_simp [hx.ne']
    rw [hmul, Real.exp_log (kernelI_pos hx)]
  rw [hexp, wTheta_def]; dsimp [kernelI, kernelA]; field_simp [hx.ne']

private lemma wTheta_pos_iff_kernelTheta_lt {θ x : ℝ} (hx : 0 < x) :
    0 < wTheta θ x ↔ kernelTheta x < θ := by
  rw [wTheta_eq_kernelTheta hx, mul_pos_iff_of_pos_left (by positivity : 0 < x ^ 2 / 2),
    sub_pos, Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

private lemma wTheta_eq_zero_iff_kernelTheta_eq {θ x : ℝ} (hx : 0 < x) :
    wTheta θ x = 0 ↔ kernelTheta x = θ := by
  rw [wTheta_eq_kernelTheta hx, mul_eq_zero]
  simp only [show x ^ 2 / 2 ≠ 0 by positivity, false_or, sub_eq_zero, Real.exp_eq_exp]
  constructor <;> intro h <;> nlinarith

private lemma wTheta_neg_iff_lt_kernelTheta {θ x : ℝ} (hx : 0 < x) :
    wTheta θ x < 0 ↔ θ < kernelTheta x := by
  rw [wTheta_eq_kernelTheta hx, mul_neg_iff]
  have hx2 : 0 < x ^ 2 / 2 := by positivity
  simp only [hx2, true_and, hx2.not_gt, false_and, or_false, sub_neg, Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
  ((hasDerivAt_id' x).neg.exp).congr_deriv (by simp)

private lemma pos_of_hasDerivAt_pos_Ici {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x > 0, 0 < f' x) :
    ∀ x > 0, 0 < f x := by
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x hx ↦ hpos x (by simpa [interior_Ici] using hx))
  intro x hx; rw [← hf0]
  exact hmono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x > 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x hx ↦ hnn x (by simpa [interior_Ici] using hx))
  intro x hx; rw [← hf0]
  exact hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx

private lemma hasDerivAt_poly_exp {a b c : ℝ} (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a * t ^ 2 + b * t + c) * Real.exp t)
      ((a * x ^ 2 + (2 * a + b) * x + (b + c)) * Real.exp x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * x + b) x := by
    have hp := (((hasDerivAt_pow 2 x).const_mul a).add
      ((hasDerivAt_id' x).const_mul b)).add_const c
    exact hp.congr_deriv (by ring)
  exact (h1.mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)

private lemma kernelQ_pos {x : ℝ} (hx : 0 < x) :
    0 < (x ^ 2 - 4 * x + 2) * Real.exp x + (x ^ 3 + x ^ 2 + 4 * x - 4) + 2 * Real.exp (-x) := by
  let Q5 : ℝ → ℝ := fun t ↦ (t ^ 2 + 6 * t + 2) * Real.exp t - 2 * Real.exp (-t)
  let Q4 : ℝ → ℝ := fun t ↦ (t ^ 2 + 4 * t - 2) * Real.exp t + 2 * Real.exp (-t)
  let Q3 : ℝ → ℝ := fun t ↦ (t ^ 2 + 2 * t - 4) * Real.exp t + 6 - 2 * Real.exp (-t)
  let Q2 : ℝ → ℝ := fun t ↦ (t ^ 2 - 4) * Real.exp t + (6 * t + 2) + 2 * Real.exp (-t)
  let Q1 : ℝ → ℝ :=
    fun t ↦ (t ^ 2 - 2 * t - 2) * Real.exp t + (3 * t ^ 2 + 2 * t + 4) - 2 * Real.exp (-t)
  let Q0 : ℝ → ℝ :=
    fun t ↦ (t ^ 2 - 4 * t + 2) * Real.exp t + (t ^ 3 + t ^ 2 + 4 * t - 4) + 2 * Real.exp (-t)
  have hexp2 (t : ℝ) : HasDerivAt (fun u : ℝ ↦ 2 * Real.exp (-u)) (-2 * Real.exp (-t)) t :=
    ((hasDerivAt_exp_neg t).const_mul 2).congr_deriv (by ring)
  have hQ5 : ∀ t > 0, 0 < Q5 t := fun t ht ↦ by
    have hgt : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
    dsimp [Q5]; nlinarith [Real.exp_pos t, sq_nonneg t]
  have hQ4 : ∀ t > 0, 0 < Q4 t :=
    pos_of_hasDerivAt_pos_Ici (by dsimp [Q4]; norm_num) (fun t ↦
      (((hasDerivAt_poly_exp (a := 1) (b := 4) (c := -2) t).add (hexp2 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [Q4]; ring)).congr_deriv (by dsimp [Q5]; ring)) hQ5
  have hQ3 : ∀ t > 0, 0 < Q3 t :=
    pos_of_hasDerivAt_pos_Ici (by dsimp [Q3]; norm_num) (fun t ↦
      ((((hasDerivAt_poly_exp (a := 1) (b := 2) (c := -4) t).add_const 6).sub
        (hexp2 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [Q3]; ring)).congr_deriv (by dsimp [Q4]; ring)) hQ4
  have hQ2 : ∀ t > 0, 0 < Q2 t :=
    pos_of_hasDerivAt_pos_Ici (by dsimp [Q2]; norm_num) (fun t ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ 6 * u + 2) 6 t := by
        simpa using ((hasDerivAt_id' t).const_mul 6).add_const 2
      exact ((((hasDerivAt_poly_exp (a := 1) (b := 0) (c := -4) t).add hl).add
        (hexp2 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [Q2]; ring)).congr_deriv (by dsimp [Q3]; ring)) hQ3
  have hQ1 : ∀ t > 0, 0 < Q1 t :=
    pos_of_hasDerivAt_pos_Ici (by dsimp [Q1]; norm_num) (fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2 + 2 * u + 4) (6 * t + 2) t :=
        ((((hasDerivAt_pow 2 t).const_mul 3).add
          ((hasDerivAt_id' t).const_mul 2)).add_const 4).congr_deriv (by ring)
      exact ((((hasDerivAt_poly_exp (a := 1) (b := -2) (c := -2) t).add hp).sub
        (hexp2 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [Q1]; ring)).congr_deriv (by dsimp [Q2]; ring)) hQ2
  have hQ0 : ∀ t > 0, 0 < Q0 t :=
    pos_of_hasDerivAt_pos_Ici (by dsimp [Q0]; norm_num) (fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3 + u ^ 2 + 4 * u - 4) (3 * t ^ 2 + 2 * t + 4) t :=
        ((((hasDerivAt_pow 3 t).add (hasDerivAt_pow 2 t)).add
          ((hasDerivAt_id' t).const_mul 4)).sub_const 4).congr_deriv (by ring)
      exact ((((hasDerivAt_poly_exp (a := 1) (b := -4) (c := 2) t).add hp).add
        (hexp2 t)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [Q0]; ring)).congr_deriv (by dsimp [Q1]; ring)) hQ1
  exact hQ0 x hx

private lemma kernelA_hasDerivAt (x : ℝ) : HasDerivAt kernelA (1 - Real.exp (-x)) x := by
  have h := ((hasDerivAt_id' x).sub_const 1).add (hasDerivAt_exp_neg x)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma kernelG_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt kernelG (-(1 - Real.exp (-x)) / kernelA x + 2 / x) x := by
  have hA : 0 < kernelA x := kernelA_pos hx
  have hdI : HasDerivAt kernelI
      (2 * ((1 - Real.exp (-x)) * x ^ 2 - kernelA x * (2 * x)) / (x ^ 2) ^ 2) x :=
    (((kernelA_hasDerivAt x).const_mul 2).div (hasDerivAt_pow 2 x)
      (pow_ne_zero 2 hx.ne')).congr_deriv (by ring)
  refine (hdI.log (kernelI_pos hx).ne').neg.congr_deriv ?_
  dsimp [kernelI]; field_simp [hx.ne', hA.ne']; ring

private lemma kernelG'_hasDerivAt_neg {x : ℝ} (hx : 0 < x) :
    ∃ d2 : ℝ, d2 < 0 ∧
      HasDerivAt (fun t : ℝ ↦ -(1 - Real.exp (-t)) / kernelA t + 2 / t) d2 x := by
  have hA : 0 < kernelA x := kernelA_pos hx
  have hdNum : HasDerivAt (fun t : ℝ ↦ -(1 - Real.exp (-t))) (-Real.exp (-x)) x :=
    (((hasDerivAt_exp_neg x).const_sub 1).neg).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 / t) (-2 / x ^ 2) x :=
    (((hasDerivAt_inv hx.ne').const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  refine ⟨_, ?_, (hdNum.div (kernelA_hasDerivAt x) hA.ne').add hd2⟩
  set N : ℝ := (x ^ 2 - 4 * x + 2) + (x ^ 3 + x ^ 2 + 4 * x - 4) * Real.exp (-x) +
      2 * Real.exp (-x) ^ 2
  have hQN : Real.exp x * N =
      (x ^ 2 - 4 * x + 2) * Real.exp x + (x ^ 3 + x ^ 2 + 4 * x - 4) + 2 * Real.exp (-x) := by
    have h1 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp x * Real.exp (-x) ^ 2 = Real.exp (-x) := by
      calc Real.exp x * Real.exp (-x) ^ 2 = (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
        _ = Real.exp (-x) := by rw [h1, one_mul]
    dsimp [N]
    linear_combination (x ^ 3 + x ^ 2 + 4 * x - 4) * h1 + 2 * h2
  have hN_pos : 0 < N := by
    have hQ := kernelQ_pos hx; rw [← hQN] at hQ
    exact pos_of_mul_pos_right hQ (Real.exp_pos x).le
  have hval :
      (-Real.exp (-x) * kernelA x - -(1 - Real.exp (-x)) * (1 - Real.exp (-x))) / kernelA x ^ 2 +
        -2 / x ^ 2 = -N / (x ^ 2 * kernelA x ^ 2) := by
    have hA' : x - 1 + Real.exp (-x) ≠ 0 := hA.ne'
    dsimp [N, kernelA]; field_simp [hx.ne', hA']; ring
  rw [hval]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hN_pos) (by positivity)

private lemma exp_neg_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have hf1 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t) :=
    fun t _ ↦ by linarith [Real.add_one_le_exp (-t)]
  have hf2 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    nonneg_of_hasDerivAt_nonneg_Ici (by norm_num) (fun t ↦
      ((((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
        (hasDerivAt_exp_neg t)).congr_deriv (by ring)) (fun t ht ↦ hf1 t ht.le)
  have hf3 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg_Ici (by norm_num) (fun t ↦
      ((hasDerivAt_exp_neg t).sub
        ((((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)) (fun t ht ↦ hf2 t ht.le)
  have hf4 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) :=
    nonneg_of_hasDerivAt_nonneg_Ici (by norm_num) (fun t ↦
      ((((((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
          (hasDerivAt_exp_neg t)).congr_deriv (by ring)) (fun t ht ↦ hf3 t ht.le)
  exact ⟨by linarith [hf3 x hx], by linarith [hf4 x hx]⟩

private lemma kernelI_bounds_near_zero {x : ℝ} (hx : 0 < x) :
    1 - x / 3 ≤ kernelI x ∧ kernelI x ≤ 1 - x / 3 + x ^ 2 / 12 := by
  obtain ⟨hlo, hhi⟩ := exp_neg_taylor_bounds hx.le
  dsimp [kernelI, kernelA]
  exact ⟨(le_div_iff₀ (sq_pos_of_pos hx)).mpr (by nlinarith),
    (div_le_iff₀ (sq_pos_of_pos hx)).mpr (by nlinarith)⟩

private lemma tendsto_kernelTheta_nhdsWithin_zero :
    Tendsto kernelTheta (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hlo : Tendsto (fun x : ℝ ↦ 1 / 3 - x / 12) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have hc : Continuous (fun x : ℝ ↦ (1 / 3 : ℝ) - x / 12) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun x : ℝ ↦ 1 / (3 - x)) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) / (3 - x)) 0 := by
      have hne : (3 : ℝ) - 0 ≠ 0 := by norm_num
      fun_prop (disch := exact hne)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    obtain ⟨_, hIhi⟩ := kernelI_bounds_near_zero hx
    have hlog := Real.log_le_sub_one_of_pos (kernelI_pos hx)
    dsimp [kernelTheta, kernelG]; rw [le_div_iff₀ hx]; nlinarith
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    obtain ⟨hIlo, _⟩ := kernelI_bounds_near_zero hx.1
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (kernelI_pos hx.1))
    rw [Real.log_inv] at hlog
    have hden : 0 < 1 - x / 3 := by linarith [hx.2]
    have h3x : 0 < 3 - x := by linarith [hx.2]
    have hinv : (kernelI x)⁻¹ ≤ (1 - x / 3)⁻¹ := inv_anti₀ hden hIlo
    have heq : ((1 - x / 3)⁻¹ - 1) / x = 1 / (3 - x) := by
      field_simp [hx.1.ne', hden.ne', h3x.ne']; ring
    dsimp [kernelTheta, kernelG]
    exact (div_le_div_of_nonneg_right (by linarith) hx.1.le).trans_eq heq

private lemma tendsto_kernelG_nhdsWithin_zero : Tendsto kernelG (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ x * kernelTheta x) (𝓝[>] 0) (𝓝 (0 * (1 / 3))) :=
    ((continuous_id.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).mul
      tendsto_kernelTheta_nhdsWithin_zero
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp [kernelTheta]; field_simp [hx.ne']

private lemma strictAntiOn_kernelTheta : StrictAntiOn kernelTheta (Ioi 0) := by
  let g' : ℝ → ℝ := fun x ↦ -(1 - Real.exp (-x)) / kernelA x + 2 / x
  let h : ℝ → ℝ := fun x ↦ x * g' x - kernelG x
  have hh_deriv : ∀ x > 0, ∃ d : ℝ, d < 0 ∧ HasDerivAt h d x := by
    intro x hx
    obtain ⟨d2, hd2, hdg'⟩ := kernelG'_hasDerivAt_neg hx
    exact ⟨x * d2, mul_neg_of_pos_of_neg hx hd2,
      (((hasDerivAt_id' x).mul hdg').sub (kernelG_hasDerivAt hx)).congr_deriv (by ring)⟩
  have hh_anti : StrictAntiOn h (Ioi 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
      (fun x hx ↦ let ⟨_, _, hd⟩ := hh_deriv x hx; hd.continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (f' := fun x ↦ deriv h x)
    · obtain ⟨_, _, hd⟩ := hh_deriv x (by simpa [interior_Ioi] using hx)
      rw [hd.deriv]; exact hd.hasDerivWithinAt
    · obtain ⟨_, hdneg, hd⟩ := hh_deriv x (by simpa [interior_Ioi] using hx)
      rwa [hd.deriv]
  have hxg'_eq {x : ℝ} (hx : 0 < x) :
      x * g' x = (x - 2 + (x + 2) * Real.exp (-x)) / kernelA x := by
    have hA' : x - 1 + Real.exp (-x) ≠ 0 := (kernelA_pos hx).ne'
    dsimp [g', kernelA]; field_simp [hx.ne', hA']; ring
  have hxg'_lim : Tendsto (fun x : ℝ ↦ x * g' x) (𝓝[>] 0) (𝓝 0) := by
    have hhi : Tendsto (fun x : ℝ ↦ (3 / 2 : ℝ) * x) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ (3 / 2 : ℝ) * x) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
      obtain ⟨hlo, _⟩ := exp_neg_taylor_bounds hx.1.le
      rw [hxg'_eq hx.1]
      exact div_nonneg (by nlinarith [hx.1, hx.2, sq_nonneg x]) (kernelA_pos hx.1).le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
      obtain ⟨hlo, hhi'⟩ := exp_neg_taylor_bounds hx.1.le
      have hA_lo : x ^ 2 / 3 ≤ kernelA x := by dsimp [kernelA]; nlinarith [hx.1, hx.2, sq_nonneg x]
      have hexp_le : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by nlinarith [hx.1, hx.2, sq_nonneg x]
      have hnum_le : x - 2 + (x + 2) * Real.exp (-x) ≤ x ^ 3 / 2 := by nlinarith [hx.1]
      rw [hxg'_eq hx.1, div_le_iff₀ (kernelA_pos hx.1)]
      nlinarith [hx.1]
  have hh_lim : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    simpa [h] using hxg'_lim.sub tendsto_kernelG_nhdsWithin_zero
  have hh_neg : ∀ x > 0, h x < 0 := by
    intro x hx
    have hhalf : 0 < x / 2 := half_pos hx
    have hle : h (x / 2) ≤ 0 := ge_of_tendsto hh_lim <| by
      filter_upwards [Ioo_mem_nhdsGT hhalf] with y hy
      exact (hh_anti hy.1 hhalf hy.2).le
    linarith [hh_anti hhalf hx (half_lt_self hx)]
  have hθ_deriv : ∀ x > 0, HasDerivAt kernelTheta (h x / x ^ 2) x := fun x hx ↦
    ((kernelG_hasDerivAt hx).div (hasDerivAt_id' x) hx.ne').congr_deriv (by dsimp [h, g']; ring)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun x hx ↦ (hθ_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hθ_deriv x (by simpa [interior_Ioi] using hx)).hasDerivWithinAt)
    (fun x hx ↦ div_neg_of_neg_of_pos (hh_neg x (by simpa [interior_Ioi] using hx))
      (sq_pos_of_pos (by simpa [interior_Ioi] using hx)))

private lemma tendsto_kernelTheta_atTop : Tendsto kernelTheta atTop (𝓝 0) := by
  have hhi : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) := by
    have hsq : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨max b 0 ^ 2, fun x hx ↦ (le_max_left b 0).trans <|
        (Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx)⟩
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hI_le : kernelI x ≤ 1 := by
      dsimp [kernelI, kernelA]; rw [div_le_one (sq_pos_of_pos hx0)]; nlinarith
    dsimp [kernelTheta, kernelG]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (kernelI_pos hx0).le hI_le)) hx0.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hI_ge : 1 / x ≤ kernelI x := by
      dsimp [kernelI, kernelA]; rw [div_le_div_iff₀ hx0 (sq_pos_of_pos hx0)]
      nlinarith [Real.exp_pos (-x)]
    have hlog_ge : -Real.log x ≤ Real.log (kernelI x) := by
      calc -Real.log x = Real.log (1 / x) := by rw [one_div, Real.log_inv]
        _ ≤ Real.log (kernelI x) := Real.log_le_log (one_div_pos.mpr hx0) hI_ge
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hlog_sqrt : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      rw [Real.log_sqrt hx0.le] at h1
      linarith
    have hdiv_eq : (2 * Real.sqrt x) / x = 2 / Real.sqrt x := by
      rw [div_eq_div_iff hx0.ne' hsqrt_pos.ne']
      linear_combination 2 * Real.mul_self_sqrt hx0.le
    dsimp [kernelTheta, kernelG]
    calc -Real.log (kernelI x) / x ≤ Real.log x / x :=
          div_le_div_of_nonneg_right (by linarith) hx0.le
      _ ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog_sqrt hx0.le
      _ = 2 / Real.sqrt x := hdiv_eq

private lemma kernelTheta_lt_one_third {x : ℝ} (hx : 0 < x) : kernelTheta x < 1 / 3 := by
  have hhalf : 0 < x / 2 := half_pos hx
  have hle : kernelTheta (x / 2) ≤ 1 / 3 := ge_of_tendsto tendsto_kernelTheta_nhdsWithin_zero <| by
    filter_upwards [Ioo_mem_nhdsGT hhalf] with y hy
    exact (strictAntiOn_kernelTheta hy.1 hhalf hy.2).le
  linarith [strictAntiOn_kernelTheta hhalf hx (half_lt_self hx)]

/-- Lemma `\label{calculus}`(a): if $\theta \ge 1/3$, then $W_\theta(x) > 0$ for all $x > 0$. -/
theorem wTheta_pos_of_one_third_le {θ x : ℝ} (hθ : 1 / 3 ≤ θ) (hx : 0 < x) :
    0 < wTheta θ x :=
  (wTheta_pos_iff_kernelTheta_lt hx).mpr (lt_of_lt_of_le (kernelTheta_lt_one_third hx) hθ)

/-- Lemma `\label{calculus}`(b), existence and uniqueness: if $0 < \theta < 1/3$, then
$W_\theta$ has a unique positive zero. -/
theorem existsUnique_pos_wTheta_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3) :
    ∃! x : ℝ, 0 < x ∧ wTheta θ x = 0 := by
  have ha_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), θ < kernelTheta x :=
    tendsto_kernelTheta_nhdsWithin_zero.eventually (Ioi_mem_nhds hθ1)
  obtain ⟨a, haθ, ha0⟩ := (ha_ev.and self_mem_nhdsWithin).exists
  have hb_ev : ∀ᶠ x in atTop, kernelTheta x < θ :=
    tendsto_kernelTheta_atTop.eventually (Iio_mem_nhds hθ0)
  obtain ⟨b, hbθ, hba⟩ := (hb_ev.and (eventually_ge_atTop a)).exists
  have hcont : ContinuousOn kernelTheta (Icc a b) :=
    ContinuousOn.mono (s := Ioi 0)
      (fun x (hx : 0 < x) ↦
        ((kernelG_hasDerivAt hx).continuousAt.div continuousAt_id hx.ne').continuousWithinAt)
      (fun _ hx ↦ lt_of_lt_of_le ha0 hx.1)
  obtain ⟨x, hxIcc, hxθ⟩ := intermediate_value_Icc' hba hcont ⟨hbθ.le, haθ.le⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hxIcc.1
  refine ⟨x, ⟨hx0, (wTheta_eq_zero_iff_kernelTheta_eq hx0).mpr hxθ⟩, ?_⟩
  rintro y ⟨hy0, hyw⟩
  exact strictAntiOn_kernelTheta.injOn hy0 hx0
    (((wTheta_eq_zero_iff_kernelTheta_eq hy0).mp hyw).trans hxθ.symm)

/-- The unique positive zero $x_\theta$ of $W_\theta$ for $0 < \theta < 1/3$ (and $0$ outside
this range). -/
def xTheta (θ : ℝ) : ℝ := by
  classical
  exact if h : 0 < θ ∧ θ < 1 / 3 then (existsUnique_pos_wTheta_eq_zero h.1 h.2).exists.choose else 0

/-- Positivity of $x_\theta$ for $0 < \theta < 1/3$. -/
theorem xTheta_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3) : 0 < xTheta θ := by
  classical
  rw [xTheta]; split_ifs with h
  · exact (existsUnique_pos_wTheta_eq_zero h.1 h.2).exists.choose_spec.1
  · exact absurd ⟨hθ0, hθ1⟩ h

/-- Zero property $W_\theta(x_\theta) = 0$ for $0 < \theta < 1/3$. -/
theorem wTheta_xTheta {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3) : wTheta θ (xTheta θ) = 0 := by
  classical
  rw [xTheta]; split_ifs with h
  · exact (existsUnique_pos_wTheta_eq_zero h.1 h.2).exists.choose_spec.2
  · exact absurd ⟨hθ0, hθ1⟩ h

/-- Characterization of $x_\theta$ as the unique positive zero of $W_\theta$ for
$0 < \theta < 1/3$. -/
theorem xTheta_eq_of_wTheta_eq_zero {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3)
    (hx : 0 < x) (hw : wTheta θ x = 0) : xTheta θ = x :=
  (existsUnique_pos_wTheta_eq_zero hθ0 hθ1).unique
    ⟨xTheta_pos hθ0 hθ1, wTheta_xTheta hθ0 hθ1⟩ ⟨hx, hw⟩

/-- Lemma `\label{calculus}`(b): if $0 < \theta < 1/3$ and $0 < x < x_\theta$, then
$W_\theta(x) < 0$. -/
theorem wTheta_neg_of_lt_xTheta {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3)
    (hx0 : 0 < x) (hx : x < xTheta θ) : wTheta θ x < 0 := by
  have hpos := xTheta_pos hθ0 hθ1
  have hθeq : kernelTheta (xTheta θ) = θ :=
    (wTheta_eq_zero_iff_kernelTheta_eq hpos).mp (wTheta_xTheta hθ0 hθ1)
  exact (wTheta_neg_iff_lt_kernelTheta hx0).mpr (hθeq ▸ strictAntiOn_kernelTheta hx0 hpos hx)

/-- Lemma `\label{calculus}`(b): if $0 < \theta < 1/3$ and $x_\theta < x$, then
$W_\theta(x) > 0$. -/
theorem wTheta_pos_of_xTheta_lt {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3)
    (hx : xTheta θ < x) : 0 < wTheta θ x := by
  have hpos := xTheta_pos hθ0 hθ1
  have hx0 : 0 < x := lt_trans hpos hx
  have hθeq : kernelTheta (xTheta θ) = θ :=
    (wTheta_eq_zero_iff_kernelTheta_eq hpos).mp (wTheta_xTheta hθ0 hθ1)
  exact (wTheta_pos_iff_kernelTheta_lt hx0).mpr (hθeq ▸ strictAntiOn_kernelTheta hpos hx0 hx)

/-- Nonnegativity of $W_\theta(x)$ for $x \ge x_\theta$ when $0 < \theta < 1/3$. -/
theorem wTheta_nonneg_of_xTheta_le {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3)
    (hx : xTheta θ ≤ x) : 0 ≤ wTheta θ x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [wTheta_xTheta hθ0 hθ1]
  · exact (wTheta_pos_of_xTheta_lt hθ0 hθ1 hlt).le

/-- Upper-bound certification criterion for $x_\theta$: if $0 < \theta < 1/3$, $x > 0$, and
$W_\theta(x) > 0$, then $x_\theta < x$. -/
theorem xTheta_lt_of_wTheta_pos {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3)
    (hx0 : 0 < x) (hw : 0 < wTheta θ x) : xTheta θ < x := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith [wTheta_xTheta hθ0 hθ1]
  · linarith [wTheta_neg_of_lt_xTheta hθ0 hθ1 hx0 hlt]

/-! ### Prime-sum positivity criteria (`\label{positive:1}`, `\label{positive:2}`,
`\label{S_Kv:}`) -/

private lemma sigma2_pos_of_thetaParam_pos {σ : ℝ × ℝ × ℝ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (hθ : 0 < thetaParam σ) : 0 < σ.2.2 := by
  rw [thetaParam_def, div_pos_iff_of_pos_right (sub_pos.mpr h01)] at hθ
  linarith

private lemma one_sub_eta_exp_nonneg {h η t : ℝ} (hh : 0 ≤ h) (hη : η ≤ 1) (ht : 0 < t)
    (m : ℕ) : 0 ≤ 1 - η * Real.exp (-h * ((m : ℝ) + 1) * t) := by
  have hexp_pos : 0 < Real.exp (-h * ((m : ℝ) + 1) * t) := Real.exp_pos _
  have hprod : 0 ≤ h * ((m : ℝ) + 1) * t := by positivity
  have hexp_le : Real.exp (-h * ((m : ℝ) + 1) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  rcases le_or_gt η 0 with hη0 | hη0 <;> nlinarith

/-- Criterion `\label{positive:1}`: if $\theta(\boldsymbol{\sigma}) \ge 1/3$, then
$\Xi^*_{\boldsymbol{\sigma}, h, \eta}(t) \ge 0$ for all $t > 0$. -/
theorem primeTermXiStar_nonneg_of_one_third_le {σ : ℝ × ℝ × ℝ} {h η t : ℝ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (hh : 0 ≤ h) (hη : η ≤ 1)
    (hθ : 1 / 3 ≤ thetaParam σ) (ht : 0 < t) :
    0 ≤ primeTermXiStar σ h η t := by
  have h2 : 0 < σ.2.2 := sigma2_pos_of_thetaParam_pos h0 h01 (lt_of_lt_of_le (by norm_num) hθ)
  refine (primeTermXiStar_hasSum (η := η) h0 h01 h2 hh ht).nonneg fun m ↦ ?_
  have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr h01
  have hw := wTheta_pos_of_one_third_le hθ (by positivity : 0 < (σ.2.1 - σ.1) * ((m : ℝ) + 1) * t)
  exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (one_sub_eta_exp_nonneg hh hη ht m))
    (by positivity)) hw.le

/-- Criterion `\label{positive:2}`: if $0 < \theta(\boldsymbol{\sigma}) < 1/3$,
$x_\theta \le x_u$, and $t \ge x_u / (\sigma_1 - \sigma_0)$, then
$\Xi^*_{\boldsymbol{\sigma}, h, \eta}(t) \ge 0$. -/
theorem primeTermXiStar_nonneg_of_ge_div {σ : ℝ × ℝ × ℝ} {h η xu t : ℝ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (hh : 0 ≤ h) (hη : η ≤ 1)
    (hθ0 : 0 < thetaParam σ) (hθ1 : thetaParam σ < 1 / 3)
    (hxu : xTheta (thetaParam σ) ≤ xu) (ht : xu / (σ.2.1 - σ.1) ≤ t) :
    0 ≤ primeTermXiStar σ h η t := by
  have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr h01
  have hxu_pos : 0 < xu := lt_of_lt_of_le (xTheta_pos hθ0 hθ1) hxu
  have htpos : 0 < t := lt_of_lt_of_le (div_pos hxu_pos hd) ht
  have h2 : 0 < σ.2.2 := sigma2_pos_of_thetaParam_pos h0 h01 hθ0
  refine (primeTermXiStar_hasSum (η := η) h0 h01 h2 hh htpos).nonneg fun m ↦ ?_
  have harg : xTheta (thetaParam σ) ≤ (σ.2.1 - σ.1) * ((m : ℝ) + 1) * t := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hxt : xu ≤ (σ.2.1 - σ.1) * t := by linarith [(div_le_iff₀ hd).mp ht]
    nlinarith
  exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
    (one_sub_eta_exp_nonneg hh hη htpos m)) (by positivity))
    (wTheta_nonneg_of_xTheta_le hθ0 hθ1 harg)

/-- The truncation threshold $v = \lceil x_u / ((\sigma_1 - \sigma_0) \log 2) \rceil$. -/
def primeTruncIdx (σ : ℝ × ℝ × ℝ) (xu : ℝ) : ℕ :=
  Nat.ceil (xu / ((σ.2.1 - σ.1) * Real.log 2))

/-- Unfolding equation for `primeTruncIdx`. -/
theorem primeTruncIdx_def (σ : ℝ × ℝ × ℝ) (xu : ℝ) :
    primeTruncIdx σ xu = Nat.ceil (xu / ((σ.2.1 - σ.1) * Real.log 2)) := by rfl

/-- The finite partial prime sum $S_N(t)$ consisting of the first $N$ terms ($m = 1, \dots, N$)
of the series `\label{Stechkin}`. -/
def partialPrimeSum (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N,
    Real.exp (-σ.1 * ((m : ℝ) + 1) * t) * (1 - η * Real.exp (-h * ((m : ℝ) + 1) * t)) /
      ((m : ℝ) + 1) * wTheta (thetaParam σ) ((σ.2.1 - σ.1) * ((m : ℝ) + 1) * t)

/-- Unfolding equation for `partialPrimeSum`. -/
theorem partialPrimeSum_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) :
    partialPrimeSum σ h η N t =
      ∑ m ∈ Finset.range N,
        Real.exp (-σ.1 * ((m : ℝ) + 1) * t) * (1 - η * Real.exp (-h * ((m : ℝ) + 1) * t)) /
          ((m : ℝ) + 1) * wTheta (thetaParam σ) ((σ.2.1 - σ.1) * ((m : ℝ) + 1) * t) := by rfl

/-- Truncation lower bound `\label{S_Kv:}`: for $0 < \theta(\boldsymbol{\sigma}) < 1/3$,
$x_\theta \le x_u$, $K \ge 1$, and $t \ge \log 2$, all tail terms with index beyond
$K \cdot v$ are nonnegative, so $S_{Kv}(t) \le \Xi^*_{\boldsymbol{\sigma}, h, \eta}(t)$. -/
theorem partialPrimeSum_le_primeTermXiStar {σ : ℝ × ℝ × ℝ} {h η xu t : ℝ} {K : ℕ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (hh : 0 ≤ h) (hη : η ≤ 1)
    (hθ0 : 0 < thetaParam σ) (hθ1 : thetaParam σ < 1 / 3)
    (hxu : xTheta (thetaParam σ) ≤ xu) (hK : 1 ≤ K) (ht : Real.log 2 ≤ t) :
    partialPrimeSum σ h η (K * primeTruncIdx σ xu) t ≤ primeTermXiStar σ h η t := by
  have hd : 0 < σ.2.1 - σ.1 := sub_pos.mpr h01
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htpos : 0 < t := lt_of_lt_of_le hlog2 ht
  set v : ℕ := primeTruncIdx σ xu
  have htail := (hasSum_nat_add_iff' (K * v)).mpr
    (primeTermXiStar_hasSum (η := η) h0 h01 (sigma2_pos_of_thetaParam_pos h0 h01 hθ0) hh htpos)
  have htail_nn : 0 ≤ primeTermXiStar σ h η t - partialPrimeSum σ h η (K * v) t := by
    rw [partialPrimeSum_def]
    refine htail.nonneg fun k ↦ ?_
    have hv_le : xu / ((σ.2.1 - σ.1) * Real.log 2) ≤ (v : ℝ) := by
      dsimp [v]; rw [primeTruncIdx_def]; exact Nat.le_ceil _
    have hkv : (v : ℝ) ≤ ((k + K * v : ℕ) : ℝ) + 1 := by
      have hcast : (v : ℝ) ≤ ((k + K * v : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_left v (by omega)) (Nat.le_add_left _ _)
      linarith
    have harg : xTheta (thetaParam σ) ≤ (σ.2.1 - σ.1) * (((k + K * v : ℕ) : ℝ) + 1) * t := by
      have h1 : xu ≤ (σ.2.1 - σ.1) * Real.log 2 * (v : ℝ) := by
        linarith [(div_le_iff₀ (mul_pos hd hlog2)).mp hv_le]
      nlinarith [Nat.cast_nonneg (α := ℝ) v, mul_le_mul_of_nonneg_left hkv hd.le,
        mul_le_mul_of_nonneg_left ht hd.le]
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
      (one_sub_eta_exp_nonneg hh hη htpos (k + K * v))) (by positivity))
      (wTheta_nonneg_of_xTheta_le hθ0 hθ1 harg)
  linarith

/-! ### Series identity and tail lower bound for $\Delta_{\mathbb{C}}$ -/

/-- The $n$-th unshifted series summand for $\Delta_{\mathbb{C}}(a_0, a_1, a_2)$. -/
def deltaCUnshiftedTerm (a₀ a₁ a₂ : ℝ) (n : ℕ) : ℝ :=
  (a₁ - a₀) / (a₀ + n) - Real.log ((a₁ + n) / (a₀ + n)) - (a₁ - a₀) ^ 2 / (2 * (a₂ + n) ^ 2)

/-- Unfolding equation for `deltaCUnshiftedTerm`. -/
theorem deltaCUnshiftedTerm_def (a₀ a₁ a₂ : ℝ) (n : ℕ) :
    deltaCUnshiftedTerm a₀ a₁ a₂ n =
      (a₁ - a₀) / (a₀ + n) - Real.log ((a₁ + n) / (a₀ + n)) -
        (a₁ - a₀) ^ 2 / (2 * (a₂ + n) ^ 2) := by rfl

private lemma hasSum_digamma_sub_real {a₀ t : ℝ} (ha₀ : 0 < a₀) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ 1 / (a₀ + n) - 1 / (t + n)) (Real.digamma t - Real.digamma a₀) := by
  have hgauss (u : ℝ) (hu : 0 < u) :
      HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (u + n))
        (Real.digamma u + Real.eulerMascheroniConstant) := by
    have hs := Complex.hasSum_re (Complex.summable_gaussSeries (u : ℂ)).hasSum
    have hne : ∀ m : ℕ, (u : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have heq := congrArg Complex.re (Complex.digamma_eq_gaussSeries hne)
    rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
      Complex.ofReal_re] at heq
    rw [show (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((u : ℂ) + n))).re =
      Real.digamma u + Real.eulerMascheroniConstant by linarith] at hs
    refine hs.congr_fun fun n ↦ ?_
    have hc : 1 / ((n : ℂ) + 1) - 1 / ((u : ℂ) + n) =
        (((1 / ((n : ℝ) + 1) - 1 / (u + n) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hc, Complex.ofReal_re]
  have hdiff := (hgauss t ht).sub (hgauss a₀ ha₀)
  rw [show Real.digamma t + Real.eulerMascheroniConstant -
    (Real.digamma a₀ + Real.eulerMascheroniConstant) = Real.digamma t - Real.digamma a₀ by ring]
    at hdiff
  exact hdiff.congr_fun fun _ ↦ by ring

private lemma hasSum_log_Gamma_sub_linear {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) :
    HasSum (fun n : ℕ ↦ (a₁ - a₀) / (a₀ + n) - Real.log ((a₁ + n) / (a₀ + n)))
      (-(a₁ - a₀) * Real.digamma a₀ + Real.log (Real.Gamma a₁ / Real.Gamma a₀)) := by
  have ha₁ : 0 < a₁ := lt_trans ha₀ ha₀₁
  let F : ℕ → ℝ → ℝ := fun n t ↦ 1 / (a₀ + n) - 1 / (t + n)
  have hsum_bound : Summable fun n : ℕ ↦ (a₁ - a₀) / (a₀ + n) ^ 2 :=
    ((Real.hasSum_polygamma_of_pos (le_refl 1) ha₀).summable.mul_left (a₁ - a₀)).congr
      fun _ ↦ by simp [Nat.factorial]; ring
  have hswap : HasSum (fun n : ℕ ↦ ∫ t in a₀..a₁, F n t)
      (∫ t in a₀..a₁, (Real.digamma t - Real.digamma a₀)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (a₁ - a₀) / (a₀ + n) ^ 2) ?_ ?_ (Eventually.of_forall fun _ _ ↦ hsum_bound)
      intervalIntegrable_const (Eventually.of_forall fun t ht ↦ ?_)
    · intro n
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le ha₀₁.le] at ht
      have htn : t + (n : ℝ) ≠ 0 := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
      dsimp [F]; fun_prop (disch := exact htn)
    · intro n
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le ha₀₁.le] at ht
      have ha₀n : 0 < a₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have htn : 0 < t + (n : ℝ) := by linarith [ht.1]
      have hnn : 0 ≤ F n t := sub_nonneg.mpr (one_div_le_one_div_of_le ha₀n (by linarith [ht.1]))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp [F]
      rw [div_sub_div _ _ ha₀n.ne' htn.ne', one_mul, mul_one,
        show t + (n : ℝ) - (a₀ + n) = t - a₀ by ring]
      exact div_le_div₀ (sub_nonneg.mpr ha₀₁.le) (by linarith [ht.2]) (sq_pos_of_pos ha₀n)
        (by nlinarith [ht.1])
    · rw [Set.uIoc_of_le ha₀₁.le] at ht; exact hasSum_digamma_sub_real ha₀ (lt_trans ha₀ ht.1)
  have hterm (n : ℕ) :
      ∫ t in a₀..a₁, F n t = (a₁ - a₀) / (a₀ + n) - Real.log ((a₁ + n) / (a₀ + n)) := by
    have ha₀n : 0 < a₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha₁n : 0 < a₁ + (n : ℝ) := by linarith
    have hderiv : ∀ t ∈ uIcc a₀ a₁,
        HasDerivAt (fun u : ℝ ↦ u / (a₀ + n) - Real.log (u + n)) (F n t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le ha₀₁.le] at ht
      have htn : t + (n : ℝ) ≠ 0 := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
      exact ((hasDerivAt_id' t).div_const (a₀ + (n : ℝ))).sub
        (((hasDerivAt_id' t).add_const (n : ℝ)).log htn) |>.congr_deriv (by simp [F, one_div])
    have hint : IntervalIntegrable (F n) MeasureTheory.volume a₀ a₁ :=
      ContinuousOn.intervalIntegrable fun t ht ↦ by
        rw [Set.uIcc_of_le ha₀₁.le] at ht
        have htn : t + (n : ℝ) ≠ 0 := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
        dsimp [F]; fun_prop (disch := exact htn)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div ha₁n.ne' ha₀n.ne']; ring
  have hrhs :
      ∫ t in a₀..a₁, (Real.digamma t - Real.digamma a₀) =
        -(a₁ - a₀) * Real.digamma a₀ + Real.log (Real.Gamma a₁ / Real.Gamma a₀) := by
    have hderiv : ∀ t ∈ uIcc a₀ a₁,
        HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma u) - u * Real.digamma a₀)
          (Real.digamma t - Real.digamma a₀) t := fun t ht ↦ by
      rw [Set.uIcc_of_le ha₀₁.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le ha₀ ht.1
      have h1 := Real.hasDerivAt_log_Gamma (x := t) fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 : HasDerivAt (fun u : ℝ ↦ u * Real.digamma a₀) (Real.digamma a₀) t := by
        simpa using (hasDerivAt_id' t).mul_const (Real.digamma a₀)
      exact h1.sub h2
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.digamma t - Real.digamma a₀)
        MeasureTheory.volume a₀ a₁ := by
      have hc : ContinuousOn Real.digamma (Ioi 0) := by
        simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
      exact ((hc.mono fun t ht ↦ by
        rw [Set.uIcc_of_le ha₀₁.le] at ht; exact lt_of_lt_of_le ha₀ ht.1).sub
        continuousOn_const).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.log_div (Real.Gamma_pos_of_pos ha₁).ne' (Real.Gamma_pos_of_pos ha₀).ne']
    ring
  rw [hrhs] at hswap
  exact hswap.congr_fun fun n ↦ (hterm n).symm

/-- Convergent Hurwitz-type series for the unshifted part of $\Delta_{\mathbb{C}}$. -/
theorem deltaC_unshifted_hasSum {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₀₁ : a₀ < a₁) (ha₂ : 0 < a₂) :
    HasSum (deltaCUnshiftedTerm a₀ a₁ a₂)
      (-(a₁ - a₀) * Real.digamma a₀ + Real.log (Real.Gamma a₁ / Real.Gamma a₀) -
        (1 / 2) * (a₁ - a₀) ^ 2 * Real.polygamma 1 a₂) := by
  have h1 := hasSum_log_Gamma_sub_linear ha₀ ha₀₁
  have h2 := (Real.hasSum_polygamma_of_pos (le_refl 1) ha₂).mul_left ((1 / 2) * (a₁ - a₀) ^ 2)
  refine (h1.sub h2).congr_fun fun n ↦ ?_
  have ha₂n : a₂ + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [deltaCUnshiftedTerm_def]
  simp only [Nat.factorial, Nat.cast_one, mul_one, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num,
    show (1 : ℕ) + 1 = 2 by rfl]
  field_simp [ha₂n]

/-- Convergent series representation for $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta)$. -/
theorem deltaC_hasSum {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (h2 : 0 < σ.2.2) (hh : 0 ≤ h) :
    HasSum
      (fun n : ℕ ↦
        deltaCUnshiftedTerm σ.1 σ.2.1 σ.2.2 n -
          η * deltaCUnshiftedTerm (σ.1 + h) (σ.2.1 + h) (σ.2.2 + h) n)
      (deltaC σ h η) := by
  have hsub := (deltaC_unshifted_hasSum h0 h01 h2).sub
    ((deltaC_unshifted_hasSum (by linarith : 0 < σ.1 + h)
      (by linarith : σ.1 + h < σ.2.1 + h) (by linarith : 0 < σ.2.2 + h)).mul_left η)
  have hrhs :
      (-(σ.2.1 - σ.1) * Real.digamma σ.1 + Real.log (Real.Gamma σ.2.1 / Real.Gamma σ.1) -
          (1 / 2) * (σ.2.1 - σ.1) ^ 2 * Real.polygamma 1 σ.2.2) -
        η * (-(σ.2.1 + h - (σ.1 + h)) * Real.digamma (σ.1 + h) +
          Real.log (Real.Gamma (σ.2.1 + h) / Real.Gamma (σ.1 + h)) -
          (1 / 2) * (σ.2.1 + h - (σ.1 + h)) ^ 2 * Real.polygamma 1 (σ.2.2 + h)) =
      deltaC σ h η := by rw [deltaC_def]; ring
  rwa [hrhs] at hsub

private lemma hasSum_inv_pow_sub_succ {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p) :
    HasSum (fun k : ℕ ↦ 1 / (a + k) ^ p - 1 / (a + (k + 1 : ℕ)) ^ p) (1 / a ^ p) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
  · have hpos : 0 < a + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : (a + (k : ℝ)) ^ p ≤ (a + ((k + 1 : ℕ) : ℝ)) ^ p := by gcongr; omega
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hpos p) hle)
  · have htel (M : ℕ) :
        ∑ k ∈ Finset.range M, (1 / (a + k) ^ p - 1 / (a + (k + 1 : ℕ)) ^ p) =
          1 / a ^ p - 1 / (a + M) ^ p := by
      simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / (a + k) ^ p) M
    simp_rw [htel]
    have hpow : Tendsto (fun M : ℕ ↦ (a + (M : ℝ)) ^ p) atTop atTop :=
      (tendsto_pow_atTop (by omega : p ≠ 0)).comp
        (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpow)

private lemma log_cubic_remainder_mono {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ v - Real.log (1 + v) - (v ^ 2 / 2 - v ^ 3 / 3) ∧
      v - Real.log (1 + v) - (v ^ 2 / 2 - v ^ 3 / 3) ≤
        u - Real.log (1 + u) - (u ^ 2 / 2 - u ^ 3 / 3) := by
  let R : ℝ → ℝ := fun t ↦ t - Real.log (1 + t) - (t ^ 2 / 2 - t ^ 3 / 3)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R (t ^ 3 / (1 + t)) t := fun t (ht : 0 ≤ t) ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id' t).const_add 1).log ht1
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 3) (t - t ^ 2) t :=
      (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv
        (by ring)
    exact (((hasDerivAt_id' t).sub h2).sub h3).congr_deriv (by field_simp [ht1]; ring)
  have hmono : MonotoneOn R (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ div_nonneg (pow_nonneg (interior_subset ht) 3)
        (by linarith [show (0 : ℝ) ≤ t from interior_subset ht]))
  have hR0 : R 0 = 0 := by dsimp [R]; simp
  exact ⟨by rw [← hR0]; exact hmono (by simp : (0 : ℝ) ∈ Ici 0) hv hv,
    hmono hv (le_trans hv hvu) hvu⟩

private lemma deltaC_tail_term_le {d x y h η : ℝ}
    (hd : 0 < d) (hx1 : 1 < x) (hxy : x ≤ y) (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    -((1 - η) * d ^ 3 / 6) * (1 / (x - 1) ^ 2 - 1 / x ^ 2) -
      (η * d ^ 3 * h / 3) * (1 / (x - 1) ^ 3 - 1 / x ^ 3) ≤
    (d / x - Real.log ((x + d) / x) - d ^ 2 / (2 * y ^ 2)) -
      η * (d / (x + h) - Real.log ((x + d + h) / (x + h)) - d ^ 2 / (2 * (y + h) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hxh : 0 < x + h := by linarith
  have hyh : 0 < y + h := by linarith
  set u : ℝ := d / x
  set v : ℝ := d / (x + h)
  have hvu : v ≤ u := div_le_div_of_nonneg_left hd.le hx0 (by linarith)
  obtain ⟨hRv0, hRv_le⟩ := log_cubic_remainder_mono (div_nonneg hd.le hxh.le) hvu
  have hR_diff : 0 ≤ (u - Real.log (1 + u) - (u ^ 2 / 2 - u ^ 3 / 3)) -
      η * (v - Real.log (1 + v) - (v ^ 2 / 2 - v ^ 3 / 3)) := by nlinarith
  have hsq_diff : 0 ≤ (1 / x ^ 2 - 1 / y ^ 2) - η * (1 / (x + h) ^ 2 - 1 / (y + h) ^ 2) := by
    have h1 : 0 ≤ 1 / x ^ 2 - 1 / y ^ 2 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hx0) (by nlinarith))
    have h2 : 1 / y ^ 2 - 1 / (y + h) ^ 2 ≤ 1 / x ^ 2 - 1 / (x + h) ^ 2 := by
      have hfx : 1 / x ^ 2 - 1 / (x + h) ^ 2 =
          h * (1 / (x ^ 2 * (x + h)) + 1 / (x * (x + h) ^ 2)) := by
        field_simp [hx0.ne', hxh.ne']; ring
      have hfy : 1 / y ^ 2 - 1 / (y + h) ^ 2 =
          h * (1 / (y ^ 2 * (y + h)) + 1 / (y * (y + h) ^ 2)) := by
        field_simp [hy0.ne', hyh.ne']; ring
      rw [hfx, hfy]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (one_div_le_one_div_of_le (by positivity) (by gcongr))
        (one_div_le_one_div_of_le (by positivity) (by gcongr))) hh
    have hsplit : (1 / x ^ 2 - 1 / y ^ 2) - η * (1 / (x + h) ^ 2 - 1 / (y + h) ^ 2) =
        (1 - η) * (1 / x ^ 2 - 1 / y ^ 2) +
          η * ((1 / x ^ 2 - 1 / (x + h) ^ 2) - (1 / y ^ 2 - 1 / (y + h) ^ 2)) := by ring
    rw [hsplit]; nlinarith
  have hcube : 1 / x ^ 3 - 1 / (x + h) ^ 3 ≤ 3 * h / x ^ 4 := by
    have hid : 1 / x ^ 3 - 1 / (x + h) ^ 3 =
        h * (3 * x ^ 2 + 3 * x * h + h ^ 2) / (x ^ 3 * (x + h) ^ 3) := by
      field_simp [hx0.ne', hxh.ne']; ring
    rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 3 * h * (x ^ 3 * (x + h) ^ 3) - h * (3 * x ^ 2 + 3 * x * h + h ^ 2) * x ^ 4 =
        h ^ 2 * x ^ 3 * (6 * x ^ 2 + 8 * x * h + 3 * h ^ 2) := by ring
    linarith [show 0 ≤ h ^ 2 * x ^ 3 * (6 * x ^ 2 + 8 * x * h + 3 * h ^ 2) by positivity]
  have htel3 : 1 / x ^ 3 ≤ (1 / (x - 1) ^ 2 - 1 / x ^ 2) / 2 := by
    have hdiff : (1 / (x - 1) ^ 2 - 1 / x ^ 2) / 2 - 1 / x ^ 3 =
        (3 * x - 2) / (2 * x ^ 3 * (x - 1) ^ 2) := by field_simp [hx0.ne', hxm1.ne']; ring
    linarith [div_nonneg (show 0 ≤ 3 * x - 2 by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * x ^ 3 * (x - 1) ^ 2)]
  have htel4 : 1 / x ^ 4 ≤ (1 / (x - 1) ^ 3 - 1 / x ^ 3) / 3 := by
    have hdiff : (1 / (x - 1) ^ 3 - 1 / x ^ 3) / 3 - 1 / x ^ 4 =
        (6 * x ^ 2 - 8 * x + 3) / (3 * x ^ 4 * (x - 1) ^ 3) := by
      field_simp [hx0.ne', hxm1.ne']; ring
    linarith [div_nonneg (show 0 ≤ 6 * x ^ 2 - 8 * x + 3 by nlinarith [sq_nonneg (x - 2 / 3)])
      (by positivity : (0 : ℝ) ≤ 3 * x ^ 4 * (x - 1) ^ 3)]
  have hu1 : (x + d) / x = 1 + u := by dsimp [u]; field_simp [hx0.ne']
  have hv1 : (x + d + h) / (x + h) = 1 + v := by dsimp [v]; field_simp [hxh.ne']; ring
  have hrew :
      (d / x - Real.log ((x + d) / x) - d ^ 2 / (2 * y ^ 2)) -
        η * (d / (x + h) - Real.log ((x + d + h) / (x + h)) - d ^ 2 / (2 * (y + h) ^ 2)) =
      ((u - Real.log (1 + u) - (u ^ 2 / 2 - u ^ 3 / 3)) -
        η * (v - Real.log (1 + v) - (v ^ 2 / 2 - v ^ 3 / 3))) +
      (d ^ 2 / 2) * ((1 / x ^ 2 - 1 / y ^ 2) - η * (1 / (x + h) ^ 2 - 1 / (y + h) ^ 2)) -
      ((1 - η) * d ^ 3 / 3) * (1 / x ^ 3) -
      (η * d ^ 3 / 3) * (1 / x ^ 3 - 1 / (x + h) ^ 3) := by
    rw [hu1, hv1]; dsimp [u, v]; field_simp [hx0.ne', hxh.ne', hy0.ne', hyh.ne']; ring
  rw [hrew]
  have hsq_nn : 0 ≤ d ^ 2 / 2 *
      ((1 / x ^ 2 - 1 / y ^ 2) - η * (1 / (x + h) ^ 2 - 1 / (y + h) ^ 2)) :=
    mul_nonneg (by positivity) hsq_diff
  have hb1 : ((1 - η) * d ^ 3 / 3) * (1 / x ^ 3) ≤
      ((1 - η) * d ^ 3 / 6) * (1 / (x - 1) ^ 2 - 1 / x ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left htel3 (by positivity : 0 ≤ (1 - η) * d ^ 3 / 3)]
  have hb2 : (η * d ^ 3 / 3) * (1 / x ^ 3 - 1 / (x + h) ^ 3) ≤
      (η * d ^ 3 * h / 3) * (1 / (x - 1) ^ 3 - 1 / x ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ η * d ^ 3 / 3)
    have h2 := mul_le_mul_of_nonneg_left htel4 (by positivity : 0 ≤ η * d ^ 3 * h)
    linarith [show (η * d ^ 3 / 3) * (3 * h / x ^ 4) = (η * d ^ 3 * h) * (1 / x ^ 4) by ring]
  linarith

/-- Elementary tail lower bound for $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta)$ after
truncating the series `deltaC_hasSum` at $N \ge 1$ terms. -/
theorem deltaC_tail_lower_bound {σ : ℝ × ℝ × ℝ} {h η : ℝ} {N : ℕ}
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N,
        (deltaCUnshiftedTerm σ.1 σ.2.1 σ.2.2 n -
          η * deltaCUnshiftedTerm (σ.1 + h) (σ.2.1 + h) (σ.2.2 + h) n) -
      (1 - η) * (σ.2.1 - σ.1) ^ 3 / (6 * (σ.1 + N - 1) ^ 2) -
      η * (σ.2.1 - σ.1) ^ 3 * h / (3 * (σ.1 + N - 1) ^ 3) ≤ deltaC σ h η := by
  have h2 : 0 < σ.2.2 := lt_of_lt_of_le h0 h02
  set d : ℝ := σ.2.1 - σ.1
  set a : ℝ := σ.1 + (N : ℝ) - 1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < a := by dsimp [a]; linarith
  have htail := (hasSum_nat_add_iff' N).mpr (deltaC_hasSum (η := η) h0 h01 h2 hh)
  have hlow := ((hasSum_inv_pow_sub_succ ha (by omega : 1 ≤ 2)).mul_left
    (-((1 - η) * d ^ 3 / 6))).sub
    ((hasSum_inv_pow_sub_succ ha (by omega : 1 ≤ 3)).mul_left (η * d ^ 3 * h / 3))
  have hle := hasSum_le (fun k ↦ ?_) hlow htail
  · have hsimp :
        -((1 - η) * d ^ 3 / 6) * (1 / a ^ 2) - η * d ^ 3 * h / 3 * (1 / a ^ 3) =
          -((1 - η) * d ^ 3 / (6 * a ^ 2)) - η * d ^ 3 * h / (3 * a ^ 3) := by
      field_simp [ha.ne']
    rw [hsimp] at hle; linarith
  · set x : ℝ := σ.1 + ((k + N : ℕ) : ℝ)
    set y : ℝ := σ.2.2 + ((k + N : ℕ) : ℝ)
    have hx_eq : x = a + ((k + 1 : ℕ) : ℝ) := by dsimp [x, a]; push_cast; ring
    have hxm1_eq : x - 1 = a + (k : ℝ) := by dsimp [x, a]; push_cast; ring
    have hbound := deltaC_tail_term_le (d := d) (x := x) (y := y) (sub_pos.mpr h01)
      (by linarith [Nat.cast_nonneg (α := ℝ) k, hx_eq]) (by dsimp [x, y]; linarith) hh hη0 hη1
    calc
      -((1 - η) * d ^ 3 / 6) * (1 / (a + k) ^ 2 - 1 / (a + (k + 1 : ℕ)) ^ 2) -
          η * d ^ 3 * h / 3 * (1 / (a + k) ^ 3 - 1 / (a + (k + 1 : ℕ)) ^ 3)
        = -((1 - η) * d ^ 3 / 6) * (1 / (x - 1) ^ 2 - 1 / x ^ 2) -
            (η * d ^ 3 * h / 3) * (1 / (x - 1) ^ 3 - 1 / x ^ 3) := by rw [hxm1_eq, hx_eq]
      _ ≤ (d / x - Real.log ((x + d) / x) - d ^ 2 / (2 * y ^ 2)) -
            η * (d / (x + h) - Real.log ((x + d + h) / (x + h)) - d ^ 2 / (2 * (y + h) ^ 2)) :=
          hbound
      _ = deltaCUnshiftedTerm σ.1 σ.2.1 σ.2.2 (k + N) -
            η * deltaCUnshiftedTerm (σ.1 + h) (σ.2.1 + h) (σ.2.2 + h) (k + N) := by
          rw [deltaCUnshiftedTerm_def, deltaCUnshiftedTerm_def]
          rw [show x + d + h = σ.2.1 + h + ((k + N : ℕ) : ℝ) by dsimp [x, d]; ring,
            show x + d = σ.2.1 + ((k + N : ℕ) : ℝ) by dsimp [x, d]; ring,
            show x + h = σ.1 + h + ((k + N : ℕ) : ℝ) by dsimp [x]; ring,
            show y + h = σ.2.2 + h + ((k + N : ℕ) : ℝ) by dsimp [y]; ring,
            show σ.2.1 + h - (σ.1 + h) = d by dsimp [d]; ring]

end Papers.arxiv_2610_16010
