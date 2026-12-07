module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Marchesi, "Beyond Murray's Law:
   Non-Universal Branching Exponents from Vessel-Wall Metabolic Costs", arXiv:2603.13687 (v3),
   https://arxiv.org/abs/2603.13687v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_13687.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Bounds, Asymmetry, Asymptotics, and Structural Stability

This module formalizes the strict non-universality bounds for the local branching exponent
`α*(Q)` of the three-term vessel-wall metabolic cost functional, its strict monotonicity in
flow `Q`, invariance of the strict bounds under asymmetric bifurcations, high- and low-flow
asymptotic limits, and structural stability under wall-exponent perturbations, active smooth-muscle
tone, and Womersley pulsatile flow.

## Main declarations

- `localBranchingExponent`: Symmetric local branching exponent
  `α*(Q) = log 2 / log (r*(Q)/r*(Q/2))`.
- `localBranchingExponent_wellDef`: Positivity of the denominator and exact power-law identity.
- `localBranchingExponent_bounds`: Strict bounds `(5 + p) / 2 < α*(Q) < 3` (Theorem `thm:bounds`).
- `strictMonoOn_localBranchingExponent`: Strict monotonicity of `Q ↦ α*(Q)` on `(0, ∞)`
  (Section `sec:predictions`, Prediction 1).
- `asymBranchingEquation`, `existsUnique_asymBranchingExponent`: Existence, uniqueness, and strict
  bounds `(5 + p) / 2 < α*(Q, f) < 3` for asymmetric bifurcations (Corollary `cor:asym`).
- `tendsto_localBranchingExponent_atTop`, `tendsto_localBranchingExponent_nhdsGT_zero`:
  Asymptotic limits `α*(Q) → 3` as `Q → +∞` and `α*(Q) → (5 + p) / 2` as `Q → 0⁺`
  (Corollary `cor:asymp`).
- `generation_wall_exponent_stability`, `active_tone_stability`, `womersley_strictMonoOn`,
  `womersley_perturbed_bounds`, `womersley_perturbed_bounds_nonvacuous`,
  `womersley_bounds_counterexample`: Structural stability analyses
  (Subsection `sec:structural_stability` and Section `sec:setup` Womersley pulsatility).

## Source correspondence

- `localBranchingExponent`, `localBranchingExponent_bounds`: Theorem `thm:bounds` (`eq:bounds`,
  `eq:hrho`) in Section 3 of `arXiv:2603.13687v3`.
- `strictMonoOn_localBranchingExponent`: Prediction 1 in Section 7 of `arXiv:2603.13687v3`.
- `asymBranchingEquation`, `existsUnique_asymBranchingExponent`: Corollary `cor:asym` in Section 3
  of `arXiv:2603.13687v3`.
- `tendsto_localBranchingExponent_atTop`, `tendsto_localBranchingExponent_nhdsGT_zero`:
  Corollary `cor:asymp` in Section 3 of `arXiv:2603.13687v3`.
- `generation_wall_exponent_stability`, `active_tone_stability`, `womersley_perturbed_bounds`:
  Subsection `sec:structural_stability` and Section 2 (Womersley pulsatility) of
  `arXiv:2603.13687v3`.

## Formalization Notes

In Section 2 (Womersley pulsatility, `arXiv:2603.13687v3`), the text asserts that the strict
bounds `(5 + p) / 2 < α*(Q) < 3` are preserved under arbitrary smooth modifiers `F(Wo(r))`
satisfying `F̃(Wo) = 4 F(Wo) - Wo F'(Wo) > 0`. While strict monotonicity of `r_Wo(Q)` holds
whenever `F̃(r) r⁻⁵` is strictly decreasing (`womersley_strictMonoOn`), the exponent bounds can
fail if `F̃(r)` varies rapidly across scales (`womersley_bounds_counterexample` for `F(r) = r³`),
and hold under the sharp ratio condition on `F̃(r_Wo(Q/2)) / F̃(r_Wo(Q))`
(`womersley_perturbed_bounds`).
-/

public section

namespace Papers.arxiv_2603_13687

open Filter Set Topology

/-- Local branching exponent `α*(Q) = log 2 / log (r*(Q) / r*(Q / 2))` at a symmetric
bifurcation (`thm:bounds`). -/
@[expose] noncomputable def localBranchingExponent (a B C p Q : ℝ) : ℝ :=
  Real.log 2 / Real.log (optimalRadius a B C p Q / optimalRadius a B C p (Q / 2))

theorem localBranchingExponent_def (a B C p Q : ℝ) :
    localBranchingExponent a B C p Q =
      Real.log 2 / Real.log (optimalRadius a B C p Q / optimalRadius a B C p (Q / 2)) := rfl

/-- Dimensionless ratio polynomial `h(ρ) = 4 ρ⁶ + 4 λ ρ^(5+p) - 1 - λ` (`eq:hrho`). -/
@[expose] noncomputable def branchingRatioPoly (p lam rho : ℝ) : ℝ :=
  4 * rho ^ (6 : ℝ) + 4 * lam * rho ^ (5 + p) - 1 - lam

theorem branchingRatioPoly_def (p lam rho : ℝ) :
    branchingRatioPoly p lam rho = 4 * rho ^ (6 : ℝ) + 4 * lam * rho ^ (5 + p) - 1 - lam := rfl

private lemma rpow_lt_rpow_of_neg {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hz : z < 0) :
    y ^ z < x ^ z := by
  have hy : 0 < y := lt_trans hx hxy
  rw [show z = -(-z) by ring, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_lt_rpow hx.le hxy (by linarith))

private noncomputable def wallDimlessRatio (B C p r : ℝ) : ℝ :=
  (1 + p) * C * r ^ (p - 1) / (2 * B)

private lemma wallDimlessRatio_pos {B C p r : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    0 < wallDimlessRatio B C p r := by
  unfold wallDimlessRatio
  have hp1 : 0 < 1 + p := by linarith [hp.1]
  have hrp : 0 < r ^ (p - 1) := Real.rpow_pos_of_pos hr _
  positivity

private lemma strictAntiOn_wallDimlessRatio {B C p : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (wallDimlessRatio B C p) (Ioi 0) := by
  intro r₁ hr₁ _ _ hlt
  unfold wallDimlessRatio
  have hp1 : 0 < 1 + p := by linarith [hp.1]
  have hrpow := rpow_lt_rpow_of_neg hr₁ hlt (by linarith [hp.2] : p - 1 < 0)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hrpow (mul_pos hp1 hC)) (by positivity)

private lemma strictMonoOn_branchingRatioPoly {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    StrictMonoOn (branchingRatioPoly p lam) (Ioi 0) := by
  intro x hx y _ hxy
  rw [branchingRatioPoly_def, branchingRatioPoly_def]
  have h1 := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le hxy (by norm_num : (0 : ℝ) < 6)) (by norm_num : (0 : ℝ) < 4)
  have h2 := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le hxy (by linarith : (0 : ℝ) < 5 + p)) (by positivity : 0 < 4 * lam)
  linarith

private lemma radius_ratio_bounds {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    let r₀ := optimalRadius a B C p Q
    let r₁ := optimalRadius a B C p (Q / 2)
    0 < r₁ / r₀ ∧ r₁ / r₀ < 1 ∧ 1 < r₀ / r₁ := by
  have hBC : 0 < B + C := add_pos hB hC
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  have hr₁ := optimalRadius_pos ha hB.le hC.le hBC hp.1 (half_pos hQ)
  have hlt := strictMonoOn_optimalRadius ha hB.le hC.le hBC hp.1 (half_pos hQ) hQ (half_lt_self hQ)
  exact ⟨div_pos hr₁ hr₀, (div_lt_one hr₀).mpr hlt, (one_lt_div hr₁).mpr hlt⟩

/-- Well-definedness of `localBranchingExponent`: the logarithmic denominator is strictly
positive and `r*(Q)^α*(Q) = 2 * r*(Q/2)^α*(Q)`. -/
theorem localBranchingExponent_wellDef {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    0 < Real.log (optimalRadius a B C p Q / optimalRadius a B C p (Q / 2)) ∧
      optimalRadius a B C p Q ^ localBranchingExponent a B C p Q =
        2 * optimalRadius a B C p (Q / 2) ^ localBranchingExponent a B C p Q := by
  have hBC : 0 < B + C := add_pos hB hC
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  have hr₁ := optimalRadius_pos ha hB.le hC.le hBC hp.1 (half_pos hQ)
  obtain ⟨_, _, hgt1⟩ := radius_ratio_bounds ha hB hC hp hQ
  have hlog := Real.log_pos hgt1
  refine ⟨hlog, ?_⟩
  set α := localBranchingExponent a B C p Q
  have hpow : (optimalRadius a B C p Q / optimalRadius a B C p (Q / 2)) ^ α = 2 := by
    rw [Real.rpow_def_of_pos (div_pos hr₀ hr₁)]
    have hmul : Real.log (optimalRadius a B C p Q / optimalRadius a B C p (Q / 2)) * α =
        Real.log 2 := mul_div_cancel₀ _ hlog.ne'
    rw [hmul, Real.exp_log (by norm_num)]
  rw [Real.div_rpow hr₀.le hr₁.le] at hpow
  exact (div_eq_iff (Real.rpow_pos_of_pos hr₁ α).ne').mp hpow

private lemma branchingRatioPoly_eq_of_ratio {B C p r₀ r₁ κ : ℝ}
    (hB : 0 < B) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hrel : 4 * maintenanceMarginal B C p r₁ = κ * maintenanceMarginal B C p r₀) :
    branchingRatioPoly p ((1 + p) * C * r₀ ^ (p - 1) / (2 * B)) (r₁ / r₀) =
      (κ - 1) * (1 + (1 + p) * C * r₀ ^ (p - 1) / (2 * B)) := by
  set ρ := r₁ / r₀
  set lam := (1 + p) * C * r₀ ^ (p - 1) / (2 * B)
  rw [maintenanceMarginal_def, maintenanceMarginal_def] at hrel
  have hden : 2 * B * r₀ ^ (6 : ℝ) ≠ 0 := by positivity
  have hr₀6_ne : r₀ ^ (6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr₀ 6).ne'
  have hr₀5p_ne : r₀ ^ (5 + p) ≠ 0 := (Real.rpow_pos_of_pos hr₀ (5 + p)).ne'
  have hrel_pow : r₀ ^ (5 + p) / r₀ ^ (6 : ℝ) = r₀ ^ (p - 1) := by
    rw [← Real.rpow_sub hr₀]; congr 1; ring
  have hterm1 : 4 * (2 * B * r₁ ^ (6 : ℝ)) / (2 * B * r₀ ^ (6 : ℝ)) = 4 * ρ ^ (6 : ℝ) := by
    rw [Real.div_rpow hr₁.le hr₀.le]; field_simp [hB.ne', hr₀6_ne]
  have hterm2 : 4 * ((1 + p) * C * r₁ ^ (5 + p)) / (2 * B * r₀ ^ (6 : ℝ)) =
      4 * lam * ρ ^ (5 + p) := by
    have hsplit : r₁ ^ (5 + p) / r₀ ^ (6 : ℝ) =
        r₀ ^ (p - 1) * (r₁ ^ (5 + p) / r₀ ^ (5 + p)) := by
      rw [← hrel_pow]; field_simp [hr₀6_ne, hr₀5p_ne]
    calc 4 * ((1 + p) * C * r₁ ^ (5 + p)) / (2 * B * r₀ ^ (6 : ℝ))
        = (4 * ((1 + p) * C) / (2 * B)) * (r₁ ^ (5 + p) / r₀ ^ (6 : ℝ)) := by ring
      _ = (4 * ((1 + p) * C) / (2 * B)) * (r₀ ^ (p - 1) * (r₁ ^ (5 + p) / r₀ ^ (5 + p))) := by
          rw [hsplit]
      _ = 4 * lam * ρ ^ (5 + p) := by
          dsimp [lam, ρ]; rw [Real.div_rpow hr₁.le hr₀.le]; ring
  have hterm3 : 2 * B * r₀ ^ (6 : ℝ) / (2 * B * r₀ ^ (6 : ℝ)) = 1 := div_self hden
  have hterm4 : (1 + p) * C * r₀ ^ (5 + p) / (2 * B * r₀ ^ (6 : ℝ)) = lam := by
    calc (1 + p) * C * r₀ ^ (5 + p) / (2 * B * r₀ ^ (6 : ℝ))
        = ((1 + p) * C / (2 * B)) * (r₀ ^ (5 + p) / r₀ ^ (6 : ℝ)) := by ring
      _ = lam := by rw [hrel_pow]; dsimp [lam]; ring
  have hdiv := congrArg (· / (2 * B * r₀ ^ (6 : ℝ))) hrel
  have hadd : (4 * (2 * B * r₁ ^ (6 : ℝ)) + 4 * ((1 + p) * C * r₁ ^ (5 + p))) /
      (2 * B * r₀ ^ (6 : ℝ)) =
      κ * ((2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)) /
        (2 * B * r₀ ^ (6 : ℝ))) := by
    calc (4 * (2 * B * r₁ ^ (6 : ℝ)) + 4 * ((1 + p) * C * r₁ ^ (5 + p))) /
          (2 * B * r₀ ^ (6 : ℝ))
        = 4 * (2 * B * r₁ ^ (6 : ℝ) + (1 + p) * C * r₁ ^ (5 + p)) /
            (2 * B * r₀ ^ (6 : ℝ)) := by ring
      _ = κ * (2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)) /
            (2 * B * r₀ ^ (6 : ℝ)) := hdiv
      _ = κ * ((2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)) /
            (2 * B * r₀ ^ (6 : ℝ))) := mul_div_assoc _ _ _
  rw [add_div, add_div, hterm1, hterm2, hterm3, hterm4] at hadd
  rw [branchingRatioPoly_def]; linarith

/-- The radius ratio `ρ = r*(Q/2) / r*(Q)` is a root of `branchingRatioPoly p λ` (`eq:hrho`). -/
theorem branchingRatioPoly_eq_zero {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    branchingRatioPoly p ((1 + p) * C * optimalRadius a B C p Q ^ (p - 1) / (2 * B))
      (optimalRadius a B C p (Q / 2) / optimalRadius a B C p Q) = 0 := by
  have hBC : 0 < B + C := add_pos hB hC
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  have hr₁ := optimalRadius_pos ha hB.le hC.le hBC hp.1 (half_pos hQ)
  have hc₀ := optimalRadius_char ha hB.le hC.le hBC hp.1 hQ
  have hc₁ := optimalRadius_char ha hB.le hC.le hBC hp.1 (half_pos hQ)
  have hrel : 4 * maintenanceMarginal B C p (optimalRadius a B C p (Q / 2)) =
      1 * maintenanceMarginal B C p (optimalRadius a B C p Q) := by rw [hc₁, hc₀]; ring
  have h := branchingRatioPoly_eq_of_ratio hB hr₀ hr₁ hrel
  linarith

private lemma branchingRatioPoly_murray_val (p lam : ℝ) :
    branchingRatioPoly p lam ((2 : ℝ) ^ (-(1 / 3 : ℝ))) =
      lam * (4 * (2 : ℝ) ^ (-(5 + p) / 3) - 1) := by
  rw [branchingRatioPoly_def]
  have h1 : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (6 : ℝ) = (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (5 + p) = (2 : ℝ) ^ (-(5 + p) / 3) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [h1, h2]; ring

private lemma branchingRatioPoly_wall_val {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (lam : ℝ) :
    branchingRatioPoly p lam ((2 : ℝ) ^ (-2 / (5 + p))) =
      4 * (2 : ℝ) ^ (-12 / (5 + p)) - 1 := by
  rw [branchingRatioPoly_def]
  have hp5 : (5 + p) ≠ 0 := by linarith [hp.1]
  have h1 : ((2 : ℝ) ^ (-2 / (5 + p))) ^ (5 + p) = (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hp5]; norm_num
  have h2 : ((2 : ℝ) ^ (-2 / (5 + p))) ^ (6 : ℝ) = (2 : ℝ) ^ (-12 / (5 + p)) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [h1, h2]; ring

private lemma branchingRatioPoly_murray_pos {p lam : ℝ} (hp : p < 1) (hlam : 0 < lam) :
    0 < branchingRatioPoly p lam ((2 : ℝ) ^ (-(1 / 3 : ℝ))) := by
  rw [branchingRatioPoly_murray_val]
  have h3 : (1 / 4 : ℝ) < (2 : ℝ) ^ (-(5 + p) / 3) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  nlinarith

private lemma branchingRatioPoly_wall_neg {p lam : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    branchingRatioPoly p lam ((2 : ℝ) ^ (-2 / (5 + p))) < 0 := by
  rw [branchingRatioPoly_wall_val hp]
  have h3 : (2 : ℝ) ^ (-12 / (5 + p)) < (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    rw [div_lt_iff₀ (by linarith [hp.1])]; linarith [hp.2]
  linarith

private lemma radius_ratio_strict_bounds {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    (2 : ℝ) ^ (-2 / (5 + p)) < optimalRadius a B C p (Q / 2) / optimalRadius a B C p Q ∧
      optimalRadius a B C p (Q / 2) / optimalRadius a B C p Q < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hBC : 0 < B + C := add_pos hB hC
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  obtain ⟨hrho_pos, _, _⟩ := radius_ratio_bounds ha hB hC hp hQ
  set ρ := optimalRadius a B C p (Q / 2) / optimalRadius a B C p Q
  set lam := wallDimlessRatio B C p (optimalRadius a B C p Q)
  have hlam : 0 < lam := wallDimlessRatio_pos hB hC hp hr₀
  have hroot : branchingRatioPoly p lam ρ = 0 := branchingRatioPoly_eq_zero ha hB hC hp hQ
  have hmono : StrictMonoOn (branchingRatioPoly p lam) (Ioi 0) :=
    strictMonoOn_branchingRatioPoly hp.1 hlam
  have hW_pos : 0 < (2 : ℝ) ^ (-2 / (5 + p)) := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hW_neg := branchingRatioPoly_wall_neg (lam := lam) hp
  have hM_pos' : 0 < branchingRatioPoly p lam ((2 : ℝ) ^ (-(1 / 3 : ℝ))) :=
    branchingRatioPoly_murray_pos hp.2 hlam
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hroot; linarith
    · have := hmono hrho_pos hW_pos hlt; linarith
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hroot; linarith
    · have := hmono hM_pos hrho_pos hlt; linarith

private lemma localBranchingExponent_bounds_of_ratio {p ρ : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hρ_pos : 0 < ρ)
    (hW : (2 : ℝ) ^ (-2 / (5 + p)) < ρ) (hM : ρ < (2 : ℝ) ^ (-(1 / 3 : ℝ))) :
    (5 + p) / 2 < Real.log 2 / Real.log ρ⁻¹ ∧ Real.log 2 / Real.log ρ⁻¹ < 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hW_pos : 0 < (2 : ℝ) ^ (-2 / (5 + p)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlogW := Real.log_lt_log hW_pos hW
  have hlogM := Real.log_lt_log hρ_pos hM
  rw [Real.log_rpow (by norm_num)] at hlogW hlogM
  rw [Real.log_inv]
  have hden_low : Real.log 2 / 3 < -Real.log ρ := by linarith
  have hden_high : -Real.log ρ < 2 * Real.log 2 / (5 + p) := by
    have : (-2 / (5 + p)) * Real.log 2 = -(2 * Real.log 2 / (5 + p)) := by ring
    linarith
  have hden_pos : 0 < -Real.log ρ := lt_trans (by positivity) hden_low
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have hmul := (lt_div_iff₀ (by linarith [hp.1] : (0 : ℝ) < 5 + p)).mp hden_high
    nlinarith
  · rw [div_lt_iff₀ hden_pos]; linarith

/-- **Theorem 4 (`thm:bounds`, `eq:bounds`)**: For `a, B, C > 0`, `p ∈ (0, 1)`, and `Q > 0`,
the local branching exponent satisfies `(5 + p) / 2 < α*(Q) < 3`. -/
theorem localBranchingExponent_bounds {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    (5 + p) / 2 < localBranchingExponent a B C p Q ∧ localBranchingExponent a B C p Q < 3 := by
  obtain ⟨hρ_pos, _, _⟩ := radius_ratio_bounds ha hB hC hp hQ
  obtain ⟨hW, hM⟩ := radius_ratio_strict_bounds ha hB hC hp hQ
  have hinv : (optimalRadius a B C p (Q / 2) / optimalRadius a B C p Q)⁻¹ =
      optimalRadius a B C p Q / optimalRadius a B C p (Q / 2) := inv_div _ _
  have hb := localBranchingExponent_bounds_of_ratio hp hρ_pos hW hM
  rw [hinv] at hb; exact hb

/-- **Prediction 1 (`sec:predictions`)**: For `a, B, C > 0` and `p ∈ (0, 1)`, `Q ↦ α*(Q)` is
strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_localBranchingExponent {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (localBranchingExponent a B C p) (Ioi 0) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hQ₁₂
  have hBC : 0 < B + C := add_pos hB hC
  have hr₀₁ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ₁
  have hr₀₂ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ₂
  have hr₀_lt := strictMonoOn_optimalRadius ha hB.le hC.le hBC hp.1 hQ₁ hQ₂ hQ₁₂
  set lam₁ := wallDimlessRatio B C p (optimalRadius a B C p Q₁)
  set lam₂ := wallDimlessRatio B C p (optimalRadius a B C p Q₂)
  have hlam₁ : 0 < lam₁ := wallDimlessRatio_pos hB hC hp hr₀₁
  have hlam₂ : 0 < lam₂ := wallDimlessRatio_pos hB hC hp hr₀₂
  have hlam_lt : lam₂ < lam₁ := strictAntiOn_wallDimlessRatio hB hC hp hr₀₁ hr₀₂ hr₀_lt
  set ρ₁ := optimalRadius a B C p (Q₁ / 2) / optimalRadius a B C p Q₁
  set ρ₂ := optimalRadius a B C p (Q₂ / 2) / optimalRadius a B C p Q₂
  obtain ⟨hρ₁_pos, _, _⟩ := radius_ratio_bounds ha hB hC hp hQ₁
  obtain ⟨hρ₂_pos, _, hinv₂_gt⟩ := radius_ratio_bounds ha hB hC hp hQ₂
  obtain ⟨_, hρ₁_ltM⟩ := radius_ratio_strict_bounds ha hB hC hp hQ₁
  have hroot₁ : branchingRatioPoly p lam₁ ρ₁ = 0 := branchingRatioPoly_eq_zero ha hB hC hp hQ₁
  have hroot₂ : branchingRatioPoly p lam₂ ρ₂ = 0 := branchingRatioPoly_eq_zero ha hB hC hp hQ₂
  have hρ₁_pow6 : ρ₁ ^ (6 : ℝ) < 1 / 4 := by
    calc ρ₁ ^ (6 : ℝ) < ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (6 : ℝ) :=
          Real.rpow_lt_rpow hρ₁_pos.le hρ₁_ltM (by norm_num)
      _ = 1 / 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hcoeff_pos : 0 < 4 * ρ₁ ^ (5 + p) - 1 := by
    have hdecomp : 4 * ρ₁ ^ (6 : ℝ) - 1 + lam₁ * (4 * ρ₁ ^ (5 + p) - 1) = 0 := by
      rw [branchingRatioPoly_def] at hroot₁; linarith
    exact pos_of_mul_pos_right (by linarith) hlam₁.le
  have hpoly_neg : branchingRatioPoly p lam₂ ρ₁ < branchingRatioPoly p lam₂ ρ₂ := by
    rw [hroot₂, branchingRatioPoly_def]
    have hrewrite : 4 * ρ₁ ^ (6 : ℝ) + 4 * lam₂ * ρ₁ ^ (5 + p) - 1 - lam₂ =
        (4 * ρ₁ ^ (6 : ℝ) - 1) + lam₂ * (4 * ρ₁ ^ (5 + p) - 1) := by ring
    have hrewrite₁ : (4 * ρ₁ ^ (6 : ℝ) - 1) + lam₁ * (4 * ρ₁ ^ (5 + p) - 1) = 0 := by
      rw [branchingRatioPoly_def] at hroot₁; linarith
    rw [hrewrite]; nlinarith
  have hρ_lt : ρ₁ < ρ₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq] at hpoly_neg; exact lt_irrefl _ hpoly_neg
    · have := strictMonoOn_branchingRatioPoly hp.1 hlam₂ hρ₂_pos hρ₁_pos hgt; linarith
  have hinv_lt : ρ₂⁻¹ < ρ₁⁻¹ := (inv_lt_inv₀ hρ₂_pos hρ₁_pos).mpr hρ_lt
  have hinv₁ : ρ₁⁻¹ = optimalRadius a B C p Q₁ / optimalRadius a B C p (Q₁ / 2) := inv_div _ _
  have hinv₂ : ρ₂⁻¹ = optimalRadius a B C p Q₂ / optimalRadius a B C p (Q₂ / 2) := inv_div _ _
  have hlog_pos : 0 < Real.log ρ₂⁻¹ := Real.log_pos (hinv₂ ▸ hinv₂_gt)
  have hlog_lt := Real.log_lt_log (inv_pos.mpr hρ₂_pos) hinv_lt
  dsimp [localBranchingExponent]
  rw [← hinv₁, ← hinv₂]
  exact div_lt_div_of_pos_left (Real.log_pos one_lt_two) hlog_pos hlog_lt

/-- **Prediction 2 (`sec:predictions`, wall-cost sensitivity)**: For fixed `a, B, Q > 0` and
`p ∈ (0, 1)`, increasing the wall metabolic coefficient `C > 0` strictly decreases the local
branching exponent `α*(Q)`. -/
theorem strictAntiOn_localBranchingExponent_wallCost {a B p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    StrictAntiOn (fun C : ℝ ↦ localBranchingExponent a B C p Q) (Ioi 0) := by
  intro C₁ hC₁ C₂ hC₂ hC₁₂
  have hBC₁ : 0 < B + C₁ := add_pos hB hC₁
  have hBC₂ : 0 < B + C₂ := add_pos hB hC₂
  set r₀₁ := optimalRadius a B C₁ p Q
  set r₀₂ := optimalRadius a B C₂ p Q
  have hr₀₁ := optimalRadius_pos ha hB.le hC₁.le hBC₁ hp.1 hQ
  have hr₀₂ := optimalRadius_pos ha hB.le hC₂.le hBC₂ hp.1 hQ
  have hc₀₁ := optimalRadius_char ha hB.le hC₁.le hBC₁ hp.1 hQ
  have hc₀₂ := optimalRadius_char ha hB.le hC₂.le hBC₂ hp.1 hQ
  have hr₀_lt : r₀₂ < r₀₁ := by
    have hmarg_lt : maintenanceMarginal B C₁ p r₀₂ < maintenanceMarginal B C₁ p r₀₁ := by
      rw [hc₀₁, ← hc₀₂, maintenanceMarginal_def, maintenanceMarginal_def]
      have hp1 : 0 < 1 + p := by linarith [hp.1]
      have hrp : 0 < r₀₂ ^ (5 + p) := Real.rpow_pos_of_pos hr₀₂ _
      have hprod : (1 + p) * C₁ * r₀₂ ^ (5 + p) < (1 + p) * C₂ * r₀₂ ^ (5 + p) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hC₁₂ hp1) hrp
      linarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq] at hmarg_lt; exact lt_irrefl _ hmarg_lt
    · have := strictMonoOn_maintenanceMarginal hB.le hC₁.le hBC₁ hp.1 hr₀₁ hr₀₂ hgt; linarith
  set lam₁ := wallDimlessRatio B C₁ p r₀₁
  set lam₂ := wallDimlessRatio B C₂ p r₀₂
  have hlam₁ : 0 < lam₁ := wallDimlessRatio_pos hB hC₁ hp hr₀₁
  have hlam₂ : 0 < lam₂ := wallDimlessRatio_pos hB hC₂ hp hr₀₂
  have hlam_lt : lam₁ < lam₂ := by
    dsimp [lam₁, lam₂, wallDimlessRatio]
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have hrpow_lt : r₀₁ ^ (p - 1) < r₀₂ ^ (p - 1) :=
      rpow_lt_rpow_of_neg hr₀₂ hr₀_lt (by linarith [hp.2] : p - 1 < 0)
    have hrpow₁_pos : 0 < r₀₁ ^ (p - 1) := Real.rpow_pos_of_pos hr₀₁ _
    exact div_lt_div_of_pos_right (mul_lt_mul'' (mul_lt_mul_of_pos_left hC₁₂ hp1) hrpow_lt
      (mul_nonneg hp1.le hC₁.le) hrpow₁_pos.le) (by positivity)
  set ρ₁ := optimalRadius a B C₁ p (Q / 2) / r₀₁
  set ρ₂ := optimalRadius a B C₂ p (Q / 2) / r₀₂
  obtain ⟨hρ₁_pos, _, hinv₁_gt⟩ := radius_ratio_bounds ha hB hC₁ hp hQ
  obtain ⟨hρ₂_pos, _, _⟩ := radius_ratio_bounds ha hB hC₂ hp hQ
  obtain ⟨_, hρ₂_ltM⟩ := radius_ratio_strict_bounds ha hB hC₂ hp hQ
  have hroot₁ : branchingRatioPoly p lam₁ ρ₁ = 0 := branchingRatioPoly_eq_zero ha hB hC₁ hp hQ
  have hroot₂ : branchingRatioPoly p lam₂ ρ₂ = 0 := branchingRatioPoly_eq_zero ha hB hC₂ hp hQ
  have hρ₂_pow6 : ρ₂ ^ (6 : ℝ) < 1 / 4 := by
    calc ρ₂ ^ (6 : ℝ) < ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (6 : ℝ) :=
          Real.rpow_lt_rpow hρ₂_pos.le hρ₂_ltM (by norm_num)
      _ = 1 / 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hcoeff_pos : 0 < 4 * ρ₂ ^ (5 + p) - 1 := by
    have hdecomp : 4 * ρ₂ ^ (6 : ℝ) - 1 + lam₂ * (4 * ρ₂ ^ (5 + p) - 1) = 0 := by
      rw [branchingRatioPoly_def] at hroot₂; linarith
    exact pos_of_mul_pos_right (by linarith) hlam₂.le
  have hpoly_lt : branchingRatioPoly p lam₁ ρ₂ < branchingRatioPoly p lam₁ ρ₁ := by
    rw [hroot₁, branchingRatioPoly_def]
    have hrewrite : 4 * ρ₂ ^ (6 : ℝ) + 4 * lam₁ * ρ₂ ^ (5 + p) - 1 - lam₁ =
        (4 * ρ₂ ^ (6 : ℝ) - 1) + lam₁ * (4 * ρ₂ ^ (5 + p) - 1) := by ring
    have hrewrite₂ : (4 * ρ₂ ^ (6 : ℝ) - 1) + lam₂ * (4 * ρ₂ ^ (5 + p) - 1) = 0 := by
      rw [branchingRatioPoly_def] at hroot₂; linarith
    rw [hrewrite]; nlinarith
  have hρ_lt : ρ₂ < ρ₁ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq] at hpoly_lt; exact lt_irrefl _ hpoly_lt
    · have := strictMonoOn_branchingRatioPoly hp.1 hlam₁ hρ₁_pos hρ₂_pos hgt; linarith
  have hinv_lt : ρ₁⁻¹ < ρ₂⁻¹ := (inv_lt_inv₀ hρ₁_pos hρ₂_pos).mpr hρ_lt
  have hinv₁ : ρ₁⁻¹ = optimalRadius a B C₁ p Q / optimalRadius a B C₁ p (Q / 2) := inv_div _ _
  have hinv₂ : ρ₂⁻¹ = optimalRadius a B C₂ p Q / optimalRadius a B C₂ p (Q / 2) := inv_div _ _
  have hlog_pos : 0 < Real.log ρ₁⁻¹ := Real.log_pos (hinv₁ ▸ hinv₁_gt)
  have hlog_lt := Real.log_lt_log (inv_pos.mpr hρ₁_pos) hinv_lt
  dsimp [localBranchingExponent]
  rw [← hinv₁, ← hinv₂]
  exact div_lt_div_of_pos_left (Real.log_pos one_lt_two) hlog_pos hlog_lt

/-- Asymmetric bifurcation branching equation
`r*(Q)^α = r*(f Q)^α + r*((1 - f) Q)^α` (`cor:asym`). -/
@[expose] def asymBranchingEquation (a B C p Q f α : ℝ) : Prop :=
  optimalRadius a B C p Q ^ α =
    optimalRadius a B C p (f * Q) ^ α + optimalRadius a B C p ((1 - f) * Q) ^ α

theorem asymBranchingEquation_def (a B C p Q f α : ℝ) :
    asymBranchingEquation a B C p Q f α ↔
      optimalRadius a B C p Q ^ α =
        optimalRadius a B C p (f * Q) ^ α + optimalRadius a B C p ((1 - f) * Q) ^ α := Iff.rfl

private lemma asym_upper_bound_part {a B C p Q f : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) (hf : f ∈ Ioo (0 : ℝ) 1) :
    (optimalRadius a B C p (f * Q) / optimalRadius a B C p Q) ^ (3 : ℝ) < f := by
  have hBC : 0 < B + C := add_pos hB hC
  set r₀ := optimalRadius a B C p Q
  set rf := optimalRadius a B C p (f * Q)
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  have hrf := optimalRadius_pos ha hB.le hC.le hBC hp.1 (mul_pos hf.1 hQ)
  set rTest := f ^ (1 / 3 : ℝ) * r₀
  have hrTest : 0 < rTest := mul_pos (Real.rpow_pos_of_pos hf.1 _) hr₀
  have hmarg_r₀ := optimalRadius_char ha hB.le hC.le hBC hp.1 hQ
  have hmarg_rf := optimalRadius_char ha hB.le hC.le hBC hp.1 (mul_pos hf.1 hQ)
  have hpow6 : rTest ^ (6 : ℝ) = f ^ (2 : ℝ) * r₀ ^ (6 : ℝ) := by
    dsimp [rTest]
    rw [Real.mul_rpow (Real.rpow_nonneg hf.1.le _) hr₀.le, ← Real.rpow_mul hf.1.le]
    congr 2; norm_num
  have hpow5p : rTest ^ (5 + p) = f ^ ((5 + p) / 3) * r₀ ^ (5 + p) := by
    dsimp [rTest]; rw [Real.mul_rpow (Real.rpow_nonneg hf.1.le _) hr₀.le, ← Real.rpow_mul hf.1.le]
    congr 2; ring
  have hfp_gt : f ^ (2 : ℝ) < f ^ ((5 + p) / 3) :=
    Real.rpow_lt_rpow_of_exponent_gt hf.1 hf.2 (by linarith [hp.2])
  have hC_pos : 0 < (1 + p) * C * r₀ ^ (5 + p) := by
    have : 0 < 1 + p := by linarith [hp.1]
    have : 0 < r₀ ^ (5 + p) := Real.rpow_pos_of_pos hr₀ _; positivity
  have hmarg_gt : maintenanceMarginal B C p rf < maintenanceMarginal B C p rTest := by
    rw [hmarg_rf, maintenanceMarginal_def, hpow6, hpow5p]
    have h4a : 4 * a * (f * Q) ^ 2 = f ^ (2 : ℝ) * (4 * a * Q ^ 2) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [h4a, ← hmarg_r₀, maintenanceMarginal_def]; nlinarith
  have hrf_lt : rf < rTest := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq] at hmarg_gt; exact lt_irrefl _ hmarg_gt
    · have := strictMonoOn_maintenanceMarginal hB.le hC.le hBC hp.1 hrTest hrf hgt; linarith
  calc (rf / r₀) ^ (3 : ℝ) < (f ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
        Real.rpow_lt_rpow (div_nonneg hrf.le hr₀.le) ((div_lt_iff₀ hr₀).mpr hrf_lt) (by norm_num)
    _ = f := by rw [← Real.rpow_mul hf.1.le]; norm_num

private lemma asym_lower_bound_part {a B C p Q f : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) (hf : f ∈ Ioo (0 : ℝ) 1) :
    f < (optimalRadius a B C p (f * Q) / optimalRadius a B C p Q) ^ ((5 + p) / 2) := by
  have hBC : 0 < B + C := add_pos hB hC
  have hp5 : (5 + p) ≠ 0 := by linarith [hp.1]
  set r₀ := optimalRadius a B C p Q
  set rf := optimalRadius a B C p (f * Q)
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  have hrf := optimalRadius_pos ha hB.le hC.le hBC hp.1 (mul_pos hf.1 hQ)
  set rTest := f ^ (2 / (5 + p)) * r₀
  have hrTest : 0 < rTest := mul_pos (Real.rpow_pos_of_pos hf.1 _) hr₀
  have hmarg_r₀ := optimalRadius_char ha hB.le hC.le hBC hp.1 hQ
  have hmarg_rf := optimalRadius_char ha hB.le hC.le hBC hp.1 (mul_pos hf.1 hQ)
  have hpow6 : rTest ^ (6 : ℝ) = f ^ (12 / (5 + p)) * r₀ ^ (6 : ℝ) := by
    dsimp [rTest]; rw [Real.mul_rpow (Real.rpow_nonneg hf.1.le _) hr₀.le, ← Real.rpow_mul hf.1.le]
    congr 2; ring
  have hpow5p : rTest ^ (5 + p) = f ^ (2 : ℝ) * r₀ ^ (5 + p) := by
    dsimp [rTest]; rw [Real.mul_rpow (Real.rpow_nonneg hf.1.le _) hr₀.le, ← Real.rpow_mul hf.1.le,
      div_mul_cancel₀ _ hp5]
  have hf6_lt : f ^ (12 / (5 + p)) < f ^ (2 : ℝ) := by
    refine Real.rpow_lt_rpow_of_exponent_gt hf.1 hf.2 ?_
    rw [lt_div_iff₀ (by linarith [hp.1])]; linarith [hp.2]
  have hB_pos : 0 < 2 * B * r₀ ^ (6 : ℝ) := by positivity
  have hmarg_lt : maintenanceMarginal B C p rTest < maintenanceMarginal B C p rf := by
    rw [hmarg_rf, maintenanceMarginal_def, hpow6, hpow5p]
    have h4a : 4 * a * (f * Q) ^ 2 = f ^ (2 : ℝ) * (4 * a * Q ^ 2) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [h4a, ← hmarg_r₀, maintenanceMarginal_def]; nlinarith
  have hrTest_lt : rTest < rf := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq] at hmarg_lt; exact lt_irrefl _ hmarg_lt
    · have := strictMonoOn_maintenanceMarginal hB.le hC.le hBC hp.1 hrf hrTest hgt; linarith
  calc f = (f ^ (2 / (5 + p))) ^ ((5 + p) / 2) := by
        rw [← Real.rpow_mul hf.1.le, show 2 / (5 + p) * ((5 + p) / 2) = 1 by field_simp [hp5],
          Real.rpow_one]
    _ < (rf / r₀) ^ ((5 + p) / 2) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hf.1.le _) ((lt_div_iff₀ hr₀).mpr hrTest_lt)
          (by linarith [hp.1])

/-- **Corollary 5 (`cor:asym`)**: For any asymmetric flow split `f ∈ (0, 1)`, there exists a
unique `α > 0` satisfying `r*(Q)^α = r*(f Q)^α + r*((1 - f) Q)^α`, and every real solution obeys
`(5 + p) / 2 < α < 3`. -/
theorem existsUnique_asymBranchingExponent {a B C p Q f : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) (hf : f ∈ Ioo (0 : ℝ) 1) :
    (∃! α : ℝ, 0 < α ∧ asymBranchingEquation a B C p Q f α) ∧
      ∀ α : ℝ, asymBranchingEquation a B C p Q f α → (5 + p) / 2 < α ∧ α < 3 := by
  have hBC : 0 < B + C := add_pos hB hC
  have hf' : 1 - f ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hf.2], by linarith [hf.1]⟩
  set r₀ := optimalRadius a B C p Q
  set r₁ := optimalRadius a B C p (f * Q)
  set r₂ := optimalRadius a B C p ((1 - f) * Q)
  have hr₀ := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
  have hr₁ := optimalRadius_pos ha hB.le hC.le hBC hp.1 (mul_pos hf.1 hQ)
  have hr₂ := optimalRadius_pos ha hB.le hC.le hBC hp.1 (mul_pos hf'.1 hQ)
  set x := r₁ / r₀
  set y := r₂ / r₀
  have hx_pos : 0 < x := div_pos hr₁ hr₀
  have hy_pos : 0 < y := div_pos hr₂ hr₀
  have hx_lt1 : x < 1 := (div_lt_one hr₀).mpr
    (strictMonoOn_optimalRadius ha hB.le hC.le hBC hp.1 (mul_pos hf.1 hQ) hQ
      (mul_lt_of_lt_one_left hQ hf.2))
  have hy_lt1 : y < 1 := (div_lt_one hr₀).mpr
    (strictMonoOn_optimalRadius ha hB.le hC.le hBC hp.1 (mul_pos hf'.1 hQ) hQ
      (mul_lt_of_lt_one_left hQ hf'.2))
  set G : ℝ → ℝ := fun α ↦ x ^ α + y ^ α
  have hG_anti : StrictAnti G := fun _ _ hα ↦
    add_lt_add (Real.rpow_lt_rpow_of_exponent_gt hx_pos hx_lt1 hα)
      (Real.rpow_lt_rpow_of_exponent_gt hy_pos hy_lt1 hα)
  have hG_iff : ∀ α : ℝ, asymBranchingEquation a B C p Q f α ↔ G α = 1 := by
    intro α; rw [asymBranchingEquation_def]; dsimp [G, x, y]
    rw [Real.div_rpow hr₁.le hr₀.le, Real.div_rpow hr₂.le hr₀.le, ← add_div,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos hr₀ α).ne', eq_comm]
  have hG3_lt : G 3 < 1 := by
    have h1 := asym_upper_bound_part ha hB hC hp hQ hf
    have h2 := asym_upper_bound_part ha hB hC hp hQ hf'
    dsimp [G, x, y]; linarith
  have hG_beta_gt : 1 < G ((5 + p) / 2) := by
    have h1 := asym_lower_bound_part ha hB hC hp hQ hf
    have h2 := asym_lower_bound_part ha hB hC hp hQ hf'
    dsimp [G, x, y]; linarith
  have hG_cont : ContinuousOn G (Icc ((5 + p) / 2) 3) :=
    ((Real.continuous_const_rpow hx_pos.ne').add
      (Real.continuous_const_rpow hy_pos.ne')).continuousOn
  obtain ⟨α, hα_mem, hGα⟩ :=
    intermediate_value_Icc' (by linarith [hp.2]) hG_cont ⟨hG3_lt.le, hG_beta_gt.le⟩
  have hα_low : (5 + p) / 2 < α := by
    rcases eq_or_lt_of_le hα_mem.1 with heq | hlt
    · rw [← heq] at hGα; linarith
    · exact hlt
  have hα_high : α < 3 := by
    rcases eq_or_lt_of_le hα_mem.2 with heq | hlt
    · rw [heq] at hGα; linarith
    · exact hlt
  have huniq : ∀ α' : ℝ, asymBranchingEquation a B C p Q f α' → α' = α := fun α' hEq' ↦
    hG_anti.injective (((hG_iff α').mp hEq').trans hGα.symm)
  exact ⟨⟨α, ⟨by linarith [hp.1], (hG_iff α).mpr hGα⟩, fun α' ⟨_, hEq'⟩ ↦ huniq α' hEq'⟩,
    fun α' hEq' ↦ huniq α' hEq' ▸ ⟨hα_low, hα_high⟩⟩

/-- **Corollary 9 (`cor:asymp`, high-flow limit)**: `α*(Q) → 3` as `Q → +∞`. -/
theorem tendsto_localBranchingExponent_atTop {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (localBranchingExponent a B C p) atTop (nhds 3) := by
  have hBC : 0 < B + C := add_pos hB hC
  let r₀ : ℝ → ℝ := fun Q ↦ optimalRadius a B C p Q
  let ρ : ℝ → ℝ := fun Q ↦ optimalRadius a B C p (Q / 2) / r₀ Q
  let lam : ℝ → ℝ := fun Q ↦ wallDimlessRatio B C p (r₀ Q)
  have hlam_zero : Tendsto lam atTop (nhds 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ (p - 1)) atTop (nhds 0) := by
      convert tendsto_rpow_neg_atTop (by linarith [hp.2] : 0 < -(p - 1)) using 2; ring_nf
    have hmul := ((hpow.comp (tendsto_optimalRadius_atTop ha hB.le hC.le hBC hp.1)).const_mul
      ((1 + p) * C)).div_const (2 * B)
    simpa [lam, wallDimlessRatio] using hmul
  have hdiff_zero : Tendsto (fun Q ↦ 4 * (ρ Q) ^ (6 : ℝ) - 1) atTop (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Metric.tendsto_nhds.mp hlam_zero (ε / 4) (by positivity)] with Q hQ hlamQ
    have hroot := branchingRatioPoly_eq_zero ha hB hC hp hQ
    rw [branchingRatioPoly_def] at hroot
    obtain ⟨hρ_pos, hρ_lt1, _⟩ := radius_ratio_bounds ha hB hC hp hQ
    have hlam_pos := wallDimlessRatio_pos hB hC hp (optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ)
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos] at hlamQ
    rw [Real.dist_eq, sub_zero]
    have heq : 4 * (ρ Q) ^ (6 : ℝ) - 1 = lam Q * (1 - 4 * (ρ Q) ^ (5 + p)) := by
      dsimp [ρ, lam, wallDimlessRatio, r₀] at hroot ⊢; linarith
    have hρ5p_pos : 0 < (ρ Q) ^ (5 + p) := Real.rpow_pos_of_pos hρ_pos _
    have hρ5p_lt1 := Real.rpow_lt_one hρ_pos.le hρ_lt1 (by linarith [hp.1] : 0 < 5 + p)
    have hbnd : |1 - 4 * (ρ Q) ^ (5 + p)| ≤ 4 := by
      dsimp [ρ, r₀] at hρ5p_pos hρ5p_lt1; rw [abs_le]; constructor <;> linarith
    rw [heq, abs_mul, abs_of_pos hlam_pos]
    calc lam Q * |1 - 4 * (ρ Q) ^ (5 + p)| ≤ lam Q * 4 :=
          mul_le_mul_of_nonneg_left hbnd hlam_pos.le
      _ < (ε / 4) * 4 := by linarith
      _ = ε := by ring
  have hρ6_lim : Tendsto (fun Q ↦ (ρ Q) ^ (6 : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
    convert (hdiff_zero.add_const (1 : ℝ)).div_const (4 : ℝ) using 2 <;> norm_num
  have hρ_lim : Tendsto ρ atTop (nhds ((2 : ℝ) ^ (-(1 / 3 : ℝ)))) := by
    have hcont :=
      (Real.continuousAt_rpow_const (1 / 4 : ℝ) (1 / 6 : ℝ) (Or.inl (by norm_num))).tendsto
    have hlim_val : (1 / 4 : ℝ) ^ (1 / 6 : ℝ) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hlim_val] at hcont
    refine (hcont.comp hρ6_lim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
    obtain ⟨hρ_pos, _, _⟩ := radius_ratio_bounds ha hB hC hp hQ
    dsimp [Function.comp, ρ, r₀]; rw [← Real.rpow_mul hρ_pos.le]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase_pos : 0 < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog_lim : Tendsto (fun Q ↦ -Real.log (ρ Q)) atTop (nhds (Real.log 2 / 3)) := by
    have hneg : Tendsto (fun Q ↦ -Real.log (ρ Q)) atTop
        (nhds (-Real.log ((2 : ℝ) ^ (-(1 / 3 : ℝ))))) :=
      ((Real.continuousAt_log hbase_pos.ne').tendsto.comp hρ_lim).neg
    convert hneg using 2; rw [Real.log_rpow (by norm_num)]; ring
  have hmain := (tendsto_const_nhds (x := Real.log 2)).div hlog_lim
    (by positivity : Real.log 2 / 3 ≠ 0)
  rw [show Real.log 2 / (Real.log 2 / 3) = 3 by field_simp [hlog2.ne']] at hmain
  have hfn : (fun Q ↦ Real.log 2 / -Real.log (ρ Q)) = localBranchingExponent a B C p :=
    funext fun Q ↦ by dsimp [localBranchingExponent, ρ, r₀]; rw [← Real.log_inv, inv_div]
  exact hfn ▸ hmain

/-- **Corollary 9 (`cor:asymp`, low-flow limit)**: `α*(Q) → (5 + p) / 2` as `Q → 0⁺`. -/
theorem tendsto_localBranchingExponent_nhdsGT_zero {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (localBranchingExponent a B C p) (nhdsWithin 0 (Ioi 0)) (nhds ((5 + p) / 2)) := by
  have hBC : 0 < B + C := add_pos hB hC
  let r₀ : ℝ → ℝ := fun Q ↦ optimalRadius a B C p Q
  let ρ : ℝ → ℝ := fun Q ↦ optimalRadius a B C p (Q / 2) / r₀ Q
  let lam : ℝ → ℝ := fun Q ↦ wallDimlessRatio B C p (r₀ Q)
  have hlam_top : Tendsto lam (nhdsWithin 0 (Ioi 0)) atTop := by
    have hpow_zero : Tendsto (fun r : ℝ ↦ r ^ (1 - p))
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun r hr ↦ Real.rpow_pos_of_pos hr _⟩
      have hcont := (Real.continuousAt_rpow_const 0 (1 - p)
        (Or.inr (by linarith [hp.2]))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow (by linarith [hp.2])] at hcont; exact hcont
    have hinv_top := Filter.Tendsto.inv_tendsto_nhdsGT_zero hpow_zero
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have hconst_pos : 0 < (1 + p) * C / (2 * B) := by positivity
    refine ((hinv_top.comp
      (tendsto_optimalRadius_nhdsGT_zero ha hB.le hC.le hBC hp.1)).const_mul_atTop
        hconst_pos).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with Q hQ
    have hr_pos := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
    dsimp [lam, wallDimlessRatio, Function.comp]
    rw [← Real.rpow_neg hr_pos.le, show -(1 - p) = p - 1 by ring]; ring
  have hinv_lam := tendsto_inv_atTop_zero.comp hlam_top
  have hdiff_zero : Tendsto (fun Q ↦ 4 * (ρ Q) ^ (5 + p) - 1) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_mem_nhdsWithin,
      Metric.tendsto_nhds.mp hinv_lam (ε / 4) (by positivity)] with Q hQ hlamQ
    have hroot := branchingRatioPoly_eq_zero ha hB hC hp hQ
    rw [branchingRatioPoly_def] at hroot
    obtain ⟨hρ_pos, hρ_lt1, _⟩ := radius_ratio_bounds ha hB hC hp hQ
    have hlam_pos := wallDimlessRatio_pos hB hC hp (optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ)
    simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hlamQ
    have hlamQ' : (lam Q)⁻¹ < ε / 4 := (abs_of_pos (inv_pos.mpr hlam_pos)) ▸ hlamQ
    rw [Real.dist_eq, sub_zero]
    have heq : 4 * (ρ Q) ^ (5 + p) - 1 = (lam Q)⁻¹ * (1 - 4 * (ρ Q) ^ (6 : ℝ)) := by
      have hmul : lam Q * (4 * (ρ Q) ^ (5 + p) - 1) = 1 - 4 * (ρ Q) ^ (6 : ℝ) := by
        dsimp [ρ, lam, wallDimlessRatio, r₀] at hroot ⊢; linarith
      rw [← hmul, inv_mul_cancel_left₀ hlam_pos.ne']
    have hρ6_pos : 0 < (ρ Q) ^ (6 : ℝ) := Real.rpow_pos_of_pos hρ_pos _
    have hρ6_lt1 := Real.rpow_lt_one hρ_pos.le hρ_lt1 (by norm_num : (0 : ℝ) < 6)
    have hbnd : |1 - 4 * (ρ Q) ^ (6 : ℝ)| ≤ 4 := by
      dsimp [ρ, r₀] at hρ6_pos hρ6_lt1; rw [abs_le]; constructor <;> linarith
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    calc (lam Q)⁻¹ * |1 - 4 * (ρ Q) ^ (6 : ℝ)| ≤ (lam Q)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hlam_pos.le)
      _ < (ε / 4) * 4 := by linarith
      _ = ε := by ring
  have hρ5p_lim :
      Tendsto (fun Q ↦ (ρ Q) ^ (5 + p)) (nhdsWithin 0 (Ioi 0)) (nhds (1 / 4 : ℝ)) := by
    convert (hdiff_zero.add_const (1 : ℝ)).div_const (4 : ℝ) using 2 <;> norm_num
  have hp5 : (5 + p) ≠ 0 := by linarith [hp.1]
  have hρ_lim : Tendsto ρ (nhdsWithin 0 (Ioi 0)) (nhds ((2 : ℝ) ^ (-2 / (5 + p)))) := by
    have hcont :=
      (Real.continuousAt_rpow_const (1 / 4 : ℝ) (1 / (5 + p)) (Or.inl (by norm_num))).tendsto
    have hlim_val : (1 / 4 : ℝ) ^ (1 / (5 + p)) = (2 : ℝ) ^ (-2 / (5 + p)) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hlim_val] at hcont
    refine (hcont.comp hρ5p_lim).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with Q hQ
    obtain ⟨hρ_pos, _, _⟩ := radius_ratio_bounds ha hB hC hp hQ
    dsimp [Function.comp, ρ, r₀]
    rw [← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hp5, Real.rpow_one]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase_pos : 0 < (2 : ℝ) ^ (-2 / (5 + p)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog_lim : Tendsto (fun Q ↦ -Real.log (ρ Q)) (nhdsWithin 0 (Ioi 0))
      (nhds (2 * Real.log 2 / (5 + p))) := by
    have hneg : Tendsto (fun Q ↦ -Real.log (ρ Q)) (nhdsWithin 0 (Ioi 0))
        (nhds (-Real.log ((2 : ℝ) ^ (-2 / (5 + p))))) :=
      ((Real.continuousAt_log hbase_pos.ne').tendsto.comp hρ_lim).neg
    convert hneg using 2; rw [Real.log_rpow (by norm_num)]; ring
  have hmain := (tendsto_const_nhds (x := Real.log 2)).div hlog_lim
    (by positivity : 2 * Real.log 2 / (5 + p) ≠ 0)
  rw [show Real.log 2 / (2 * Real.log 2 / (5 + p)) = (5 + p) / 2 by
    field_simp [hlog2.ne', hp5]] at hmain
  have hfn : (fun Q ↦ Real.log 2 / -Real.log (ρ Q)) = localBranchingExponent a B C p :=
    funext fun Q ↦ by dsimp [localBranchingExponent, ρ, r₀]; rw [← Real.log_inv, inv_div]
  exact hfn ▸ hmain

/-- **Subsection 3.1, Perturbation 1**: Generation-dependent wall-scaling variations
`p(g) = p̄ + δp` around `p̄ = 0.77` with `|δp| < 0.23` preserve `p(g) ∈ (0, 1)` and hence the
strict non-universality bounds. -/
theorem generation_wall_exponent_stability {a B C pBar δp Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C)
    (hpBar : pBar = 0.77) (hδp : |δp| < 0.23) (hQ : 0 < Q) :
    (pBar + δp ∈ Ioo (0 : ℝ) 1) ∧
      (5 + (pBar + δp)) / 2 < localBranchingExponent a B C (pBar + δp) Q ∧
      localBranchingExponent a B C (pBar + δp) Q < 3 := by
  have habs := abs_lt.mp hδp
  have hp : pBar + δp ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact ⟨hp, localBranchingExponent_bounds ha hB hC hp hQ⟩

/-- **Subsection 3.1, Perturbation 2**: Active smooth-muscle vascular tone renormalizes
`B ↦ B + B_active > 0` while preserving `(5 + p) / 2 < α*(Q) < 3`. -/
theorem active_tone_stability {a B B_active C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hB_act : 0 < B_active) (hC : 0 < C)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    (5 + p) / 2 < localBranchingExponent a (B + B_active) C p Q ∧
      localBranchingExponent a (B + B_active) C p Q < 3 :=
  localBranchingExponent_bounds ha (add_pos hB hB_act) hC hp hQ

/-- Womersley viscous-dissipation derivative modifier `F̃(r) = 4 F(r) - r F'(r)` (Section 2). -/
@[expose] noncomputable def womersleyModifierTilde (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * F r - r * deriv F r

theorem womersleyModifierTilde_def (F : ℝ → ℝ) (r : ℝ) :
    womersleyModifierTilde F r = 4 * F r - r * deriv F r := rfl

/-- First radial derivative of the Womersley-modified cost
`Φ_Wo(r) = a Q² F(r) r⁻⁴ + B r² + C r^(1+p)` for smooth `F` on `(0, ∞)` (Section 2). -/
theorem hasDerivAt_womersleyCostPhi {a B C p Q r : ℝ} {F : ℝ → ℝ}
    (hFsmooth : ContDiffOn ℝ ⊤ F (Ioi 0)) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ a * Q ^ 2 * F x * x ^ (-4 : ℝ) + B * x ^ (2 : ℝ) + C * x ^ (1 + p))
      (-a * Q ^ 2 * womersleyModifierTilde F r * r ^ (-5 : ℝ) + 2 * B * r + (1 + p) * C * r ^ p)
      r := by
  have hFdiff : HasDerivAt F (deriv F r) r :=
    ((hFsmooth.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  have hrpow4 : HasDerivAt (fun x : ℝ ↦ x ^ (-4 : ℝ)) (-4 * r ^ (-5 : ℝ)) r := by
    convert Real.hasDerivAt_rpow_const (p := (-4 : ℝ)) (Or.inl hr.ne') using 1; norm_num
  have hrel : r * r ^ (-5 : ℝ) = r ^ (-4 : ℝ) := by
    calc r * r ^ (-5 : ℝ) = r ^ (1 : ℝ) * r ^ (-5 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (-4 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
  have h1 : HasDerivAt (fun x : ℝ ↦ a * Q ^ 2 * F x * x ^ (-4 : ℝ))
      (-a * Q ^ 2 * womersleyModifierTilde F r * r ^ (-5 : ℝ)) r := by
    convert (hFdiff.mul hrpow4).const_mul (a * Q ^ 2) using 1
    · ext x; simp only [Pi.mul_apply]; ring
    · rw [womersleyModifierTilde_def, ← hrel]; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ B * x ^ (2 : ℝ)) (2 * B * r) r := by
    convert (Real.hasDerivAt_rpow_const (p := (2 : ℝ)) (Or.inl hr.ne')).const_mul B using 1
    norm_num; ring
  have h3 : HasDerivAt (fun x : ℝ ↦ C * x ^ (1 + p)) ((1 + p) * C * r ^ p) r := by
    convert (Real.hasDerivAt_rpow_const (p := 1 + p) (Or.inl hr.ne')).const_mul C using 1
    rw [show 1 + p - 1 = p by ring]; ring
  exact (h1.add h2).add h3

private lemma strictMonoOn_womersleyMaintenance {B C p : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hp : 0 < p) :
    StrictMonoOn (fun r : ℝ ↦ 2 * B * r + (1 + p) * C * r ^ p) (Ioi 0) := by
  intro r₁ hr₁ _ _ hlt
  have h1 : 2 * B * r₁ < 2 * B * _ := mul_lt_mul_of_pos_left hlt (by positivity)
  have h2 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁.le hlt hp)
    (by positivity : 0 < (1 + p) * C)
  linarith

private lemma womersley_eq_marginal {a B C p Q r : ℝ} {F : ℝ → ℝ} (hr : 0 < r)
    (heq : a * Q ^ 2 * womersleyModifierTilde F r * r ^ (-5 : ℝ) =
      2 * B * r + (1 + p) * C * r ^ p) :
    maintenanceMarginal B C p r = a * Q ^ 2 * womersleyModifierTilde F r := by
  have hm := congrArg (· * r ^ (5 : ℝ)) heq
  have hneg5 : r ^ (-5 : ℝ) = (r ^ (5 : ℝ))⁻¹ := Real.rpow_neg hr.le 5
  have hr5_ne : r ^ (5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr 5).ne'
  have h6 : r * r ^ (5 : ℝ) = r ^ (6 : ℝ) := by
    calc r * r ^ (5 : ℝ) = r ^ (1 : ℝ) * r ^ (5 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (6 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
  have h5p : r ^ p * r ^ (5 : ℝ) = r ^ (5 + p) := by rw [← Real.rpow_add hr]; ring_nf
  rw [maintenanceMarginal_def]; rw [hneg5, add_mul] at hm
  have hcancel : a * Q ^ 2 * womersleyModifierTilde F r * (r ^ (5 : ℝ))⁻¹ * r ^ (5 : ℝ) =
      a * Q ^ 2 * womersleyModifierTilde F r := by
    rw [mul_assoc, inv_mul_cancel₀ hr5_ne, mul_one]
  have hBterm : 2 * B * r * r ^ (5 : ℝ) = 2 * B * r ^ (6 : ℝ) := by rw [mul_assoc, h6]
  have hCterm : (1 + p) * C * r ^ p * r ^ (5 : ℝ) = (1 + p) * C * r ^ (5 + p) := by
    rw [mul_assoc, h5p]
  rw [hcancel, hBterm, hCterm] at hm; exact hm.symm

/-- Under Womersley pulsatile viscous modification with logarithmic derivative
`r F'(r) / F(r) < 4` (so `F̃(r) > 0`) and `r ↦ F̃(r) r⁻⁵` strictly antitone on `(0, ∞)`,
the optimal radius `r_Wo(Q)` is strictly increasing on `(0, ∞)`. -/
theorem womersley_strictMonoOn {a B C p : ℝ} {F rWo : ℝ → ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hF_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < F r)
    (hlogDeriv : ∀ r ∈ Ioi (0 : ℝ), r * deriv F r / F r < 4)
    (hFtilde_anti : StrictAntiOn (fun r ↦ womersleyModifierTilde F r * r ^ (-5 : ℝ)) (Ioi 0))
    (hrWo : ∀ Q > 0, 0 < rWo Q ∧
      a * Q ^ 2 * womersleyModifierTilde F (rWo Q) * (rWo Q) ^ (-5 : ℝ) =
        2 * B * rWo Q + (1 + p) * C * (rWo Q) ^ p) :
    StrictMonoOn rWo (Ioi 0) := by
  have hFtilde_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < womersleyModifierTilde F r := fun r hr ↦ by
    have hlt := (div_lt_iff₀ (hF_pos r hr)).mp (hlogDeriv r hr)
    rw [womersleyModifierTilde_def]; linarith
  intro Q₁ hQ₁ Q₂ hQ₂ hQ₁₂
  obtain ⟨hr₁, hc₁⟩ := hrWo Q₁ hQ₁
  obtain ⟨hr₂, hc₂⟩ := hrWo Q₂ hQ₂
  have hQsq : a * Q₁ ^ 2 < a * Q₂ ^ 2 := by
    have : Q₁ ^ 2 < Q₂ ^ 2 := by nlinarith [hQ₁.out, hQ₂.out]
    exact mul_lt_mul_of_pos_left this ha
  have hft₁ : 0 < womersleyModifierTilde F (rWo Q₁) * (rWo Q₁) ^ (-5 : ℝ) :=
    mul_pos (hFtilde_pos _ hr₁) (Real.rpow_pos_of_pos hr₁ _)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have hlhs := mul_lt_mul_of_pos_right hQsq hft₁
    rw [← mul_assoc, ← mul_assoc, hc₁] at hlhs; rw [← heq, hc₂] at hlhs
    exact lt_irrefl _ hlhs
  · have hanti := hFtilde_anti hr₂ hr₁ hgt
    have hmono := strictMonoOn_womersleyMaintenance hB hC hp.1 hr₂ hr₁ hgt
    have hlhs := lt_trans (mul_lt_mul_of_pos_right hQsq hft₁)
      (mul_lt_mul_of_pos_left hanti (mul_pos ha (sq_pos_of_pos hQ₂)))
    rw [← mul_assoc, ← mul_assoc, hc₁, hc₂] at hlhs; linarith

private lemma womersley_isMinOn_of_stationarity {a B C p Q r₀ : ℝ} {F : ℝ → ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : 0 < p) (hQ : 0 < Q) (hr₀ : 0 < r₀)
    (hFsmooth : ContDiffOn ℝ ⊤ F (Ioi 0))
    (hFtilde_anti : StrictAntiOn (fun r ↦ womersleyModifierTilde F r * r ^ (-5 : ℝ)) (Ioi 0))
    (hstat : a * Q ^ 2 * womersleyModifierTilde F r₀ * r₀ ^ (-5 : ℝ) =
      2 * B * r₀ + (1 + p) * C * r₀ ^ p) :
    IsMinOn
      (fun x : ℝ ↦ a * Q ^ 2 * F x * x ^ (-4 : ℝ) + B * x ^ (2 : ℝ) + C * x ^ (1 + p))
      (Ioi 0) r₀ := by
  set Φ : ℝ → ℝ :=
    fun x ↦ a * Q ^ 2 * F x * x ^ (-4 : ℝ) + B * x ^ (2 : ℝ) + C * x ^ (1 + p)
  set Φ' : ℝ → ℝ :=
    fun x ↦ -a * Q ^ 2 * womersleyModifierTilde F x * x ^ (-5 : ℝ) +
      2 * B * x + (1 + p) * C * x ^ p
  have hQsq : 0 < a * Q ^ 2 := mul_pos ha (sq_pos_of_pos hQ)
  have hΦ'0 : Φ' r₀ = 0 := by dsimp [Φ']; linarith
  have hmono_deriv : StrictMonoOn Φ' (Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hanti := hFtilde_anti hx₁ hx₂ hlt
    have h1 : -a * Q ^ 2 * womersleyModifierTilde F x₁ * x₁ ^ (-5 : ℝ) <
        -a * Q ^ 2 * womersleyModifierTilde F x₂ * x₂ ^ (-5 : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hanti hQsq
      linarith
    have h2 := strictMonoOn_womersleyMaintenance hB hC hp hx₁ hx₂ hlt
    dsimp [Φ']
    linarith
  have hanti_left : AntitoneOn Φ (Ioc 0 r₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 r₀) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_womersleyCostPhi hFsmooth hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_womersleyCostPhi hFsmooth hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_womersleyCostPhi hFsmooth hx.1).deriv, ← hΦ'0]
      exact (hmono_deriv hx.1 hr₀ hx.2).le
  have hmono_right : MonotoneOn Φ (Ici r₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici r₀) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_womersleyCostPhi hFsmooth
        (lt_of_lt_of_le hr₀ hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_womersleyCostPhi hFsmooth
        (lt_trans hr₀ hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_womersleyCostPhi hFsmooth (lt_trans hr₀ hx)).deriv, ← hΦ'0]
      exact (hmono_deriv hr₀ (lt_trans hr₀ hx) hx).le
  intro x hx
  rcases le_or_gt x r₀ with hle | hgt
  · exact hanti_left ⟨hx, hle⟩ ⟨hr₀, le_rfl⟩ hle
  · exact hmono_right le_rfl hgt.le hgt.le

/-- **Section 2 (Womersley pulsatility, sharp repair)**: When `F` is smooth on `(0, ∞)` with
`F(r) > 0`, logarithmic derivative `r F'(r) / F(r) < 4`, `r ↦ F̃(r) r⁻⁵` strictly antitone,
and the scale ratio `κ = F̃(r_Wo(Q/2)) / F̃(r_Wo(Q))` satisfies the sharp bounds
`(4 · 2^(-12/(5+p)) + λ) / (1 + λ) < κ < (1 + 4 λ · 2^(-(5+p)/3)) / (1 + λ)`
(with `λ = (1 + p) C r_Wo(Q)^(p - 1) / (2 B)`), `r_Wo` is strictly increasing on `(0, ∞)`,
stationary and globally minimizing on `(0, ∞)` at every `Q > 0`, and satisfies
`(5 + p) / 2 < log 2 / log (r_Wo(Q) / r_Wo(Q/2)) < 3`. -/
theorem womersley_perturbed_bounds {a B C p : ℝ} {F rWo : ℝ → ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hFsmooth : ContDiffOn ℝ ⊤ F (Ioi 0))
    (hF_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < F r)
    (hlogDeriv : ∀ r ∈ Ioi (0 : ℝ), r * deriv F r / F r < 4)
    (hFtilde_anti : StrictAntiOn (fun r ↦ womersleyModifierTilde F r * r ^ (-5 : ℝ)) (Ioi 0))
    (hrWo : ∀ Q > 0, 0 < rWo Q ∧
      a * Q ^ 2 * womersleyModifierTilde F (rWo Q) * (rWo Q) ^ (-5 : ℝ) =
        2 * B * rWo Q + (1 + p) * C * (rWo Q) ^ p)
    (hκ : ∀ Q > 0,
      let lam := (1 + p) * C * (rWo Q) ^ (p - 1) / (2 * B)
      let κ := womersleyModifierTilde F (rWo (Q / 2)) / womersleyModifierTilde F (rWo Q)
      (4 * (2 : ℝ) ^ (-12 / (5 + p)) + lam) / (1 + lam) < κ ∧
        κ < (1 + 4 * lam * (2 : ℝ) ^ (-(5 + p) / 3)) / (1 + lam)) :
    StrictMonoOn rWo (Ioi 0) ∧
      ∀ Q > 0,
        HasDerivAt
          (fun x : ℝ ↦ a * Q ^ 2 * F x * x ^ (-4 : ℝ) + B * x ^ (2 : ℝ) + C * x ^ (1 + p))
          0 (rWo Q) ∧
        IsMinOn
          (fun x : ℝ ↦ a * Q ^ 2 * F x * x ^ (-4 : ℝ) + B * x ^ (2 : ℝ) + C * x ^ (1 + p))
          (Ioi 0) (rWo Q) ∧
        (5 + p) / 2 < Real.log 2 / Real.log (rWo Q / rWo (Q / 2)) ∧
        Real.log 2 / Real.log (rWo Q / rWo (Q / 2)) < 3 := by
  have hmono_rWo := womersley_strictMonoOn ha hB hC hp hF_pos hlogDeriv hFtilde_anti hrWo
  have hFtilde_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < womersleyModifierTilde F r := fun r hr ↦ by
    have hlt := (div_lt_iff₀ (hF_pos r hr)).mp (hlogDeriv r hr)
    rw [womersleyModifierTilde_def]; linarith
  refine ⟨hmono_rWo, fun Q hQ ↦ ?_⟩
  obtain ⟨hr₀, hc₀⟩ := hrWo Q hQ
  obtain ⟨hr₁, hc₁⟩ := hrWo (Q / 2) (half_pos hQ)
  have hStat₀ : HasDerivAt
      (fun x : ℝ ↦ a * Q ^ 2 * F x * x ^ (-4 : ℝ) + B * x ^ (2 : ℝ) + C * x ^ (1 + p))
      0 (rWo Q) := by convert hasDerivAt_womersleyCostPhi hFsmooth hr₀ using 1; linarith
  have hMin₀ := womersley_isMinOn_of_stationarity ha hB hC hp.1 hQ hr₀ hFsmooth hFtilde_anti hc₀
  refine ⟨hStat₀, hMin₀, ?_⟩
  have hFt₀ : 0 < womersleyModifierTilde F (rWo Q) := hFtilde_pos _ hr₀
  set r₀ := rWo Q
  set r₁ := rWo (Q / 2)
  set ρ := r₁ / r₀
  set lam := (1 + p) * C * r₀ ^ (p - 1) / (2 * B)
  set κ := womersleyModifierTilde F r₁ / womersleyModifierTilde F r₀
  have hρ_pos : 0 < ρ := div_pos hr₁ hr₀
  have hlam_pos : 0 < lam := by
    have hp1 : 0 < 1 + p := by linarith [hp.1]
    have hrp : 0 < r₀ ^ (p - 1) := Real.rpow_pos_of_pos hr₀ _
    positivity
  have hrel : 4 * maintenanceMarginal B C p r₁ = κ * maintenanceMarginal B C p r₀ := by
    rw [womersley_eq_marginal hr₁ hc₁, womersley_eq_marginal hr₀ hc₀]
    dsimp [κ]; field_simp [hFt₀.ne']; ring
  have hpoly_eq := branchingRatioPoly_eq_of_ratio hB hr₀ hr₁ hrel
  obtain ⟨hκ_low, hκ_high⟩ := hκ Q hQ
  have h1lam : 0 < 1 + lam := by linarith
  have hW_lt : branchingRatioPoly p lam ((2 : ℝ) ^ (-2 / (5 + p))) <
      branchingRatioPoly p lam ρ := by
    have hm := (div_lt_iff₀ h1lam).mp hκ_low
    rw [branchingRatioPoly_wall_val hp]; dsimp [ρ, lam] at hpoly_eq ⊢; linarith
  have hM_gt : branchingRatioPoly p lam ρ <
      branchingRatioPoly p lam ((2 : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hm := (lt_div_iff₀ h1lam).mp hκ_high
    rw [branchingRatioPoly_murray_val]; dsimp [ρ, lam] at hpoly_eq ⊢; linarith
  have hmono := strictMonoOn_branchingRatioPoly hp.1 hlam_pos
  have hW_pos : 0 < (2 : ℝ) ^ (-2 / (5 + p)) := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hW_rho : (2 : ℝ) ^ (-2 / (5 + p)) < ρ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hW_lt; exact lt_irrefl _ hW_lt
    · have := hmono hρ_pos hW_pos hlt; linarith
  have hM_rho : ρ < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hM_gt; exact lt_irrefl _ hM_gt
    · have := hmono hM_pos hρ_pos hlt; linarith
  have hb := localBranchingExponent_bounds_of_ratio hp hρ_pos hW_rho hM_rho
  have hinv : ρ⁻¹ = rWo Q / rWo (Q / 2) := inv_div _ _
  rw [hinv] at hb; exact hb

/-- Non-vacuity witness for `womersley_perturbed_bounds`: the steady Poiseuille modifier
`F(r) = 1` with `r_Wo = optimalRadius a B C p` satisfies every hypothesis of
`womersley_perturbed_bounds` for all `a, B, C > 0` and `p ∈ (0, 1)`. -/
theorem womersley_perturbed_bounds_nonvacuous {a B C p : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) :
    let F : ℝ → ℝ := fun _ ↦ 1
    let rWo : ℝ → ℝ := optimalRadius a B C p
    ContDiffOn ℝ ⊤ F (Ioi 0) ∧
      (∀ r ∈ Ioi (0 : ℝ), 0 < F r) ∧
      (∀ r ∈ Ioi (0 : ℝ), r * deriv F r / F r < 4) ∧
      StrictAntiOn (fun r ↦ womersleyModifierTilde F r * r ^ (-5 : ℝ)) (Ioi 0) ∧
      (∀ Q > 0, 0 < rWo Q ∧
        a * Q ^ 2 * womersleyModifierTilde F (rWo Q) * (rWo Q) ^ (-5 : ℝ) =
          2 * B * rWo Q + (1 + p) * C * (rWo Q) ^ p) ∧
      (∀ Q > 0,
        let lam := (1 + p) * C * (rWo Q) ^ (p - 1) / (2 * B)
        let κ := womersleyModifierTilde F (rWo (Q / 2)) / womersleyModifierTilde F (rWo Q)
        (4 * (2 : ℝ) ^ (-12 / (5 + p)) + lam) / (1 + lam) < κ ∧
          κ < (1 + 4 * lam * (2 : ℝ) ^ (-(5 + p) / 3)) / (1 + lam)) := by
  intro F rWo
  have hBC : 0 < B + C := by linarith
  have hFt : ∀ r : ℝ, womersleyModifierTilde F r = 4 := fun r ↦ by
    rw [womersleyModifierTilde_def]
    simp [F]
  refine ⟨contDiffOn_const, fun _ _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro r _
    simp [F]
  · intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only
    rw [hFt r₁, hFt r₂]
    exact mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hr₁ hlt (by norm_num)) (by norm_num)
  · intro Q hQ
    have hr := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
    refine ⟨hr, ?_⟩
    have hc := optimalRadius_char ha hB.le hC.le hBC hp.1 hQ
    rw [maintenanceMarginal_def] at hc
    rw [hFt]
    dsimp [rWo] at hr ⊢
    have hm := congrArg (· * (optimalRadius a B C p Q) ^ (-5 : ℝ)) hc
    have h6 : (optimalRadius a B C p Q) ^ (6 : ℝ) * (optimalRadius a B C p Q) ^ (-5 : ℝ) =
        optimalRadius a B C p Q := by
      rw [← Real.rpow_add hr]; norm_num
    have h5p : (optimalRadius a B C p Q) ^ (5 + p) * (optimalRadius a B C p Q) ^ (-5 : ℝ) =
        (optimalRadius a B C p Q) ^ p := by
      rw [← Real.rpow_add hr]; ring_nf
    rw [add_mul] at hm
    have hBterm : 2 * B * (optimalRadius a B C p Q) ^ (6 : ℝ) *
        (optimalRadius a B C p Q) ^ (-5 : ℝ) = 2 * B * optimalRadius a B C p Q := by
      rw [mul_assoc, h6]
    have hCterm : (1 + p) * C * (optimalRadius a B C p Q) ^ (5 + p) *
        (optimalRadius a B C p Q) ^ (-5 : ℝ) = (1 + p) * C * (optimalRadius a B C p Q) ^ p := by
      rw [mul_assoc, h5p]
    rw [hBterm, hCterm] at hm
    linarith
  · intro Q hQ lam κ
    have hr := optimalRadius_pos ha hB.le hC.le hBC hp.1 hQ
    have hlam_pos : 0 < lam := by
      dsimp [lam]
      have hp1 : 0 < 1 + p := by linarith [hp.1]
      have hrp : 0 < (rWo Q) ^ (p - 1) := Real.rpow_pos_of_pos hr _
      positivity
    have h1lam : 0 < 1 + lam := by linarith
    have hκ_eq : κ = 1 := by
      dsimp [κ]
      rw [hFt, hFt]
      norm_num
    have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    have hlow_exp : -12 / (5 + p) < -2 := by
      rw [div_lt_iff₀ (by linarith [hp.1])]
      linarith [hp.2]
    have hlow_pow : (2 : ℝ) ^ (-12 / (5 + p)) < 1 / 4 := by
      rw [← h2m2]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlow_exp
    have hhigh_exp : -2 < -(5 + p) / 3 := by linarith [hp.2]
    have hhigh_pow : 1 / 4 < (2 : ℝ) ^ (-(5 + p) / 3) := by
      rw [← h2m2]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hhigh_exp
    rw [hκ_eq, div_lt_one h1lam, one_lt_div h1lam]
    refine ⟨by linarith, ?_⟩
    nlinarith

/-- **Counterexample to unconditioned Womersley bound invariance (`sec:setup`, lines 233–245)**:
For `F(r) = r³` on `(0, ∞)`, `F` is smooth and positive with `F̃(r) = r³ > 0`
(`r F'(r)/F(r) = 3 < 4`) and `r ↦ F̃(r) r⁻⁵ = r⁻²` strictly antitone, yet at `a = 1`, `B = 1/2`,
`C = 2/3`, `p = 1/2`, `Q = 2√2`, the unique global-minimizer map `r_Wo` violates
`(5 + p)/2 < α_Wo(Q)` (`α_Wo(Q) < 2 < 11/4`). -/
theorem womersley_bounds_counterexample :
    ∃ (a B C p Q : ℝ) (F rWo : ℝ → ℝ),
      0 < a ∧ 0 < B ∧ 0 < C ∧ p ∈ Ioo (0 : ℝ) 1 ∧ 0 < Q ∧
      ContDiffOn ℝ ⊤ F (Ioi 0) ∧
      (∀ r ∈ Ioi (0 : ℝ), 0 < F r) ∧
      (∀ r ∈ Ioi (0 : ℝ), r * deriv F r / F r < 4) ∧
      StrictAntiOn (fun r ↦ womersleyModifierTilde F r * r ^ (-5 : ℝ)) (Ioi 0) ∧
      (∀ Q' > 0, 0 < rWo Q' ∧
        a * Q' ^ 2 * womersleyModifierTilde F (rWo Q') * (rWo Q') ^ (-5 : ℝ) =
          2 * B * rWo Q' + (1 + p) * C * (rWo Q') ^ p) ∧
      (∀ Q' > 0, IsMinOn
        (fun x : ℝ ↦ a * Q' ^ 2 * F x * x ^ (-4 : ℝ) + B * x ^ (2 : ℝ) + C * x ^ (1 + p))
        (Ioi 0) (rWo Q')) ∧
      Real.log 2 / Real.log (rWo Q / rWo (Q / 2)) < (5 + p) / 2 := by
  let F : ℝ → ℝ := fun r ↦ r ^ (3 : ℕ)
  have hF_deriv : ∀ r : ℝ, deriv F r = 3 * r ^ (2 : ℕ) := fun r ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ x * (x * x)) (1 * (r * r) + r * (1 * r + r * 1)) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_id r).mul (hasDerivAt_id r))
    have hfn : (fun x : ℝ ↦ x * (x * x)) = F := funext fun x ↦ by dsimp [F]; ring
    rw [hfn] at hd; rw [hd.deriv]; ring
  have hFt_eq : ∀ r : ℝ, womersleyModifierTilde F r = r ^ (3 : ℕ) := fun r ↦ by
    rw [womersleyModifierTilde_def, hF_deriv]; dsimp [F]; ring
  have hFt_rpow : ∀ r > 0, womersleyModifierTilde F r * r ^ (-5 : ℝ) = r ^ (-2 : ℝ) := fun r hr ↦ by
    rw [hFt_eq, ← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num
  let lhsFn : ℝ → ℝ → ℝ := fun Q' r ↦ Q' ^ 2 * r ^ (-2 : ℝ)
  let rhsFn : ℝ → ℝ := fun r ↦ r + r ^ (1 / 2 : ℝ)
  have hrhs_mono : StrictMonoOn rhsFn (Ioi 0) := fun r₁ hr₁ _ _ hlt ↦ by
    dsimp [rhsFn]; linarith [Real.rpow_lt_rpow hr₁.le hlt (by norm_num : (0 : ℝ) < 1 / 2)]
  have hexists_sol : ∀ Q' > 0, ∃! r ∈ Ioi (0 : ℝ), lhsFn Q' r = rhsFn r := by
    intro Q' hQ'
    have hQ'pos : 0 < Q' := hQ'
    set rLo := min 1 (Q' ^ 2 / 2)
    set rHi := max 1 (Q' ^ 2 + 1)
    have hrLo_pos : 0 < rLo := lt_min zero_lt_one (by positivity)
    have hrLo_le1 : rLo ≤ 1 := min_le_left _ _
    have hrHi_ge1 : 1 ≤ rHi := le_max_left _ _
    have hrHi_pos : 0 < rHi := lt_of_lt_of_le zero_lt_one hrHi_ge1
    have hLo_ineq : rhsFn rLo ≤ lhsFn Q' rLo := by
      dsimp [rhsFn, lhsFn]
      have hhalf : rLo ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hrLo_pos.le hrLo_le1 (by norm_num)
      have hneg2 : rLo⁻¹ ≤ rLo ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrLo_pos.le,
          Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have hmul := mul_le_mul_of_nonneg_left hneg2 (sq_nonneg Q')
      have h2 : 2 ≤ Q' ^ 2 * rLo⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hrLo_pos]; linarith [min_le_right (1 : ℝ) (Q' ^ 2 / 2)]
      linarith
    have hHi_ineq : lhsFn Q' rHi ≤ rhsFn rHi := by
      dsimp [rhsFn, lhsFn]
      have hneg2 : rHi ^ (-2 : ℝ) ≤ rHi⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrHi_pos.le,
          Real.rpow_natCast]
        exact inv_anti₀ hrHi_pos (by nlinarith)
      have h1 := mul_le_mul_of_nonneg_left hneg2 (sq_nonneg Q')
      have h2 : Q' ^ 2 * rHi⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hrHi_pos]; linarith [le_max_right (1 : ℝ) (Q' ^ 2 + 1)]
      have h3 : 0 ≤ rHi ^ (1 / 2 : ℝ) := Real.rpow_nonneg hrHi_pos.le _
      linarith
    have hcont : ContinuousOn (fun r ↦ lhsFn Q' r - rhsFn r) (Icc rLo rHi) := fun r hr ↦ by
      have hrp : 0 < r := lt_of_lt_of_le hrLo_pos hr.1
      exact ((ContinuousAt.mul continuousAt_const
        (Real.continuousAt_rpow_const r (-2) (Or.inl hrp.ne'))).sub
        (continuousAt_id.add
          (Real.continuousAt_rpow_const r (1 / 2) (Or.inl hrp.ne')))).continuousWithinAt
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc' (le_trans hrLo_le1 hrHi_ge1) hcont
      ⟨sub_nonpos.mpr hHi_ineq, sub_nonneg.mpr hLo_ineq⟩
    refine ⟨r₀, ⟨lt_of_lt_of_le hrLo_pos hr₀_mem.1, sub_eq_zero.mp hr₀_eq⟩, ?_⟩
    intro r ⟨hr_pos, hr_eq⟩
    by_contra hne
    rcases lt_trichotomy r r₀ with hlt | rfl | hgt
    · have hl := rpow_lt_rpow_of_neg hr_pos hlt (by norm_num : (-2 : ℝ) < 0)
      have hrhs := hrhs_mono hr_pos (lt_of_lt_of_le hrLo_pos hr₀_mem.1) hlt
      dsimp [lhsFn] at hr_eq; have h0 := sub_eq_zero.mp hr₀_eq; dsimp [lhsFn] at h0
      nlinarith [sq_pos_of_pos hQ'pos]
    · exact hne rfl
    · have hl := rpow_lt_rpow_of_neg (lt_of_lt_of_le hrLo_pos hr₀_mem.1) hgt
          (by norm_num : (-2 : ℝ) < 0)
      have hrhs := hrhs_mono (lt_of_lt_of_le hrLo_pos hr₀_mem.1) hr_pos hgt
      dsimp [lhsFn] at hr_eq; have h0 := sub_eq_zero.mp hr₀_eq; dsimp [lhsFn] at h0
      nlinarith [sq_pos_of_pos hQ'pos]
  let rWo : ℝ → ℝ := fun Q' ↦ if h : 0 < Q' then Classical.choose (hexists_sol Q' h) else 0
  have hrWo_spec : ∀ Q' > 0, 0 < rWo Q' ∧ lhsFn Q' (rWo Q') = rhsFn (rWo Q') := fun Q' hQ' ↦ by
    simp only [rWo, hQ', ↓reduceDIte]; exact (Classical.choose_spec (hexists_sol Q' hQ')).1
  have hrWo_uniq : ∀ Q' > 0, ∀ r > 0, lhsFn Q' r = rhsFn r → rWo Q' = r :=
    fun Q' hQ' r hr heq ↦ by
      simp only [rWo, hQ', ↓reduceDIte]
      exact ((Classical.choose_spec (hexists_sol Q' hQ')).2 r ⟨hr, heq⟩).symm
  have hFsmooth : ContDiffOn ℝ ⊤ F (Ioi 0) := (contDiff_id.pow 3).contDiffOn
  have hFtilde_anti : StrictAntiOn (fun r ↦ womersleyModifierTilde F r * r ^ (-5 : ℝ)) (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only; rw [hFt_rpow r₁ hr₁, hFt_rpow r₂ hr₂]
    exact rpow_lt_rpow_of_neg hr₁ hlt (by norm_num)
  have hrWo_stat : ∀ Q' > 0, 0 < rWo Q' ∧
      1 * Q' ^ 2 * womersleyModifierTilde F (rWo Q') * (rWo Q') ^ (-5 : ℝ) =
        2 * (1 / 2) * rWo Q' + (1 + 1 / 2) * (2 / 3) * (rWo Q') ^ (1 / 2 : ℝ) := by
    intro Q' hQ'
    obtain ⟨hr, heq⟩ := hrWo_spec Q' hQ'
    refine ⟨hr, ?_⟩
    have h1 : 1 * Q' ^ 2 * womersleyModifierTilde F (rWo Q') * (rWo Q') ^ (-5 : ℝ) =
        lhsFn Q' (rWo Q') := by rw [mul_assoc (1 * Q' ^ 2), hFt_rpow (rWo Q') hr, one_mul]
    rw [h1, heq]; dsimp [rhsFn]; ring
  refine ⟨1, 1 / 2, 2 / 3, 1 / 2, 2 * Real.sqrt 2, F, rWo,
    zero_lt_one, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by positivity,
    hFsmooth, ?_, ?_, hFtilde_anti, hrWo_stat, ?_, ?_⟩
  · intro r (hr : 0 < r); dsimp [F]; positivity
  · intro r (hr : 0 < r); rw [hF_deriv]; dsimp [F]
    have hfr : 0 < r ^ (3 : ℕ) := by positivity
    rw [div_lt_iff₀ hfr]; linarith
  · intro Q' hQ'
    obtain ⟨hr, heq⟩ := hrWo_stat Q' hQ'
    exact womersley_isMinOn_of_stationarity zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hQ' hr hFsmooth hFtilde_anti heq
  · have hr1 : rWo (2 * Real.sqrt 2 / 2) = 1 := by
      rw [show 2 * Real.sqrt 2 / 2 = Real.sqrt 2 by ring]
      refine hrWo_uniq (Real.sqrt 2) (by positivity) 1 zero_lt_one ?_
      dsimp [lhsFn, rhsFn]
      rw [Real.sq_sqrt (by norm_num), Real.one_rpow, Real.one_rpow]
      norm_num
    have hr0_gt : Real.sqrt 2 < rWo (2 * Real.sqrt 2) := by
      obtain ⟨hr0, heq0⟩ := hrWo_spec (2 * Real.sqrt 2) (by positivity)
      by_contra hle; push Not at hle
      have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
      have hneg2 : (Real.sqrt 2) ^ (-2 : ℝ) ≤ (rWo (2 * Real.sqrt 2)) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hr0 hle (by norm_num)
      have hlhs_ge : 4 ≤ lhsFn (2 * Real.sqrt 2) (rWo (2 * Real.sqrt 2)) := by
        dsimp [lhsFn]
        have hqsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
          calc (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
            _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 8 := by norm_num
        have hsqrt_neg2 : (Real.sqrt 2) ^ (-2 : ℝ) = 1 / 2 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hsqrt_pos.le,
            Real.rpow_natCast, Real.sq_sqrt (by norm_num)]; norm_num
        rw [hqsq]; linarith
      have hrhs_lt : rhsFn (rWo (2 * Real.sqrt 2)) < 4 := by
        dsimp [rhsFn]
        have hsqrt_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hpow_lt : (rWo (2 * Real.sqrt 2)) ^ (1 / 2 : ℝ) < 2 := by
          calc (rWo (2 * Real.sqrt 2)) ^ (1 / 2 : ℝ) ≤ (Real.sqrt 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hr0.le hle (by norm_num)
            _ < 2 ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow hsqrt_pos.le hsqrt_lt2 (by norm_num)
            _ < 2 := by
                conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
                exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
        linarith
      linarith
    rw [hr1, div_one]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hr0_gt' : (2 : ℝ) ^ (1 / 2 : ℝ) < rWo (2 * Real.sqrt 2) := by
      convert hr0_gt using 1; exact (Real.sqrt_eq_rpow 2).symm
    have h1 := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ (1 / 2 : ℝ)) hr0_gt'
    rw [Real.log_rpow (by norm_num)] at h1
    have hdiv_lt : Real.log 2 / Real.log (rWo (2 * Real.sqrt 2)) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith

end Papers.arxiv_2603_13687
