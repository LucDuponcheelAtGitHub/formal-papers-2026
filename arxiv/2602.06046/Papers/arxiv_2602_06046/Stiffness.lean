module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadeus Brandes, "The Preservation
   Tradeoff: A Thermodynamic Bound in the Diminishing-Returns Regime", arXiv:2602.06046 (v2),
   https://arxiv.org/abs/2602.06046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Effective Throughput, Preservation Stiffness, and the Stiffness-Odds Identity

This module formalizes the foundational response-function formalism of Section 2 and the
phase-diagram diagnostics of Section 5.1 of Amadeus Brandes's *"The Preservation Tradeoff:
A Thermodynamic Bound in the Diminishing-Returns Regime"* (`arXiv:2602.06046v2`):

1. **Effective throughput**: for a system with total resource capacity normalized to unity,
   partitioned into payload share $1 - \kappa$ and maintenance share $\kappa$, effective
   throughput is $T_{\mathrm{eff}}(\kappa) = (1 - \kappa) R(\kappa)$, where $R(\kappa)$ is the
   reliability function.
2. **Preservation stiffness and logarithmic elasticity**: preservation stiffness is defined by
   $\mathcal{S}_\kappa = R(\kappa) / (\kappa R'(\kappa))$ and equals the reciprocal logarithmic
   elasticity $(\mathrm{d}\ln R / \mathrm{d}\ln\kappa)^{-1}$ under the log-coordinate
   parametrization $\kappa = e^t$.
3. **First-order optimality and the Stiffness-Odds Identity**: at any interior critical point or
   local/global maximizer $\kappa^* \in (0, 1)$ of $T_{\mathrm{eff}}$ with $R(\kappa^*) \neq 0$,
   $\mathcal{S}_\kappa(\kappa^*) = (1 - \kappa^*) / \kappa^*$.
4. **Resource odds and diagnostic phase regimes**: comparing $\mathcal{S}_\kappa$ against the
   strictly antitone resource odds $(1 - \kappa) / \kappa$ partitions operating points into the
   stiff, equilibrium, and soft modes, characterized by the sign of $T'_{\mathrm{eff}}(\kappa)$
   when $\kappa > 0$ and $R'(\kappa) > 0$, together with phase-diagram benchmark inequalities and
   explicit smooth reliability witnesses.

## Main declarations

* `Papers.arxiv_2602_06046.effectiveThroughput`,
  `Papers.arxiv_2602_06046.effectiveThroughput_def`,
  `Papers.arxiv_2602_06046.effectiveThroughput_zero`,
  `Papers.arxiv_2602_06046.effectiveThroughput_one`,
  `Papers.arxiv_2602_06046.effectiveThroughput_pos_of_mem_Ioo`,
  `Papers.arxiv_2602_06046.effectiveThroughput_nonneg_of_mem_Icc`.
* `Papers.arxiv_2602_06046.preservationStiffness`,
  `Papers.arxiv_2602_06046.preservationStiffness_def`,
  `Papers.arxiv_2602_06046.preservationStiffness_eq_of_hasDerivAt`,
  `Papers.arxiv_2602_06046.preservationStiffness_pos_of_hasDerivAt`,
  `Papers.arxiv_2602_06046.one_lt_preservationStiffness_iff_of_hasDerivAt`,
  `Papers.arxiv_2602_06046.hasDerivAt_log_comp_exp`,
  `Papers.arxiv_2602_06046.preservationStiffness_eq_inv_deriv_log_comp_exp`.
* `Papers.arxiv_2602_06046.hasDerivAt_effectiveThroughput`,
  `Papers.arxiv_2602_06046.deriv_effectiveThroughput_eq`,
  `Papers.arxiv_2602_06046.stiffness_odds_of_deriv_eq_zero`,
  `Papers.arxiv_2602_06046.stiffness_odds_identity_of_isLocalMax`,
  `Papers.arxiv_2602_06046.stiffness_odds_identity_of_isMaxOn_Icc`.
* `Papers.arxiv_2602_06046.resourceOdds`,
  `Papers.arxiv_2602_06046.resourceOdds_def`,
  `Papers.arxiv_2602_06046.resourceOdds_one`,
  `Papers.arxiv_2602_06046.resourceOdds_half`,
  `Papers.arxiv_2602_06046.resourceOdds_pos_of_mem_Ioo`,
  `Papers.arxiv_2602_06046.resourceOdds_strictAntiOn`,
  `Papers.arxiv_2602_06046.one_lt_resourceOdds_iff`,
  `Papers.arxiv_2602_06046.le_resourceOdds_iff`,
  `Papers.arxiv_2602_06046.IsEquilibriumMode`,
  `Papers.arxiv_2602_06046.isEquilibriumMode_iff`,
  `Papers.arxiv_2602_06046.IsStiffMode`,
  `Papers.arxiv_2602_06046.isStiffMode_iff`,
  `Papers.arxiv_2602_06046.IsSoftMode`,
  `Papers.arxiv_2602_06046.isSoftMode_iff`,
  `Papers.arxiv_2602_06046.stiff_equilibrium_soft_trichotomy`,
  `Papers.arxiv_2602_06046.isEquilibriumMode_of_isLocalMax`,
  `Papers.arxiv_2602_06046.isEquilibriumMode_of_isMaxOn_Icc`,
  `Papers.arxiv_2602_06046.preservationStiffness_sub_resourceOdds_eq`,
  `Papers.arxiv_2602_06046.isEquilibriumMode_iff_deriv_eq_zero`,
  `Papers.arxiv_2602_06046.isStiffMode_iff_deriv_neg`,
  `Papers.arxiv_2602_06046.isSoftMode_iff_deriv_pos`,
  `Papers.arxiv_2602_06046.phase_overengineered_stiff`,
  `Papers.arxiv_2602_06046.phase_underprotected_soft`,
  `Papers.arxiv_2602_06046.stiffness_odds_linear_example`,
  `Papers.arxiv_2602_06046.exp_saturation_stiff_at_half`,
  `Papers.arxiv_2602_06046.exp_saturation_soft_at_quarter`.

## Source correspondence

In `preservation_tradeoff_arXiv_ABrandes.tex` (`arXiv:2602.06046v2`):
* Section 2 (Formalism: The Preservation Stiffness):
  - Eq. `\ref{eq:throughput}`: `effectiveThroughput`, `effectiveThroughput_def`,
    `effectiveThroughput_zero`, `effectiveThroughput_one`, `effectiveThroughput_pos_of_mem_Ioo`.
  - Eq. `\ref{eq:stiffness}`: `preservationStiffness`, `preservationStiffness_def`,
    `preservationStiffness_eq_of_hasDerivAt`, `hasDerivAt_log_comp_exp`,
    `preservationStiffness_eq_inv_deriv_log_comp_exp`.
  - Eq. `\ref{eq:identity}` (Stiffness-Odds Identity): `hasDerivAt_effectiveThroughput`,
    `deriv_effectiveThroughput_eq`, `stiffness_odds_of_deriv_eq_zero`,
    `stiffness_odds_identity_of_isLocalMax`, `stiffness_odds_identity_of_isMaxOn_Icc`.
  - Resource odds and stiff/equilibrium/soft modes: `resourceOdds`, `resourceOdds_def`,
    `resourceOdds_pos_of_mem_Ioo`, `resourceOdds_strictAntiOn`, `IsEquilibriumMode`,
    `IsStiffMode`, `IsSoftMode`, `stiff_equilibrium_soft_trichotomy`.
* Section 5.1 (The Stiffness as a Diagnostic) and Figure `\ref{fig:phase}`:
  - Diagnostic derivative-sign characterizations: `preservationStiffness_sub_resourceOdds_eq`,
    `isEquilibriumMode_iff_deriv_eq_zero`, `isStiffMode_iff_deriv_neg`,
    `isSoftMode_iff_deriv_pos`.
  - Phase-diagram benchmark points and smooth reliability witnesses:
    `phase_overengineered_stiff`, `phase_underprotected_soft`, `stiffness_odds_linear_example`,
    `exp_saturation_stiff_at_half`, `exp_saturation_soft_at_quarter`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_06046

open Filter Set
open scoped Topology

/-! ### Effective Throughput -/

/-- Effective throughput $T_{\mathrm{eff}}(\kappa) = (1 - \kappa) R(\kappa)$ of a system with
total capacity normalized to unity, payload share $1 - \kappa$, maintenance share $\kappa$,
and reliability function $R$. -/
def effectiveThroughput (R : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (1 - κ) * R κ

/-- Definitional unfolding of `effectiveThroughput`. -/
theorem effectiveThroughput_def (R : ℝ → ℝ) (κ : ℝ) :
    effectiveThroughput R κ = (1 - κ) * R κ :=
  rfl

/-- At zero maintenance ($\kappa = 0$), effective throughput equals baseline reliability $R(0)$. -/
@[simp]
theorem effectiveThroughput_zero (R : ℝ → ℝ) :
    effectiveThroughput R 0 = R 0 := by
  simp [effectiveThroughput_def]

/-- At full maintenance ($\kappa = 1$), no payload capacity remains and throughput vanishes. -/
@[simp]
theorem effectiveThroughput_one (R : ℝ → ℝ) :
    effectiveThroughput R 1 = 0 := by
  simp [effectiveThroughput_def]

/-- For an interior maintenance allocation $\kappa \in (0, 1)$ with positive reliability
$R(\kappa) > 0$, the effective throughput is strictly positive. -/
theorem effectiveThroughput_pos_of_mem_Ioo {R : ℝ → ℝ} {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hR : 0 < R κ) :
    0 < effectiveThroughput R κ := by
  rw [effectiveThroughput_def]
  exact mul_pos (sub_pos.mpr hκ.2) hR

/-- For $\kappa \in [0, 1]$ and $R(\kappa) \ge 0$, the effective throughput is nonnegative. -/
theorem effectiveThroughput_nonneg_of_mem_Icc {R : ℝ → ℝ} {κ : ℝ}
    (hκ : κ ∈ Set.Icc 0 1) (hR : 0 ≤ R κ) :
    0 ≤ effectiveThroughput R κ := by
  rw [effectiveThroughput_def]
  exact mul_nonneg (sub_nonneg.mpr hκ.2) hR

/-! ### Preservation Stiffness and Logarithmic Elasticity -/

/-- Preservation stiffness $\mathcal{S}_\kappa = R(\kappa) / (\kappa R'(\kappa))$, defined via
Mathlib's derivative `deriv R κ`. -/
def preservationStiffness (R : ℝ → ℝ) (κ : ℝ) : ℝ :=
  R κ / (κ * deriv R κ)

/-- Definitional unfolding of `preservationStiffness`. -/
theorem preservationStiffness_def (R : ℝ → ℝ) (κ : ℝ) :
    preservationStiffness R κ = R κ / (κ * deriv R κ) :=
  rfl

/-- Evaluation of `preservationStiffness` from an explicit `HasDerivAt` witness. -/
theorem preservationStiffness_eq_of_hasDerivAt {R : ℝ → ℝ} {r' κ : ℝ}
    (hR : HasDerivAt R r' κ) :
    preservationStiffness R κ = R κ / (κ * r') := by
  rw [preservationStiffness_def, hR.deriv]

/-- Positivity of preservation stiffness when $\kappa > 0$, $R(\kappa) > 0$, and
$R'(\kappa) > 0$. -/
theorem preservationStiffness_pos_of_hasDerivAt {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : 0 < κ) (hRpos : 0 < R κ) (hr' : 0 < r') (hR : HasDerivAt R r' κ) :
    0 < preservationStiffness R κ := by
  rw [preservationStiffness_eq_of_hasDerivAt hR]
  exact div_pos hRpos (mul_pos hκ hr')

/-- Preservation stiffness exceeds $1$ if and only if $R(\kappa) > \kappa R'(\kappa)$ when
$\kappa > 0$ and $R'(\kappa) > 0$. -/
theorem one_lt_preservationStiffness_iff_of_hasDerivAt {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : 0 < κ) (hr' : 0 < r') (hR : HasDerivAt R r' κ) :
    1 < preservationStiffness R κ ↔ κ * r' < R κ := by
  rw [preservationStiffness_eq_of_hasDerivAt hR, one_lt_div (mul_pos hκ hr')]

/-- Logarithmic elasticity derivative: under the log-coordinate substitution $t = \ln \kappa$
($\kappa > 0$, $R(\kappa) > 0$), the derivative of $t \mapsto \ln R(e^t)$ at $\ln \kappa$ equals
$\kappa R'(\kappa) / R(\kappa)$. -/
theorem hasDerivAt_log_comp_exp {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : 0 < κ) (hRpos : 0 < R κ) (hR : HasDerivAt R r' κ) :
    HasDerivAt (fun t ↦ Real.log (R (Real.exp t))) (κ * r' / R κ) (Real.log κ) := by
  have hexp : HasDerivAt Real.exp κ (Real.log κ) := by
    simpa [Real.exp_log hκ] using Real.hasDerivAt_exp (Real.log κ)
  have hcomp : HasDerivAt (fun t ↦ R (Real.exp t)) (r' * κ) (Real.log κ) := by
    have hR_exp : HasDerivAt R r' (Real.exp (Real.log κ)) := by
      rwa [Real.exp_log hκ]
    exact hR_exp.comp (Real.log κ) hexp
  have hne : R (Real.exp (Real.log κ)) ≠ 0 := by
    rw [Real.exp_log hκ]
    exact hRpos.ne'
  have hlog := hcomp.log hne
  rw [Real.exp_log hκ, mul_comm r' κ] at hlog
  exact hlog

/-- Inverse logarithmic elasticity identity: for $\kappa > 0$ and $R(\kappa) > 0$, preservation
stiffness equals the reciprocal of the derivative of $t \mapsto \ln R(e^t)$ at $\ln \kappa$. -/
theorem preservationStiffness_eq_inv_deriv_log_comp_exp {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : 0 < κ) (hRpos : 0 < R κ) (hR : HasDerivAt R r' κ) :
    preservationStiffness R κ =
      (deriv (fun t ↦ Real.log (R (Real.exp t))) (Real.log κ))⁻¹ := by
  rw [(hasDerivAt_log_comp_exp hκ hRpos hR).deriv, inv_div,
    preservationStiffness_eq_of_hasDerivAt hR]

/-! ### Throughput Derivative and Stiffness-Odds Identity -/

/-- Product-rule derivative of effective throughput:
$T'_{\mathrm{eff}}(\kappa) = -R(\kappa) + (1 - \kappa) R'(\kappa)$. -/
theorem hasDerivAt_effectiveThroughput {R : ℝ → ℝ} {r' κ : ℝ}
    (hR : HasDerivAt R r' κ) :
    HasDerivAt (effectiveThroughput R) (-R κ + (1 - κ) * r') κ := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) κ := by
    simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
  have hmul := hsub.mul hR
  exact hmul.congr_deriv (by ring)

/-- Evaluation of `deriv (effectiveThroughput R) κ` from an explicit `HasDerivAt` witness. -/
theorem deriv_effectiveThroughput_eq {R : ℝ → ℝ} {r' κ : ℝ}
    (hR : HasDerivAt R r' κ) :
    deriv (effectiveThroughput R) κ = -R κ + (1 - κ) * r' :=
  (hasDerivAt_effectiveThroughput hR).deriv

/-- **Stiffness-Odds Identity** from the first-order criticality condition: if $\kappa \in (0, 1)$,
$R(\kappa) \neq 0$, and $-R(\kappa) + (1 - \kappa) R'(\kappa) = 0$, then
$\mathcal{S}_\kappa = (1 - \kappa) / \kappa$. -/
theorem stiffness_odds_of_deriv_eq_zero {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hR : HasDerivAt R r' κ) (hRne : R κ ≠ 0)
    (hcrit : -R κ + (1 - κ) * r' = 0) :
    preservationStiffness R κ = (1 - κ) / κ := by
  have h1sub : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ₁.ne'
  have hr'_eq : r' = R κ / (1 - κ) := by
    rw [eq_div_iff h1sub]
    linarith
  rw [preservationStiffness_eq_of_hasDerivAt hR, hr'_eq]
  have hκ_ne : κ ≠ 0 := hκ₀.ne'
  field_simp

/-- **Stiffness-Odds Identity** at an interior local maximizer of effective throughput: if
$\kappa \in (0, 1)$ is a local maximizer of $T_{\mathrm{eff}}$ and $R$ is differentiable at
$\kappa$ with $R(\kappa) \neq 0$, then $\mathcal{S}_\kappa = (1 - \kappa) / \kappa$. -/
theorem stiffness_odds_identity_of_isLocalMax {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hmax : IsLocalMax (effectiveThroughput R) κ)
    (hR : HasDerivAt R r' κ) (hRne : R κ ≠ 0) :
    preservationStiffness R κ = (1 - κ) / κ := by
  have hcrit : -R κ + (1 - κ) * r' = 0 :=
    hmax.hasDerivAt_eq_zero (hasDerivAt_effectiveThroughput hR)
  exact stiffness_odds_of_deriv_eq_zero hκ.1 hκ.2 hR hRne hcrit

/-- **Stiffness-Odds Identity** at an interior global maximizer on $[0, 1]$: if
$\kappa \in (0, 1)$ maximizes $T_{\mathrm{eff}}$ on $[0, 1]$ and $R$ is differentiable at
$\kappa$ with $R(\kappa) \neq 0$, then $\mathcal{S}_\kappa = (1 - \kappa) / \kappa$. -/
theorem stiffness_odds_identity_of_isMaxOn_Icc {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hmax : IsMaxOn (effectiveThroughput R) (Set.Icc 0 1) κ)
    (hR : HasDerivAt R r' κ) (hRne : R κ ≠ 0) :
    preservationStiffness R κ = (1 - κ) / κ :=
  stiffness_odds_identity_of_isLocalMax hκ (hmax.isLocalMax (Icc_mem_nhds hκ.1 hκ.2)) hR hRne

/-! ### Resource Odds and Diagnostic Phase Regimes -/

/-- Resource odds $(1 - \kappa) / \kappa$: the ratio of payload capacity $1 - \kappa$ to
maintenance capacity $\kappa$. -/
def resourceOdds (κ : ℝ) : ℝ :=
  (1 - κ) / κ

/-- Definitional unfolding of `resourceOdds`. -/
theorem resourceOdds_def (κ : ℝ) :
    resourceOdds κ = (1 - κ) / κ :=
  rfl

/-- At full maintenance ($\kappa = 1$), the resource odds vanish. -/
@[simp]
theorem resourceOdds_one : resourceOdds 1 = 0 := by
  simp [resourceOdds_def]

/-- At symmetric allocation ($\kappa = 1 / 2$), the resource odds equal $1$. -/
theorem resourceOdds_half : resourceOdds (1 / 2) = 1 := by
  rw [resourceOdds_def]
  norm_num

/-- Simp-normal form of `resourceOdds_half`. -/
@[simp]
theorem resourceOdds_inv_two : resourceOdds 2⁻¹ = 1 := by
  rw [resourceOdds_def]
  norm_num

/-- For any interior allocation $\kappa \in (0, 1)$, the resource odds are strictly positive. -/
theorem resourceOdds_pos_of_mem_Ioo {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    0 < resourceOdds κ := by
  rw [resourceOdds_def]
  exact div_pos (sub_pos.mpr hκ.2) hκ.1

/-- Resource odds $\kappa \mapsto (1 - \kappa) / \kappa$ are strictly antitone on $(0, \infty)$. -/
theorem resourceOdds_strictAntiOn : StrictAntiOn resourceOdds (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [resourceOdds_def, resourceOdds_def]
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hdiff : (1 - x) / x - (1 - y) / y = (y - x) / (x * y) := by
    field_simp
    ring
  have hpos : 0 < (y - x) / (x * y) := div_pos (sub_pos.mpr hxy) (mul_pos hx0 hy0)
  linarith

/-- For $\kappa > 0$, resource odds exceed $1$ if and only if $\kappa < 1 / 2$. -/
theorem one_lt_resourceOdds_iff {κ : ℝ} (hκ : 0 < κ) :
    1 < resourceOdds κ ↔ κ < 1 / 2 := by
  rw [resourceOdds_def, one_lt_div hκ]
  constructor <;> intro h <;> linarith

/-- For $\kappa > 0$ and $c \ge 0$, $c \le (1 - \kappa) / \kappa$ if and only if
$\kappa \le 1 / (1 + c)$. -/
theorem le_resourceOdds_iff {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) :
    c ≤ resourceOdds κ ↔ κ ≤ 1 / (1 + c) := by
  have h1c : 0 < 1 + c := by linarith
  rw [resourceOdds_def, le_div_iff₀ hκ, le_div_iff₀ h1c]
  constructor <;> intro h <;> nlinarith

/-- Equilibrium regime: preservation stiffness matches resource odds,
$\mathcal{S}_\kappa = (1 - \kappa) / \kappa$. -/
def IsEquilibriumMode (R : ℝ → ℝ) (κ : ℝ) : Prop :=
  preservationStiffness R κ = resourceOdds κ

@[simp, grind =]
theorem isEquilibriumMode_iff (R : ℝ → ℝ) (κ : ℝ) :
    IsEquilibriumMode R κ ↔ preservationStiffness R κ = resourceOdds κ :=
  Iff.rfl

/-- Stiff regime: preservation stiffness exceeds resource odds,
$\mathcal{S}_\kappa > (1 - \kappa) / \kappa$, indicating saturated error suppression and
over-allocated maintenance. -/
def IsStiffMode (R : ℝ → ℝ) (κ : ℝ) : Prop :=
  resourceOdds κ < preservationStiffness R κ

@[simp, grind =]
theorem isStiffMode_iff (R : ℝ → ℝ) (κ : ℝ) :
    IsStiffMode R κ ↔ resourceOdds κ < preservationStiffness R κ :=
  Iff.rfl

/-- Soft regime: preservation stiffness falls below resource odds,
$\mathcal{S}_\kappa < (1 - \kappa) / \kappa$, indicating high responsiveness and
under-allocated maintenance. -/
def IsSoftMode (R : ℝ → ℝ) (κ : ℝ) : Prop :=
  preservationStiffness R κ < resourceOdds κ

@[simp, grind =]
theorem isSoftMode_iff (R : ℝ → ℝ) (κ : ℝ) :
    IsSoftMode R κ ↔ preservationStiffness R κ < resourceOdds κ :=
  Iff.rfl

/-- Every operating point $(\kappa, \mathcal{S}_\kappa)$ lies in exactly one of the stiff,
equilibrium, or soft modes. -/
theorem stiff_equilibrium_soft_trichotomy (R : ℝ → ℝ) (κ : ℝ) :
    IsStiffMode R κ ∨ IsEquilibriumMode R κ ∨ IsSoftMode R κ := by
  rcases lt_trichotomy (preservationStiffness R κ) (resourceOdds κ) with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

/-- An interior local maximizer of effective throughput with $R(\kappa) \neq 0$ lies on the
equilibrium locus. -/
theorem isEquilibriumMode_of_isLocalMax {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hmax : IsLocalMax (effectiveThroughput R) κ)
    (hR : HasDerivAt R r' κ) (hRne : R κ ≠ 0) :
    IsEquilibriumMode R κ :=
  stiffness_odds_identity_of_isLocalMax hκ hmax hR hRne

/-- An interior global maximizer of effective throughput on $[0, 1]$ with $R(\kappa) \neq 0$
lies on the equilibrium locus. -/
theorem isEquilibriumMode_of_isMaxOn_Icc {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hmax : IsMaxOn (effectiveThroughput R) (Set.Icc 0 1) κ)
    (hR : HasDerivAt R r' κ) (hRne : R κ ≠ 0) :
    IsEquilibriumMode R κ :=
  stiffness_odds_identity_of_isMaxOn_Icc hκ hmax hR hRne

/-- Exact deviation identity linking the gap between preservation stiffness and resource odds
to the marginal throughput derivative:
$\mathcal{S}_\kappa - (1 - \kappa) / \kappa = -T'_{\mathrm{eff}}(\kappa) / (\kappa R'(\kappa))$. -/
theorem preservationStiffness_sub_resourceOdds_eq {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : κ ≠ 0) (hR : HasDerivAt R r' κ) (hr' : r' ≠ 0) :
    preservationStiffness R κ - resourceOdds κ =
      -deriv (effectiveThroughput R) κ / (κ * r') := by
  rw [preservationStiffness_eq_of_hasDerivAt hR, resourceOdds_def, deriv_effectiveThroughput_eq hR]
  field_simp
  ring

/-- Diagnostic equilibrium equivalence: for $\kappa > 0$ and $R'(\kappa) > 0$, stiffness matches
resource odds if and only if $T'_{\mathrm{eff}}(\kappa) = 0$. -/
theorem isEquilibriumMode_iff_deriv_eq_zero {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : 0 < κ) (hR : HasDerivAt R r' κ) (hr' : 0 < r') :
    IsEquilibriumMode R κ ↔ deriv (effectiveThroughput R) κ = 0 := by
  have hden : 0 < κ * r' := mul_pos hκ hr'
  have hsub := preservationStiffness_sub_resourceOdds_eq hκ.ne' hR hr'.ne'
  rw [isEquilibriumMode_iff, ← sub_eq_zero, hsub, div_eq_zero_iff, neg_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hden.ne', Or.inl⟩

/-- Diagnostic stiff-mode equivalence: for $\kappa > 0$ and $R'(\kappa) > 0$, the system is in the
stiff mode if and only if $T'_{\mathrm{eff}}(\kappa) < 0$. -/
theorem isStiffMode_iff_deriv_neg {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : 0 < κ) (hR : HasDerivAt R r' κ) (hr' : 0 < r') :
    IsStiffMode R κ ↔ deriv (effectiveThroughput R) κ < 0 := by
  have hden : 0 < κ * r' := mul_pos hκ hr'
  have hsub := preservationStiffness_sub_resourceOdds_eq hκ.ne' hR hr'.ne'
  rw [isStiffMode_iff, ← sub_pos, hsub, div_pos_iff_of_pos_right hden, neg_pos]

/-- Diagnostic soft-mode equivalence: for $\kappa > 0$ and $R'(\kappa) > 0$, the system is in the
soft mode if and only if $0 < T'_{\mathrm{eff}}(\kappa)$. -/
theorem isSoftMode_iff_deriv_pos {R : ℝ → ℝ} {r' κ : ℝ}
    (hκ : 0 < κ) (hR : HasDerivAt R r' κ) (hr' : 0 < r') :
    IsSoftMode R κ ↔ 0 < deriv (effectiveThroughput R) κ := by
  have hden : 0 < κ * r' := mul_pos hκ hr'
  have hsub := preservationStiffness_sub_resourceOdds_eq hκ.ne' hR hr'.ne'
  rw [isSoftMode_iff, ← sub_neg, hsub, div_lt_iff₀ hden, zero_mul, neg_lt_zero]

/-! ### Phase-Diagram Benchmarks and Smooth Reliability Witnesses -/

/-- Phase-diagram over-engineered benchmark point $(\kappa, \mathcal{S}_\kappa) = (0.55, 2.8)$:
since $(1 - 0.55) / 0.55 = 9 / 11 < 2.8$, the point lies strictly above the equilibrium locus
in the stiff region. -/
theorem phase_overengineered_stiff :
    resourceOdds (55 / 100) < (28 / 10 : ℝ) := by
  rw [resourceOdds_def]
  norm_num

/-- Phase-diagram under-protected benchmark point $(\kappa, \mathcal{S}_\kappa) = (0.18, 3.5)$:
since $3.5 < 41 / 9 = (1 - 0.18) / 0.18$, the point lies strictly below the equilibrium locus
in the soft region. -/
theorem phase_underprotected_soft :
    (35 / 10 : ℝ) < resourceOdds (18 / 100) := by
  rw [resourceOdds_def]
  norm_num

/-- Non-vacuity benchmark for linear reliability $R(\kappa) = \kappa$: $\kappa = 1 / 2$ is an
interior global maximizer of $T_{\mathrm{eff}}(\kappa) = (1 - \kappa)\kappa$ on $[0, 1]$,
satisfying the Stiffness-Odds Identity $\mathcal{S}_{1/2} = (1 - 1/2)/(1/2) = 1$ and lying on
the equilibrium locus. -/
theorem stiffness_odds_linear_example :
    IsMaxOn (effectiveThroughput (fun κ ↦ κ)) (Set.Icc 0 1) (1 / 2) ∧
      preservationStiffness (fun κ ↦ κ) (1 / 2) = (1 - 1 / 2) / (1 / 2) ∧
      IsEquilibriumMode (fun κ ↦ κ) (1 / 2) := by
  have hmax : IsMaxOn (effectiveThroughput (fun κ ↦ κ)) (Set.Icc 0 1) (1 / 2) := by
    intro κ _
    simp only [Set.mem_ofPred_eq, effectiveThroughput_def]
    nlinarith [sq_nonneg (κ - 1 / 2)]
  have hκ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by
    constructor <;> norm_num
  have hid : preservationStiffness (fun κ ↦ κ) (1 / 2) = (1 - 1 / 2) / (1 / 2) :=
    stiffness_odds_identity_of_isMaxOn_Icc hκ hmax (hasDerivAt_id (1 / 2 : ℝ)) (by norm_num)
  exact ⟨hmax, hid, hid⟩

private theorem hasDerivAt_exp_saturation_two (κ : ℝ) :
    HasDerivAt (fun x ↦ 1 - Real.exp (-2 * x)) (2 * Real.exp (-2 * κ)) κ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) κ := by
    simpa using (hasDerivAt_id κ).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (Real.exp (-2 * κ) * (-2)) κ :=
    (Real.hasDerivAt_exp (-2 * κ)).comp κ hlin
  exact ((hasDerivAt_const κ (1 : ℝ)).sub hexp).congr_deriv (by ring)

/-- Smooth exponential-saturation witness $R(\kappa) = 1 - e^{-2\kappa}$ at $\kappa = 1 / 2$:
since $e > 2$, $T'_{\mathrm{eff}}(1/2) = 2 e^{-1} - 1 < 0$ and the system operates in the
stiff mode. -/
theorem exp_saturation_stiff_at_half :
    IsStiffMode (fun κ ↦ 1 - Real.exp (-2 * κ)) (1 / 2) := by
  have hR := hasDerivAt_exp_saturation_two (1 / 2)
  rw [isStiffMode_iff_deriv_neg (by norm_num) hR (by positivity), deriv_effectiveThroughput_eq hR]
  have hexp : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hmul : 2 * Real.exp (-1) < Real.exp 1 * Real.exp (-1) :=
    mul_lt_mul_of_pos_right hexp (Real.exp_pos (-1))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have harg : -2 * (1 / 2 : ℝ) = -1 := by norm_num
  rw [harg]
  linarith

/-- Smooth exponential-saturation witness $R(\kappa) = 1 - e^{-2\kappa}$ at $\kappa = 1 / 4$:
since $e^{-1/2} > 1 / 2$, $T'_{\mathrm{eff}}(1/4) = (5 / 2) e^{-1/2} - 1 > 0$ and the system
operates in the soft mode. -/
theorem exp_saturation_soft_at_quarter :
    IsSoftMode (fun κ ↦ 1 - Real.exp (-2 * κ)) (1 / 4) := by
  have hR := hasDerivAt_exp_saturation_two (1 / 4)
  rw [isSoftMode_iff_deriv_pos (by norm_num) hR (by positivity), deriv_effectiveThroughput_eq hR]
  have hne : -(1 / 2 : ℝ) ≠ 0 := by norm_num
  have hexp : 1 / 2 < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp hne]
  have harg : -2 * (1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  rw [harg]
  linarith

end Papers.arxiv_2602_06046
