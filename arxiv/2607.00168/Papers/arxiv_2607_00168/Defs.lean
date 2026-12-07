module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjin Tong, Luca-Andrei Manea, "Data
   Sharing and Competition in Learning-by-Deploying Industries: Insights from Robotics and
   Beyond", arXiv:2607.00168 (v1), https://arxiv.org/abs/2607.00168. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Equilibrium Regimes for Learning-by-Deploying Industries

Core definitions, reduced-form value functions, first-order conditions, regularity conditions,
equilibrium selectors, and demand specifications for Tong and Manea (`arXiv:2607.00168v1`):

1. **Exogenous-price two-period model**:
   - Two-period firm profit `twoPeriodExogenousProfit`, period-2 profit `period2ExogenousProfit`,
     optimal period-2 capacity rule `period2OptCap`, and optimized continuation value `contValue`.
   - Reduced-form first-period objectives `valNF`, `valSP`, `valNP` and first-order conditions
     `focNF`, `focNP`, `focSP`.
   - Regularity condition `IsRegularExogenous`, equilibrium capacities
     `eqCapNF1`, `eqCapNP1`, `eqCapSP1`, `eqCapNF2`, `eqCapNP2`, `eqCapSP2`, total welfares
     `welfareNF`, `welfareNP`, `welfareSP`, capacity-reversal sign test
     `reversalSignTest`, and welfare wedges `welfareWedgePool`,
     `welfareWedgeCoord`.
2. **Product-market competition with endogenous data sharing**:
   - Period-0 announcements `SharingAction`, data-sharing regimes `Regime`, `period0Regime`,
     linear inverse demand `linearInvDemand`, period-2 Cournot profit `cournotPeriod2Profit`,
     best response `cournotPeriod2BR`, symmetric Cournot equilibrium `cournotPeriod2SymEq`, and
     reduced period-2 value `cournotVal2`.
   - Exogenous period-1 capacity benchmark: `IsInteriorCournot`,
     sharing-sustainability threshold `sharingThresholdSlope`, and
     no-expansion limit value `cournotVal2NoExp`.
   - Endogenous period-1 capacity benchmark (`c₂ → ∞`): two-period profits
     `noExpTwoPeriodProfitF`, `noExpTwoPeriodProfitP`, first-order
     conditions `noExpFocF`, `noExpFocP`, regularity `IsStage1Regular`, equilibrium capacities
     `stage1CapP`, `stage1CapF`, and capacity
     wedge decomposition `wedgeTotal = wedgeBase + wedgeComp`.
3. **General inverse demand and multi-firm extensions**:
   - Total industry revenue `totalIndustryRevenue`, general reduced value `generalVal2NoExp`,
     pooling gain `generalExogCapPoolingDiff`, local demand
     elasticity `localDemandElasticity`, representative inverse demands (`isoelasticInvDemand`,
     `logitInvDemand`, `saturatingLogitInvDemand`, `convexInvDemand`), multi-firm Cournot
     expressions (`cournotPeriod2SymEqMulti`, `sharingThresholdSlopeMulti`), and the saturating
     learning curve `saturatingLearningCurve`.

## Main declarations

- `Papers.arxiv_2607_00168.period2OptCap`, `Papers.arxiv_2607_00168.contValue`,
  `Papers.arxiv_2607_00168.valNF`, `Papers.arxiv_2607_00168.valSP`,
  `Papers.arxiv_2607_00168.valNP`, `Papers.arxiv_2607_00168.focNF`,
  `Papers.arxiv_2607_00168.focNP`, `Papers.arxiv_2607_00168.focSP`,
  `Papers.arxiv_2607_00168.IsRegularExogenous`, `Papers.arxiv_2607_00168.eqCapNF1`,
  `Papers.arxiv_2607_00168.eqCapNP1`, `Papers.arxiv_2607_00168.eqCapSP1`,
  `Papers.arxiv_2607_00168.reversalSignTest`, `Papers.arxiv_2607_00168.welfareWedgePool`,
  `Papers.arxiv_2607_00168.welfareWedgeCoord`.
- `Papers.arxiv_2607_00168.SharingAction`, `Papers.arxiv_2607_00168.Regime`,
  `Papers.arxiv_2607_00168.cournotPeriod2BR`, `Papers.arxiv_2607_00168.cournotPeriod2SymEq`,
  `Papers.arxiv_2607_00168.cournotVal2`, `Papers.arxiv_2607_00168.IsInteriorCournot`,
  `Papers.arxiv_2607_00168.sharingThresholdSlope`, `Papers.arxiv_2607_00168.IsStage1Regular`,
  `Papers.arxiv_2607_00168.stage1CapP`, `Papers.arxiv_2607_00168.stage1CapF`,
  `Papers.arxiv_2607_00168.wedgeBase`, `Papers.arxiv_2607_00168.wedgeComp`,
  `Papers.arxiv_2607_00168.wedgeTotal`.
- `Papers.arxiv_2607_00168.totalIndustryRevenue`,
  `Papers.arxiv_2607_00168.generalExogCapPoolingDiff`,
  `Papers.arxiv_2607_00168.localDemandElasticity`,
  `Papers.arxiv_2607_00168.isoelasticInvDemand`, `Papers.arxiv_2607_00168.logitInvDemand`,
  `Papers.arxiv_2607_00168.saturatingLogitInvDemand`, `Papers.arxiv_2607_00168.convexInvDemand`,
  `Papers.arxiv_2607_00168.saturatingLearningCurve`.

## Source correspondence

- Section 3 (Simple Exogenous-Price Model, `main.tex`, lines 88–223): exogenous-price model
  definitions and Assumption 1.
- Section 4.1 (Linear Inverse Demand, `main.tex`, lines 293–458): endogenous data-sharing and
  Cournot competition definitions.
- Sections 4.2 and 5 (General Inverse Demand and Numerical Exploration, `main.tex`, lines 462–526,
  and Figures 1–2): general inverse demand, elasticity, and representative demand specifications.

## Formalization Notes

- In Section 5 (`main.tex`, line 493), the paper describes the "Logit (maturing market)" case
  qualitatively as an S-shaped, saturating market whose marginal price drop steepens near a
  ceiling, whereas Figures 1 and 2 (`fig_sim_paths.png` and `fig_sim_competition.png`, `main.tex`,
  lines 500–523) label the rational curve $P(Q) = a/(1 + kQ)$ as "Logit". We retain
  `logitInvDemand` for the explicit Figure 1–2 formula and provide `saturatingLogitInvDemand` for
  the ceiling-saturating S-shaped binary logit inverse demand matching the Section 5 prose.
-/

public section

namespace Papers.arxiv_2607_00168

section ExogenousPriceDefs

/-- Full two-period discounted profit of firm $i$ under exogenous per-unit revenue $r$,
period-1 capacity $K_1$, period-2 capacity $K_2$, and period-2 learning state $N_2$, with
baseline productivity $\eta_{\min} = \eta(0)$. -/
@[expose]
noncomputable def twoPeriodExogenousProfit (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (K₁ K₂ N₂ : ℝ) : ℝ :=
  r * K₁ * η 0 - (c₁ / 2) * K₁ ^ 2 + δ * (r * K₂ * η N₂ - (c₂ / 2) * (K₂ - K₁) ^ 2)

/-- Definitional equality for `twoPeriodExogenousProfit`. -/
theorem twoPeriodExogenousProfit_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    twoPeriodExogenousProfit r c₁ c₂ δ η =
      fun K₁ K₂ N₂ ↦
        r * K₁ * η 0 - (c₁ / 2) * K₁ ^ 2 + δ * (r * K₂ * η N₂ - (c₂ / 2) * (K₂ - K₁) ^ 2) :=
  rfl

/-- Pointwise evaluation of `twoPeriodExogenousProfit`. -/
@[simp]
theorem twoPeriodExogenousProfit_apply (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (K₁ K₂ N₂ : ℝ) :
    twoPeriodExogenousProfit r c₁ c₂ δ η K₁ K₂ N₂ =
      r * K₁ * η 0 - (c₁ / 2) * K₁ ^ 2 + δ * (r * K₂ * η N₂ - (c₂ / 2) * (K₂ - K₁) ^ 2) :=
  rfl

/-- Period-2 subproblem objective $r K_{i,2} \eta(N) - \frac{c_2}{2}(K_{i,2} - K_{i,1})^2$
for fixed period-1 capacity $K_1$ and period-2 learning state $N$. -/
@[expose]
noncomputable def period2ExogenousProfit (r c₂ : ℝ) (η : ℝ → ℝ) (K₁ N K₂ : ℝ) : ℝ :=
  r * K₂ * η N - (c₂ / 2) * (K₂ - K₁) ^ 2

/-- Definitional equality for `period2ExogenousProfit`. -/
theorem period2ExogenousProfit_def (r c₂ : ℝ) (η : ℝ → ℝ) :
    period2ExogenousProfit r c₂ η = fun K₁ N K₂ ↦ r * K₂ * η N - (c₂ / 2) * (K₂ - K₁) ^ 2 :=
  rfl

/-- Pointwise evaluation of `period2ExogenousProfit`. -/
@[simp]
theorem period2ExogenousProfit_apply (r c₂ : ℝ) (η : ℝ → ℝ) (K₁ N K₂ : ℝ) :
    period2ExogenousProfit r c₂ η K₁ N K₂ = r * K₂ * η N - (c₂ / 2) * (K₂ - K₁) ^ 2 :=
  rfl

/-- Optimal period-2 capacity rule $K_{i,2}^*(K_{i,1}, N) = K_{i,1} + \frac{r \eta(N)}{c_2}$
from Lemma 1. -/
@[expose]
noncomputable def period2OptCap (r c₂ : ℝ) (η : ℝ → ℝ) (K₁ N : ℝ) : ℝ :=
  K₁ + r * η N / c₂

/-- Definitional equality for `period2OptCap`. -/
theorem period2OptCap_def (r c₂ : ℝ) (η : ℝ → ℝ) :
    period2OptCap r c₂ η = fun K₁ N ↦ K₁ + r * η N / c₂ :=
  rfl

/-- Pointwise evaluation of `period2OptCap`. -/
@[simp]
theorem period2OptCap_apply (r c₂ : ℝ) (η : ℝ → ℝ) (K₁ N : ℝ) :
    period2OptCap r c₂ η K₁ N = K₁ + r * η N / c₂ :=
  rfl

/-- Optimized per-firm period-2 continuation value
$\phi(K, N) = r K \eta(N) + \frac{r^2}{2 c_2} \eta(N)^2$. -/
@[expose]
noncomputable def contValue (r c₂ : ℝ) (η : ℝ → ℝ) (K N : ℝ) : ℝ :=
  r * K * η N + r ^ 2 / (2 * c₂) * (η N) ^ 2

/-- Definitional equality for `contValue`. -/
theorem contValue_def (r c₂ : ℝ) (η : ℝ → ℝ) :
    contValue r c₂ η = fun K N ↦ r * K * η N + r ^ 2 / (2 * c₂) * (η N) ^ 2 :=
  rfl

/-- Pointwise evaluation of `contValue`. -/
@[simp]
theorem contValue_apply (r c₂ : ℝ) (η : ℝ → ℝ) (K N : ℝ) :
    contValue r c₂ η K N = r * K * η N + r ^ 2 / (2 * c₂) * (η N) ^ 2 :=
  rfl

/-- Reduced-form first-period objective under Fragmented Nash:
$V_{\mathrm{NF}}(x) = r \eta_{\min} x - \frac{c_1}{2} x^2 + \delta \phi(x, x)$. -/
@[expose]
noncomputable def valNF (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * η 0 * x - (c₁ / 2) * x ^ 2 + δ * contValue r c₂ η x x

/-- Definitional equality for `valNF`. -/
theorem valNF_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    valNF r c₁ c₂ δ η = fun x ↦ r * η 0 * x - (c₁ / 2) * x ^ 2 + δ * contValue r c₂ η x x :=
  rfl

/-- Pointwise evaluation of `valNF`. -/
@[simp]
theorem valNF_apply (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    valNF r c₁ c₂ δ η x = r * η 0 * x - (c₁ / 2) * x ^ 2 + δ * contValue r c₂ η x x :=
  rfl

/-- Reduced-form first-period objective under the Pooled Social Planner:
$V_{\mathrm{SP}}(x) = r \eta_{\min} x - \frac{c_1}{2} x^2 + \delta \phi(x, 2x)$. -/
@[expose]
noncomputable def valSP (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * η 0 * x - (c₁ / 2) * x ^ 2 + δ * contValue r c₂ η x (2 * x)

/-- Definitional equality for `valSP`. -/
theorem valSP_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    valSP r c₁ c₂ δ η =
      fun x ↦ r * η 0 * x - (c₁ / 2) * x ^ 2 + δ * contValue r c₂ η x (2 * x) :=
  rfl

/-- Pointwise evaluation of `valSP`. -/
@[simp]
theorem valSP_apply (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    valSP r c₁ c₂ δ η x = r * η 0 * x - (c₁ / 2) * x ^ 2 + δ * contValue r c₂ η x (2 * x) :=
  rfl

/-- Asymmetric per-firm first-period objective under Pooled Nash:
$V_i^{\mathrm{NP}}(x_i, x_j) = r \eta_{\min} x_i - \frac{c_1}{2} x_i^2
+ \delta \phi(x_i, x_i + x_j)$. -/
@[expose]
noncomputable def valNP (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x_i x_j : ℝ) : ℝ :=
  r * η 0 * x_i - (c₁ / 2) * x_i ^ 2 + δ * contValue r c₂ η x_i (x_i + x_j)

/-- Definitional equality for `valNP`. -/
theorem valNP_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    valNP r c₁ c₂ δ η =
      fun x_i x_j ↦ r * η 0 * x_i - (c₁ / 2) * x_i ^ 2 + δ * contValue r c₂ η x_i (x_i + x_j) :=
  rfl

/-- Pointwise evaluation of `valNP`. -/
@[simp]
theorem valNP_apply (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x_i x_j : ℝ) :
    valNP r c₁ c₂ δ η x_i x_j =
      r * η 0 * x_i - (c₁ / 2) * x_i ^ 2 + δ * contValue r c₂ η x_i (x_i + x_j) :=
  rfl

/-- Fragmented Nash first-order condition $F_{\mathrm{NF}}(x)$. -/
@[expose]
noncomputable def focNF (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * η 0 - c₁ * x + δ * (r * (η x + x * deriv η x) + r ^ 2 / c₂ * η x * deriv η x)

/-- Definitional equality for `focNF`. -/
theorem focNF_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    focNF r c₁ c₂ δ η =
      fun x ↦
        r * η 0 - c₁ * x + δ * (r * (η x + x * deriv η x) + r ^ 2 / c₂ * η x * deriv η x) :=
  rfl

/-- Pointwise evaluation of `focNF`. -/
@[simp]
theorem focNF_apply (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    focNF r c₁ c₂ δ η x =
      r * η 0 - c₁ * x + δ * (r * (η x + x * deriv η x) + r ^ 2 / c₂ * η x * deriv η x) :=
  rfl

/-- Pooled Nash symmetric first-order condition $F_{\mathrm{NP}}(x)$. -/
@[expose]
noncomputable def focNP (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * η 0 - c₁ * x +
    δ * (r * (η (2 * x) + x * deriv η (2 * x)) + r ^ 2 / c₂ * η (2 * x) * deriv η (2 * x))

/-- Definitional equality for `focNP`. -/
theorem focNP_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    focNP r c₁ c₂ δ η =
      fun x ↦
        r * η 0 - c₁ * x +
          δ * (r * (η (2 * x) + x * deriv η (2 * x)) + r ^ 2 / c₂ * η (2 * x) * deriv η (2 * x)) :=
  rfl

/-- Pointwise evaluation of `focNP`. -/
@[simp]
theorem focNP_apply (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    focNP r c₁ c₂ δ η x =
      r * η 0 - c₁ * x +
        δ * (r * (η (2 * x) + x * deriv η (2 * x)) + r ^ 2 / c₂ * η (2 * x) * deriv η (2 * x)) :=
  rfl

/-- Pooled Social Planner first-order condition $F_{\mathrm{SP}}(x)$. -/
@[expose]
noncomputable def focSP (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * η 0 - c₁ * x +
    δ * (r * (η (2 * x) + 2 * x * deriv η (2 * x)) +
      2 * r ^ 2 / c₂ * η (2 * x) * deriv η (2 * x))

/-- Definitional equality for `focSP`. -/
theorem focSP_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    focSP r c₁ c₂ δ η =
      fun x ↦
        r * η 0 - c₁ * x +
          δ * (r * (η (2 * x) + 2 * x * deriv η (2 * x)) +
            2 * r ^ 2 / c₂ * η (2 * x) * deriv η (2 * x)) :=
  rfl

/-- Pointwise evaluation of `focSP`. -/
@[simp]
theorem focSP_apply (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    focSP r c₁ c₂ δ η x =
      r * η 0 - c₁ * x +
        δ * (r * (η (2 * x) + 2 * x * deriv η (2 * x)) +
          2 * r ^ 2 / c₂ * η (2 * x) * deriv η (2 * x)) :=
  rfl

/-- Regularity condition for the exogenous-price model (Assumption 1):
$\eta(N) > 0$ on $[0, \infty)$, strict concavity of $V_{\mathrm{NF}}$, $V_{\mathrm{SP}}$, and
$V_i^{\mathrm{NP}}(\cdot, x_j)$ on $[0, \infty)$, and strict anti-monotonicity with unique
interior roots in $(0, \infty)$ for $F_{\mathrm{NF}}$, $F_{\mathrm{NP}}$, and $F_{\mathrm{SP}}$. -/
@[expose]
def IsRegularExogenous (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) : Prop :=
  (∀ N ∈ Set.Ici (0 : ℝ), 0 < η N) ∧
  StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valNF r c₁ c₂ δ η) ∧
  StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valSP r c₁ c₂ δ η) ∧
  (∀ x_j ∈ Set.Ici (0 : ℝ),
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x_i ↦ valNP r c₁ c₂ δ η x_i x_j)) ∧
  StrictAntiOn (focNF r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
  StrictAntiOn (focNP r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
  StrictAntiOn (focSP r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
  (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focNF r c₁ c₂ δ η x = 0) ∧
  (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focNP r c₁ c₂ δ η x = 0) ∧
  (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focSP r c₁ c₂ δ η x = 0)

/-- Definitional equality for `IsRegularExogenous`. -/
theorem isRegularExogenous_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    IsRegularExogenous r c₁ c₂ δ η =
      ((∀ N ∈ Set.Ici (0 : ℝ), 0 < η N) ∧
       StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valNF r c₁ c₂ δ η) ∧
       StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valSP r c₁ c₂ δ η) ∧
       (∀ x_j ∈ Set.Ici (0 : ℝ),
         StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x_i ↦ valNP r c₁ c₂ δ η x_i x_j)) ∧
       StrictAntiOn (focNF r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
       StrictAntiOn (focNP r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
       StrictAntiOn (focSP r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
       (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focNF r c₁ c₂ δ η x = 0) ∧
       (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focNP r c₁ c₂ δ η x = 0) ∧
       (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focSP r c₁ c₂ δ η x = 0)) :=
  rfl

/-- Logical equivalence unfolding `IsRegularExogenous`. -/
theorem isRegularExogenous_iff (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    IsRegularExogenous r c₁ c₂ δ η ↔
      (∀ N ∈ Set.Ici (0 : ℝ), 0 < η N) ∧
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valNF r c₁ c₂ δ η) ∧
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (valSP r c₁ c₂ δ η) ∧
      (∀ x_j ∈ Set.Ici (0 : ℝ),
        StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x_i ↦ valNP r c₁ c₂ δ η x_i x_j)) ∧
      StrictAntiOn (focNF r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn (focNP r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn (focSP r c₁ c₂ δ η) (Set.Ioi (0 : ℝ)) ∧
      (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focNF r c₁ c₂ δ η x = 0) ∧
      (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focNP r c₁ c₂ δ η x = 0) ∧
      (∃! x, x ∈ Set.Ioi (0 : ℝ) ∧ focSP r c₁ c₂ δ η x = 0) :=
  Iff.rfl

/-- Symmetric Fragmented Nash period-1 capacity $x_{\mathrm{NF}} = K^*_{\mathrm{NF},1}$. -/
noncomputable def eqCapNF1 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  Classical.choose hReg.2.2.2.2.2.2.2.1.exists

/-- Positivity of `eqCapNF1`. -/
theorem eqCapNF1_pos (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    0 < eqCapNF1 r c₁ c₂ δ η hReg :=
  (Classical.choose_spec hReg.2.2.2.2.2.2.2.1.exists).1

/-- First-order root property `focNF ... (eqCapNF1 ...) = 0`. -/
theorem focNF_eqCapNF1 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    focNF r c₁ c₂ δ η (eqCapNF1 r c₁ c₂ δ η hReg) = 0 :=
  (Classical.choose_spec hReg.2.2.2.2.2.2.2.1.exists).2

/-- Uniqueness characterization of `eqCapNF1` among positive roots of `focNF`. -/
theorem eqCapNF1_eq_of_foc_eq_zero (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) {x : ℝ} (hx : 0 < x)
    (hfoc : focNF r c₁ c₂ δ η x = 0) :
    x = eqCapNF1 r c₁ c₂ δ η hReg :=
  hReg.2.2.2.2.2.2.2.1.unique ⟨hx, hfoc⟩ (Classical.choose_spec hReg.2.2.2.2.2.2.2.1.exists)

/-- Symmetric Pooled Nash period-1 capacity $x_{\mathrm{NP}} = K^*_{\mathrm{NP},1}$. -/
noncomputable def eqCapNP1 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  Classical.choose hReg.2.2.2.2.2.2.2.2.1.exists

/-- Positivity of `eqCapNP1`. -/
theorem eqCapNP1_pos (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    0 < eqCapNP1 r c₁ c₂ δ η hReg :=
  (Classical.choose_spec hReg.2.2.2.2.2.2.2.2.1.exists).1

/-- First-order root property `focNP ... (eqCapNP1 ...) = 0`. -/
theorem focNP_eqCapNP1 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    focNP r c₁ c₂ δ η (eqCapNP1 r c₁ c₂ δ η hReg) = 0 :=
  (Classical.choose_spec hReg.2.2.2.2.2.2.2.2.1.exists).2

/-- Uniqueness characterization of `eqCapNP1` among positive roots of `focNP`. -/
theorem eqCapNP1_eq_of_foc_eq_zero (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) {x : ℝ} (hx : 0 < x)
    (hfoc : focNP r c₁ c₂ δ η x = 0) :
    x = eqCapNP1 r c₁ c₂ δ η hReg :=
  hReg.2.2.2.2.2.2.2.2.1.unique ⟨hx, hfoc⟩ (Classical.choose_spec hReg.2.2.2.2.2.2.2.2.1.exists)

/-- Symmetric Pooled Social Planner period-1 capacity $x_{\mathrm{SP}} = K^*_{\mathrm{SP},1}$. -/
noncomputable def eqCapSP1 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  Classical.choose hReg.2.2.2.2.2.2.2.2.2.exists

/-- Positivity of `eqCapSP1`. -/
theorem eqCapSP1_pos (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    0 < eqCapSP1 r c₁ c₂ δ η hReg :=
  (Classical.choose_spec hReg.2.2.2.2.2.2.2.2.2.exists).1

/-- First-order root property `focSP ... (eqCapSP1 ...) = 0`. -/
theorem focSP_eqCapSP1 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    focSP r c₁ c₂ δ η (eqCapSP1 r c₁ c₂ δ η hReg) = 0 :=
  (Classical.choose_spec hReg.2.2.2.2.2.2.2.2.2.exists).2

/-- Uniqueness characterization of `eqCapSP1` among positive roots of `focSP`. -/
theorem eqCapSP1_eq_of_foc_eq_zero (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) {x : ℝ} (hx : 0 < x)
    (hfoc : focSP r c₁ c₂ δ η x = 0) :
    x = eqCapSP1 r c₁ c₂ δ η hReg :=
  hReg.2.2.2.2.2.2.2.2.2.unique ⟨hx, hfoc⟩ (Classical.choose_spec hReg.2.2.2.2.2.2.2.2.2.exists)

/-- Symmetric Fragmented Nash period-2 capacity
$K^*_{\mathrm{NF},2} = x_{\mathrm{NF}} + \frac{r \eta(x_{\mathrm{NF}})}{c_2}$. -/
@[expose]
noncomputable def eqCapNF2 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  period2OptCap r c₂ η (eqCapNF1 r c₁ c₂ δ η hReg) (eqCapNF1 r c₁ c₂ δ η hReg)

/-- Definitional equality for `eqCapNF2`. -/
theorem eqCapNF2_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNF2 r c₁ c₂ δ η hReg =
      period2OptCap r c₂ η (eqCapNF1 r c₁ c₂ δ η hReg) (eqCapNF1 r c₁ c₂ δ η hReg) :=
  rfl

/-- Symmetric Pooled Nash period-2 capacity
$K^*_{\mathrm{NP},2} = x_{\mathrm{NP}} + \frac{r \eta(2 x_{\mathrm{NP}})}{c_2}$. -/
@[expose]
noncomputable def eqCapNP2 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  period2OptCap r c₂ η (eqCapNP1 r c₁ c₂ δ η hReg) (2 * eqCapNP1 r c₁ c₂ δ η hReg)

/-- Definitional equality for `eqCapNP2`. -/
theorem eqCapNP2_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapNP2 r c₁ c₂ δ η hReg =
      period2OptCap r c₂ η (eqCapNP1 r c₁ c₂ δ η hReg) (2 * eqCapNP1 r c₁ c₂ δ η hReg) :=
  rfl

/-- Symmetric Pooled Social Planner period-2 capacity
$K^*_{\mathrm{SP},2} = x_{\mathrm{SP}} + \frac{r \eta(2 x_{\mathrm{SP}})}{c_2}$. -/
@[expose]
noncomputable def eqCapSP2 (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  period2OptCap r c₂ η (eqCapSP1 r c₁ c₂ δ η hReg) (2 * eqCapSP1 r c₁ c₂ δ η hReg)

/-- Definitional equality for `eqCapSP2`. -/
theorem eqCapSP2_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    eqCapSP2 r c₁ c₂ δ η hReg =
      period2OptCap r c₂ η (eqCapSP1 r c₁ c₂ δ η hReg) (2 * eqCapSP1 r c₁ c₂ δ η hReg) :=
  rfl

/-- Total industry welfare $W^*_{\mathrm{NF}} = 2 V_{\mathrm{NF}}(x_{\mathrm{NF}})$ under
Fragmented Nash. -/
@[expose]
noncomputable def welfareNF (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  2 * valNF r c₁ c₂ δ η (eqCapNF1 r c₁ c₂ δ η hReg)

/-- Definitional equality for `welfareNF`. -/
theorem welfareNF_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareNF r c₁ c₂ δ η hReg = 2 * valNF r c₁ c₂ δ η (eqCapNF1 r c₁ c₂ δ η hReg) :=
  rfl

/-- Total industry welfare $W^*_{\mathrm{NP}} = 2 V_{\mathrm{SP}}(x_{\mathrm{NP}})$ under
Pooled Nash. -/
@[expose]
noncomputable def welfareNP (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  2 * valSP r c₁ c₂ δ η (eqCapNP1 r c₁ c₂ δ η hReg)

/-- Definitional equality for `welfareNP`. -/
theorem welfareNP_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareNP r c₁ c₂ δ η hReg = 2 * valSP r c₁ c₂ δ η (eqCapNP1 r c₁ c₂ δ η hReg) :=
  rfl

/-- Total industry welfare $W^*_{\mathrm{SP}} = 2 V_{\mathrm{SP}}(x_{\mathrm{SP}})$ under
the Pooled Social Planner. -/
@[expose]
noncomputable def welfareSP (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  2 * valSP r c₁ c₂ δ η (eqCapSP1 r c₁ c₂ δ η hReg)

/-- Definitional equality for `welfareSP`. -/
theorem welfareSP_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareSP r c₁ c₂ δ η hReg = 2 * valSP r c₁ c₂ δ η (eqCapSP1 r c₁ c₂ δ η hReg) :=
  rfl

/-- Capacity reversal sign test $D(x)$ from Proposition 3:
$D(x) = r[\eta(2x) - \eta(x) + x(\eta'(2x) - \eta'(x))]
+ \frac{r^2}{c_2}[\eta(2x)\eta'(2x) - \eta(x)\eta'(x)]$. -/
@[expose]
noncomputable def reversalSignTest (r c₂ : ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * (η (2 * x) - η x + x * (deriv η (2 * x) - deriv η x)) +
    r ^ 2 / c₂ * (η (2 * x) * deriv η (2 * x) - η x * deriv η x)

/-- Definitional equality for `reversalSignTest`. -/
theorem reversalSignTest_def (r c₂ : ℝ) (η : ℝ → ℝ) :
    reversalSignTest r c₂ η =
      fun x ↦
        r * (η (2 * x) - η x + x * (deriv η (2 * x) - deriv η x)) +
          r ^ 2 / c₂ * (η (2 * x) * deriv η (2 * x) - η x * deriv η x) :=
  rfl

/-- Pointwise evaluation of `reversalSignTest`. -/
@[simp]
theorem reversalSignTest_apply (r c₂ : ℝ) (η : ℝ → ℝ) (x : ℝ) :
    reversalSignTest r c₂ η x =
      r * (η (2 * x) - η x + x * (deriv η (2 * x) - deriv η x)) +
        r ^ 2 / c₂ * (η (2 * x) * deriv η (2 * x) - η x * deriv η x) :=
  rfl

/-- Pooling welfare wedge $\Delta_{\mathrm{pool}} = W^*_{\mathrm{NP}} - W^*_{\mathrm{NF}}$
from Proposition 4. -/
@[expose]
noncomputable def welfareWedgePool (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  welfareNP r c₁ c₂ δ η hReg - welfareNF r c₁ c₂ δ η hReg

/-- Definitional equality for `welfareWedgePool`. -/
theorem welfareWedgePool_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareWedgePool r c₁ c₂ δ η hReg =
      welfareNP r c₁ c₂ δ η hReg - welfareNF r c₁ c₂ δ η hReg :=
  rfl

/-- Coordination welfare wedge $\Delta_{\mathrm{coord}} = W^*_{\mathrm{SP}} - W^*_{\mathrm{NP}}$
from Proposition 4. -/
@[expose]
noncomputable def welfareWedgeCoord (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) : ℝ :=
  welfareSP r c₁ c₂ δ η hReg - welfareNP r c₁ c₂ δ η hReg

/-- Definitional equality for `welfareWedgeCoord`. -/
theorem welfareWedgeCoord_def (r c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsRegularExogenous r c₁ c₂ δ η) :
    welfareWedgeCoord r c₁ c₂ δ η hReg =
      welfareSP r c₁ c₂ δ η hReg - welfareNP r c₁ c₂ δ η hReg :=
  rfl

end ExogenousPriceDefs

section EndogenousSharingDefs

/-- Period-0 data-sharing announcement $s_i \in \{S, N\}$. -/
inductive SharingAction : Type
  | share
  | noShare
  deriving DecidableEq, Inhabited

/-- Finite enumeration of `SharingAction`. -/
scoped instance instFintypeSharingAction : Fintype SharingAction where
  elems := {.share, .noShare}
  complete s := by cases s <;> simp

/-- Industry data-sharing architecture $R \in \{P, F\}$ (`pooled` vs `fragmented`). -/
inductive Regime : Type
  | pooled
  | fragmented
  deriving DecidableEq, Inhabited

/-- Finite enumeration of `Regime`. -/
scoped instance instFintypeRegime : Fintype Regime where
  elems := {.pooled, .fragmented}
  complete r := by cases r <;> simp

/-- Period-0 pool-formation rule: the pool forms if and only if
both firms announce `SharingAction.share`. -/
@[expose]
def period0Regime (s₁ s₂ : SharingAction) : Regime :=
  match s₁, s₂ with
  | .share, .share => .pooled
  | _, _ => .fragmented

/-- Definitional equality for `period0Regime`. -/
theorem period0Regime_def :
    period0Regime = fun s₁ s₂ ↦
      match s₁, s₂ with
      | .share, .share => .pooled
      | _, _ => .fragmented :=
  rfl

/-- Pool formation at `(share, share)`. -/
@[simp]
theorem period0Regime_share_share :
    period0Regime .share .share = .pooled :=
  rfl

/-- Fragmentation whenever player 1 plays `noShare`. -/
@[simp]
theorem period0Regime_noShare_left (s₂ : SharingAction) :
    period0Regime .noShare s₂ = .fragmented :=
  rfl

/-- Fragmentation whenever player 2 plays `noShare`. -/
@[simp]
theorem period0Regime_noShare_right (s₁ : SharingAction) :
    period0Regime s₁ .noShare = .fragmented := by
  cases s₁ <;> rfl

/-- Characterization of when the shared data pool forms. -/
@[simp]
theorem period0Regime_eq_pooled_iff (s₁ s₂ : SharingAction) :
    period0Regime s₁ s₂ = .pooled ↔ s₁ = .share ∧ s₂ = .share := by
  cases s₁ <;> cases s₂ <;> simp

/-- Linear inverse demand $P(Q) = a - b Q$. -/
@[expose]
def linearInvDemand (a b Q : ℝ) : ℝ :=
  a - b * Q

/-- Definitional equality for `linearInvDemand`. -/
theorem linearInvDemand_def (a b : ℝ) :
    linearInvDemand a b = fun Q ↦ a - b * Q :=
  rfl

/-- Pointwise evaluation of `linearInvDemand`. -/
@[simp]
theorem linearInvDemand_apply (a b Q : ℝ) :
    linearInvDemand a b Q = a - b * Q :=
  rfl

/-- Firm $i$'s period-2 productivity $\eta_{i,2}$ as a function of period-0 announcements
$(s_1, s_2)$, period-1 capacities $(K_{1,1}, K_{2,1})$, and firm $i$'s own period-1 capacity
$K_{i,1}$. -/
@[expose]
def endoPeriod2Productivity (η : ℝ → ℝ) (s₁ s₂ : SharingAction)
    (K₁₁ K₂₁ K_i1 : ℝ) : ℝ :=
  match period0Regime s₁ s₂ with
  | .pooled => η (K₁₁ + K₂₁)
  | .fragmented => η K_i1

/-- Definitional equality for `endoPeriod2Productivity`. -/
theorem endoPeriod2Productivity_def (η : ℝ → ℝ) :
    endoPeriod2Productivity η = fun s₁ s₂ K₁₁ K₂₁ K_i1 ↦
      match period0Regime s₁ s₂ with
      | .pooled => η (K₁₁ + K₂₁)
      | .fragmented => η K_i1 :=
  rfl

/-- Pooled period-2 productivity under `(share, share)`. -/
@[simp]
theorem endoPeriod2Productivity_share_share (η : ℝ → ℝ) (K₁₁ K₂₁ K_i1 : ℝ) :
    endoPeriod2Productivity η .share .share K₁₁ K₂₁ K_i1 = η (K₁₁ + K₂₁) :=
  rfl

/-- Full two-period discounted profit $\pi_i$ under linear inverse demand $P_t(Q_t) = a - b Q_t$
and endogenous data-sharing announcements $(s_1, s_2)$
(equation (11) in Section 4.1.1, `main.tex`, lines 329–332). -/
@[expose]
noncomputable def endoTwoPeriodProfit (a b c₁ c₂ δ : ℝ) (η : ℝ → ℝ)
    (s₁ s₂ : SharingAction) (K₁₁ K₂₁ K₁₂ K₂₂ : ℝ) : ℝ :=
  let η₁₂ := endoPeriod2Productivity η s₁ s₂ K₁₁ K₂₁ K₁₁
  let η₂₂ := endoPeriod2Productivity η s₁ s₂ K₁₁ K₂₁ K₂₁
  (a - b * (K₁₁ + K₂₁) * η 0) * K₁₁ * η 0 - (c₁ / 2) * K₁₁ ^ 2 +
    δ * ((a - b * (K₁₂ * η₁₂ + K₂₂ * η₂₂)) * K₁₂ * η₁₂ - (c₂ / 2) * (K₁₂ - K₁₁) ^ 2)

/-- Definitional equality for `endoTwoPeriodProfit`. -/
theorem endoTwoPeriodProfit_def (a b c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    endoTwoPeriodProfit a b c₁ c₂ δ η = fun s₁ s₂ K₁₁ K₂₁ K₁₂ K₂₂ ↦
      let η₁₂ := endoPeriod2Productivity η s₁ s₂ K₁₁ K₂₁ K₁₁
      let η₂₂ := endoPeriod2Productivity η s₁ s₂ K₁₁ K₂₁ K₂₁
      (a - b * (K₁₁ + K₂₁) * η 0) * K₁₁ * η 0 - (c₁ / 2) * K₁₁ ^ 2 +
        δ * ((a - b * (K₁₂ * η₁₂ + K₂₂ * η₂₂)) * K₁₂ * η₁₂ - (c₂ / 2) * (K₁₂ - K₁₁) ^ 2) :=
  rfl

/-- Period-2 Cournot subproblem payoff for firm $i$ given rival capacity $K_{j,2}$,
productivities $(\eta_i, \eta_j)$, and own period-1 capacity $K_{i,1}$. -/
@[expose]
noncomputable def cournotPeriod2Profit (a b c₂ η_i η_j K_i1 K_j2 K_i2 : ℝ) : ℝ :=
  (a - b * (η_i * K_i2 + η_j * K_j2)) * (η_i * K_i2) - (c₂ / 2) * (K_i2 - K_i1) ^ 2

/-- Definitional equality for `cournotPeriod2Profit`. -/
theorem cournotPeriod2Profit_def (a b c₂ η_i η_j K_i1 K_j2 : ℝ) :
    cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 = fun K_i2 ↦
      (a - b * (η_i * K_i2 + η_j * K_j2)) * (η_i * K_i2) - (c₂ / 2) * (K_i2 - K_i1) ^ 2 :=
  rfl

/-- Pointwise evaluation of `cournotPeriod2Profit`. -/
@[simp]
theorem cournotPeriod2Profit_apply (a b c₂ η_i η_j K_i1 K_j2 K_i2 : ℝ) :
    cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 K_i2 =
      (a - b * (η_i * K_i2 + η_j * K_j2)) * (η_i * K_i2) - (c₂ / 2) * (K_i2 - K_i1) ^ 2 :=
  rfl

/-- Period-2 Cournot best response $K_{i,2}^{\mathrm{br}}(K_{j,2}; \eta_i, \eta_j, K_{i,1})$
from Lemma 3. -/
@[expose]
noncomputable def cournotPeriod2BR (a b c₂ η_i η_j K_i1 K_j2 : ℝ) : ℝ :=
  max K_i1 ((η_i * (a - b * η_j * K_j2) + c₂ * K_i1) / (2 * b * η_i ^ 2 + c₂))

/-- Definitional equality for `cournotPeriod2BR`. -/
theorem cournotPeriod2BR_def (a b c₂ η_i η_j K_i1 : ℝ) :
    cournotPeriod2BR a b c₂ η_i η_j K_i1 = fun K_j2 ↦
      max K_i1 ((η_i * (a - b * η_j * K_j2) + c₂ * K_i1) / (2 * b * η_i ^ 2 + c₂)) :=
  rfl

/-- Pointwise evaluation of `cournotPeriod2BR`. -/
@[simp]
theorem cournotPeriod2BR_apply (a b c₂ η_i η_j K_i1 K_j2 : ℝ) :
    cournotPeriod2BR a b c₂ η_i η_j K_i1 K_j2 =
      max K_i1 ((η_i * (a - b * η_j * K_j2) + c₂ * K_i1) / (2 * b * η_i ^ 2 + c₂)) :=
  rfl

/-- Symmetric period-2 Cournot equilibrium capacity
$K_2^*(\eta, K_1) = \frac{a\eta + c_2 K_1}{3b\eta^2 + c_2}$
from Lemma 3. -/
@[expose]
noncomputable def cournotPeriod2SymEq (a b c₂ η K₁ : ℝ) : ℝ :=
  (a * η + c₂ * K₁) / (3 * b * η ^ 2 + c₂)

/-- Definitional equality for `cournotPeriod2SymEq`. -/
theorem cournotPeriod2SymEq_def (a b c₂ : ℝ) :
    cournotPeriod2SymEq a b c₂ = fun η K₁ ↦ (a * η + c₂ * K₁) / (3 * b * η ^ 2 + c₂) :=
  rfl

/-- Pointwise evaluation of `cournotPeriod2SymEq`. -/
@[simp]
theorem cournotPeriod2SymEq_apply (a b c₂ η K₁ : ℝ) :
    cournotPeriod2SymEq a b c₂ η K₁ = (a * η + c₂ * K₁) / (3 * b * η ^ 2 + c₂) :=
  rfl

/-- Symmetric reduced period-2 value $v_2(\eta, K_1)$. -/
@[expose]
noncomputable def cournotVal2 (a b c₂ η K₁ : ℝ) : ℝ :=
  let k2 := cournotPeriod2SymEq a b c₂ η K₁
  k2 * η * (a - 2 * b * η * k2) - (c₂ / 2) * (k2 - K₁) ^ 2

/-- Definitional equality for `cournotVal2`. -/
theorem cournotVal2_def (a b c₂ : ℝ) :
    cournotVal2 a b c₂ = fun η K₁ ↦
      let k2 := cournotPeriod2SymEq a b c₂ η K₁
      k2 * η * (a - 2 * b * η * k2) - (c₂ / 2) * (k2 - K₁) ^ 2 :=
  rfl

/-- Pointwise evaluation of `cournotVal2`. -/
@[simp]
theorem cournotVal2_apply (a b c₂ η K₁ : ℝ) :
    cournotVal2 a b c₂ η K₁ =
      cournotPeriod2SymEq a b c₂ η K₁ * η * (a - 2 * b * η * cournotPeriod2SymEq a b c₂ η K₁) -
        (c₂ / 2) * (cournotPeriod2SymEq a b c₂ η K₁ - K₁) ^ 2 :=
  rfl

/-- Regime-dependent symmetric period-2 productivity $\eta^R(K)$:
$\eta^P(K) = \eta(2K)$ and $\eta^F(K) = \eta(K)$. -/
@[expose]
def regimeProductivity (η : ℝ → ℝ) (r : Regime) (K : ℝ) : ℝ :=
  match r with
  | .pooled => η (2 * K)
  | .fragmented => η K

/-- Definitional equality for `regimeProductivity`. -/
theorem regimeProductivity_def (η : ℝ → ℝ) :
    regimeProductivity η = fun r K ↦
      match r with
      | .pooled => η (2 * K)
      | .fragmented => η K :=
  rfl

/-- Pooled regime productivity $\eta^P(K) = \eta(2K)$. -/
@[simp]
theorem regimeProductivity_pooled (η : ℝ → ℝ) (K : ℝ) :
    regimeProductivity η .pooled K = η (2 * K) :=
  rfl

/-- Fragmented regime productivity $\eta^F(K) = \eta(K)$. -/
@[simp]
theorem regimeProductivity_fragmented (η : ℝ → ℝ) (K : ℝ) :
    regimeProductivity η .fragmented K = η K :=
  rfl

/-- Symmetric reduced two-period Cournot payoff $V^R(K)$ under regime $R \in \{P, F\}$. -/
@[expose]
noncomputable def cournotSymVal (a b c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (r : Regime) (K : ℝ) : ℝ :=
  (a - 2 * b * η 0 * K) * K * η 0 - (c₁ / 2) * K ^ 2 +
    δ * cournotVal2 a b c₂ (regimeProductivity η r K) K

/-- Definitional equality for `cournotSymVal`. -/
theorem cournotSymVal_def (a b c₁ c₂ δ : ℝ) (η : ℝ → ℝ) :
    cournotSymVal a b c₁ c₂ δ η = fun r K ↦
      (a - 2 * b * η 0 * K) * K * η 0 - (c₁ / 2) * K ^ 2 +
        δ * cournotVal2 a b c₂ (regimeProductivity η r K) K :=
  rfl

/-- Pointwise evaluation of `cournotSymVal`. -/
@[simp]
theorem cournotSymVal_apply (a b c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (r : Regime) (K : ℝ) :
    cournotSymVal a b c₁ c₂ δ η r K =
      (a - 2 * b * η 0 * K) * K * η 0 - (c₁ / 2) * K ^ 2 +
        δ * cournotVal2 a b c₂ (regimeProductivity η r K) K :=
  rfl

/-- Sustainability of data pooling in period 0: $U^P > U^F$, so
`(share, share)` is a strictly Pareto-dominant Nash equilibrium. -/
@[expose]
def IsSustainablePooling (uP uF : ℝ) : Prop :=
  uF < uP

/-- Definitional equality for `IsSustainablePooling`. -/
theorem isSustainablePooling_def (uP uF : ℝ) :
    IsSustainablePooling uP uF = (uF < uP) :=
  rfl

/-- Logical characterization of `IsSustainablePooling`. -/
@[simp]
theorem isSustainablePooling_iff (uP uF : ℝ) :
    IsSustainablePooling uP uF ↔ uF < uP :=
  Iff.rfl

/-- Two-player normal-form period-0 data-sharing game payoff:
both firms receive `uP` at `(share, share)` and `uF` at the other three action profiles. -/
@[expose]
def period0GamePayoff (uP uF : ℝ) (_ : Fin 2) (s : Fin 2 → SharingAction) : ℝ :=
  match period0Regime (s 0) (s 1) with
  | .pooled => uP
  | .fragmented => uF

/-- Definitional equality for `period0GamePayoff`. -/
theorem period0GamePayoff_def (uP uF : ℝ) :
    period0GamePayoff uP uF = fun _ s ↦
      match period0Regime (s 0) (s 1) with
      | .pooled => uP
      | .fragmented => uF :=
  rfl

/-- Pointwise evaluation of `period0GamePayoff`. -/
@[simp]
theorem period0GamePayoff_apply (uP uF : ℝ) (i : Fin 2) (s : Fin 2 → SharingAction) :
    period0GamePayoff uP uF i s =
      match period0Regime (s 0) (s 1) with
      | .pooled => uP
      | .fragmented => uF :=
  rfl

/-- Period-0 pooling payoff gain $U^P(b) - U^F(b) = \delta [v_2(\eta(2K), K) - v_2(\eta(K), K)]$
in the exogenous period-1 capacity benchmark. -/
@[expose]
noncomputable def exogCapPoolingDiff (a b c₂ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  δ * (cournotVal2 a b c₂ (η (2 * K)) K - cournotVal2 a b c₂ (η K) K)

/-- Definitional equality for `exogCapPoolingDiff`. -/
theorem exogCapPoolingDiff_def (a b c₂ δ : ℝ) (η : ℝ → ℝ) :
    exogCapPoolingDiff a b c₂ δ η = fun K ↦
      δ * (cournotVal2 a b c₂ (η (2 * K)) K - cournotVal2 a b c₂ (η K) K) :=
  rfl

/-- Pointwise evaluation of `exogCapPoolingDiff`. -/
@[simp]
theorem exogCapPoolingDiff_apply (a b c₂ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    exogCapPoolingDiff a b c₂ δ η K =
      δ * (cournotVal2 a b c₂ (η (2 * K)) K - cournotVal2 a b c₂ (η K) K) :=
  rfl

/-- Interior period-2 Cournot condition $b < \frac{a}{3 K \eta(2K)}$
(Assumption 2). -/
@[expose]
def IsInteriorCournot (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) : Prop :=
  b < a / (3 * K * η (2 * K))

/-- Definitional equality for `IsInteriorCournot`. -/
theorem isInteriorCournot_def (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    IsInteriorCournot a b η K = (b < a / (3 * K * η (2 * K))) :=
  rfl

/-- Logical characterization of `IsInteriorCournot`. -/
@[simp]
theorem isInteriorCournot_iff (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    IsInteriorCournot a b η K ↔ b < a / (3 * K * η (2 * K)) :=
  Iff.rfl

/-- Sharing-sustainability demand-slope threshold $b^\star(K) = \frac{a}{2 K (\eta(2K) + \eta(K))}$
from Proposition 5(a). -/
@[expose]
noncomputable def sharingThresholdSlope (a : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  a / (2 * K * (η (2 * K) + η K))

/-- Definitional equality for `sharingThresholdSlope`. -/
theorem sharingThresholdSlope_def (a : ℝ) (η : ℝ → ℝ) :
    sharingThresholdSlope a η = fun K ↦ a / (2 * K * (η (2 * K) + η K)) :=
  rfl

/-- Pointwise evaluation of `sharingThresholdSlope`. -/
@[simp]
theorem sharingThresholdSlope_apply (a : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    sharingThresholdSlope a η K = a / (2 * K * (η (2 * K) + η K)) :=
  rfl

/-- Reduced period-2 value $K \eta (a - 2 b K \eta)$ in the no-expansion limit $c_2 \to \infty$
(`K_2 = K`). -/
@[expose]
def cournotVal2NoExp (a b η K : ℝ) : ℝ :=
  K * η * (a - 2 * b * K * η)

/-- Definitional equality for `cournotVal2NoExp`. -/
theorem cournotVal2NoExp_def (a b : ℝ) :
    cournotVal2NoExp a b = fun η K ↦ K * η * (a - 2 * b * K * η) :=
  rfl

/-- Pointwise evaluation of `cournotVal2NoExp`. -/
@[simp]
theorem cournotVal2NoExp_apply (a b η K : ℝ) :
    cournotVal2NoExp a b η K = K * η * (a - 2 * b * K * η) :=
  rfl

/-- Period-0 pooling payoff gain $U^P - U^F$ in the no-expansion limit $c_2 \to \infty$. -/
@[expose]
def exogCapPoolingDiffNoExp (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  δ * (cournotVal2NoExp a b (η (2 * K)) K - cournotVal2NoExp a b (η K) K)

/-- Definitional equality for `exogCapPoolingDiffNoExp`. -/
theorem exogCapPoolingDiffNoExp_def (a b δ : ℝ) (η : ℝ → ℝ) :
    exogCapPoolingDiffNoExp a b δ η = fun K ↦
      δ * (cournotVal2NoExp a b (η (2 * K)) K - cournotVal2NoExp a b (η K) K) :=
  rfl

/-- Pointwise evaluation of `exogCapPoolingDiffNoExp`. -/
@[simp]
theorem exogCapPoolingDiffNoExp_apply (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    exogCapPoolingDiffNoExp a b δ η K =
      δ * (cournotVal2NoExp a b (η (2 * K)) K - cournotVal2NoExp a b (η K) K) :=
  rfl

/-- Partial derivative $\frac{\partial K_2^*}{\partial \eta}(\eta, K)$ of the symmetric
period-2 Cournot capacity with respect to productivity $\eta$. -/
@[expose]
noncomputable def cournotPeriod2SymEqDerivEta (a b c₂ K η_val : ℝ) : ℝ :=
  (a * (3 * b * η_val ^ 2 + c₂) - (a * η_val + c₂ * K) * (6 * b * η_val)) /
    (3 * b * η_val ^ 2 + c₂) ^ 2

/-- Definitional equality for `cournotPeriod2SymEqDerivEta`. -/
theorem cournotPeriod2SymEqDerivEta_def (a b c₂ K : ℝ) :
    cournotPeriod2SymEqDerivEta a b c₂ K = fun η_val ↦
      (a * (3 * b * η_val ^ 2 + c₂) - (a * η_val + c₂ * K) * (6 * b * η_val)) /
        (3 * b * η_val ^ 2 + c₂) ^ 2 :=
  rfl

/-- Pointwise evaluation of `cournotPeriod2SymEqDerivEta`. -/
@[simp]
theorem cournotPeriod2SymEqDerivEta_apply (a b c₂ K η_val : ℝ) :
    cournotPeriod2SymEqDerivEta a b c₂ K η_val =
      (a * (3 * b * η_val ^ 2 + c₂) - (a * η_val + c₂ * K) * (6 * b * η_val)) /
        (3 * b * η_val ^ 2 + c₂) ^ 2 :=
  rfl

/-- Two-period profit $\pi_i^F(K_i, K_j)$ under fragmentation in the no-expansion limit
$c_2 \to \infty$ (`K_{i,2} = K_i`, equation (22) in Section 4.1.4, `main.tex`, lines 418–421). -/
@[expose]
noncomputable def noExpTwoPeriodProfitF (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K_i K_j : ℝ) : ℝ :=
  (a - b * η 0 * (K_i + K_j)) * K_i * η 0 - (c₁ / 2) * K_i ^ 2 +
    δ * (a - b * (K_i * η K_i + K_j * η K_j)) * K_i * η K_i

/-- Definitional equality for `noExpTwoPeriodProfitF`. -/
theorem noExpTwoPeriodProfitF_def (a b c₁ δ : ℝ) (η : ℝ → ℝ) :
    noExpTwoPeriodProfitF a b c₁ δ η = fun K_i K_j ↦
      (a - b * η 0 * (K_i + K_j)) * K_i * η 0 - (c₁ / 2) * K_i ^ 2 +
        δ * (a - b * (K_i * η K_i + K_j * η K_j)) * K_i * η K_i :=
  rfl

/-- Pointwise evaluation of `noExpTwoPeriodProfitF`. -/
@[simp]
theorem noExpTwoPeriodProfitF_apply (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K_i K_j : ℝ) :
    noExpTwoPeriodProfitF a b c₁ δ η K_i K_j =
      (a - b * η 0 * (K_i + K_j)) * K_i * η 0 - (c₁ / 2) * K_i ^ 2 +
        δ * (a - b * (K_i * η K_i + K_j * η K_j)) * K_i * η K_i :=
  rfl

/-- Two-period profit $\pi_i^P(K_i, K_j)$ under pooling in the no-expansion limit
$c_2 \to \infty$ (`K_{i,2} = K_i`, equation (22) in Section 4.1.4, `main.tex`, lines 418–421). -/
@[expose]
noncomputable def noExpTwoPeriodProfitP (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K_i K_j : ℝ) : ℝ :=
  (a - b * η 0 * (K_i + K_j)) * K_i * η 0 - (c₁ / 2) * K_i ^ 2 +
    δ * (a - b * (K_i + K_j) * η (K_i + K_j)) * K_i * η (K_i + K_j)

/-- Definitional equality for `noExpTwoPeriodProfitP`. -/
theorem noExpTwoPeriodProfitP_def (a b c₁ δ : ℝ) (η : ℝ → ℝ) :
    noExpTwoPeriodProfitP a b c₁ δ η = fun K_i K_j ↦
      (a - b * η 0 * (K_i + K_j)) * K_i * η 0 - (c₁ / 2) * K_i ^ 2 +
        δ * (a - b * (K_i + K_j) * η (K_i + K_j)) * K_i * η (K_i + K_j) :=
  rfl

/-- Pointwise evaluation of `noExpTwoPeriodProfitP`. -/
@[simp]
theorem noExpTwoPeriodProfitP_apply (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K_i K_j : ℝ) :
    noExpTwoPeriodProfitP a b c₁ δ η K_i K_j =
      (a - b * η 0 * (K_i + K_j)) * K_i * η 0 - (c₁ / 2) * K_i ^ 2 +
        δ * (a - b * (K_i + K_j) * η (K_i + K_j)) * K_i * η (K_i + K_j) :=
  rfl

/-- Symmetric evaluation $g^F(K) = (\eta(K) + K \eta'(K))(a - 3 b K \eta(K))$ of the period-2
marginal return under fragmentation. -/
@[expose]
noncomputable def noExpGrad2F (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  (η K + K * deriv η K) * (a - 3 * b * K * η K)

/-- Definitional equality for `noExpGrad2F`. -/
theorem noExpGrad2F_def (a b : ℝ) (η : ℝ → ℝ) :
    noExpGrad2F a b η = fun K ↦ (η K + K * deriv η K) * (a - 3 * b * K * η K) :=
  rfl

/-- Pointwise evaluation of `noExpGrad2F`. -/
@[simp]
theorem noExpGrad2F_apply (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    noExpGrad2F a b η K = (η K + K * deriv η K) * (a - 3 * b * K * η K) :=
  rfl

/-- Symmetric evaluation
$g^P(K) = \eta(2K)(a - 3 b K \eta(2K)) + K \eta'(2K)(a - 4 b K \eta(2K))$ of the period-2
marginal return under pooling. -/
@[expose]
noncomputable def noExpGrad2P (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  η (2 * K) * (a - 3 * b * K * η (2 * K)) + K * deriv η (2 * K) * (a - 4 * b * K * η (2 * K))

/-- Definitional equality for `noExpGrad2P`. -/
theorem noExpGrad2P_def (a b : ℝ) (η : ℝ → ℝ) :
    noExpGrad2P a b η = fun K ↦
      η (2 * K) * (a - 3 * b * K * η (2 * K)) +
        K * deriv η (2 * K) * (a - 4 * b * K * η (2 * K)) :=
  rfl

/-- Pointwise evaluation of `noExpGrad2P`. -/
@[simp]
theorem noExpGrad2P_apply (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    noExpGrad2P a b η K =
      η (2 * K) * (a - 3 * b * K * η (2 * K)) +
        K * deriv η (2 * K) * (a - 4 * b * K * η (2 * K)) :=
  rfl

/-- Symmetric period-1 Cournot--Nash first-order condition $F^F(K)$ under fragmentation
in the $c_2 \to \infty$ benchmark. -/
@[expose]
noncomputable def noExpFocF (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  a * η 0 - (3 * b * η 0 ^ 2 + c₁) * K + δ * noExpGrad2F a b η K

/-- Definitional equality for `noExpFocF`. -/
theorem noExpFocF_def (a b c₁ δ : ℝ) (η : ℝ → ℝ) :
    noExpFocF a b c₁ δ η =
      fun K ↦ a * η 0 - (3 * b * η 0 ^ 2 + c₁) * K + δ * noExpGrad2F a b η K :=
  rfl

/-- Pointwise evaluation of `noExpFocF`. -/
@[simp]
theorem noExpFocF_apply (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    noExpFocF a b c₁ δ η K = a * η 0 - (3 * b * η 0 ^ 2 + c₁) * K + δ * noExpGrad2F a b η K :=
  rfl

/-- Symmetric period-1 Cournot--Nash first-order condition $F^P(K)$ under pooling
in the $c_2 \to \infty$ benchmark. -/
@[expose]
noncomputable def noExpFocP (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  a * η 0 - (3 * b * η 0 ^ 2 + c₁) * K + δ * noExpGrad2P a b η K

/-- Definitional equality for `noExpFocP`. -/
theorem noExpFocP_def (a b c₁ δ : ℝ) (η : ℝ → ℝ) :
    noExpFocP a b c₁ δ η =
      fun K ↦ a * η 0 - (3 * b * η 0 ^ 2 + c₁) * K + δ * noExpGrad2P a b η K :=
  rfl

/-- Pointwise evaluation of `noExpFocP`. -/
@[simp]
theorem noExpFocP_apply (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    noExpFocP a b c₁ δ η K = a * η 0 - (3 * b * η 0 ^ 2 + c₁) * K + δ * noExpGrad2P a b η K :=
  rfl

/-- Period-1 regularity condition in the $c_2 \to \infty$ benchmark
(Assumption 3): $c_1 > 0$, and $F^P, F^F$ are strictly decreasing on
$(0, \infty)$ with unique interior roots $K^P_\star, K^F_\star \in (0, \infty)$. -/
@[expose]
def IsStage1Regular (a b c₁ δ : ℝ) (η : ℝ → ℝ) : Prop :=
  0 < c₁ ∧
  StrictAntiOn (noExpFocP a b c₁ δ η) (Set.Ioi (0 : ℝ)) ∧
  StrictAntiOn (noExpFocF a b c₁ δ η) (Set.Ioi (0 : ℝ)) ∧
  (∃! K, K ∈ Set.Ioi (0 : ℝ) ∧ noExpFocP a b c₁ δ η K = 0) ∧
  (∃! K, K ∈ Set.Ioi (0 : ℝ) ∧ noExpFocF a b c₁ δ η K = 0)

/-- Definitional equality for `IsStage1Regular`. -/
theorem isStage1Regular_def (a b c₁ δ : ℝ) (η : ℝ → ℝ) :
    IsStage1Regular a b c₁ δ η =
      (0 < c₁ ∧
       StrictAntiOn (noExpFocP a b c₁ δ η) (Set.Ioi (0 : ℝ)) ∧
       StrictAntiOn (noExpFocF a b c₁ δ η) (Set.Ioi (0 : ℝ)) ∧
       (∃! K, K ∈ Set.Ioi (0 : ℝ) ∧ noExpFocP a b c₁ δ η K = 0) ∧
       (∃! K, K ∈ Set.Ioi (0 : ℝ) ∧ noExpFocF a b c₁ δ η K = 0)) :=
  rfl

/-- Logical equivalence unfolding `IsStage1Regular`. -/
theorem isStage1Regular_iff (a b c₁ δ : ℝ) (η : ℝ → ℝ) :
    IsStage1Regular a b c₁ δ η ↔
      0 < c₁ ∧
      StrictAntiOn (noExpFocP a b c₁ δ η) (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn (noExpFocF a b c₁ δ η) (Set.Ioi (0 : ℝ)) ∧
      (∃! K, K ∈ Set.Ioi (0 : ℝ) ∧ noExpFocP a b c₁ δ η K = 0) ∧
      (∃! K, K ∈ Set.Ioi (0 : ℝ) ∧ noExpFocF a b c₁ δ η K = 0) :=
  Iff.rfl

/-- Symmetric pooled period-1 Cournot--Nash capacity $K^P_\star$. -/
noncomputable def stage1CapP (a b c₁ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsStage1Regular a b c₁ δ η) : ℝ :=
  Classical.choose hReg.2.2.2.1.exists

/-- Positivity of `stage1CapP`. -/
theorem stage1CapP_pos (a b c₁ δ : ℝ) (η : ℝ → ℝ) (hReg : IsStage1Regular a b c₁ δ η) :
    0 < stage1CapP a b c₁ δ η hReg :=
  (Classical.choose_spec hReg.2.2.2.1.exists).1

/-- First-order root property `noExpFocP ... (stage1CapP ...) = 0`. -/
theorem noExpFocP_stage1CapP (a b c₁ δ : ℝ) (η : ℝ → ℝ) (hReg : IsStage1Regular a b c₁ δ η) :
    noExpFocP a b c₁ δ η (stage1CapP a b c₁ δ η hReg) = 0 :=
  (Classical.choose_spec hReg.2.2.2.1.exists).2

/-- Uniqueness characterization of `stage1CapP` among positive roots of `noExpFocP`. -/
theorem stage1CapP_eq_of_foc_eq_zero (a b c₁ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsStage1Regular a b c₁ δ η) {K : ℝ} (hK : 0 < K)
    (hfoc : noExpFocP a b c₁ δ η K = 0) :
    K = stage1CapP a b c₁ δ η hReg :=
  hReg.2.2.2.1.unique ⟨hK, hfoc⟩ (Classical.choose_spec hReg.2.2.2.1.exists)

/-- Symmetric fragmented period-1 Cournot--Nash capacity $K^F_\star$. -/
noncomputable def stage1CapF (a b c₁ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsStage1Regular a b c₁ δ η) : ℝ :=
  Classical.choose hReg.2.2.2.2.exists

/-- Positivity of `stage1CapF`. -/
theorem stage1CapF_pos (a b c₁ δ : ℝ) (η : ℝ → ℝ) (hReg : IsStage1Regular a b c₁ δ η) :
    0 < stage1CapF a b c₁ δ η hReg :=
  (Classical.choose_spec hReg.2.2.2.2.exists).1

/-- First-order root property `noExpFocF ... (stage1CapF ...) = 0`. -/
theorem noExpFocF_stage1CapF (a b c₁ δ : ℝ) (η : ℝ → ℝ) (hReg : IsStage1Regular a b c₁ δ η) :
    noExpFocF a b c₁ δ η (stage1CapF a b c₁ δ η hReg) = 0 :=
  (Classical.choose_spec hReg.2.2.2.2.exists).2

/-- Uniqueness characterization of `stage1CapF` among positive roots of `noExpFocF`. -/
theorem stage1CapF_eq_of_foc_eq_zero (a b c₁ δ : ℝ) (η : ℝ → ℝ)
    (hReg : IsStage1Regular a b c₁ δ η) {K : ℝ} (hK : 0 < K)
    (hfoc : noExpFocF a b c₁ δ η K = 0) :
    K = stage1CapF a b c₁ δ η hReg :=
  hReg.2.2.2.2.unique ⟨hK, hfoc⟩ (Classical.choose_spec hReg.2.2.2.2.exists)

/-- Baseline component $\Delta_0(K) = a[(\eta(2K) - \eta(K)) + K(\eta'(2K) - \eta'(K))]$
of the capacity-wedge sign test in Proposition 6. -/
@[expose]
noncomputable def wedgeBase (a : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  a * ((η (2 * K) - η K) + K * (deriv η (2 * K) - deriv η K))

/-- Definitional equality for `wedgeBase`. -/
theorem wedgeBase_def (a : ℝ) (η : ℝ → ℝ) :
    wedgeBase a η = fun K ↦ a * ((η (2 * K) - η K) + K * (deriv η (2 * K) - deriv η K)) :=
  rfl

/-- Pointwise evaluation of `wedgeBase`. -/
@[simp]
theorem wedgeBase_apply (a : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    wedgeBase a η K = a * ((η (2 * K) - η K) + K * (deriv η (2 * K) - deriv η K)) :=
  rfl

/-- Competitive correction $\Delta_{\mathrm{comp}}(K)$ in Proposition 6:
$-3 b K (\eta(2K)^2 - \eta(K)^2) - b K^2 (4 \eta(2K)\eta'(2K) - 3 \eta(K)\eta'(K))$. -/
@[expose]
noncomputable def wedgeComp (b : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  -3 * b * K * (η (2 * K) ^ 2 - η K ^ 2) -
    b * K ^ 2 * (4 * η (2 * K) * deriv η (2 * K) - 3 * η K * deriv η K)

/-- Definitional equality for `wedgeComp`. -/
theorem wedgeComp_def (b : ℝ) (η : ℝ → ℝ) :
    wedgeComp b η = fun K ↦
      -3 * b * K * (η (2 * K) ^ 2 - η K ^ 2) -
        b * K ^ 2 * (4 * η (2 * K) * deriv η (2 * K) - 3 * η K * deriv η K) :=
  rfl

/-- Pointwise evaluation of `wedgeComp`. -/
@[simp]
theorem wedgeComp_apply (b : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    wedgeComp b η K =
      -3 * b * K * (η (2 * K) ^ 2 - η K ^ 2) -
        b * K ^ 2 * (4 * η (2 * K) * deriv η (2 * K) - 3 * η K * deriv η K) :=
  rfl

/-- Total capacity-wedge sign test $\Delta(K) = \Delta_0(K) + \Delta_{\mathrm{comp}}(K)$
from Proposition 6. -/
@[expose]
noncomputable def wedgeTotal (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  wedgeBase a η K + wedgeComp b η K

/-- Definitional equality for `wedgeTotal`. -/
theorem wedgeTotal_def (a b : ℝ) (η : ℝ → ℝ) :
    wedgeTotal a b η = fun K ↦ wedgeBase a η K + wedgeComp b η K :=
  rfl

/-- Pointwise evaluation of `wedgeTotal`. -/
@[simp]
theorem wedgeTotal_apply (a b : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    wedgeTotal a b η K = wedgeBase a η K + wedgeComp b η K :=
  rfl

end EndogenousSharingDefs

section GeneralDemandDefs

/-- Total industry revenue $T(Q) = Q \cdot P(Q)$. -/
@[expose]
def totalIndustryRevenue (P : ℝ → ℝ) (Q : ℝ) : ℝ :=
  Q * P Q

/-- Definitional equality for `totalIndustryRevenue`. -/
theorem totalIndustryRevenue_def (P : ℝ → ℝ) :
    totalIndustryRevenue P = fun Q ↦ Q * P Q :=
  rfl

/-- Pointwise evaluation of `totalIndustryRevenue`. -/
@[simp]
theorem totalIndustryRevenue_apply (P : ℝ → ℝ) (Q : ℝ) :
    totalIndustryRevenue P Q = Q * P Q :=
  rfl

/-- Per-firm reduced period-2 value $v_2(\eta, K) = P(2 K \eta) \cdot K \eta$ under general
inverse demand $P$ with exogenous period-1 capacity $K$ and no period-2 expansion. -/
@[expose]
def generalVal2NoExp (P : ℝ → ℝ) (η_val K : ℝ) : ℝ :=
  P (2 * K * η_val) * (K * η_val)

/-- Definitional equality for `generalVal2NoExp`. -/
theorem generalVal2NoExp_def (P : ℝ → ℝ) :
    generalVal2NoExp P = fun η_val K ↦ P (2 * K * η_val) * (K * η_val) :=
  rfl

/-- Pointwise evaluation of `generalVal2NoExp`. -/
@[simp]
theorem generalVal2NoExp_apply (P : ℝ → ℝ) (η_val K : ℝ) :
    generalVal2NoExp P η_val K = P (2 * K * η_val) * (K * η_val) :=
  rfl

/-- Period-0 pooling payoff gain $U^P - U^F = \delta [v_2(\eta(2K), K) - v_2(\eta(K), K)]$
under general inverse demand $P$. -/
@[expose]
def generalExogCapPoolingDiff (P : ℝ → ℝ) (δ : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  δ * (generalVal2NoExp P (η (2 * K)) K - generalVal2NoExp P (η K) K)

/-- Definitional equality for `generalExogCapPoolingDiff`. -/
theorem generalExogCapPoolingDiff_def (P : ℝ → ℝ) (δ : ℝ) (η : ℝ → ℝ) :
    generalExogCapPoolingDiff P δ η = fun K ↦
      δ * (generalVal2NoExp P (η (2 * K)) K - generalVal2NoExp P (η K) K) :=
  rfl

/-- Pointwise evaluation of `generalExogCapPoolingDiff`. -/
@[simp]
theorem generalExogCapPoolingDiff_apply (P : ℝ → ℝ) (δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    generalExogCapPoolingDiff P δ η K =
      δ * (generalVal2NoExp P (η (2 * K)) K - generalVal2NoExp P (η K) K) :=
  rfl

/-- Local price elasticity of industry demand $\varepsilon_D(Q) = -\frac{P(Q)}{Q P'(Q)}$. -/
@[expose]
noncomputable def localDemandElasticity (P : ℝ → ℝ) (Q : ℝ) : ℝ :=
  -P Q / (Q * deriv P Q)

/-- Definitional equality for `localDemandElasticity`. -/
theorem localDemandElasticity_def (P : ℝ → ℝ) :
    localDemandElasticity P = fun Q ↦ -P Q / (Q * deriv P Q) :=
  rfl

/-- Pointwise evaluation of `localDemandElasticity`. -/
@[simp]
theorem localDemandElasticity_apply (P : ℝ → ℝ) (Q : ℝ) :
    localDemandElasticity P Q = -P Q / (Q * deriv P Q) :=
  rfl

/-- Isoelastic (constant-elasticity) inverse demand $P(Q) = A Q^{-1/\varepsilon}$. -/
@[expose]
noncomputable def isoelasticInvDemand (A ε Q : ℝ) : ℝ :=
  A * Q ^ (-(1 / ε))

/-- Definitional equality for `isoelasticInvDemand`. -/
theorem isoelasticInvDemand_def (A ε : ℝ) :
    isoelasticInvDemand A ε = fun Q ↦ A * Q ^ (-(1 / ε)) :=
  rfl

/-- Pointwise evaluation of `isoelasticInvDemand`. -/
@[simp]
theorem isoelasticInvDemand_apply (A ε Q : ℝ) :
    isoelasticInvDemand A ε Q = A * Q ^ (-(1 / ε)) :=
  rfl

/-- Rational inverse demand $P(Q) = \frac{a}{1 + k Q}$ labeled "Logit" in Figures 1 and 2
(`fig_sim_paths.png` and `fig_sim_competition.png`, `main.tex`, lines 500–523). This rational
curve is strictly convex and elastic everywhere on $(0, \infty)$; see `saturatingLogitInvDemand`
for the ceiling-saturating S-shaped binary logit inverse demand matching the qualitative prose
in Section 5 (`main.tex`, line 493). -/
@[expose]
noncomputable def logitInvDemand (a k Q : ℝ) : ℝ :=
  a / (1 + k * Q)

/-- Definitional equality for `logitInvDemand`. -/
theorem logitInvDemand_def (a k : ℝ) :
    logitInvDemand a k = fun Q ↦ a / (1 + k * Q) :=
  rfl

/-- Pointwise evaluation of `logitInvDemand`. -/
@[simp]
theorem logitInvDemand_apply (a k Q : ℝ) :
    logitInvDemand a k Q = a / (1 + k * Q) :=
  rfl

/-- Ceiling-saturating binary logit inverse demand
$P(Q) = p_0 + \frac{1}{\beta} \ln\!\left(\frac{M - Q}{Q}\right)$ on $Q \in (0, M)$,
inverting the S-shaped direct logit demand $Q(P) = \frac{M}{1 + e^{\beta(P - p_0)}}$ with market
ceiling $M > 0$, midpoint price $p_0$, and price sensitivity $\beta > 0$ (formalizing the
qualitative S-shaped maturing-market description in Section 5, `main.tex`, line 493). -/
@[expose]
noncomputable def saturatingLogitInvDemand (M p₀ β Q : ℝ) : ℝ :=
  p₀ + (1 / β) * Real.log ((M - Q) / Q)

/-- Definitional equality for `saturatingLogitInvDemand`. -/
theorem saturatingLogitInvDemand_def (M p₀ β : ℝ) :
    saturatingLogitInvDemand M p₀ β = fun Q ↦ p₀ + (1 / β) * Real.log ((M - Q) / Q) :=
  rfl

/-- Pointwise evaluation of `saturatingLogitInvDemand`. -/
@[simp]
theorem saturatingLogitInvDemand_apply (M p₀ β Q : ℝ) :
    saturatingLogitInvDemand M p₀ β Q = p₀ + (1 / β) * Real.log ((M - Q) / Q) :=
  rfl

/-- Convex (exponential capacity-limited) inverse demand $P(Q) = a e^{-\beta Q}$. -/
@[expose]
noncomputable def convexInvDemand (a β Q : ℝ) : ℝ :=
  a * Real.exp (-β * Q)

/-- Definitional equality for `convexInvDemand`. -/
theorem convexInvDemand_def (a β : ℝ) :
    convexInvDemand a β = fun Q ↦ a * Real.exp (-β * Q) :=
  rfl

/-- Pointwise evaluation of `convexInvDemand`. -/
@[simp]
theorem convexInvDemand_apply (a β Q : ℝ) :
    convexInvDemand a β Q = a * Real.exp (-β * Q) :=
  rfl

/-- Symmetric $n$-firm period-2 Cournot equilibrium capacity
$K_2^*(n, \eta, K_1) = \frac{a\eta + c_2 K_1}{(n + 1) b \eta^2 + c_2}$. -/
@[expose]
noncomputable def cournotPeriod2SymEqMulti (n : ℕ) (a b c₂ η K₁ : ℝ) : ℝ :=
  (a * η + c₂ * K₁) / (((n : ℝ) + 1) * b * η ^ 2 + c₂)

/-- Definitional equality for `cournotPeriod2SymEqMulti`. -/
theorem cournotPeriod2SymEqMulti_def (n : ℕ) (a b c₂ : ℝ) :
    cournotPeriod2SymEqMulti n a b c₂ =
      fun η K₁ ↦ (a * η + c₂ * K₁) / (((n : ℝ) + 1) * b * η ^ 2 + c₂) :=
  rfl

/-- Pointwise evaluation of `cournotPeriod2SymEqMulti`. -/
@[simp]
theorem cournotPeriod2SymEqMulti_apply (n : ℕ) (a b c₂ η K₁ : ℝ) :
    cournotPeriod2SymEqMulti n a b c₂ η K₁ =
      (a * η + c₂ * K₁) / (((n : ℝ) + 1) * b * η ^ 2 + c₂) :=
  rfl

/-- Sharing-sustainability demand-slope threshold
$b^\star(n, K) = \frac{a}{n K (\eta(n K) + \eta(K))}$ for $n$-firm Cournot competition in the
exogenous period-1 capacity, no-expansion benchmark. -/
@[expose]
noncomputable def sharingThresholdSlopeMulti (n : ℕ) (a : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  a / ((n : ℝ) * K * (η ((n : ℝ) * K) + η K))

/-- Definitional equality for `sharingThresholdSlopeMulti`. -/
theorem sharingThresholdSlopeMulti_def (n : ℕ) (a : ℝ) (η : ℝ → ℝ) :
    sharingThresholdSlopeMulti n a η = fun K ↦ a / ((n : ℝ) * K * (η ((n : ℝ) * K) + η K)) :=
  rfl

/-- Pointwise evaluation of `sharingThresholdSlopeMulti`. -/
@[simp]
theorem sharingThresholdSlopeMulti_apply (n : ℕ) (a : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    sharingThresholdSlopeMulti n a η K = a / ((n : ℝ) * K * (η ((n : ℝ) * K) + η K)) :=
  rfl

/-- Canonical saturating learning curve $\eta_{\mathrm{sat}}(N) = 1 + \frac{N}{1 + N}$ on
$[0, \infty)$ ($C^\infty$, strictly increasing, strictly concave, bounded in $[1, 2)$). -/
@[expose]
noncomputable def saturatingLearningCurve (N : ℝ) : ℝ :=
  1 + N / (1 + N)

/-- Definitional equality for `saturatingLearningCurve`. -/
theorem saturatingLearningCurve_def :
    saturatingLearningCurve = fun N ↦ 1 + N / (1 + N) :=
  rfl

/-- Pointwise evaluation of `saturatingLearningCurve`. -/
@[simp]
theorem saturatingLearningCurve_apply (N : ℝ) :
    saturatingLearningCurve N = 1 + N / (1 + N) :=
  rfl

/-- The canonical saturating learning curve $\eta_{\mathrm{sat}}(N) = 1 + \frac{N}{1 + N}$ is
strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_saturatingLearningCurve :
    StrictMonoOn saturatingLearningCurve (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [saturatingLearningCurve_apply]
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hdiff : (1 + y / (1 + y)) - (1 + x / (1 + x)) = (y - x) / ((1 + x) * (1 + y)) := by
    field_simp [hx1.ne', hy1.ne']
    ring
  have hpos : 0 < (y - x) / ((1 + x) * (1 + y)) :=
    div_pos (sub_pos.mpr hxy) (mul_pos hx1 hy1)
  linarith

/-- The canonical saturating learning curve $\eta_{\mathrm{sat}}(N) = 1 + \frac{N}{1 + N}$ is
strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_saturatingLearningCurve :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) saturatingLearningCurve := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul, saturatingLearningCurve_apply]
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hcomb : 0 < 1 + (t₁ * x + t₂ * y) := by nlinarith
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hid : (1 + (t₁ * x + t₂ * y) / (1 + (t₁ * x + t₂ * y))) -
      (t₁ * (1 + x / (1 + x)) + t₂ * (1 + y / (1 + y))) =
      t₁ * t₂ * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (t₁ * x + t₂ * y))) := by
    have ht₂_eq : t₂ = 1 - t₁ := by linarith
    subst ht₂_eq
    field_simp [hx1.ne', hy1.ne', hcomb.ne']
    ring
  have hpos : 0 < t₁ * t₂ * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (t₁ * x + t₂ * y))) :=
    div_pos (mul_pos (mul_pos ht₁ ht₂) (sq_pos_of_ne_zero hne))
      (mul_pos (mul_pos hx1 hy1) hcomb)
  linarith

end GeneralDemandDefs

end Papers.arxiv_2607_00168
