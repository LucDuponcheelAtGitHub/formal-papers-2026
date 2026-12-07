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

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2607_00168.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Endogenous Data Sharing under Linear Inverse Demand

Formalization of Section 4.1 of Tong and Manea (`arXiv:2607.00168v1`),
analyzing downstream Cournot competition with endogenous period-0 data-sharing decisions under
linear inverse demand $P_t(Q_t) = a - b Q_t$:

1. **Period-2 Cournot subgame**:
   - Constrained best-response characterization `cournotPeriod2BR` on $[K_{i,1}, \infty)$
     (`cournotPeriod2BR_ge`, `isMaxOn_cournotPeriod2Profit_cournotPeriod2BR`,
     `eq_cournotPeriod2BR_of_isMaxOn`), game-theoretic bridge `isBestResponseOn_cournotPeriod2BR`,
     slack irreversibility `cournotPeriod2SymEq_gt`, and uniqueness of the symmetric Cournot
     equilibrium `cournotPeriod2SymEq_fixedPoint`, `eq_cournotPeriod2SymEq_of_fixedPoint`, and
     `eq_cournotPeriod2SymEq_of_pair_bestResponse`.
2. **Period-0 data-sharing game**:
   - Universal stability of `(noShare, noShare)` (`isNashEquilibrium_period0_noShare`),
     threshold condition for `(share, share)` (`isNashEquilibrium_period0_share_iff`), and Pareto
     dominance under `IsSustainablePooling` (`pareto_dominates_of_isSustainablePooling`).
3. **Exogenous period-1 capacity benchmark and sustainability threshold**:
   - Nonemptiness of the interior Cournot interval below $a / (3 K \eta(2K))$
     (`sharingThresholdSlope_lt_interior_bound`).
   - Part (a): no-expansion limit $c_2 \to \infty$ (`tendsto_cournotVal2_atTop_c2`,
     `tendsto_exogCapPoolingDiff_atTop_c2`) and closed-form threshold
     `exogCapPoolingDiffNoExp_pos_iff`.
   - Part (b): positivity near $b = 0$ (`exogCapPoolingDiff_zero_pos`,
     `eventually_exogCapPoolingDiff_pos_nhdsWithin_zero`), negative slope at $b = 0$
     (`hasDerivAt_exogCapPoolingDiff_zero`, `deriv_exogCapPoolingDiff_zero_neg`,
     `exists_strictAntiOn_exogCapPoolingDiff_Icc`), and the envelope decomposition
     (`hasDerivAt_cournotPeriod2SymEq_eta`, `hasDerivAt_cournotVal2_eta`).
4. **Endogenous period-1 capacity and capacity-wedge sign test**:
   - Period-1 first-order conditions from asymmetric two-period profits
     (`hasDerivAt_noExpTwoPeriodProfitF_left`, `hasDerivAt_noExpTwoPeriodProfitP_left`), additive
     wedge decomposition `noExpFocP_sub_noExpFocF`, three-way equilibrium capacity comparison
     (`stage1CapP_gt_stage1CapF_iff`, `stage1CapP_eq_stage1CapF_iff`,
     `stage1CapP_lt_stage1CapF_iff`), baseline sign indeterminacy on `saturatingLearningCurve`,
     and slope-persistence negativity (`wedgeComp_first_term_neg`,
     `wedgeComp_neg_of_slope_persistence`, `wedgeTotal_lt_wedgeBase_of_slope_persistence`).
5. **Intended-domain instantiations**:
   - Concrete witnesses establishing joint satisfiability of `IsInteriorCournot` and
     `IsStage1Regular` on `saturatingLearningCurve`.

## Main declarations

- `Papers.arxiv_2607_00168.isMaxOn_cournotPeriod2Profit_cournotPeriod2BR`,
  `Papers.arxiv_2607_00168.isBestResponseOn_cournotPeriod2BR`,
  `Papers.arxiv_2607_00168.cournotPeriod2SymEq_fixedPoint`,
  `Papers.arxiv_2607_00168.eq_cournotPeriod2SymEq_of_pair_bestResponse`.
- `Papers.arxiv_2607_00168.isNashEquilibrium_period0_noShare`,
  `Papers.arxiv_2607_00168.isNashEquilibrium_period0_share_iff`,
  `Papers.arxiv_2607_00168.pareto_dominates_of_isSustainablePooling`.
- `Papers.arxiv_2607_00168.sharingThresholdSlope_lt_interior_bound`,
  `Papers.arxiv_2607_00168.tendsto_exogCapPoolingDiff_atTop_c2`,
  `Papers.arxiv_2607_00168.exogCapPoolingDiffNoExp_pos_iff`,
  `Papers.arxiv_2607_00168.exogCapPoolingDiff_zero_pos`,
  `Papers.arxiv_2607_00168.hasDerivAt_exogCapPoolingDiff_zero`,
  `Papers.arxiv_2607_00168.exists_strictAntiOn_exogCapPoolingDiff_Icc`,
  `Papers.arxiv_2607_00168.hasDerivAt_cournotVal2_eta`.
- `Papers.arxiv_2607_00168.noExpFocP_sub_noExpFocF`,
  `Papers.arxiv_2607_00168.stage1CapP_gt_stage1CapF_iff`,
  `Papers.arxiv_2607_00168.wedgeComp_neg_of_slope_persistence`,
  `Papers.arxiv_2607_00168.isInteriorCournot_benchmark`,
  `Papers.arxiv_2607_00168.isStage1Regular_benchmark`.

## Source correspondence

- Section 4.1.1 (Setup, `main.tex`, lines 301–376):
  period-0 sharing game and period-2 Cournot subgame setup.
- Lemma 3 (`main.tex`, lines 338–349 and 600–608):
  period-2 Cournot best response and symmetric equilibrium.
- Section 4.1.3 and Proposition 5 (`main.tex`, lines 377–412 and 653–680):
  exogenous period-1 capacity benchmark and sharing-sustainability threshold.
- Section 4.1.4 and Proposition 6 (`main.tex`, lines 413–457 and 682–691):
  endogenous period-1 capacity benchmark and capacity-wedge sign test.

## Formalization Notes

- `exists_strictMono_strictConcave_wedgeBase_pos_and_neg` explicitly includes boundedness and
  $C^2$ differentiability on $(0, \infty)$ alongside strict monotonicity and strict concavity so
  the derivatives in `wedgeBase` are non-vacuously realized.
-/

public section

namespace Papers.arxiv_2607_00168

section Period2Cournot

/-- Quadratic difference identity for the period-2 Cournot profit objective around its
unconstrained stationary point. -/
private lemma cournotPeriod2Profit_sub_eq (a b c₂ η_i η_j K_i1 K_j2 x y : ℝ)
    (hden : 2 * b * η_i ^ 2 + c₂ ≠ 0) :
    cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 y -
      cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 x =
      ((2 * b * η_i ^ 2 + c₂) / 2) *
        ((x - (η_i * (a - b * η_j * K_j2) + c₂ * K_i1) / (2 * b * η_i ^ 2 + c₂)) ^ 2 -
         (y - (η_i * (a - b * η_j * K_j2) + c₂ * K_i1) / (2 * b * η_i ^ 2 + c₂)) ^ 2) := by
  simp only [cournotPeriod2Profit_apply]
  set D := 2 * b * η_i ^ 2 + c₂
  have hD : D ≠ 0 := hden
  field_simp [hD]
  ring

/-- The period-2 Cournot best response respects the capacity irreversibility constraint
$K_{i,1} \le K_{i,2}^{\mathrm{br}}$. -/
theorem cournotPeriod2BR_ge (a b c₂ η_i η_j K_i1 K_j2 : ℝ) :
    K_i1 ≤ cournotPeriod2BR a b c₂ η_i η_j K_i1 K_j2 := by
  rw [cournotPeriod2BR_apply]
  exact le_max_left _ _

/-- Period-2 Cournot best response maximizes `cournotPeriod2Profit` over the irreversible
capacity region $[K_{i,1}, \infty)$ whenever $b \ge 0$ and $c_2 > 0$. -/
theorem isMaxOn_cournotPeriod2Profit_cournotPeriod2BR {b c₂ : ℝ} (hb : 0 ≤ b) (hc₂ : 0 < c₂)
    (a η_i η_j K_i1 K_j2 : ℝ) :
    IsMaxOn (cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2) (Set.Ici K_i1)
      (cournotPeriod2BR a b c₂ η_i η_j K_i1 K_j2) := by
  intro x hx
  have hden_pos : 0 < 2 * b * η_i ^ 2 + c₂ := by positivity
  let x₀ := (η_i * (a - b * η_j * K_j2) + c₂ * K_i1) / (2 * b * η_i ^ 2 + c₂)
  have hdiff : cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 (max K_i1 x₀) -
      cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 x =
      ((2 * b * η_i ^ 2 + c₂) / 2) * ((x - x₀) ^ 2 - (max K_i1 x₀ - x₀) ^ 2) :=
    cournotPeriod2Profit_sub_eq a b c₂ η_i η_j K_i1 K_j2 x (max K_i1 x₀) hden_pos.ne'
  rw [cournotPeriod2BR_apply]
  change cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 x ≤
    cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 (max K_i1 x₀)
  change K_i1 ≤ x at hx
  have hsq : (max K_i1 x₀ - x₀) ^ 2 ≤ (x - x₀) ^ 2 := by
    by_cases hle : K_i1 ≤ x₀
    · rw [max_eq_right hle, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · push Not at hle
      rw [max_eq_left hle.le]
      have h1 : 0 ≤ K_i1 - x₀ := by linarith
      have h2 : K_i1 - x₀ ≤ x - x₀ := by linarith
      nlinarith
  have hnonneg : 0 ≤ ((2 * b * η_i ^ 2 + c₂) / 2) * ((x - x₀) ^ 2 - (max K_i1 x₀ - x₀) ^ 2) :=
    mul_nonneg (half_pos hden_pos).le (sub_nonneg.mpr hsq)
  linarith

/-- Uniqueness of the period-2 Cournot best response on $[K_{i,1}, \infty)$ when $b \ge 0$ and
$c_2 > 0$. -/
theorem eq_cournotPeriod2BR_of_isMaxOn {b c₂ x : ℝ} (hb : 0 ≤ b) (hc₂ : 0 < c₂)
    (a η_i η_j K_i1 K_j2 : ℝ) (hx_mem : x ∈ Set.Ici K_i1)
    (hx : IsMaxOn (cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2) (Set.Ici K_i1) x) :
    x = cournotPeriod2BR a b c₂ η_i η_j K_i1 K_j2 := by
  have hden_pos : 0 < 2 * b * η_i ^ 2 + c₂ := by positivity
  let x₀ := (η_i * (a - b * η_j * K_j2) + c₂ * K_i1) / (2 * b * η_i ^ 2 + c₂)
  have hmax : cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 x ≤
      cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 (max K_i1 x₀) := by
    have h := isMaxOn_cournotPeriod2Profit_cournotPeriod2BR hb hc₂ a η_i η_j K_i1 K_j2 hx_mem
    rw [cournotPeriod2BR_apply] at h
    exact h
  have hge : cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 (max K_i1 x₀) ≤
      cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 x := by
    have h := hx (cournotPeriod2BR_ge a b c₂ η_i η_j K_i1 K_j2)
    rw [cournotPeriod2BR_apply] at h
    exact h
  have hdiff : cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 (max K_i1 x₀) -
      cournotPeriod2Profit a b c₂ η_i η_j K_i1 K_j2 x =
      ((2 * b * η_i ^ 2 + c₂) / 2) * ((x - x₀) ^ 2 - (max K_i1 x₀ - x₀) ^ 2) :=
    cournotPeriod2Profit_sub_eq a b c₂ η_i η_j K_i1 K_j2 x (max K_i1 x₀) hden_pos.ne'
  rw [cournotPeriod2BR_apply]
  change x = max K_i1 x₀
  have hzero : ((2 * b * η_i ^ 2 + c₂) / 2) * ((x - x₀) ^ 2 - (max K_i1 x₀ - x₀) ^ 2) = 0 := by
    linarith
  have hsq : (x - x₀) ^ 2 = (max K_i1 x₀ - x₀) ^ 2 := by
    rcases mul_eq_zero.mp hzero with hpos | hsub
    · linarith
    · linarith
  change K_i1 ≤ x at hx_mem
  by_cases hle : K_i1 ≤ x₀
  · rw [max_eq_right hle, sub_self, zero_pow two_ne_zero] at hsq
    have hx0 : x - x₀ = 0 := sq_eq_zero_iff.mp hsq
    rw [max_eq_right hle]
    linarith
  · push Not at hle
    rw [max_eq_left hle.le] at hsq ⊢
    have hsum : 0 < (x - x₀) + (K_i1 - x₀) := by linarith
    have hprod : (x - K_i1) * ((x - x₀) + (K_i1 - x₀)) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hprod with hxk | hcontra
    · linarith
    · linarith

/-- Two-player period-2 Cournot subgame payoff profile on `Fin 2`. -/
@[expose] noncomputable def cournotPeriod2GamePayoff (a b c₂ : ℝ) (η_vec K₁ : Fin 2 → ℝ)
    (i : Fin 2) (K₂ : Fin 2 → ℝ) : ℝ :=
  cournotPeriod2Profit a b c₂ (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i)) (K₂ i)

/-- Definitional equality for `cournotPeriod2GamePayoff`. -/
theorem cournotPeriod2GamePayoff_def (a b c₂ : ℝ) (η_vec K₁ : Fin 2 → ℝ) :
    cournotPeriod2GamePayoff a b c₂ η_vec K₁ = fun i K₂ ↦
      cournotPeriod2Profit a b c₂ (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i)) (K₂ i) :=
  rfl

/-- Pointwise evaluation of `cournotPeriod2GamePayoff`. -/
@[simp]
theorem cournotPeriod2GamePayoff_apply (a b c₂ : ℝ) (η_vec K₁ : Fin 2 → ℝ)
    (i : Fin 2) (K₂ : Fin 2 → ℝ) :
    cournotPeriod2GamePayoff a b c₂ η_vec K₁ i K₂ =
      cournotPeriod2Profit a b c₂ (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i)) (K₂ i) :=
  rfl

/-- Rival index `1 - i` is distinct from `i` on `Fin 2`. -/
private lemma fin2_one_sub_ne (i : Fin 2) : (1 - i) ≠ i := by
  fin_cases i <;> decide

/-- Game-theoretic best-response bridge for the period-2 Cournot subgame on `Fin 2`. -/
theorem isBestResponseOn_cournotPeriod2BR {b c₂ : ℝ} (hb : 0 ≤ b) (hc₂ : 0 < c₂)
    (a : ℝ) (η_vec K₁ : Fin 2 → ℝ) (i : Fin 2) (K₂ : Fin 2 → ℝ) :
    GameTheory.IsBestResponseOn (fun j ↦ Set.Ici (K₁ j))
      (cournotPeriod2GamePayoff a b c₂ η_vec K₁) i K₂
      (cournotPeriod2BR a b c₂ (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i))) := by
  rw [GameTheory.isBestResponseOn_iff]
  refine ⟨cournotPeriod2BR_ge a b c₂ (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i)), fun z hz ↦ ?_⟩
  simp only [cournotPeriod2GamePayoff_apply, Function.update_self,
    Function.update_of_ne (fin2_one_sub_ne i)]
  exact isMaxOn_cournotPeriod2Profit_cournotPeriod2BR hb hc₂
    a (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i)) hz

/-- Characterization of constrained best responses in the two-player period-2 Cournot subgame. -/
theorem isBestResponseOn_cournotPeriod2Game_iff {b c₂ y : ℝ} (hb : 0 ≤ b) (hc₂ : 0 < c₂)
    (a : ℝ) (η_vec K₁ : Fin 2 → ℝ) (i : Fin 2) (K₂ : Fin 2 → ℝ) :
    GameTheory.IsBestResponseOn (fun j ↦ Set.Ici (K₁ j))
      (cournotPeriod2GamePayoff a b c₂ η_vec K₁) i K₂ y ↔
      y = cournotPeriod2BR a b c₂ (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i)) := by
  constructor
  · intro hbr
    rw [GameTheory.isBestResponseOn_iff] at hbr
    refine eq_cournotPeriod2BR_of_isMaxOn hb hc₂ a (η_vec i) (η_vec (1 - i)) (K₁ i) (K₂ (1 - i))
      hbr.1 fun z hz ↦ ?_
    have hle := hbr.2 z hz
    simp only [cournotPeriod2GamePayoff_apply, Function.update_self,
      Function.update_of_ne (fin2_one_sub_ne i)] at hle
    exact hle
  · rintro rfl
    exact isBestResponseOn_cournotPeriod2BR hb hc₂ a η_vec K₁ i K₂

/-- Under the interior Cournot condition $a > 3 b \eta K_1$ with $b \ge 0$, $c_2 > 0$, and
$\eta > 0$, the symmetric period-2 Cournot equilibrium strictly exceeds $K_1$. -/
theorem cournotPeriod2SymEq_gt {a b c₂ η K₁ : ℝ} (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hint : 3 * b * η * K₁ < a) :
    K₁ < cournotPeriod2SymEq a b c₂ η K₁ := by
  rw [cournotPeriod2SymEq_apply]
  have hden : 0 < 3 * b * η ^ 2 + c₂ := by positivity
  rw [lt_div_iff₀ hden]
  have hgap : 0 < η * (a - 3 * b * η * K₁) := mul_pos hη (sub_pos.mpr hint)
  linarith [show K₁ * (3 * b * η ^ 2 + c₂) + η * (a - 3 * b * η * K₁) = a * η + c₂ * K₁ by ring]

/-- The symmetric period-2 Cournot capacity is a fixed point of `cournotPeriod2BR` under
$a > 3 b \eta K_1$, $b \ge 0$, $c_2 > 0$, and $\eta > 0$. -/
theorem cournotPeriod2SymEq_fixedPoint {a b c₂ η K₁ : ℝ} (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hint : 3 * b * η * K₁ < a) :
    cournotPeriod2BR a b c₂ η η K₁ (cournotPeriod2SymEq a b c₂ η K₁) =
      cournotPeriod2SymEq a b c₂ η K₁ := by
  have hgt := cournotPeriod2SymEq_gt hb hc₂ hη hint
  have hden1 : 0 < 2 * b * η ^ 2 + c₂ := by positivity
  have hden2 : 0 < 3 * b * η ^ 2 + c₂ := by positivity
  have hEq : (η * (a - b * η * cournotPeriod2SymEq a b c₂ η K₁) + c₂ * K₁) /
      (2 * b * η ^ 2 + c₂) = cournotPeriod2SymEq a b c₂ η K₁ := by
    rw [cournotPeriod2SymEq_apply]
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [cournotPeriod2BR_apply, max_eq_right (hgt.le.trans hEq.symm.le), hEq]

/-- Helper ruling out a boundary-interior asymmetric best-response pair when $a > 3 b \eta K_1$. -/
private lemma not_bestResponse_boundary_interior {a b c₂ η K₁ K_i : ℝ}
    (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η) (hint : 3 * b * η * K₁ < a)
    (h1_le : (η * (a - b * η * K_i) + c₂ * K₁) / (2 * b * η ^ 2 + c₂) ≤ K₁)
    (h2 : K_i = (η * (a - b * η * K₁) + c₂ * K₁) / (2 * b * η ^ 2 + c₂)) : False := by
  have hden1 : 0 < 2 * b * η ^ 2 + c₂ := by positivity
  have hgap : 0 < η * (a - 3 * b * η * K₁) := mul_pos hη (sub_pos.mpr hint)
  rw [div_le_iff₀ hden1] at h1_le
  have hki : K_i * (2 * b * η ^ 2 + c₂) = η * (a - b * η * K₁) + c₂ * K₁ := by
    rw [h2, div_mul_cancel₀ _ hden1.ne']
  have hdiff : (K_i - K₁) * (2 * b * η ^ 2 + c₂) = η * (a - 3 * b * η * K₁) := by
    linarith [show K_i * (2 * b * η ^ 2 + c₂) - K₁ * (2 * b * η ^ 2 + c₂) =
      (K_i - K₁) * (2 * b * η ^ 2 + c₂) by ring,
      show η * (a - b * η * K₁) + c₂ * K₁ - K₁ * (2 * b * η ^ 2 + c₂) =
        η * (a - 3 * b * η * K₁) by ring]
  have h1_mul : (η * (a - b * η * K_i) + c₂ * K₁) * (2 * b * η ^ 2 + c₂) ≤
      K₁ * (2 * b * η ^ 2 + c₂) * (2 * b * η ^ 2 + c₂) :=
    mul_le_mul_of_nonneg_right h1_le hden1.le
  have hcontra : η * (a - 3 * b * η * K₁) * (b * η ^ 2 + c₂) ≤ 0 := by
    nlinarith [show (η * (a - b * η * K_i) + c₂ * K₁) * (2 * b * η ^ 2 + c₂) -
      K₁ * (2 * b * η ^ 2 + c₂) * (2 * b * η ^ 2 + c₂) +
      b * η ^ 2 * ((K_i - K₁) * (2 * b * η ^ 2 + c₂)) =
      η * (a - 3 * b * η * K₁) * (2 * b * η ^ 2 + c₂) by ring]
  have hpos : 0 < η * (a - 3 * b * η * K₁) * (b * η ^ 2 + c₂) :=
    mul_pos hgap (by positivity)
  linarith

/-- Any pair of mutual period-2 Cournot best responses in a symmetric continuation equals the
unique symmetric Cournot equilibrium `(cournotPeriod2SymEq, cournotPeriod2SymEq)`. -/
theorem eq_cournotPeriod2SymEq_of_pair_bestResponse {a b c₂ η K₁ K₁₂ K₂₂ : ℝ}
    (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η) (hint : 3 * b * η * K₁ < a)
    (h1 : K₁₂ = cournotPeriod2BR a b c₂ η η K₁ K₂₂)
    (h2 : K₂₂ = cournotPeriod2BR a b c₂ η η K₁ K₁₂) :
    K₁₂ = cournotPeriod2SymEq a b c₂ η K₁ ∧ K₂₂ = cournotPeriod2SymEq a b c₂ η K₁ := by
  have hden1 : 0 < 2 * b * η ^ 2 + c₂ := by positivity
  have hden2 : 0 < 3 * b * η ^ 2 + c₂ := by positivity
  have hgap : 0 < η * (a - 3 * b * η * K₁) := mul_pos hη (sub_pos.mpr hint)
  rw [cournotPeriod2BR_apply] at h1 h2
  rcases max_cases K₁ ((η * (a - b * η * K₂₂) + c₂ * K₁) / (2 * b * η ^ 2 + c₂)) with
    ⟨h1_eq, h1_le⟩ | ⟨h1_eq, _⟩ <;>
    rcases max_cases K₁ ((η * (a - b * η * K₁₂) + c₂ * K₁) / (2 * b * η ^ 2 + c₂)) with
      ⟨h2_eq, h2_le⟩ | ⟨h2_eq, _⟩
  · exfalso
    rw [h1, h1_eq, div_le_iff₀ hden1] at h2_le
    linarith [show η * (a - b * η * K₁) + c₂ * K₁ - K₁ * (2 * b * η ^ 2 + c₂) =
      η * (a - 3 * b * η * K₁) by ring]
  · exfalso
    have hk12_eq : K₁₂ = K₁ := h1.trans h1_eq
    rw [hk12_eq] at h2 h2_eq
    exact not_bestResponse_boundary_interior hb hc₂ hη hint h1_le (h2.trans h2_eq)
  · exfalso
    have hk22_eq : K₂₂ = K₁ := h2.trans h2_eq
    rw [hk22_eq] at h1 h1_eq
    exact not_bestResponse_boundary_interior hb hc₂ hη hint h2_le (h1.trans h1_eq)
  · have hk12 : K₁₂ * (2 * b * η ^ 2 + c₂) = η * (a - b * η * K₂₂) + c₂ * K₁ := by
      rw [h1, h1_eq, div_mul_cancel₀ _ hden1.ne']
    have hk22 : K₂₂ * (2 * b * η ^ 2 + c₂) = η * (a - b * η * K₁₂) + c₂ * K₁ := by
      rw [h2, h2_eq, div_mul_cancel₀ _ hden1.ne']
    have hsym_prod : (K₁₂ - K₂₂) * (b * η ^ 2 + c₂) = 0 := by
      linear_combination hk12 - hk22
    have hsym : K₁₂ = K₂₂ := by
      rcases mul_eq_zero.mp hsym_prod with hsub | hpos
      · linarith
      · have : 0 < b * η ^ 2 + c₂ := by positivity
        linarith
    have hsol : K₁₂ = cournotPeriod2SymEq a b c₂ η K₁ := by
      rw [cournotPeriod2SymEq_apply, eq_div_iff hden2.ne']
      rw [hsym] at hk12
      linarith [show K₂₂ * (3 * b * η ^ 2 + c₂) =
        K₂₂ * (2 * b * η ^ 2 + c₂) + b * η ^ 2 * K₂₂ by ring]
    exact ⟨hsol, hsym.symm.trans hsol⟩

/-- Uniqueness of the scalar fixed point of `cournotPeriod2BR` in a symmetric continuation. -/
theorem eq_cournotPeriod2SymEq_of_fixedPoint {a b c₂ η K₁ K₂ : ℝ}
    (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η) (hint : 3 * b * η * K₁ < a)
    (hfp : K₂ = cournotPeriod2BR a b c₂ η η K₁ K₂) :
    K₂ = cournotPeriod2SymEq a b c₂ η K₁ :=
  (eq_cournotPeriod2SymEq_of_pair_bestResponse hb hc₂ hη hint hfp hfp).1

/-- Symmetric profile `(K₂*, K₂*)` is a constrained Nash equilibrium of the period-2 Cournot
subgame under $a > 3 b \eta K_1$, $b \ge 0$, $c_2 > 0$, and $\eta > 0$. -/
theorem isNashEquilibriumOn_cournotPeriod2SymEq {a b c₂ η K₁ : ℝ}
    (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η) (hint : 3 * b * η * K₁ < a) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici K₁)
      (cournotPeriod2GamePayoff a b c₂ (fun _ ↦ η) (fun _ ↦ K₁))
      (fun _ ↦ cournotPeriod2SymEq a b c₂ η K₁) := by
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  intro i
  have hbr := isBestResponseOn_cournotPeriod2BR hb hc₂ a (fun _ ↦ η) (fun _ ↦ K₁) i
    (fun _ ↦ cournotPeriod2SymEq a b c₂ η K₁)
  simpa only [cournotPeriod2SymEq_fixedPoint hb hc₂ hη hint] using hbr

/-- Every constrained Nash equilibrium of the symmetric period-2 Cournot subgame coincides with
`(cournotPeriod2SymEq, cournotPeriod2SymEq)` in both coordinates. -/
theorem eq_cournotPeriod2SymEq_of_isNashEquilibriumOn {a b c₂ η K₁ : ℝ}
    (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η) (hint : 3 * b * η * K₁ < a)
    {K₂ : Fin 2 → ℝ}
    (hne : GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici K₁)
      (cournotPeriod2GamePayoff a b c₂ (fun _ ↦ η) (fun _ ↦ K₁)) K₂) :
    K₂ 0 = cournotPeriod2SymEq a b c₂ η K₁ ∧ K₂ 1 = cournotPeriod2SymEq a b c₂ η K₁ := by
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn] at hne
  have h0 := (isBestResponseOn_cournotPeriod2Game_iff hb hc₂ a
    (fun _ ↦ η) (fun _ ↦ K₁) 0 K₂).mp (hne 0)
  have h1 := (isBestResponseOn_cournotPeriod2Game_iff hb hc₂ a
    (fun _ ↦ η) (fun _ ↦ K₁) 1 K₂).mp (hne 1)
  change K₂ 0 = cournotPeriod2BR a b c₂ η η K₁ (K₂ 1) at h0
  change K₂ 1 = cournotPeriod2BR a b c₂ η η K₁ (K₂ 0) at h1
  exact eq_cournotPeriod2SymEq_of_pair_bestResponse hb hc₂ hη hint h0 h1

/-- Evaluation of `cournotPeriod2Profit` at the symmetric equilibrium equals `cournotVal2`. -/
theorem cournotVal2_eq_cournotPeriod2Profit (a b c₂ η K₁ : ℝ) :
    cournotVal2 a b c₂ η K₁ =
      cournotPeriod2Profit a b c₂ η η K₁
        (cournotPeriod2SymEq a b c₂ η K₁) (cournotPeriod2SymEq a b c₂ η K₁) := by
  rw [cournotVal2_apply, cournotPeriod2Profit_apply]
  ring

end Period2Cournot

section Period0SharingGame

/-- Mutual non-sharing `(noShare, noShare)` is always a pure Nash equilibrium of the period-0
data-sharing game for any continuation payoffs `uP` and `uF`. -/
theorem isNashEquilibrium_period0_noShare (uP uF : ℝ) :
    GameTheory.IsNashEquilibrium (period0GamePayoff uP uF)
      (fun _ : Fin 2 ↦ SharingAction.noShare) := by
  rw [GameTheory.isNashEquilibrium_iff]
  intro i y
  rcases i with ⟨_ | _ | n, hn⟩
  · rw [show (⟨0, hn⟩ : Fin 2) = 0 from rfl]
    cases y
    · simp only [period0GamePayoff_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        period0Regime_noShare_right, le_refl]
    · simp only [period0GamePayoff_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        period0Regime_noShare_left, le_refl]
  · rw [show (⟨1, hn⟩ : Fin 2) = 1 from rfl]
    cases y
    · simp only [period0GamePayoff_apply, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        period0Regime_noShare_left, le_refl]
    · simp only [period0GamePayoff_apply, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        period0Regime_noShare_left, le_refl]
  · omega

/-- Mutual data sharing `(share, share)` is a pure Nash equilibrium of the period-0 game if and
only if $U^F \le U^P$. -/
theorem isNashEquilibrium_period0_share_iff (uP uF : ℝ) :
    GameTheory.IsNashEquilibrium (period0GamePayoff uP uF)
      (fun _ : Fin 2 ↦ SharingAction.share) ↔ uF ≤ uP := by
  rw [GameTheory.isNashEquilibrium_iff]
  constructor
  · intro hne
    have h0 := hne 0 .noShare
    simp only [period0GamePayoff_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      period0Regime_noShare_left, period0Regime_share_share] at h0
    exact h0
  · intro hle i y
    rcases i with ⟨_ | _ | n, hn⟩
    · rw [show (⟨0, hn⟩ : Fin 2) = 0 from rfl]
      cases y
      · simp only [period0GamePayoff_apply, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          period0Regime_share_share, le_refl]
      · simp only [period0GamePayoff_apply, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          period0Regime_noShare_left, period0Regime_share_share, hle]
    · rw [show (⟨1, hn⟩ : Fin 2) = 1 from rfl]
      cases y
      · simp only [period0GamePayoff_apply, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          period0Regime_share_share, le_refl]
      · simp only [period0GamePayoff_apply, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          period0Regime_noShare_right, period0Regime_share_share, hle]
    · omega

/-- When pooling is sustainable ($U^F < U^P$), `(share, share)` is a pure Nash equilibrium and
strictly Pareto-dominates `(noShare, noShare)` for every player. -/
theorem pareto_dominates_of_isSustainablePooling {uP uF : ℝ}
    (h : IsSustainablePooling uP uF) :
    GameTheory.IsNashEquilibrium (period0GamePayoff uP uF)
      (fun _ : Fin 2 ↦ SharingAction.share) ∧
    ∀ i : Fin 2,
      period0GamePayoff uP uF i (fun _ : Fin 2 ↦ SharingAction.noShare) <
        period0GamePayoff uP uF i (fun _ : Fin 2 ↦ SharingAction.share) := by
  rw [isSustainablePooling_iff] at h
  refine ⟨(isNashEquilibrium_period0_share_iff uP uF).mpr h.le, fun i ↦ ?_⟩
  simp only [period0GamePayoff_apply, period0Regime_noShare_left, period0Regime_share_share]
  exact h

/-- At a common exogenous period-1 capacity $K$, the difference between pooled and fragmented
symmetric Cournot two-period payoffs equals `exogCapPoolingDiff`. -/
theorem cournotSymVal_pooled_sub_fragmented (a b c₁ c₂ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    cournotSymVal a b c₁ c₂ δ η .pooled K - cournotSymVal a b c₁ c₂ δ η .fragmented K =
      exogCapPoolingDiff a b c₂ δ η K := by
  simp only [cournotSymVal_apply, regimeProductivity_pooled, regimeProductivity_fragmented,
    exogCapPoolingDiff_apply]
  ring

end Period0SharingGame

section SharingThreshold

/-- Positivity of the sharing-sustainability demand-slope threshold $b^\star(K)$ when $a > 0$,
$K > 0$, $\eta(0) \ge 0$, and $\eta$ is strictly increasing on $[0, \infty)$. -/
theorem sharingThresholdSlope_pos {a K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0)) :
    0 < sharingThresholdSlope a η K := by
  rw [sharingThresholdSlope_apply]
  have hηK : η 0 < η K := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK.le hK
  have hη2K : η K < η (2 * K) := hmono hK.le (show (0 : ℝ) ≤ 2 * K by linarith) (by linarith)
  have hsum : 0 < η (2 * K) + η K := by linarith
  positivity

/-- Under concavity and strict monotonicity of $\eta$ on $[0, \infty)$ with $\eta(0) > 0$,
$a > 0$, and $K > 0$, the threshold $b^\star(K)$ lies strictly below the interior Cournot upper
bound $a / (3 K \eta(2K))$. -/
theorem sharingThresholdSlope_lt_interior_bound {a K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hK : 0 < K) (hη0 : 0 < η 0)
    (hmono : StrictMonoOn η (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) η) :
    sharingThresholdSlope a η K < a / (3 * K * η (2 * K)) := by
  rw [sharingThresholdSlope_apply]
  have hηK : η 0 < η K := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK.le hK
  have hη2K : η K < η (2 * K) := hmono hK.le (show (0 : ℝ) ≤ 2 * K by linarith) (by linarith)
  have hmid := hconc.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show (0 : ℝ) ≤ 2 * K by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change (1 / 2 : ℝ) * η 0 + (1 / 2 : ℝ) * η (2 * K) ≤
    η ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * K)) at hmid
  have hcomb : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * K) = K := by ring
  rw [hcomb] at hmid
  have hlt2 : η (2 * K) < 2 * η K := by linarith
  have hη2K_pos : 0 < η (2 * K) := by linarith
  have hden1 : 0 < 3 * K * η (2 * K) := by positivity
  have hden2 : 3 * K * η (2 * K) < 2 * K * (η (2 * K) + η K) := by nlinarith
  exact div_lt_div_of_pos_left ha hden1 hden2

/-- No-expansion limit ($c_2 \to \infty$) of the symmetric reduced period-2 Cournot value
`cournotVal2`. -/
theorem tendsto_cournotVal2_atTop_c2 (a b η K : ℝ) :
    Filter.Tendsto (fun c₂ ↦ cournotVal2 a b c₂ η K) Filter.atTop
      (nhds (cournotVal2NoExp a b η K)) := by
  have hinv : Filter.Tendsto (fun c₂ : ℝ ↦ c₂⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hk2 : Filter.Tendsto (fun c₂ ↦ cournotPeriod2SymEq a b c₂ η K) Filter.atTop (nhds K) := by
    have hlim : Filter.Tendsto
        (fun c₂ : ℝ ↦ (a * η * c₂⁻¹ + K) / (3 * b * η ^ 2 * c₂⁻¹ + 1))
        Filter.atTop (nhds ((a * η * 0 + K) / (3 * b * η ^ 2 * 0 + 1))) := by
      refine Filter.Tendsto.div ?_ ?_ (by norm_num)
      · exact (tendsto_const_nhds.mul hinv).add tendsto_const_nhds
      · exact (tendsto_const_nhds.mul hinv).add tendsto_const_nhds
    have hnorm : (a * η * 0 + K) / (3 * b * η ^ 2 * 0 + 1) = K := by ring
    rw [hnorm] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 (1 - 3 * b * η ^ 2))] with c₂ hc₂
    have hc_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hc₂)
    have hd_pos : 0 < 3 * b * η ^ 2 + c₂ := by linarith [le_max_right 1 (1 - 3 * b * η ^ 2)]
    have hden_rew : 3 * b * η ^ 2 * c₂⁻¹ + 1 = (3 * b * η ^ 2 + c₂) / c₂ := by
      field_simp [hc_pos.ne']
    rw [cournotPeriod2SymEq_apply, hden_rew]
    set D := 3 * b * η ^ 2 + c₂
    have hD : D ≠ 0 := hd_pos.ne'
    field_simp [hc_pos.ne', hD]
  have hcost : Filter.Tendsto
      (fun c₂ ↦ (c₂ / 2) * (cournotPeriod2SymEq a b c₂ η K - K) ^ 2)
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto
        (fun c₂ : ℝ ↦ ((a * η - 3 * b * η ^ 2 * K) ^ 2 / 2) *
          (c₂⁻¹ / (3 * b * η ^ 2 * c₂⁻¹ + 1) ^ 2))
        Filter.atTop (nhds (((a * η - 3 * b * η ^ 2 * K) ^ 2 / 2) *
          (0 / (3 * b * η ^ 2 * 0 + 1) ^ 2))) := by
      refine tendsto_const_nhds.mul (hinv.div ?_ (by norm_num))
      exact ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds).pow 2
    have hnorm : ((a * η - 3 * b * η ^ 2 * K) ^ 2 / 2) *
        (0 / (3 * b * η ^ 2 * 0 + 1) ^ 2) = 0 := by ring
    rw [hnorm] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 (1 - 3 * b * η ^ 2))] with c₂ hc₂
    have hc_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hc₂)
    have hd_pos : 0 < 3 * b * η ^ 2 + c₂ := by linarith [le_max_right 1 (1 - 3 * b * η ^ 2)]
    have hden_rew : 3 * b * η ^ 2 * c₂⁻¹ + 1 = (3 * b * η ^ 2 + c₂) / c₂ := by
      field_simp [hc_pos.ne']
    rw [cournotPeriod2SymEq_apply, hden_rew]
    set D := 3 * b * η ^ 2 + c₂
    have hD : D ≠ 0 := hd_pos.ne'
    field_simp [hc_pos.ne', hD]
    ring
  have htot := ((hk2.mul (tendsto_const_nhds (x := η))).mul
    ((tendsto_const_nhds (x := a)).sub
      ((tendsto_const_nhds (x := 2 * b * η)).mul hk2))).sub hcost
  have hlim_eq : K * η * (a - 2 * b * η * K) - 0 = cournotVal2NoExp a b η K := by
    rw [cournotVal2NoExp_apply]
    ring
  rw [hlim_eq] at htot
  simpa only [cournotVal2_apply] using htot

/-- No-expansion limit ($c_2 \to \infty$) of the exogenous-capacity pooling gain
`exogCapPoolingDiff`. -/
theorem tendsto_exogCapPoolingDiff_atTop_c2 (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    Filter.Tendsto (fun c₂ ↦ exogCapPoolingDiff a b c₂ δ η K) Filter.atTop
      (nhds (exogCapPoolingDiffNoExp a b δ η K)) := by
  have h := tendsto_const_nhds (x := δ).mul
    ((tendsto_cournotVal2_atTop_c2 a b (η (2 * K)) K).sub
      (tendsto_cournotVal2_atTop_c2 a b (η K) K))
  simpa only [exogCapPoolingDiff_apply, exogCapPoolingDiffNoExp_apply] using h

/-- In the no-expansion limit ($c_2 \to \infty$) with exogenous period-1 capacity $K > 0$,
$\delta > 0$, $\eta(0) \ge 0$, and $\eta$ strictly increasing on $[0, \infty)$, pooling yields a
strictly positive gain if and only if $b < b^\star(K)$. -/
theorem exogCapPoolingDiffNoExp_pos_iff {a b δ K : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0)) :
    0 < exogCapPoolingDiffNoExp a b δ η K ↔ b < sharingThresholdSlope a η K := by
  rw [exogCapPoolingDiffNoExp_apply, sharingThresholdSlope_apply]
  have hηK : η 0 < η K := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK.le hK
  have hη2K : η K < η (2 * K) := hmono hK.le (show (0 : ℝ) ≤ 2 * K by linarith) (by linarith)
  have hfac : cournotVal2NoExp a b (η (2 * K)) K - cournotVal2NoExp a b (η K) K =
      K * (η (2 * K) - η K) * (a - b * (2 * K * (η (2 * K) + η K))) := by
    simp only [cournotVal2NoExp_apply]
    ring
  rw [hfac, ← mul_assoc]
  have hpos1 : 0 < δ * (K * (η (2 * K) - η K)) := by
    have : 0 < η (2 * K) - η K := sub_pos.mpr hη2K
    positivity
  have hpos2 : 0 < 2 * K * (η (2 * K) + η K) := by
    have : 0 < η (2 * K) + η K := by linarith
    positivity
  rw [mul_pos_iff_of_pos_left hpos1, sub_pos, lt_div_iff₀ hpos2]

/-- Closed-form evaluation of `cournotVal2` at $b = 0$ when $c_2 \ne 0$. -/
private lemma cournotVal2_b_zero {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (a η_val K : ℝ) :
    cournotVal2 a 0 c₂ η_val K = a * K * η_val + a ^ 2 * η_val ^ 2 / (2 * c₂) := by
  rw [cournotVal2_apply, cournotPeriod2SymEq_apply]
  field_simp [hc₂]
  ring

/-- At $b = 0$ (exogenous-price limit), the pooling gain is strictly positive whenever $a > 0$,
$c_2 > 0$, $\delta > 0$, $K > 0$, $\eta(0) \ge 0$, and $\eta$ is strictly increasing on
$[0, \infty)$. -/
theorem exogCapPoolingDiff_zero_pos {a c₂ δ K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hK : 0 < K)
    (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0)) :
    0 < exogCapPoolingDiff a 0 c₂ δ η K := by
  rw [exogCapPoolingDiff_apply, cournotVal2_b_zero hc₂.ne', cournotVal2_b_zero hc₂.ne']
  have hηK : η 0 < η K := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK.le hK
  have hη2K : η K < η (2 * K) := hmono hK.le (show (0 : ℝ) ≤ 2 * K by linarith) (by linarith)
  have hdiff1 : 0 < η (2 * K) - η K := sub_pos.mpr hη2K
  have hdiff2 : 0 < η (2 * K) ^ 2 - η K ^ 2 := by nlinarith
  have hpos_a2 : 0 < a ^ 2 / (2 * c₂) := div_pos (sq_pos_of_pos ha) (by linarith)
  have hrew : δ * (a * K * η (2 * K) + a ^ 2 * η (2 * K) ^ 2 / (2 * c₂) -
      (a * K * η K + a ^ 2 * η K ^ 2 / (2 * c₂))) =
      δ * (a * K * (η (2 * K) - η K) + a ^ 2 / (2 * c₂) * (η (2 * K) ^ 2 - η K ^ 2)) := by
    ring
  rw [hrew]
  positivity

/-- Derivative of $b \mapsto v_2(\eta, K)$ at an arbitrary demand slope $b$ with
$3 b \eta^2 + c_2 \ne 0$. -/
private lemma hasDerivAt_cournotVal2_b {b c₂ η_val : ℝ} (hden : 3 * b * η_val ^ 2 + c₂ ≠ 0)
    (a K : ℝ) :
    HasDerivAt (fun b' ↦ cournotVal2 a b' c₂ η_val K)
      (-η_val ^ 2 * cournotPeriod2SymEq a b c₂ η_val K ^ 2 *
        (3 * b * η_val ^ 2 + 2 * c₂) / (3 * b * η_val ^ 2 + c₂)) b := by
  have hnum : HasDerivAt (fun _ : ℝ ↦ a * η_val + c₂ * K) 0 b := hasDerivAt_const b _
  have hden_d : HasDerivAt (fun b' : ℝ ↦ 3 * b' * η_val ^ 2 + c₂) (3 * η_val ^ 2) b := by
    have hd := ((hasDerivAt_id b).mul_const (3 * η_val ^ 2)).fun_add (hasDerivAt_const b c₂)
    convert hd using 1
    · ext b'
      dsimp only [id_eq]
      ring
    · ring
  have hk : HasDerivAt (fun b' ↦ cournotPeriod2SymEq a b' c₂ η_val K)
      ((0 * (3 * b * η_val ^ 2 + c₂) - (a * η_val + c₂ * K) * (3 * η_val ^ 2)) /
        (3 * b * η_val ^ 2 + c₂) ^ 2) b := by
    have hdiv := hnum.fun_div hden_d hden
    convert hdiv using 1
    ext b'
    exact cournotPeriod2SymEq_apply a b' c₂ η_val K
  have h1 : HasDerivAt (fun b' ↦ cournotPeriod2SymEq a b' c₂ η_val K * η_val)
      (((0 * (3 * b * η_val ^ 2 + c₂) - (a * η_val + c₂ * K) * (3 * η_val ^ 2)) /
        (3 * b * η_val ^ 2 + c₂) ^ 2) * η_val) b :=
    hk.mul_const η_val
  have h2 : HasDerivAt
      (fun b' ↦ a - 2 * b' * η_val * cournotPeriod2SymEq a b' c₂ η_val K)
      (0 - ((2 * 1 * η_val) * cournotPeriod2SymEq a b c₂ η_val K +
        (2 * b * η_val) * ((0 * (3 * b * η_val ^ 2 + c₂) -
          (a * η_val + c₂ * K) * (3 * η_val ^ 2)) / (3 * b * η_val ^ 2 + c₂) ^ 2))) b := by
    refine (hasDerivAt_const b a).fun_sub ?_
    exact (((hasDerivAt_id b).const_mul (2 : ℝ)).mul_const η_val).fun_mul hk
  have h3 : HasDerivAt
      (fun b' ↦ (c₂ / 2) * (cournotPeriod2SymEq a b' c₂ η_val K - K) ^ 2)
      ((c₂ / 2) * (2 * (cournotPeriod2SymEq a b c₂ η_val K - K) ^ 1 *
        ((0 * (3 * b * η_val ^ 2 + c₂) - (a * η_val + c₂ * K) * (3 * η_val ^ 2)) /
          (3 * b * η_val ^ 2 + c₂) ^ 2))) b :=
    ((hk.sub_const K).fun_pow 2).const_mul (c₂ / 2)
  have htot := (h1.fun_mul h2).fun_sub h3
  convert htot using 1
  · ext b'
    exact cournotVal2_apply a b' c₂ η_val K
  · simp only [cournotPeriod2SymEq_apply]
    set D := 3 * b * η_val ^ 2 + c₂
    have hD : D ≠ 0 := hden
    field_simp [hD]
    ring

/-- Right-hand limit of `exogCapPoolingDiff` as $b \to 0^+$. -/
theorem tendsto_exogCapPoolingDiff_nhdsWithin_zero {c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (a δ K : ℝ) (η : ℝ → ℝ) :
    Filter.Tendsto (fun b ↦ exogCapPoolingDiff a b c₂ δ η K)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (exogCapPoolingDiff a 0 c₂ δ η K)) := by
  have hden1 : 3 * (0 : ℝ) * η (2 * K) ^ 2 + c₂ ≠ 0 := by simpa using hc₂
  have hden2 : 3 * (0 : ℝ) * η K ^ 2 + c₂ ≠ 0 := by simpa using hc₂
  have hcont : ContinuousAt (fun b ↦ exogCapPoolingDiff a b c₂ δ η K) 0 := by
    have hd := (((hasDerivAt_cournotVal2_b hden1 a K).fun_sub
      (hasDerivAt_cournotVal2_b hden2 a K)).const_mul δ)
    simpa only [exogCapPoolingDiff_def] using hd.continuousAt
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- For finite $c_2 > 0$, the pooling gain $U^P(b) - U^F(b)$ remains strictly positive on a
right-neighborhood of $b = 0$. -/
theorem eventually_exogCapPoolingDiff_pos_nhdsWithin_zero {a c₂ δ K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hK : 0 < K)
    (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0)) :
    ∀ᶠ b in nhdsWithin 0 (Set.Ioi 0), 0 < exogCapPoolingDiff a b c₂ δ η K := by
  have hpos := exogCapPoolingDiff_zero_pos ha hc₂ hδ hK hη0 hmono
  have htend := tendsto_exogCapPoolingDiff_nhdsWithin_zero hc₂.ne' a δ K η
  exact (tendsto_order.mp htend).1 0 hpos

/-- Derivative of the exogenous-capacity pooling gain $b \mapsto U^P(b) - U^F(b)$ at $b = 0$
when $c_2 \ne 0$. -/
theorem hasDerivAt_exogCapPoolingDiff_zero {c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (a δ K : ℝ) (η : ℝ → ℝ) :
    HasDerivAt (fun b ↦ exogCapPoolingDiff a b c₂ δ η K)
      (-2 * δ * ((η (2 * K) * K + a * η (2 * K) ^ 2 / c₂) ^ 2 -
        (η K * K + a * η K ^ 2 / c₂) ^ 2)) 0 := by
  have hden1 : 3 * (0 : ℝ) * η (2 * K) ^ 2 + c₂ ≠ 0 := by simpa using hc₂
  have hden2 : 3 * (0 : ℝ) * η K ^ 2 + c₂ ≠ 0 := by simpa using hc₂
  have hd := (((hasDerivAt_cournotVal2_b hden1 a K).fun_sub
    (hasDerivAt_cournotVal2_b hden2 a K)).const_mul δ)
  convert hd using 1
  · ext b'
    exact exogCapPoolingDiff_apply a b' c₂ δ η K
  · simp only [cournotPeriod2SymEq_apply]
    field_simp [hc₂]
    ring

/-- The derivative of $b \mapsto U^P(b) - U^F(b)$ at $b = 0$ is strictly negative. -/
theorem deriv_exogCapPoolingDiff_zero_neg {a c₂ δ K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hK : 0 < K)
    (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0)) :
    deriv (fun b ↦ exogCapPoolingDiff a b c₂ δ η K) 0 < 0 := by
  rw [(hasDerivAt_exogCapPoolingDiff_zero hc₂.ne' a δ K η).deriv]
  have hηK : η 0 < η K := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK.le hK
  have hη2K : η K < η (2 * K) := hmono hK.le (show (0 : ℝ) ≤ 2 * K by linarith) (by linarith)
  have hηK_pos : 0 < η K := by linarith
  have hu1 : 0 < η K * K + a * η K ^ 2 / c₂ := by positivity
  have hu2 : η K * K + a * η K ^ 2 / c₂ < η (2 * K) * K + a * η (2 * K) ^ 2 / c₂ := by
    have h1 : η K * K < η (2 * K) * K := mul_lt_mul_of_pos_right hη2K hK
    have h2 : a * η K ^ 2 / c₂ < a * η (2 * K) ^ 2 / c₂ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) ha) hc₂
    linarith
  have hsq : 0 < (η (2 * K) * K + a * η (2 * K) ^ 2 / c₂) ^ 2 -
      (η K * K + a * η K ^ 2 / c₂) ^ 2 := by nlinarith
  nlinarith

/-- For finite $c_2 > 0$, there exists $\varepsilon > 0$ such that $b \mapsto U^P(b) - U^F(b)$ is
strictly decreasing on $[0, \varepsilon]$. -/
theorem exists_strictAntiOn_exogCapPoolingDiff_Icc {a c₂ δ K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hK : 0 < K)
    (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0)) :
    ∃ ε > 0, StrictAntiOn (fun b ↦ exogCapPoolingDiff a b c₂ δ η K) (Set.Icc 0 ε) := by
  let f : ℝ → ℝ := fun b ↦ exogCapPoolingDiff a b c₂ δ η K
  let g_val (η_val b : ℝ) : ℝ :=
    -η_val ^ 2 * cournotPeriod2SymEq a b c₂ η_val K ^ 2 *
      (3 * b * η_val ^ 2 + 2 * c₂) / (3 * b * η_val ^ 2 + c₂)
  let df : ℝ → ℝ := fun b ↦ δ * (g_val (η (2 * K)) b - g_val (η K) b)
  let ε₀ : ℝ := c₂ / (3 * (η (2 * K) ^ 2 + η K ^ 2) + 1)
  have hε₀ : 0 < ε₀ := by positivity
  have hden_pos : ∀ η_val : ℝ, η_val ^ 2 ≤ η (2 * K) ^ 2 + η K ^ 2 →
      ∀ b ∈ Set.Ioo (-ε₀) ε₀, 0 < 3 * b * η_val ^ 2 + c₂ := by
    intro η_val hη_le b hb
    have habs : |b| < ε₀ := abs_lt.mpr hb
    have hmul : 3 * |b| * η_val ^ 2 ≤ |b| * (3 * (η (2 * K) ^ 2 + η K ^ 2) + 1) := by
      nlinarith [abs_nonneg b]
    have hlt : |b| * (3 * (η (2 * K) ^ 2 + η K ^ 2) + 1) < c₂ :=
      (lt_div_iff₀ (by positivity)).mp habs
    have hneg : -(3 * |b| * η_val ^ 2) ≤ 3 * b * η_val ^ 2 := by
      nlinarith [neg_abs_le b, sq_nonneg η_val]
    linarith
  have hderiv_Ioo : ∀ b ∈ Set.Ioo (-ε₀) ε₀, HasDerivAt f (df b) b := by
    intro b hb
    have hd1 := hasDerivAt_cournotVal2_b
      (hden_pos (η (2 * K)) (le_add_of_nonneg_right (sq_nonneg _)) b hb).ne' a K
    have hd2 := hasDerivAt_cournotVal2_b
      (hden_pos (η K) (le_add_of_nonneg_left (sq_nonneg _)) b hb).ne' a K
    exact (hd1.fun_sub hd2).const_mul δ
  have hdf_cont : ContinuousAt df 0 := by
    have hden_on : ∀ η_val : ℝ, η_val ^ 2 ≤ η (2 * K) ^ 2 + η K ^ 2 →
        ContinuousOn (g_val η_val) (Set.Ioo (-ε₀) ε₀) := by
      intro η_val hη_le
      have hden_c : ContinuousOn (fun b : ℝ ↦ 3 * b * η_val ^ 2 + c₂) (Set.Ioo (-ε₀) ε₀) :=
        ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).add continuousOn_const
      have hne_c : ∀ b ∈ Set.Ioo (-ε₀) ε₀, 3 * b * η_val ^ 2 + c₂ ≠ 0 :=
        fun b hb ↦ (hden_pos η_val hη_le b hb).ne'
      have hk_c : ContinuousOn (fun b : ℝ ↦ cournotPeriod2SymEq a b c₂ η_val K)
          (Set.Ioo (-ε₀) ε₀) := by
        have hnum0 : ContinuousOn (fun _ : ℝ ↦ a * η_val + c₂ * K) (Set.Ioo (-ε₀) ε₀) :=
          continuousOn_const
        refine (hnum0.mul (hden_c.inv₀ hne_c)).congr fun b _ ↦ ?_
        rw [cournotPeriod2SymEq_apply, div_eq_mul_inv]
        rfl
      have hnum_c : ContinuousOn
          (fun b : ℝ ↦ -η_val ^ 2 * cournotPeriod2SymEq a b c₂ η_val K ^ 2 *
            (3 * b * η_val ^ 2 + 2 * c₂))
          (Set.Ioo (-ε₀) ε₀) :=
        ((continuousOn_const.mul (hk_c.pow 2)).mul
          (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).add
            continuousOn_const))
      exact (hnum_c.mul (hden_c.inv₀ hne_c)).congr fun b _ ↦ (div_eq_mul_inv _ _).symm
    have hnhds : Set.Ioo (-ε₀) ε₀ ∈ nhds (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩
    have hg1 : ContinuousAt (g_val (η (2 * K))) 0 :=
      (hden_on (η (2 * K)) (le_add_of_nonneg_right (sq_nonneg _))).continuousAt hnhds
    have hg2 : ContinuousAt (g_val (η K)) 0 :=
      (hden_on (η K) (le_add_of_nonneg_left (sq_nonneg _))).continuousAt hnhds
    exact continuousAt_const.mul (hg1.sub hg2)
  have hdf0 : df 0 < 0 := by
    have h0 := hderiv_Ioo 0 ⟨neg_lt_zero.mpr hε₀, hε₀⟩
    have h0' := hasDerivAt_exogCapPoolingDiff_zero hc₂.ne' a δ K η
    rw [h0.unique h0']
    have hneg := deriv_exogCapPoolingDiff_zero_neg ha hc₂ hδ hK hη0 hmono
    rwa [h0'.deriv] at hneg
  have hev : ∀ᶠ b in nhds 0, df b < 0 := (tendsto_order.mp hdf_cont.tendsto).2 0 hdf0
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr_sub⟩ := hev
  let ε : ℝ := min (ε₀ / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hr_pos)
  refine ⟨ε, hε_pos, strictAntiOn_of_deriv_neg (convex_Icc 0 ε) ?_ ?_⟩
  · refine ContinuousOn.mono (s := Set.Ioo (-ε₀) ε₀)
      (fun x hx ↦ (hderiv_Ioo x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
    have hx1 : x < ε₀ := lt_of_le_of_lt (hx.2.trans (min_le_left _ _)) (half_lt_self hε₀)
    have hx0 : -ε₀ < x := by linarith [hx.1]
    exact ⟨hx0, hx1⟩
  · intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (-ε₀) ε₀ :=
      ⟨by linarith [hx.1], lt_trans (hx.2.trans_le (min_le_left _ _)) (half_lt_self hε₀)⟩
    have hx_ball : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact lt_trans (hx.2.trans_le (min_le_right _ _)) (half_lt_self hr_pos)
    rw [(hderiv_Ioo x hx_Ioo).deriv]
    exact hr_sub hx_ball

/-- Partial derivative $\frac{\partial K_2^*}{\partial \eta}(\eta, K)$ of the symmetric period-2
Cournot equilibrium capacity with respect to $\eta$. -/
theorem hasDerivAt_cournotPeriod2SymEq_eta {b c₂ η_val : ℝ}
    (hden : 3 * b * η_val ^ 2 + c₂ ≠ 0) (a K : ℝ) :
    HasDerivAt (fun η_v ↦ cournotPeriod2SymEq a b c₂ η_v K)
      (cournotPeriod2SymEqDerivEta a b c₂ K η_val) η_val := by
  have hnum : HasDerivAt (fun η_v ↦ a * η_v + c₂ * K) a η_val := by
    simpa using ((hasDerivAt_id η_val).const_mul a).add_const (c₂ * K)
  have hden_d : HasDerivAt (fun η_v ↦ 3 * b * η_v ^ 2 + c₂) (6 * b * η_val) η_val := by
    convert (((hasDerivAt_pow 2 η_val).const_mul (3 * b)).add_const c₂) using 1
    ring
  convert hnum.fun_div hden_d hden using 1
  · ext η_v
    exact cournotPeriod2SymEq_apply a b c₂ η_v K
  · exact (cournotPeriod2SymEqDerivEta_apply a b c₂ K η_val).symm

/-- Envelope decomposition of $\frac{\partial v_2}{\partial \eta}$ into the direct productivity
effect and the strategic rival-response effect. -/
theorem hasDerivAt_cournotVal2_eta {b c₂ η_val : ℝ}
    (hden : 3 * b * η_val ^ 2 + c₂ ≠ 0) (a K : ℝ) :
    HasDerivAt (fun η_v ↦ cournotVal2 a b c₂ η_v K)
      (cournotPeriod2SymEq a b c₂ η_val K *
        (a - 4 * b * η_val * cournotPeriod2SymEq a b c₂ η_val K) -
        b * η_val ^ 2 * cournotPeriod2SymEq a b c₂ η_val K *
          cournotPeriod2SymEqDerivEta a b c₂ K η_val) η_val := by
  have hk := hasDerivAt_cournotPeriod2SymEq_eta hden a K
  have h1 : HasDerivAt (fun η_v ↦ cournotPeriod2SymEq a b c₂ η_v K * η_v)
      (cournotPeriod2SymEqDerivEta a b c₂ K η_val * η_val +
        cournotPeriod2SymEq a b c₂ η_val K * 1) η_val :=
    hk.fun_mul (hasDerivAt_id η_val)
  have h2 : HasDerivAt
      (fun η_v ↦ a - 2 * b * η_v * cournotPeriod2SymEq a b c₂ η_v K)
      (0 - ((2 * b * 1) * cournotPeriod2SymEq a b c₂ η_val K +
        (2 * b * η_val) * cournotPeriod2SymEqDerivEta a b c₂ K η_val)) η_val := by
    refine (hasDerivAt_const η_val a).fun_sub ?_
    exact ((hasDerivAt_id η_val).const_mul (2 * b)).fun_mul hk
  have h3 : HasDerivAt
      (fun η_v ↦ (c₂ / 2) * (cournotPeriod2SymEq a b c₂ η_v K - K) ^ 2)
      ((c₂ / 2) * (2 * (cournotPeriod2SymEq a b c₂ η_val K - K) ^ 1 *
        cournotPeriod2SymEqDerivEta a b c₂ K η_val)) η_val :=
    ((hk.sub_const K).fun_pow 2).const_mul (c₂ / 2)
  convert (h1.fun_mul h2).fun_sub h3 using 1
  · ext η_v
    exact cournotVal2_apply a b c₂ η_v K
  · simp only [cournotPeriod2SymEq_apply]
    set D := 3 * b * η_val ^ 2 + c₂
    have hD : D ≠ 0 := hden
    field_simp [hD]
    ring

end SharingThreshold

section CapacityWedge

/-- Differentiating the asymmetric fragmented no-expansion profit $\pi_i^F(K_i, K)$ with respect
to $K_i$ at $K_i = K$ yields `noExpFocF`. -/
theorem hasDerivAt_noExpTwoPeriodProfitF_left {η : ℝ → ℝ} {K : ℝ}
    (hη : DifferentiableAt ℝ η K) (a b c₁ δ : ℝ) :
    HasDerivAt (fun K_i ↦ noExpTwoPeriodProfitF a b c₁ δ η K_i K)
      (noExpFocF a b c₁ δ η K) K := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 K := hasDerivAt_id K
  have hηd : HasDerivAt η (deriv η K) K := hη.hasDerivAt
  have hp1_a : HasDerivAt (fun K_i ↦ (a - b * η 0 * (K_i + K)) * K_i * η 0)
      (((0 - b * η 0 * (1 + 0)) * K + (a - b * η 0 * (K + K)) * 1) * η 0) K :=
    (((hasDerivAt_const K a).fun_sub
      ((hid.fun_add (hasDerivAt_const K K)).const_mul (b * η 0))).fun_mul hid).mul_const (η 0)
  have hp1_b : HasDerivAt (fun K_i ↦ (c₁ / 2) * K_i ^ 2) ((c₁ / 2) * (2 * K ^ 1)) K :=
    (hasDerivAt_pow 2 K).const_mul (c₁ / 2)
  have hq : HasDerivAt (fun K_i ↦ K_i * η K_i) (1 * η K + K * deriv η K) K :=
    hid.fun_mul hηd
  have hp2 : HasDerivAt
      (fun K_i ↦ δ * ((a - b * (K_i * η K_i + K * η K)) * (K_i * η K_i)))
      (δ * ((0 - b * ((1 * η K + K * deriv η K) + 0)) * (K * η K) +
        (a - b * (K * η K + K * η K)) * (1 * η K + K * deriv η K))) K :=
    (((hasDerivAt_const K a).fun_sub
      ((hq.fun_add (hasDerivAt_const K (K * η K))).const_mul b)).fun_mul hq).const_mul δ
  convert (hp1_a.fun_sub hp1_b).fun_add hp2 using 1
  · ext K_i
    rw [noExpTwoPeriodProfitF_apply]
    ring
  · rw [noExpFocF_apply, noExpGrad2F_apply]
    ring

/-- Differentiating the asymmetric pooled no-expansion profit $\pi_i^P(K_i, K)$ with respect to
$K_i$ at $K_i = K$ yields `noExpFocP`. -/
theorem hasDerivAt_noExpTwoPeriodProfitP_left {η : ℝ → ℝ} {K : ℝ}
    (hη : DifferentiableAt ℝ η (2 * K)) (a b c₁ δ : ℝ) :
    HasDerivAt (fun K_i ↦ noExpTwoPeriodProfitP a b c₁ δ η K_i K)
      (noExpFocP a b c₁ δ η K) K := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 K := hasDerivAt_id K
  have h2 : K + K = 2 * K := by ring
  have hη2 : DifferentiableAt ℝ η (K + K) := by
    rw [h2]
    exact hη
  have hη_comp : HasDerivAt (fun K_i ↦ η (K_i + K)) (deriv η (2 * K)) K := by
    have hcomp := HasDerivAt.scomp (g₁ := η) (h := fun K_i : ℝ ↦ K_i + K) K hη2.hasDerivAt
      (hid.fun_add (hasDerivAt_const K K))
    convert hcomp using 1
    · rfl
    · rw [h2, add_zero, one_smul]
  have hp1_a : HasDerivAt (fun K_i ↦ (a - b * η 0 * (K_i + K)) * K_i * η 0)
      (((0 - b * η 0 * (1 + 0)) * K + (a - b * η 0 * (K + K)) * 1) * η 0) K :=
    (((hasDerivAt_const K a).fun_sub
      ((hid.fun_add (hasDerivAt_const K K)).const_mul (b * η 0))).fun_mul hid).mul_const (η 0)
  have hp1_b : HasDerivAt (fun K_i ↦ (c₁ / 2) * K_i ^ 2) ((c₁ / 2) * (2 * K ^ 1)) K :=
    (hasDerivAt_pow 2 K).const_mul (c₁ / 2)
  have hq : HasDerivAt (fun K_i ↦ K_i * η (K_i + K)) (1 * η (K + K) + K * deriv η (2 * K)) K :=
    hid.fun_mul hη_comp
  have hp2 : HasDerivAt
      (fun K_i ↦ δ * ((a - b * ((K_i + K) * η (K_i + K))) * (K_i * η (K_i + K))))
      (δ * ((0 - b * ((1 + 0) * η (K + K) + (K + K) * deriv η (2 * K))) * (K * η (K + K)) +
        (a - b * ((K + K) * η (K + K))) * (1 * η (K + K) + K * deriv η (2 * K)))) K :=
    (((hasDerivAt_const K a).fun_sub
      (((hid.fun_add (hasDerivAt_const K K)).fun_mul hη_comp).const_mul b)).fun_mul hq).const_mul δ
  convert (hp1_a.fun_sub hp1_b).fun_add hp2 using 1
  · ext K_i
    rw [noExpTwoPeriodProfitP_apply]
    ring
  · rw [h2, noExpFocP_apply, noExpGrad2P_apply]
    ring

/-- Difference of the pooled and fragmented period-1 first-order conditions equals $\delta$ times
the total capacity-wedge sign test `wedgeTotal`. -/
theorem noExpFocP_sub_noExpFocF (a b c₁ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    noExpFocP a b c₁ δ η K - noExpFocF a b c₁ δ η K = δ * wedgeTotal a b η K := by
  simp only [noExpFocP_apply, noExpFocF_apply, noExpGrad2P_apply, noExpGrad2F_apply,
    wedgeTotal_apply, wedgeBase_apply, wedgeComp_apply]
  ring

/-- Order-reversing equivalence for a strictly antitone function on `(0, ∞)`. -/
private lemma strictAntiOn_Ioi_lt_iff {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ioi 0))
    {x y : ℝ} (hx : x ∈ Set.Ioi 0) (hy : y ∈ Set.Ioi 0) :
    x < y ↔ f y < f x := by
  refine ⟨fun hlt ↦ hf hx hy hlt, fun hlt ↦ ?_⟩
  rcases lt_trichotomy x y with h1 | rfl | h3
  · exact h1
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (hf hy hx h3) (not_lt.mpr hlt.le)

/-- Under period-1 regularity and $\delta > 0$, $K^P_\star > K^F_\star$ if and only if
$\Delta(K^F_\star) > 0$. -/
theorem stage1CapP_gt_stage1CapF_iff {a b c₁ δ : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hReg : IsStage1Regular a b c₁ δ η) :
    stage1CapF a b c₁ δ η hReg < stage1CapP a b c₁ δ η hReg ↔
      0 < wedgeTotal a b η (stage1CapF a b c₁ δ η hReg) := by
  have hsub := noExpFocP_sub_noExpFocF a b c₁ δ η (stage1CapF a b c₁ δ η hReg)
  rw [noExpFocF_stage1CapF, sub_zero] at hsub
  rw [strictAntiOn_Ioi_lt_iff hReg.2.1 (stage1CapF_pos a b c₁ δ η hReg)
    (stage1CapP_pos a b c₁ δ η hReg), noExpFocP_stage1CapP, hsub]
  exact mul_pos_iff_of_pos_left hδ

/-- Under period-1 regularity and $\delta > 0$, $K^P_\star = K^F_\star$ if and only if
$\Delta(K^F_\star) = 0$. -/
theorem stage1CapP_eq_stage1CapF_iff {a b c₁ δ : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hReg : IsStage1Regular a b c₁ δ η) :
    stage1CapP a b c₁ δ η hReg = stage1CapF a b c₁ δ η hReg ↔
      wedgeTotal a b η (stage1CapF a b c₁ δ η hReg) = 0 := by
  have hKP_pos : stage1CapP a b c₁ δ η hReg ∈ Set.Ioi 0 := stage1CapP_pos a b c₁ δ η hReg
  have hKF_pos : stage1CapF a b c₁ δ η hReg ∈ Set.Ioi 0 := stage1CapF_pos a b c₁ δ η hReg
  have hanti : StrictAntiOn (noExpFocP a b c₁ δ η) (Set.Ioi 0) := hReg.2.1
  have hP0 := noExpFocP_stage1CapP a b c₁ δ η hReg
  have hF0 := noExpFocF_stage1CapF a b c₁ δ η hReg
  have hsub := noExpFocP_sub_noExpFocF a b c₁ δ η (stage1CapF a b c₁ δ η hReg)
  rw [hF0, sub_zero] at hsub
  constructor
  · intro heq
    have hfoc : δ * wedgeTotal a b η (stage1CapF a b c₁ δ η hReg) = 0 := by
      rw [← hsub, ← heq, hP0]
    exact (mul_eq_zero.mp hfoc).resolve_left hδ.ne'
  · intro hw
    have hfoc : noExpFocP a b c₁ δ η (stage1CapF a b c₁ δ η hReg) =
        noExpFocP a b c₁ δ η (stage1CapP a b c₁ δ η hReg) := by
      rw [hsub, hP0, hw, mul_zero]
    exact hanti.injOn hKF_pos hKP_pos hfoc |>.symm

/-- Under period-1 regularity and $\delta > 0$, $K^P_\star < K^F_\star$ if and only if
$\Delta(K^F_\star) < 0$. -/
theorem stage1CapP_lt_stage1CapF_iff {a b c₁ δ : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hReg : IsStage1Regular a b c₁ δ η) :
    stage1CapP a b c₁ δ η hReg < stage1CapF a b c₁ δ η hReg ↔
      wedgeTotal a b η (stage1CapF a b c₁ δ η hReg) < 0 := by
  have hsub := noExpFocP_sub_noExpFocF a b c₁ δ η (stage1CapF a b c₁ δ η hReg)
  rw [noExpFocF_stage1CapF, sub_zero] at hsub
  rw [strictAntiOn_Ioi_lt_iff hReg.2.1 (stage1CapP_pos a b c₁ δ η hReg)
    (stage1CapF_pos a b c₁ δ η hReg), noExpFocP_stage1CapP, hsub]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hδ h⟩

/-- At $b = 0$, the total capacity wedge `wedgeTotal` reduces to `wedgeBase`. -/
theorem wedgeTotal_b_zero (a : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    wedgeTotal a 0 η K = wedgeBase a η K := by
  simp only [wedgeTotal_apply, wedgeComp_apply]
  ring

/-- The baseline component $\Delta_0(K)$ coincides with the $c_2 \to \infty$ limit of the
exogenous-price capacity-reversal sign test `reversalSignTest` with $r = a$. -/
theorem tendsto_reversalSignTest_atTop_c2 (a : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    Filter.Tendsto (fun c₂ ↦ reversalSignTest a c₂ η K) Filter.atTop
      (nhds (wedgeBase a η K)) := by
  have hinv : Filter.Tendsto (fun c₂ : ℝ ↦ c₂⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hlim : Filter.Tendsto
      (fun c₂ : ℝ ↦ wedgeBase a η K +
        (a ^ 2 * (η (2 * K) * deriv η (2 * K) - η K * deriv η K)) * c₂⁻¹)
      Filter.atTop
      (nhds (wedgeBase a η K +
        (a ^ 2 * (η (2 * K) * deriv η (2 * K) - η K * deriv η K)) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hnorm : wedgeBase a η K +
      (a ^ 2 * (η (2 * K) * deriv η (2 * K) - η K * deriv η K)) * 0 = wedgeBase a η K := by
    ring
  rw [hnorm] at hlim
  refine hlim.congr fun c₂ ↦ ?_
  simp only [reversalSignTest_apply, wedgeBase_apply, div_eq_mul_inv]
  ring

/-- First derivative of `saturatingLearningCurve` at any $x$ with $1 + x \ne 0$. -/
private lemma hasDerivAt_saturatingLearningCurve {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt saturatingLearningCurve (1 / (1 + x) ^ 2) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + t / (1 + t))
      (0 + (1 * (1 + x) - x * (0 + 1)) / (1 + x) ^ 2) x :=
    (hasDerivAt_const x 1).fun_add
      ((hasDerivAt_id x).fun_div ((hasDerivAt_const x 1).fun_add (hasDerivAt_id x)) hx)
  convert hd using 1
  · ext t
    exact (saturatingLearningCurve_apply t).symm
  · ring

/-- Pointwise `deriv` of `saturatingLearningCurve` at any $x$ with $1 + x \ne 0$. -/
private lemma deriv_saturatingLearningCurve {x : ℝ} (hx : 1 + x ≠ 0) :
    deriv saturatingLearningCurve x = 1 / (1 + x) ^ 2 :=
  (hasDerivAt_saturatingLearningCurve hx).deriv

/-- Sign indeterminacy witness (positive case): for $a > 0$, `wedgeBase` is strictly positive
on `saturatingLearningCurve` at $K = 1$. -/
theorem wedgeBase_saturatingLearningCurve_pos {a : ℝ} (ha : 0 < a) :
    ∃ K > 0, 0 < wedgeBase a saturatingLearningCurve K := by
  refine ⟨1, zero_lt_one, ?_⟩
  rw [wedgeBase_apply,
    deriv_saturatingLearningCurve (by norm_num : (1 : ℝ) + 2 * 1 ≠ 0),
    deriv_saturatingLearningCurve (by norm_num : (1 : ℝ) + 1 ≠ 0)]
  simp only [saturatingLearningCurve_apply]
  norm_num
  linarith

/-- Sign indeterminacy witness (negative case): for $a > 0$, `wedgeBase` is strictly negative
on `saturatingLearningCurve` at $K = 2$. -/
theorem wedgeBase_saturatingLearningCurve_neg {a : ℝ} (ha : 0 < a) :
    ∃ K > 0, wedgeBase a saturatingLearningCurve K < 0 := by
  refine ⟨2, by norm_num, ?_⟩
  rw [wedgeBase_apply,
    deriv_saturatingLearningCurve (by norm_num : (1 : ℝ) + 2 * 2 ≠ 0),
    deriv_saturatingLearningCurve (by norm_num : (1 : ℝ) + 2 ≠ 0)]
  simp only [saturatingLearningCurve_apply]
  norm_num
  linarith

/-- Monotonicity, strict concavity, boundedness, and $C^2$ regularity of $\eta$ on $[0, \infty)$
do not determine the sign of `wedgeBase`: both positive and negative values occur on
`saturatingLearningCurve`. -/
theorem exists_strictMono_strictConcave_wedgeBase_pos_and_neg {a : ℝ} (ha : 0 < a) :
    ∃ η : ℝ → ℝ, StrictMonoOn η (Set.Ici (0 : ℝ)) ∧
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) η ∧
      BddAbove (η '' Set.Ici (0 : ℝ)) ∧
      DifferentiableOn ℝ η (Set.Ioi (0 : ℝ)) ∧
      DifferentiableOn ℝ (deriv η) (Set.Ioi (0 : ℝ)) ∧
      (∃ K > 0, 0 < wedgeBase a η K) ∧ (∃ K > 0, wedgeBase a η K < 0) := by
  have hbdd : BddAbove (saturatingLearningCurve '' Set.Ici (0 : ℝ)) := by
    refine ⟨2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    change 0 ≤ x at hx
    rw [saturatingLearningCurve_apply]
    have hx1 : 0 < 1 + x := by linarith
    have : x / (1 + x) ≤ 1 := (div_le_one hx1).mpr (by linarith)
    linarith
  have hdiff1 : DifferentiableOn ℝ saturatingLearningCurve (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (hasDerivAt_saturatingLearningCurve
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv saturatingLearningCurve) (Set.Ioi (0 : ℝ)) := by
    have heq : Set.EqOn (deriv saturatingLearningCurve) (fun x : ℝ ↦ 1 / (1 + x) ^ 2)
        (Set.Ioi (0 : ℝ)) :=
      fun x hx ↦ deriv_saturatingLearningCurve (by linarith [Set.mem_Ioi.mp hx])
    refine DifferentiableOn.congr ?_ heq
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hpow : DifferentiableAt ℝ (fun t : ℝ ↦ (1 + t) ^ 2) x :=
      ((differentiableAt_const 1).add differentiableAt_id).pow 2
    exact ((differentiableAt_const 1).div hpow (pow_ne_zero 2 hx1)).differentiableWithinAt
  exact ⟨saturatingLearningCurve, strictMonoOn_saturatingLearningCurve,
    strictConcaveOn_saturatingLearningCurve, hbdd, hdiff1, hdiff2,
    wedgeBase_saturatingLearningCurve_pos ha, wedgeBase_saturatingLearningCurve_neg ha⟩

/-- The first component $-3 b K (\eta(2K)^2 - \eta(K)^2)$ of the competitive correction
$\Delta_{\mathrm{comp}}(K)$ is strictly negative whenever $b > 0$, $K > 0$, $\eta(0) \ge 0$,
and $\eta$ is strictly increasing on $[0, \infty)$. -/
theorem wedgeComp_first_term_neg {b K : ℝ} {η : ℝ → ℝ}
    (hb : 0 < b) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0)) :
    -3 * b * K * (η (2 * K) ^ 2 - η K ^ 2) < 0 := by
  have hηK : η 0 < η K := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK.le hK
  have hη2K : η K < η (2 * K) := hmono hK.le (show (0 : ℝ) ≤ 2 * K by linarith) (by linarith)
  have hsq : 0 < η (2 * K) ^ 2 - η K ^ 2 := by nlinarith
  have hpos : 0 < 3 * b * K * (η (2 * K) ^ 2 - η K ^ 2) := by positivity
  linarith

/-- Under slope persistence $3 \eta(K) \eta'(K) \le 4 \eta(2K) \eta'(2K)$ with $b > 0$, $K > 0$,
$\eta(0) \ge 0$, and $\eta$ strictly increasing on $[0, \infty)$, the competitive correction
$\Delta_{\mathrm{comp}}(K)$ is strictly negative. -/
theorem wedgeComp_neg_of_slope_persistence {b K : ℝ} {η : ℝ → ℝ}
    (hb : 0 < b) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0))
    (hpers : 3 * η K * deriv η K ≤ 4 * η (2 * K) * deriv η (2 * K)) :
    wedgeComp b η K < 0 := by
  rw [wedgeComp_apply]
  have h1 := wedgeComp_first_term_neg hb hK hη0 hmono
  have h2 : 0 ≤ b * K ^ 2 * (4 * η (2 * K) * deriv η (2 * K) - 3 * η K * deriv η K) := by
    have : 0 ≤ 4 * η (2 * K) * deriv η (2 * K) - 3 * η K * deriv η K := sub_nonneg.mpr hpers
    positivity
  linarith

/-- Under slope persistence $3 \eta(K) \eta'(K) \le 4 \eta(2K) \eta'(2K)$, the total Cournot
capacity wedge lies strictly below the exogenous-price baseline wedge:
$\Delta(K) < \Delta_0(K)$. -/
theorem wedgeTotal_lt_wedgeBase_of_slope_persistence {a b K : ℝ} {η : ℝ → ℝ}
    (hb : 0 < b) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0))
    (hpers : 3 * η K * deriv η K ≤ 4 * η (2 * K) * deriv η (2 * K)) :
    wedgeTotal a b η K < wedgeBase a η K := by
  rw [wedgeTotal_apply]
  linarith [wedgeComp_neg_of_slope_persistence hb hK hη0 hmono hpers]

/-- Sufficient slope-persistence condition $\eta'(2K) \ge \frac{3}{4} \eta'(K)$ (with
$\eta'(K) \ge 0$) guaranteeing $\Delta_{\mathrm{comp}}(K) < 0$ and $\Delta(K) < \Delta_0(K)$. -/
theorem wedgeComp_neg_of_deriv_ratio {b K : ℝ} {η : ℝ → ℝ}
    (hb : 0 < b) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hmono : StrictMonoOn η (Set.Ici 0))
    (hdK : 0 ≤ deriv η K) (hratio : (3 / 4) * deriv η K ≤ deriv η (2 * K)) :
    wedgeComp b η K < 0 := by
  have hηK : η 0 < η K := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hK.le hK
  have hη2K : η K < η (2 * K) := hmono hK.le (show (0 : ℝ) ≤ 2 * K by linarith) (by linarith)
  have hpers : 3 * η K * deriv η K ≤ 4 * η (2 * K) * deriv η (2 * K) := by
    nlinarith
  exact wedgeComp_neg_of_slope_persistence hb hK hη0 hmono hpers

end CapacityWedge

section ConcreteInstantiations

/-- Explicit rational formula agreeing with `noExpFocF 10 1 40 1 saturatingLearningCurve` on
$(-1/2, \infty)$. -/
private noncomputable def benchFocFRat (K : ℝ) : ℝ :=
  10 - 43 * K + (1 + K / (1 + K) + K * (1 / (1 + K) ^ 2)) * (10 - 3 * K * (1 + K / (1 + K)))

/-- Explicit rational formula agreeing with `noExpFocP 10 1 40 1 saturatingLearningCurve` on
$(-1/2, \infty)$. -/
private noncomputable def benchFocPRat (K : ℝ) : ℝ :=
  10 - 43 * K +
    (1 + 2 * K / (1 + 2 * K)) * (10 - 3 * K * (1 + 2 * K / (1 + 2 * K))) +
    K * (1 / (1 + 2 * K) ^ 2) * (10 - 4 * K * (1 + 2 * K / (1 + 2 * K)))

/-- Agreement of `noExpFocF 10 1 40 1 saturatingLearningCurve` with `benchFocFRat` on
$(-1/2, \infty)$. -/
private lemma noExpFocF_bench_eqOn :
    Set.EqOn (noExpFocF 10 1 40 1 saturatingLearningCurve) benchFocFRat
      (Set.Ioi (-1 / 2 : ℝ)) := by
  intro K hK
  change (-1 / 2 : ℝ) < K at hK
  have hx : 1 + K ≠ 0 := by linarith
  simp only [noExpFocF_apply, noExpGrad2F_apply, deriv_saturatingLearningCurve hx,
    saturatingLearningCurve_apply, benchFocFRat]
  norm_num

/-- Agreement of `noExpFocP 10 1 40 1 saturatingLearningCurve` with `benchFocPRat` on
$(-1/2, \infty)$. -/
private lemma noExpFocP_bench_eqOn :
    Set.EqOn (noExpFocP 10 1 40 1 saturatingLearningCurve) benchFocPRat
      (Set.Ioi (-1 / 2 : ℝ)) := by
  intro K hK
  change (-1 / 2 : ℝ) < K at hK
  have hx : 1 + 2 * K ≠ 0 := by linarith
  simp only [noExpFocP_apply, noExpGrad2P_apply, deriv_saturatingLearningCurve hx,
    saturatingLearningCurve_apply, benchFocPRat]
  norm_num
  ring

/-- Derivative formula for `benchFocFRat` whenever $1 + K \ne 0$. -/
private lemma hasDerivAt_benchFocFRat {K : ℝ} (hx : 1 + K ≠ 0) :
    HasDerivAt benchFocFRat
      (-43 + (2 / (1 + K) ^ 3) * (10 - 3 * K * (1 + K / (1 + K))) -
        3 * (1 + K / (1 + K) + K * (1 / (1 + K) ^ 2)) ^ 2) K := by
  have hx2 : (1 + K) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t / (1 + t)) (1 / (1 + K) ^ 2) K := by
    convert hasDerivAt_saturatingLearningCurve hx using 1
    ext t
    exact saturatingLearningCurve_apply t
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (1 / (1 + t) ^ 2))
      (1 * (1 / (1 + K) ^ 2) + K * ((0 * (1 + K) ^ 2 - 1 * (2 * (1 + K) ^ 1 * (0 + 1))) /
        ((1 + K) ^ 2) ^ 2)) K := by
    refine (hasDerivAt_id K).fun_mul ?_
    exact (hasDerivAt_const K (1 : ℝ)).fun_div
      (((hasDerivAt_const K (1 : ℝ)).fun_add (hasDerivAt_id K)).fun_pow 2) hx2
  have h3 : HasDerivAt (fun t : ℝ ↦ 10 - 3 * t * (1 + t / (1 + t)))
      (0 - ((3 * 1) * (1 + K / (1 + K)) + (3 * K) * (1 / (1 + K) ^ 2))) K :=
    (hasDerivAt_const K (10 : ℝ)).fun_sub
      (((hasDerivAt_id K).const_mul (3 : ℝ)).fun_mul h1)
  have hlin : HasDerivAt (fun t : ℝ ↦ 10 - 43 * t) (0 - 43 * 1) K :=
    (hasDerivAt_const K (10 : ℝ)).fun_sub ((hasDerivAt_id K).const_mul (43 : ℝ))
  convert hlin.fun_add ((h1.fun_add h2).fun_mul h3) using 1
  · rfl
  · field_simp [hx]
    ring

/-- Strict negativity of the derivative of `benchFocFRat` for $K > 0$. -/
private lemma hasDerivAt_benchFocFRat_neg {K : ℝ} (hK : 0 < K) :
    ∃ d < 0, HasDerivAt benchFocFRat d K := by
  have hx : 1 + K ≠ 0 := by linarith
  refine ⟨_, ?_, hasDerivAt_benchFocFRat hx⟩
  have hpos1 : 0 < 1 + K := by linarith
  have hpow3 : 1 < (1 + K) ^ 3 := by
    have : (1 + K) ^ 3 = 1 + 3 * K + 3 * K ^ 2 + K ^ 3 := by ring
    nlinarith [sq_nonneg K, mul_nonneg hK.le (sq_nonneg K)]
  have hcoeff : 2 / (1 + K) ^ 3 < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsub : 10 - 3 * K * (1 + K / (1 + K)) < 10 := by
    have : 0 < 3 * K * (1 + K / (1 + K)) := by positivity
    linarith
  have hpos2 : 0 < 2 / (1 + K) ^ 3 := by positivity
  have hterm1 : (2 / (1 + K) ^ 3) * (10 - 3 * K * (1 + K / (1 + K))) < 20 := by nlinarith
  have hsq : 0 ≤ 3 * (1 + K / (1 + K) + K * (1 / (1 + K) ^ 2)) ^ 2 := by positivity
  linarith

/-- Derivative formula for `benchFocPRat` whenever $1 + 2K \ne 0$. -/
private lemma hasDerivAt_benchFocPRat {K : ℝ} (hx : 1 + 2 * K ≠ 0) :
    HasDerivAt benchFocPRat
      (-43 + (2 / (1 + 2 * K) ^ 2) * (10 - 3 * K * (1 + 2 * K / (1 + 2 * K))) -
        (1 + 2 * K / (1 + 2 * K)) *
          (3 * (1 + 2 * K / (1 + 2 * K)) + 6 * K / (1 + 2 * K) ^ 2) +
        ((1 - 2 * K) / (1 + 2 * K) ^ 3) * (10 - 4 * K * (1 + 2 * K / (1 + 2 * K))) -
        K * (1 / (1 + 2 * K) ^ 2) *
          (4 * (1 + 2 * K / (1 + 2 * K)) + 8 * K / (1 + 2 * K) ^ 2)) K := by
  have hx2 : (1 + 2 * K) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h2K : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 K := by
    simpa using (hasDerivAt_id K).const_mul (2 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t / (1 + 2 * t))
      (0 + (2 * (1 + 2 * K) - (2 * K) * (0 + 2)) / (1 + 2 * K) ^ 2) K :=
    (hasDerivAt_const K (1 : ℝ)).fun_add
      (h2K.fun_div ((hasDerivAt_const K (1 : ℝ)).fun_add h2K) hx)
  have h2 : HasDerivAt (fun t : ℝ ↦ 10 - 3 * t * (1 + 2 * t / (1 + 2 * t)))
      (0 - ((3 * 1) * (1 + 2 * K / (1 + 2 * K)) +
        (3 * K) * (0 + (2 * (1 + 2 * K) - (2 * K) * (0 + 2)) / (1 + 2 * K) ^ 2))) K :=
    (hasDerivAt_const K (10 : ℝ)).fun_sub
      (((hasDerivAt_id K).const_mul (3 : ℝ)).fun_mul h1)
  have h3 : HasDerivAt (fun t : ℝ ↦ t * (1 / (1 + 2 * t) ^ 2))
      (1 * (1 / (1 + 2 * K) ^ 2) +
        K * ((0 * (1 + 2 * K) ^ 2 - 1 * (2 * (1 + 2 * K) ^ 1 * (0 + 2))) /
          ((1 + 2 * K) ^ 2) ^ 2)) K := by
    refine (hasDerivAt_id K).fun_mul ?_
    exact (hasDerivAt_const K (1 : ℝ)).fun_div
      (((hasDerivAt_const K (1 : ℝ)).fun_add h2K).fun_pow 2) hx2
  have h4 : HasDerivAt (fun t : ℝ ↦ 10 - 4 * t * (1 + 2 * t / (1 + 2 * t)))
      (0 - ((4 * 1) * (1 + 2 * K / (1 + 2 * K)) +
        (4 * K) * (0 + (2 * (1 + 2 * K) - (2 * K) * (0 + 2)) / (1 + 2 * K) ^ 2))) K :=
    (hasDerivAt_const K (10 : ℝ)).fun_sub
      (((hasDerivAt_id K).const_mul (4 : ℝ)).fun_mul h1)
  have hlin : HasDerivAt (fun t : ℝ ↦ 10 - 43 * t) (0 - 43 * 1) K :=
    (hasDerivAt_const K (10 : ℝ)).fun_sub ((hasDerivAt_id K).const_mul (43 : ℝ))
  convert (hlin.fun_add (h1.fun_mul h2)).fun_add (h3.fun_mul h4) using 1
  · rfl
  · field_simp [hx]
    ring

/-- Strict negativity of the derivative of `benchFocPRat` for $K > 0$. -/
private lemma hasDerivAt_benchFocPRat_neg {K : ℝ} (hK : 0 < K) :
    ∃ d < 0, HasDerivAt benchFocPRat d K := by
  have hx : 1 + 2 * K ≠ 0 := by linarith
  refine ⟨_, ?_, hasDerivAt_benchFocPRat hx⟩
  have hpos1 : 0 < 1 + 2 * K := by linarith
  have hterm1 : (2 / (1 + 2 * K) ^ 2) * (10 - 3 * K * (1 + 2 * K / (1 + 2 * K))) < 20 := by
    have hpow2 : 1 < (1 + 2 * K) ^ 2 := by nlinarith
    have hcoeff : 2 / (1 + 2 * K) ^ 2 < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hsub : 10 - 3 * K * (1 + 2 * K / (1 + 2 * K)) < 10 := by
      have : 0 < 3 * K * (1 + 2 * K / (1 + 2 * K)) := by positivity
      linarith
    have hpos2 : 0 < 2 / (1 + 2 * K) ^ 2 := by positivity
    nlinarith
  have hterm2 : 0 ≤ (1 + 2 * K / (1 + 2 * K)) *
      (3 * (1 + 2 * K / (1 + 2 * K)) + 6 * K / (1 + 2 * K) ^ 2) := by positivity
  have hterm3 : ((1 - 2 * K) / (1 + 2 * K) ^ 3) *
      (10 - 4 * K * (1 + 2 * K / (1 + 2 * K))) < 10 := by
    have hrew : ((1 - 2 * K) / (1 + 2 * K) ^ 3) *
        (10 - 4 * K * (1 + 2 * K / (1 + 2 * K))) =
        ((1 - 2 * K) * (10 + 16 * K - 16 * K ^ 2)) / (1 + 2 * K) ^ 4 := by
      field_simp [hx]
      ring
    rw [hrew, div_lt_iff₀ (by positivity)]
    have hpoly : 10 * (1 + 2 * K) ^ 4 - (1 - 2 * K) * (10 + 16 * K - 16 * K ^ 2) =
        84 * K + 288 * K ^ 2 + 288 * K ^ 3 + 160 * K ^ 4 := by ring
    have hpoly_pos : 0 < 84 * K + 288 * K ^ 2 + 288 * K ^ 3 + 160 * K ^ 4 := by positivity
    linarith
  have hterm4 : 0 ≤ K * (1 / (1 + 2 * K) ^ 2) *
      (4 * (1 + 2 * K / (1 + 2 * K)) + 8 * K / (1 + 2 * K) ^ 2) := by positivity
  linarith

/-- Concrete intended-domain witness for `IsInteriorCournot` on the canonical saturating learning
curve $\eta_{\mathrm{sat}}(N) = 1 + \frac{N}{1 + N}$. -/
theorem isInteriorCournot_benchmark :
    IsInteriorCournot 10 1 saturatingLearningCurve 1 := by
  rw [isInteriorCournot_iff]
  simp only [saturatingLearningCurve_apply]
  norm_num

/-- Joint satisfiability of `IsInteriorCournot` with $a > 0$, $b > 0$, and $K > 0$. -/
theorem exists_intended_interiorCournot :
    ∃ a b K : ℝ, 0 < a ∧ 0 < b ∧ 0 < K ∧ IsInteriorCournot a b saturatingLearningCurve K :=
  ⟨10, 1, 1, by norm_num, zero_lt_one, zero_lt_one, isInteriorCournot_benchmark⟩

/-- Helper deducing strict antitonicity on `(0, ∞)` from existence of a negative derivative. -/
private lemma strictAntiOn_Ioi_of_neg_deriv {f : ℝ → ℝ}
    (hf : ∀ K ∈ Set.Ioi (0 : ℝ), ∃ d < 0, HasDerivAt f d K) :
    StrictAntiOn f (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact fun K hK ↦ (hf K hK).choose_spec.2.continuousAt.continuousWithinAt
  · intro K hK
    rw [interior_Ioi] at hK
    obtain ⟨d, hd, hderiv⟩ := hf K hK
    rwa [hderiv.deriv]

/-- Helper deducing a unique positive root in `(0, 1]` from strict antitonicity, continuity on
`[0, 1]`, and opposite endpoint signs. -/
private lemma existsUnique_pos_root_of_Icc {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Set.Ioi 0)) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hf0 : 0 < f 0) (hf1 : f 1 < 0) :
    ∃! K : ℝ, 0 < K ∧ f K = 0 := by
  obtain ⟨K₀, hK₀_mem, hK₀_eq⟩ := intermediate_value_Icc' zero_le_one hcont ⟨hf1.le, hf0.le⟩
  have hK₀_pos : 0 < K₀ := by
    rcases lt_or_eq_of_le hK₀_mem.1 with hlt | rfl
    · exact hlt
    · linarith
  exact ⟨K₀, ⟨hK₀_pos, hK₀_eq⟩, fun K ⟨hK_pos, hK_eq⟩ ↦
    hanti.injOn hK_pos hK₀_pos (hK_eq.trans hK₀_eq.symm)⟩

/-- Concrete intended-domain witness for `IsStage1Regular` on the canonical saturating learning
curve $\eta_{\mathrm{sat}}(N) = 1 + \frac{N}{1 + N}$. -/
theorem isStage1Regular_benchmark :
    IsStage1Regular 10 1 40 1 saturatingLearningCurve := by
  rw [isStage1Regular_iff]
  have hF_anti : StrictAntiOn (noExpFocF 10 1 40 1 saturatingLearningCurve) (Set.Ioi 0) := by
    refine strictAntiOn_Ioi_of_neg_deriv fun K hK ↦ ?_
    obtain ⟨d, hd, hrat⟩ := hasDerivAt_benchFocFRat_neg hK
    refine ⟨d, hd, hrat.congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_Ioi.mem_nhds (show (-1 / 2 : ℝ) < K by linarith [show 0 < K from hK])]
      with t ht
    exact noExpFocF_bench_eqOn ht
  have hP_anti : StrictAntiOn (noExpFocP 10 1 40 1 saturatingLearningCurve) (Set.Ioi 0) := by
    refine strictAntiOn_Ioi_of_neg_deriv fun K hK ↦ ?_
    obtain ⟨d, hd, hrat⟩ := hasDerivAt_benchFocPRat_neg hK
    refine ⟨d, hd, hrat.congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_Ioi.mem_nhds (show (-1 / 2 : ℝ) < K by linarith [show 0 < K from hK])]
      with t ht
    exact noExpFocP_bench_eqOn ht
  have hF_cont_Icc : ContinuousOn (noExpFocF 10 1 40 1 saturatingLearningCurve) (Set.Icc 0 1) := by
    refine ContinuousOn.congr (f := benchFocFRat) (fun K hK ↦ ?_) (fun K hK ↦ ?_)
    · have hx : 1 + K ≠ 0 := by have := hK.1; linarith
      exact (hasDerivAt_benchFocFRat hx).continuousAt.continuousWithinAt
    · have : (-1 / 2 : ℝ) < K := by have := hK.1; linarith
      exact noExpFocF_bench_eqOn this
  have hP_cont_Icc : ContinuousOn (noExpFocP 10 1 40 1 saturatingLearningCurve) (Set.Icc 0 1) := by
    refine ContinuousOn.congr (f := benchFocPRat) (fun K hK ↦ ?_) (fun K hK ↦ ?_)
    · have hx : 1 + 2 * K ≠ 0 := by have := hK.1; linarith
      exact (hasDerivAt_benchFocPRat hx).continuousAt.continuousWithinAt
    · have : (-1 / 2 : ℝ) < K := by have := hK.1; linarith
      exact noExpFocP_bench_eqOn this
  have hF0 : noExpFocF 10 1 40 1 saturatingLearningCurve 0 = 20 := by
    rw [noExpFocF_bench_eqOn (by norm_num : (-1 / 2 : ℝ) < 0)]
    simp only [benchFocFRat]; norm_num
  have hF1 : noExpFocF 10 1 40 1 saturatingLearningCurve 1 = -187 / 8 := by
    rw [noExpFocF_bench_eqOn (by norm_num : (-1 / 2 : ℝ) < 1)]
    simp only [benchFocFRat]; norm_num
  have hP0 : noExpFocP 10 1 40 1 saturatingLearningCurve 0 = 20 := by
    rw [noExpFocP_bench_eqOn (by norm_num : (-1 / 2 : ℝ) < 0)]
    simp only [benchFocPRat]; norm_num
  have hP1 : noExpFocP 10 1 40 1 saturatingLearningCurve 1 = -656 / 27 := by
    rw [noExpFocP_bench_eqOn (by norm_num : (-1 / 2 : ℝ) < 1)]
    simp only [benchFocPRat]; norm_num
  exact ⟨by norm_num, hP_anti, hF_anti,
    existsUnique_pos_root_of_Icc hP_anti hP_cont_Icc (by linarith) (by linarith),
    existsUnique_pos_root_of_Icc hF_anti hF_cont_Icc (by linarith) (by linarith)⟩

/-- Joint satisfiability of `IsStage1Regular` with $a > 0$, $b > 0$, $c_1 > 0$, and
$\delta \in (0, 1]$. -/
theorem exists_intended_stage1Regular :
    ∃ a b c₁ δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < c₁ ∧ 0 < δ ∧ δ ≤ 1 ∧
      IsStage1Regular a b c₁ δ saturatingLearningCurve :=
  ⟨10, 1, 40, 1, by norm_num, zero_lt_one, by norm_num, zero_lt_one, le_refl 1,
    isStage1Regular_benchmark⟩

end ConcreteInstantiations

end Papers.arxiv_2607_00168
