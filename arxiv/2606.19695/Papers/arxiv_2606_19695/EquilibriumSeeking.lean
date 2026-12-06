module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion
   Detection", arXiv:2606.19695 (v1), https://arxiv.org/abs/2606.19695. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.WeightedMajority
public import Papers.arxiv_2606_19695.OrientationScheduling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed Equilibrium Seeking (Algorithm 1), Theorem 2, Runtime Analysis, and Witnesses

This module formalizes Section 3.2 (*Algorithm 1: Distributed Equilibrium Seeking* and *Theorem 2:
Convergence to Nash Equilibrium*), Section 3.3 (*Runtime Analysis*), Appendix B (*Proof of
Theorem 2*), and sharpness counterexample witnesses (summarized under `## Formalization Notes` in
`README.md`) of J. Bhargav, M. Ghasemi, and S. Sundaram,
*"A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection"*
(`arXiv:2606.19695v1`).

## Mathematical overview

1. **Distributed Equilibrium Seeking (Algorithm 1) and Freund–Schapire multiplicative weights
   (`orientationScheduling.tex` §3.2, `algorithm1.tex`)**:
   - Intruder loss vector $\ell_t = x_t^\top A^{\mathcal{S}}$ (Equation `(7)`,
     `intruderLoss`), multiplicative-weight dynamics (`wmaWeightSeq`, `wmaStrategy`),
     distributed product best responses (`IsDesTrajectory`), empirical averages $(\bar{x}, \bar{y})$
     and value $\bar{v} = \bar{x}^\top A^{\mathcal{S}} \bar{y}$ (`desEmpiricalValue`), rate
     parameter $\beta = (1 + \sqrt{2 \ln |J| / \tilde{L}})^{-1}$ (Equation `(8)`,
     `desBeta`), and convergence rate
     $\epsilon_T = \frac{\sqrt{2 \tilde{L} \ln |J|}}{T} + \frac{\ln |J|}{T}$
     (Equation `(9)`, `desEpsilon`).
2. **Theorem 2 (`orientationScheduling.tex:96-114`, Appendix B)**:
   - Freund–Schapire cumulative regret bound (`wma_cumulative_loss_le_general`,
     `wma_cumulative_loss_le`), Nash value gap bound
     $v(\mathcal{S}) - \bar{v} \le \epsilon_T$ (`schedulingGameValue_sub_desEmpiricalValue_le`),
     two-sided absolute value bound $|v(\mathcal{S}) - \bar{v}| \le \epsilon_T$
     (`abs_schedulingGameValue_sub_desEmpiricalValue_le`), $\epsilon_T$-Nash equilibrium guarantee
     (`desEmpirical_isApproxNashEquilibrium`), saddle-point duality gap bound
     (`desEmpirical_saddleGap_le`), and Remark 3 coarse upper bound $\tilde{L} = T$
     (`inf_sum_intruderLoss_le_T`).
3. **Section 3.3 Runtime complexity scaling (`orientationScheduling.tex:121-134`)**:
   - Centralized interior-point LP runtime factor $T_{\mathrm{LP}}(\epsilon)$ (`lpRuntimeScale`),
     Algorithm 1 runtime factor $T_{\mathrm{alg}}(\epsilon)$ (`desRuntimeScale`), and Section 5.1
     orientation space benchmark $4^{10} = 1048576$ vs $10 \times 4 = 40$
     (`card_jointOrientations_four_ten`).
4. **Sharpness counterexample witnesses (see `## Formalization Notes` in `README.md`)**:
   - `literalNegExpUpdate_counterexample`: shows that the negative exponent printed in
     Equation `(6)` ($w_{t+1}(j) = w_t(j) \beta^{-\ell_t(j)}$ with $\beta \in (0, 1)$) amplifies
     high-loss paths on a $[0, 1]$-normalized `SensingModel`.
   - `unnormalizedPayoff_counterexample`: shows that without the $[0, 1]$ payoff normalization of
     `experiments.tex:39` Footnote 2, $v(\mathcal{S}) - \bar{v} > \epsilon_T$ on an unnormalized
     `SensingModel` ($A^{\{()\}} = \mathrm{diag}(1200, 2400)$ at $T = 2$).

## Main declarations

- `Papers.arxiv_2606_19695.intruderLoss`,
  `Papers.arxiv_2606_19695.desBeta`,
  `Papers.arxiv_2606_19695.desEpsilon`,
  `Papers.arxiv_2606_19695.wmaWeightSeq`,
  `Papers.arxiv_2606_19695.wmaStrategy`,
  `Papers.arxiv_2606_19695.wma_cumulative_loss_le`,
  `Papers.arxiv_2606_19695.IsDesTrajectory`,
  `Papers.arxiv_2606_19695.desEmpiricalValue`,
  `Papers.arxiv_2606_19695.schedulingGameValue_sub_desEmpiricalValue_le`,
  `Papers.arxiv_2606_19695.abs_schedulingGameValue_sub_desEmpiricalValue_le`,
  `Papers.arxiv_2606_19695.desEmpirical_isApproxNashEquilibrium`,
  `Papers.arxiv_2606_19695.desEmpirical_saddleGap_le`,
  `Papers.arxiv_2606_19695.lpRuntimeScale`,
  `Papers.arxiv_2606_19695.desRuntimeScale`,
  `Papers.arxiv_2606_19695.literalNegExpUpdate_counterexample`,
  `Papers.arxiv_2606_19695.unnormalizedPayoff_counterexample`

## Source correspondence

- `orientationScheduling.tex`:
  - Equation `(7)` (lines 71–74)
  - Algorithm 1 (Equation `(6)`, `algorithm1.tex` lines 1–26)
  - Theorem 2 (Equations `(8)`–`(9)`, lines 96–114),
    Appendix B (`appendix.tex` lines 88–91)
  - Section 3.3 (*Runtime Analysis*, lines 121–134)

## Formalization notes

See `## Formalization Notes` in `README.md`:
1. In Line 7 of Algorithm 1 (Equation `(6)`, `algorithm1.tex:19` and
   `orientationScheduling.tex:50`), the multiplicative weight update for the minimizing intruder is
   printed with a negative exponent $w_{t+1}(j) = w_t(j) \beta^{-\ell_t(j)}$ ($\beta \in (0, 1)$)
   rather than the Freund–Schapire update $w_{t+1}(j) = w_t(j) \beta^{\ell_t(j)}$
   (`literalNegExpUpdate_counterexample`).
2. Theorem 2 (`orientationScheduling.tex:96-114`) invokes Corollary 2 of
   Freund and Schapire (1996), which requires per-step losses $\ell_t(j) \in [0, 1]$ (corresponding
   to the $[0, 1]$ payoff matrix normalization stated in `experiments.tex:39`, Footnote 2); without
   this bound, the unscaled bound $v(\mathcal{S}) - \bar{v} \le \epsilon_T$ does not hold
   (`unnormalizedPayoff_counterexample`).
-/

public section

namespace Papers.arxiv_2606_19695

/-! ### Section 3.2, Algorithm 1 & Appendix B: Distributed Equilibrium Seeking and Theorem 2 -/

section DistributedEquilibriumSeeking

variable {I J : Type*} [Fintype I]

/-- **Equation `(7)` (`orientationScheduling.tex:71-74`)**: the
intruder's loss vector $\ell_t = x_t^\top A^{\mathcal{S}} \in \mathbb{R}^J$ at iteration $t$, with
components $\ell_t(j) = \sum_{i \in I} x_t(i) A_{i j}$. -/
@[expose] def intruderLoss (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) (j : J) : ℝ :=
  ∑ i : I, x.weights i * A i j

/-- Definitional formula for `intruderLoss`. -/
theorem intruderLoss_def (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) (j : J) :
    intruderLoss A x j = ∑ i : I, x.weights i * A i j :=
  rfl

/-- If $0 \le A_{i j} \le M$ for all $(i, j)$, then $0 \le \ell_t(j) \le M$ for every defender
mixed strategy $x \in \Delta(I)$ and path $j \in J$. -/
theorem intruderLoss_mem_Icc {A : I → J → ℝ} {M : ℝ}
    (hnonneg : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ M)
    (x : Convexity.StdSimplex ℝ I) (j : J) :
    0 ≤ intruderLoss A x j ∧ intruderLoss A x j ≤ M := by
  rw [intruderLoss_def]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (x.weights_nonneg i) (hnonneg i j), ?_⟩
  calc
    ∑ i : I, x.weights i * A i j ≤ ∑ i : I, x.weights i * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i j) (x.weights_nonneg i)
    _ = M := by rw [← Finset.sum_mul, x.total_of_fintype, one_mul]

variable [Fintype J]

/-- The expected payoff $x^\top A y$ equals the inner product $\sum_{j \in J} \ell(j) y(j)$ of the
intruder's loss vector $\ell = x^\top A$ with the intruder's mixed strategy $y$. -/
theorem expectedGamePayoff_eq_sum_intruderLoss
    (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff A x y = ∑ j : J, intruderLoss A x j * y.weights j := by
  rw [expectedGamePayoff_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intruderLoss_def, Finset.sum_mul]

/-- Linearity of `expectedGamePayoff` in the first argument under `empiricalStrategy`. -/
theorem expectedGamePayoff_empiricalStrategy_left
    (A : I → J → ℝ) (xSeq : ℕ → Convexity.StdSimplex ℝ I) {T : ℕ} (hT : 1 ≤ T)
    (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff A (empiricalStrategy xSeq hT) y =
      (∑ t ∈ Finset.range T, expectedGamePayoff A (xSeq t) y) / (T : ℝ) := by
  simp only [expectedGamePayoff_def, weights_empiricalStrategy_apply]
  have h1 : ∀ i : I,
      ∑ j : J, (∑ t ∈ Finset.range T, (xSeq t).weights i) / (T : ℝ) * A i j * y.weights j =
        (∑ t ∈ Finset.range T, ∑ j : J, (xSeq t).weights i * A i j * y.weights j) / (T : ℝ) := by
    intro i
    calc
      ∑ j : J, (∑ t ∈ Finset.range T, (xSeq t).weights i) / (T : ℝ) * A i j * y.weights j
          = ∑ j : J,
              (∑ t ∈ Finset.range T, (xSeq t).weights i * A i j * y.weights j) / (T : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (∑ j : J, ∑ t ∈ Finset.range T, (xSeq t).weights i * A i j * y.weights j) / (T : ℝ) := by
            rw [← Finset.sum_div]
      _ = (∑ t ∈ Finset.range T, ∑ j : J, (xSeq t).weights i * A i j * y.weights j) / (T : ℝ) := by
            rw [Finset.sum_comm]
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Linearity of `expectedGamePayoff` in the second argument under `empiricalStrategy`. -/
theorem expectedGamePayoff_empiricalStrategy_right
    (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I)
    (ySeq : ℕ → Convexity.StdSimplex ℝ J) {T : ℕ} (hT : 1 ≤ T) :
    expectedGamePayoff A x (empiricalStrategy ySeq hT) =
      (∑ t ∈ Finset.range T, expectedGamePayoff A x (ySeq t)) / (T : ℝ) := by
  simp only [expectedGamePayoff_def, weights_empiricalStrategy_apply]
  have h1 : ∀ i : I,
      ∑ j : J, x.weights i * A i j * ((∑ t ∈ Finset.range T, (ySeq t).weights j) / (T : ℝ)) =
        (∑ t ∈ Finset.range T, ∑ j : J, x.weights i * A i j * (ySeq t).weights j) / (T : ℝ) := by
    intro i
    calc
      ∑ j : J, x.weights i * A i j * ((∑ t ∈ Finset.range T, (ySeq t).weights j) / (T : ℝ))
          = ∑ j : J,
              (∑ t ∈ Finset.range T, x.weights i * A i j * (ySeq t).weights j) / (T : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_div_assoc', ← Finset.mul_sum]
      _ = (∑ j : J, ∑ t ∈ Finset.range T, x.weights i * A i j * (ySeq t).weights j) / (T : ℝ) := by
            rw [← Finset.sum_div]
      _ = (∑ t ∈ Finset.range T, ∑ j : J, x.weights i * A i j * (ySeq t).weights j) / (T : ℝ) := by
            rw [Finset.sum_comm]
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- **Equation `(8)` (`orientationScheduling.tex:100-102`)**: the
multiplicative penalty parameter
$$\beta = \left(1 + \sqrt{\frac{2 \ln |J|}{\tilde{L}}}\right)^{-1}.$$ -/
noncomputable abbrev desBeta (J' : Type*) [Fintype J'] (Ltilde : ℝ) : ℝ :=
  GameTheory.wmaBeta J' Ltilde

/-- Definitional formula for `desBeta`. -/
theorem desBeta_def (J' : Type*) [Fintype J'] (Ltilde : ℝ) :
    desBeta J' Ltilde = (1 + Real.sqrt (2 * Real.log (Fintype.card J') / Ltilde))⁻¹ :=
  GameTheory.wmaBeta_def J' Ltilde

/-- `desBeta J' Ltilde` is strictly positive for any `Ltilde : ℝ`. -/
theorem desBeta_pos (J' : Type*) [Fintype J'] (Ltilde : ℝ) :
    0 < desBeta J' Ltilde :=
  GameTheory.wmaBeta_pos J' Ltilde

/-- **Equation `(9)` (`orientationScheduling.tex:106-113`)**: the convergence
error bound after $T$ iterations of Algorithm 1:
$$\epsilon_T = \frac{\sqrt{2 \tilde{L} \ln |J|}}{T} + \frac{\ln |J|}{T}.$$ -/
noncomputable def desEpsilon (J' : Type*) [Fintype J'] (Ltilde : ℝ) (T : ℕ) : ℝ :=
  GameTheory.wmaRegretBound J' Ltilde / (T : ℝ)

/-- Definitional formula for `desEpsilon`. -/
theorem desEpsilon_def (J' : Type*) [Fintype J'] (Ltilde : ℝ) (T : ℕ) :
    desEpsilon J' Ltilde T =
      Real.sqrt (2 * Ltilde * Real.log (Fintype.card J')) / (T : ℝ) +
        Real.log (Fintype.card J') / (T : ℝ) := by
  rw [desEpsilon, GameTheory.wmaRegretBound_def, add_div]

/-- Standard Freund–Schapire multiplicative-weight sequence (`orientationScheduling.tex:50`,
`algorithm1.tex:6,19`, with the repaired positive loss exponent
$w_{t+1}(j) = w_t(j) \beta^{\ell_t(j)}$ for a sequence of loss vectors
$\ell : \mathbb{N} \to J \to \mathbb{R}$):
$w_0(j) = 1 / |J|$ and $w_{t+1}(j) = w_t(j) \beta^{\ell_t(j)}$. -/
noncomputable abbrev wmaWeightSeq (β : ℝ) (ℓ : ℕ → J → ℝ) : ℕ → J → ℝ :=
  GameTheory.wmaWeightSeq β ℓ

@[simp, grind =]
theorem wmaWeightSeq_zero (β : ℝ) (ℓ : ℕ → J → ℝ) (j : J) :
    wmaWeightSeq β ℓ 0 j = (Fintype.card J : ℝ)⁻¹ :=
  GameTheory.wmaWeightSeq_zero β ℓ j

@[simp, grind =]
theorem wmaWeightSeq_succ (β : ℝ) (ℓ : ℕ → J → ℝ) (t : ℕ) (j : J) :
    wmaWeightSeq β ℓ (t + 1) j = wmaWeightSeq β ℓ t j * β ^ (ℓ t j) :=
  GameTheory.wmaWeightSeq_succ β ℓ t j

/-- Closed-form product formula for `wmaWeightSeq`:
$w_T(j) = |J|^{-1} \beta^{\sum_{t < T} \ell_t(j)}$ when $\beta > 0$. -/
theorem wmaWeightSeq_eq_inv_card_mul_rpow {β : ℝ} (hβ : 0 < β) (ℓ : ℕ → J → ℝ) (T : ℕ) (j : J) :
    wmaWeightSeq β ℓ T j =
      (Fintype.card J : ℝ)⁻¹ * β ^ (∑ t ∈ Finset.range T, ℓ t j) :=
  GameTheory.wmaWeightSeq_eq_inv_card_mul_rpow hβ ℓ T j

/-- When $J$ is nonempty and $\beta > 0$, every weight $w_t(j)$ is strictly positive. -/
theorem wmaWeightSeq_pos [Nonempty J] {β : ℝ} (hβ : 0 < β) (ℓ : ℕ → J → ℝ) (t : ℕ) (j : J) :
    0 < wmaWeightSeq β ℓ t j :=
  GameTheory.wmaWeightSeq_pos hβ ℓ t j

/-- At iteration $t = 0$, the total weight $\sum_{j \in J} w_0(j)$ is $1$. -/
theorem sum_wmaWeightSeq_zero [Nonempty J] (β : ℝ) (ℓ : ℕ → J → ℝ) :
    ∑ j : J, wmaWeightSeq β ℓ 0 j = 1 :=
  GameTheory.sum_wmaWeightSeq_zero β ℓ

/-- Normalized intruder mixed strategy $y_t = w_t / (\mathbf{1}^\top w_t) \in \Delta(J)$ at
iteration $t$ (Line 3 of Algorithm 1, `algorithm1.tex:9`). -/
noncomputable abbrev wmaStrategy [Nonempty J] {β : ℝ} (hβ : 0 < β) (ℓ : ℕ → J → ℝ) (t : ℕ) :
    Convexity.StdSimplex ℝ J :=
  GameTheory.wmaStrategy hβ ℓ t

/-- Definitional formula for `wmaStrategy`. -/
theorem wmaStrategy_def [Nonempty J] {β : ℝ} (hβ : 0 < β) (ℓ : ℕ → J → ℝ) (t : ℕ) (j : J) :
    (wmaStrategy hβ ℓ t).weights j =
      wmaWeightSeq β ℓ t j / ∑ j' : J, wmaWeightSeq β ℓ t j' :=
  GameTheory.weights_wmaStrategy_apply hβ ℓ t j

/-- **Freund–Schapire Multiplicative-Weights Cumulative Loss Bound (`freund1996game`, Theorem 1)**:
for any sequence of loss vectors $\ell : \mathbb{N} \to J \to [0, 1]$ and any parameter
$\beta \in (0, 1)$, the cumulative expected loss of `wmaStrategy` over $T$ rounds satisfies, for
every pure action $j^\star \in J$,
$$\sum_{t < T} \sum_{j \in J} \ell_t(j) y_t(j) \le
  \frac{\ln(1 / \beta)}{1 - \beta} \sum_{t < T} \ell_t(j^\star) + \frac{\ln |J|}{1 - \beta}.$$ -/
theorem wma_cumulative_loss_le_general [Nonempty J] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ℓ : ℕ → J → ℝ} (hℓ0 : ∀ t j, 0 ≤ ℓ t j) (hℓ1 : ∀ t j, ℓ t j ≤ 1)
    (T : ℕ) (jStar : J) :
    ∑ t ∈ Finset.range T, ∑ j : J, ℓ t j * (wmaStrategy hβ0 ℓ t).weights j ≤
      (Real.log (1 / β) / (1 - β)) * (∑ t ∈ Finset.range T, ℓ t jStar) +
        Real.log (Fintype.card J) / (1 - β) :=
  GameTheory.wma_cumulative_loss_le_general hβ0 hβ1 hℓ0 hℓ1 T jStar

/-- **Tuned Freund–Schapire Regret Bound (`freund1996game`, Theorem 1 & Corollary 2)**: with
$\beta = \mathrm{desBeta}\ J\ \tilde{L} = (1 + \sqrt{2 \ln |J| / \tilde{L}})^{-1}$ where
$\tilde{L} > 0$ and $\min_{j \in J} \sum_{t < T} \ell_t(j) \le \tilde{L}$, any $[0, 1]$-bounded
loss sequence $\ell$ satisfies
$$\sum_{t < T} \sum_{j \in J} \ell_t(j) y_t(j) \le
  \min_{j \in J} \sum_{t < T} \ell_t(j) + \sqrt{2 \tilde{L} \ln |J|} + \ln |J|.$$ -/
theorem wma_cumulative_loss_le [Nonempty J] {ℓ : ℕ → J → ℝ}
    (hℓ0 : ∀ t j, 0 ≤ ℓ t j) (hℓ1 : ∀ t j, ℓ t j ≤ 1)
    (T : ℕ) {Ltilde : ℝ} (hLpos : 0 < Ltilde)
    (hLtilde : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j) ≤
      Ltilde) :
    ∑ t ∈ Finset.range T, ∑ j : J, ℓ t j * (wmaStrategy (desBeta_pos J Ltilde) ℓ t).weights j ≤
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j) +
        Real.sqrt (2 * Ltilde * Real.log (Fintype.card J)) +
        Real.log (Fintype.card J) := by
  rw [add_assoc, ← GameTheory.wmaRegretBound_def]
  exact GameTheory.wma_cumulative_loss_le hℓ0 hℓ1 T hLpos hLtilde

variable {Q Θ : Type*} [DecidableEq Q] [Fintype Θ]

/-- Relational predicate characterizing any valid execution of Algorithm 1
(*Distributed Equilibrium Seeking*, `algorithm1.tex:1-26`) with arbitrary tie-breaking among
per-sensor best responses in Line 4:
at each iteration $t$, $y_t = w_t / (\mathbf{1}^\top w_t)$, each sensor $q \in \mathcal{S}$ selects
$\sigma^{q\star}_t \in \argmax_{\sigma \in \Delta(\Theta)} \sigma^\top A^q y_t$, the defender forms
the product strategy $x_t = \bigotimes_{q \in \mathcal{S}} \sigma^{q\star}_t$, the intruder observes
loss $\ell_t = x_t^\top A^{\mathcal{S}}$, and weights update via
$w_{t+1}(j) = w_t(j) \beta^{\ell_t(j)}$. -/
@[expose] def IsDesTrajectory [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) {β : ℝ} (hβ : 0 < β)
    (σSeq : ℕ → S → Convexity.StdSimplex ℝ Θ)
    (xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ))
    (ySeq : ℕ → Convexity.StdSimplex ℝ J) : Prop :=
  let ℓ : ℕ → J → ℝ := fun t j ↦ intruderLoss (defenderPayoffMatrix M S) (xSeq t) j
  (∀ t, ySeq t = wmaStrategy hβ ℓ t) ∧
    (∀ t, xSeq t = productMixedStrategy (σSeq t)) ∧
    (∀ t (q : S) (σ : Convexity.StdSimplex ℝ Θ),
      expectedGamePayoff (subGameMatrix M q.1) σ (ySeq t) ≤
        expectedGamePayoff (subGameMatrix M q.1) (σSeq t q) (ySeq t))

/-- Definitional formula for `IsDesTrajectory`. -/
theorem isDesTrajectory_def [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) {β : ℝ} (hβ : 0 < β)
    (σSeq : ℕ → S → Convexity.StdSimplex ℝ Θ)
    (xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ))
    (ySeq : ℕ → Convexity.StdSimplex ℝ J) :
    IsDesTrajectory M S hβ σSeq xSeq ySeq =
      (let ℓ : ℕ → J → ℝ := fun t j ↦ intruderLoss (defenderPayoffMatrix M S) (xSeq t) j
       (∀ t, ySeq t = wmaStrategy hβ ℓ t) ∧
         (∀ t, xSeq t = productMixedStrategy (σSeq t)) ∧
         (∀ t (q : S) (σ : Convexity.StdSimplex ℝ Θ),
           expectedGamePayoff (subGameMatrix M q.1) σ (ySeq t) ≤
             expectedGamePayoff (subGameMatrix M q.1) (σSeq t q) (ySeq t))) :=
  rfl

/-- Empirical game value $\bar{v} = \bar{x}^\top A^{\mathcal{S}} \bar{y}$ returned by Line 9 of
Algorithm 1 (`algorithm1.tex:23`). -/
@[expose] noncomputable def desEmpiricalValue
    (M : SensingModel Q Θ J) (S : Finset Q)
    (xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ))
    (ySeq : ℕ → Convexity.StdSimplex ℝ J) {T : ℕ} (hT : 1 ≤ T) : ℝ :=
  expectedGamePayoff (defenderPayoffMatrix M S)
    (empiricalStrategy xSeq hT) (empiricalStrategy ySeq hT)

/-- Definitional formula for `desEmpiricalValue`. -/
theorem desEmpiricalValue_def
    (M : SensingModel Q Θ J) (S : Finset Q)
    (xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ))
    (ySeq : ℕ → Convexity.StdSimplex ℝ J) {T : ℕ} (hT : 1 ≤ T) :
    desEmpiricalValue M S xSeq ySeq hT =
      expectedGamePayoff (defenderPayoffMatrix M S)
        (empiricalStrategy xSeq hT) (empiricalStrategy ySeq hT) :=
  rfl

/-- In any DES trajectory, by Theorem 1 (`productMixedStrategy_isMax_of_subGame_isMax`), every
defender iterate $x_t = \bigotimes_{q \in \mathcal{S}} \sigma^{q\star}_t$ is a global best response
to $y_t$ with respect to the full game matrix $A^{\mathcal{S}}$. -/
theorem IsDesTrajectory.defender_isBestResponse [Nonempty J]
    {M : SensingModel Q Θ J} {S : Finset Q} {β : ℝ} {hβ : 0 < β}
    {σSeq : ℕ → S → Convexity.StdSimplex ℝ Θ}
    {xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ)}
    {ySeq : ℕ → Convexity.StdSimplex ℝ J}
    (hdes : IsDesTrajectory M S hβ σSeq xSeq ySeq) (t : ℕ)
    (x : Convexity.StdSimplex ℝ (S → Θ)) :
    expectedGamePayoff (defenderPayoffMatrix M S) x (ySeq t) ≤
      expectedGamePayoff (defenderPayoffMatrix M S) (xSeq t) (ySeq t) := by
  rw [hdes.2.1 t]
  exact productMixedStrategy_isMax_of_subGame_isMax M S (ySeq t) (σSeq t) (hdes.2.2 t) x

/-- Constructive existence of a canonical `IsDesTrajectory` using `perSensorBestResponse`. -/
noncomputable def canonicalDesState [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) (β : ℝ) :
    ℕ → { w : J → ℝ // ∀ j, 0 < w j }
  | 0 =>
    ⟨fun _ ↦ (Fintype.card J : ℝ)⁻¹,
      fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)⟩
  | t + 1 =>
    let st := canonicalDesState M S β t
    let yt := normalizeWeights st.1 st.2
    let xt := distributedBestResponse M S yt
    let ℓt := intruderLoss (defenderPayoffMatrix M S) xt
    if hβ : 0 < β then
      ⟨fun j ↦ st.1 j * β ^ (ℓt j),
        fun j ↦ mul_pos (st.2 j) (Real.rpow_pos_of_pos hβ _)⟩
    else
      st

/-- Canonical per-sensor strategy trajectory of Algorithm 1. -/
noncomputable def canonicalDesPerSensorSeq [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) (β : ℝ) (t : ℕ) (q : S) :
    Convexity.StdSimplex ℝ Θ :=
  let st := canonicalDesState M S β t
  perSensorBestResponse M q.1 (normalizeWeights st.1 st.2)

/-- Canonical joint defender strategy trajectory $x_t$ of Algorithm 1. -/
noncomputable def canonicalDesDefenderSeq [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) (β : ℝ) (t : ℕ) :
    Convexity.StdSimplex ℝ (S → Θ) :=
  productMixedStrategy (canonicalDesPerSensorSeq M S β t)

/-- Canonical intruder strategy trajectory $y_t$ of Algorithm 1. -/
noncomputable def canonicalDesIntruderSeq [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) (β : ℝ) (t : ℕ) :
    Convexity.StdSimplex ℝ J :=
  let st := canonicalDesState M S β t
  normalizeWeights st.1 st.2

private lemma canonicalDesState_eq_wmaWeightSeq [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    (canonicalDesState M S β t).1 =
      wmaWeightSeq β
        (fun s j ↦ intruderLoss (defenderPayoffMatrix M S) (canonicalDesDefenderSeq M S β s) j)
        t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    ext j
    dsimp [canonicalDesState]
    rw [dite_eq_left_of_eq_true (eq_true hβ)]
    exact congr_arg (· * _) (congr_fun ih j)

/-- The canonical Algorithm 1 rollout `(canonicalDesPerSensorSeq, canonicalDesDefenderSeq,
canonicalDesIntruderSeq)` forms a valid `IsDesTrajectory`. -/
theorem isDesTrajectory_canonical [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q) {β : ℝ} (hβ : 0 < β) :
    IsDesTrajectory M S hβ
      (canonicalDesPerSensorSeq M S β)
      (canonicalDesDefenderSeq M S β)
      (canonicalDesIntruderSeq M S β) := by
  refine ⟨fun t ↦ ?_, fun _ ↦ rfl,
    fun t q σ ↦ perSensorBestResponse_isMax M q.1 (canonicalDesIntruderSeq M S β t) σ⟩
  ext j
  simp only [canonicalDesIntruderSeq, wmaStrategy_def, weights_normalizeWeights_apply,
    canonicalDesState_eq_wmaWeightSeq M S hβ t]

/-- **Duality sandwich and $\epsilon_T$-saddle-point bound for Algorithm 1
(`orientationScheduling.tex:96-114`, Appendix B `appendix.tex:88-91`)**: for any valid execution
`IsDesTrajectory` of Algorithm 1 over $T \ge 1$ iterations on a $[0, 1]$-normalized game matrix
$A^{\mathcal{S}}$ (`experiments.tex:39`, Footnote 2) with $\beta = \mathrm{desBeta}\ J\ \tilde{L}$
and $\tilde{L} \ge \min_{j \in J} \sum_{t < T} \ell_t(j)$, the empirical strategies
$(\bar{x}, \bar{y})$ satisfy, for every defender strategy $x \in \Delta(\mathcal{S} \to \Theta)$
and intruder strategy $y \in \Delta(J)$,
$$x^\top A^{\mathcal{S}} \bar{y} - \bar{x}^\top A^{\mathcal{S}} y \le \epsilon_T.$$ -/
theorem desEmpirical_saddleGap_le [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q)
    (hnorm : ∀ (i : S → Θ) (j : J), defenderPayoffMatrix M S i j ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) {Ltilde : ℝ} (hLpos : 0 < Ltilde)
    {σSeq : ℕ → S → Convexity.StdSimplex ℝ Θ}
    {xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ)}
    {ySeq : ℕ → Convexity.StdSimplex ℝ J}
    (hdes : IsDesTrajectory M S (desBeta_pos J Ltilde) σSeq xSeq ySeq)
    (hLtilde :
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ ∑ t ∈ Finset.range T,
          intruderLoss (defenderPayoffMatrix M S) (xSeq t) j) ≤ Ltilde)
    (x : Convexity.StdSimplex ℝ (S → Θ)) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff (defenderPayoffMatrix M S) x (empiricalStrategy ySeq hT) -
      expectedGamePayoff (defenderPayoffMatrix M S) (empiricalStrategy xSeq hT) y ≤
        desEpsilon J Ltilde T := by
  let A := defenderPayoffMatrix M S
  let ℓ : ℕ → J → ℝ := fun t j ↦ intruderLoss A (xSeq t) j
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hℓ0 : ∀ t j, 0 ≤ ℓ t j :=
    fun t j ↦ (intruderLoss_mem_Icc (defenderPayoffMatrix_nonneg M S) hnorm (xSeq t) j).1
  have hℓ1 : ∀ t j, ℓ t j ≤ 1 :=
    fun t j ↦ (intruderLoss_mem_Icc (defenderPayoffMatrix_nonneg M S) hnorm (xSeq t) j).2
  have hupper :
      expectedGamePayoff A x (empiricalStrategy ySeq hT) ≤
        (∑ t ∈ Finset.range T, ∑ j : J,
          ℓ t j * (wmaStrategy (desBeta_pos J Ltilde) ℓ t).weights j) / (T : ℝ) := by
    rw [expectedGamePayoff_empiricalStrategy_right]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) hT_pos.le
    calc
      expectedGamePayoff A x (ySeq t) ≤ expectedGamePayoff A (xSeq t) (ySeq t) :=
        hdes.defender_isBestResponse t x
      _ = ∑ j : J, ℓ t j * (wmaStrategy (desBeta_pos J Ltilde) ℓ t).weights j := by
        rw [expectedGamePayoff_eq_sum_intruderLoss, hdes.1 t]
  have hlower :
      (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j)) / (T : ℝ) ≤
        expectedGamePayoff A (empiricalStrategy xSeq hT) y := by
    rw [expectedGamePayoff_empiricalStrategy_left]
    have hsum_y :
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j) ≤
          ∑ t ∈ Finset.range T, expectedGamePayoff A (xSeq t) y := by
      calc
        Finset.univ.inf' Finset.univ_nonempty (fun j' ↦ ∑ t ∈ Finset.range T, ℓ t j')
            = ∑ j : J,
                (Finset.univ.inf' Finset.univ_nonempty (fun j' ↦ ∑ t ∈ Finset.range T, ℓ t j')) *
                  y.weights j := by
              rw [← Finset.mul_sum, y.total_of_fintype, mul_one]
        _ ≤ ∑ j : J, (∑ t ∈ Finset.range T, ℓ t j) * y.weights j :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right
                  (Finset.inf'_le (fun j' ↦ ∑ t ∈ Finset.range T, ℓ t j') (Finset.mem_univ j))
                  (y.weights_nonneg j)
        _ = ∑ t ∈ Finset.range T, expectedGamePayoff A (xSeq t) y := by
              simp_rw [expectedGamePayoff_eq_sum_intruderLoss, Finset.sum_mul]
              rw [Finset.sum_comm]
    exact div_le_div_of_nonneg_right hsum_y hT_pos.le
  have hwma := wma_cumulative_loss_le hℓ0 hℓ1 T hLpos hLtilde
  have hwma_div :
      (∑ t ∈ Finset.range T, ∑ j : J,
        ℓ t j * (wmaStrategy (desBeta_pos J Ltilde) ℓ t).weights j) / (T : ℝ) ≤
        (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range T, ℓ t j)) / (T : ℝ) +
          desEpsilon J Ltilde T := by
    rw [desEpsilon, GameTheory.wmaRegretBound_def, ← add_div, ← add_assoc]
    exact div_le_div_of_nonneg_right hwma hT_pos.le
  linarith

/-- **Theorem 2 (Equation `(9)`, `orientationScheduling.tex:96-114`,
Appendix B `appendix.tex:88-91`)**: for a sensor placement $\mathcal{S} \subseteq \mathcal{Q}$, let
$(\bar{x}, \bar{y})$ and $\bar{v} = \bar{x}^\top A^{\mathcal{S}} \bar{y}$ denote the empirical mixed
strategies and game value returned by Algorithm 1 after $T \ge 1$ iterations on a
$[0, 1]$-normalized payoff matrix $A^{\mathcal{S}}$ (`experiments.tex:39`, Footnote 2) with
$\beta = (1 + \sqrt{2 \ln |J| / \tilde{L}})^{-1}$ (`desBeta J Ltilde`), where
$0 < \tilde{L}$ and $\min_{j \in J} \sum_{t < T} \ell_t(j) \le \tilde{L}$. Then the Nash
equilibrium game value $v(\mathcal{S})$ satisfies
$$v(\mathcal{S}) - \bar{v} \le \epsilon_T =
  \frac{\sqrt{2 \tilde{L} \ln |J|}}{T} + \frac{\ln |J|}{T}.$$ -/
theorem schedulingGameValue_sub_desEmpiricalValue_le [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q)
    (hnorm : ∀ (i : S → Θ) (j : J), defenderPayoffMatrix M S i j ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) {Ltilde : ℝ} (hLpos : 0 < Ltilde)
    {σSeq : ℕ → S → Convexity.StdSimplex ℝ Θ}
    {xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ)}
    {ySeq : ℕ → Convexity.StdSimplex ℝ J}
    (hdes : IsDesTrajectory M S (desBeta_pos J Ltilde) σSeq xSeq ySeq)
    (hLtilde :
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ ∑ t ∈ Finset.range T,
          intruderLoss (defenderPayoffMatrix M S) (xSeq t) j) ≤ Ltilde) :
    schedulingGameValue M S - desEmpiricalValue M S xSeq ySeq hT ≤ desEpsilon J Ltilde T := by
  obtain ⟨xStar, yStar, hNE, hval⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M S)
  have hv_le : schedulingGameValue M S ≤
      expectedGamePayoff (defenderPayoffMatrix M S) xStar (empiricalStrategy ySeq hT) := by
    rw [schedulingGameValue_def, hval]
    exact hNE.2 (empiricalStrategy ySeq hT)
  have hgap := desEmpirical_saddleGap_le M S hnorm hT hLpos hdes hLtilde
    xStar (empiricalStrategy ySeq hT)
  rw [desEmpiricalValue_def]
  linarith

/-- **Two-sided Nash value gap bound for Algorithm 1 (Theorem 2,
`orientationScheduling.tex:96-116`)**: under the hypotheses of Theorem 2, the empirical value
$\bar{v} = \bar{x}^\top A^{\mathcal{S}} \bar{y}$ satisfies the two-sided error bound
$$|v(\mathcal{S}) - \bar{v}| \le \epsilon_T.$$ -/
theorem abs_schedulingGameValue_sub_desEmpiricalValue_le [Nonempty Θ] [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q)
    (hnorm : ∀ (i : S → Θ) (j : J), defenderPayoffMatrix M S i j ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) {Ltilde : ℝ} (hLpos : 0 < Ltilde)
    {σSeq : ℕ → S → Convexity.StdSimplex ℝ Θ}
    {xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ)}
    {ySeq : ℕ → Convexity.StdSimplex ℝ J}
    (hdes : IsDesTrajectory M S (desBeta_pos J Ltilde) σSeq xSeq ySeq)
    (hLtilde :
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ ∑ t ∈ Finset.range T,
          intruderLoss (defenderPayoffMatrix M S) (xSeq t) j) ≤ Ltilde) :
    |schedulingGameValue M S - desEmpiricalValue M S xSeq ySeq hT| ≤ desEpsilon J Ltilde T := by
  obtain ⟨xStar, yStar, hNE, hval⟩ :=
    exists_isZeroSumNashEquilibrium_and_value (defenderPayoffMatrix M S)
  have h1 := schedulingGameValue_sub_desEmpiricalValue_le M S hnorm hT hLpos hdes hLtilde
  have hv_ge : expectedGamePayoff (defenderPayoffMatrix M S) (empiricalStrategy xSeq hT) yStar ≤
      schedulingGameValue M S := by
    rw [schedulingGameValue_def, hval]
    exact hNE.1 (empiricalStrategy xSeq hT)
  have hgap2 := desEmpirical_saddleGap_le M S hnorm hT hLpos hdes hLtilde
    (empiricalStrategy xSeq hT) yStar
  rw [abs_sub_le_iff]
  refine ⟨h1, ?_⟩
  rw [desEmpiricalValue_def]
  linarith

/-- **$\epsilon_T$-Nash equilibrium guarantee for Algorithm 1 (Theorem 2,
`orientationScheduling.tex:96-116`)**: under the hypotheses of Theorem 2, the empirical strategy
pair $(\bar{x}, \bar{y})$ is an $\epsilon_T$-Nash equilibrium of the zero-sum orientation
scheduling game: for every defender mixed strategy $x \in \Delta(\mathcal{S} \to \Theta)$ and
intruder mixed strategy $y \in \Delta(J)$,
$$x^\top A^{\mathcal{S}} \bar{y} \le \bar{v} + \epsilon_T \quad \text{and} \quad
  \bar{v} - \epsilon_T \le \bar{x}^\top A^{\mathcal{S}} y.$$ -/
theorem desEmpirical_isApproxNashEquilibrium [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q)
    (hnorm : ∀ (i : S → Θ) (j : J), defenderPayoffMatrix M S i j ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) {Ltilde : ℝ} (hLpos : 0 < Ltilde)
    {σSeq : ℕ → S → Convexity.StdSimplex ℝ Θ}
    {xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ)}
    {ySeq : ℕ → Convexity.StdSimplex ℝ J}
    (hdes : IsDesTrajectory M S (desBeta_pos J Ltilde) σSeq xSeq ySeq)
    (hLtilde :
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ ∑ t ∈ Finset.range T,
          intruderLoss (defenderPayoffMatrix M S) (xSeq t) j) ≤ Ltilde) :
    (∀ x : Convexity.StdSimplex ℝ (S → Θ),
      expectedGamePayoff (defenderPayoffMatrix M S) x (empiricalStrategy ySeq hT) ≤
        desEmpiricalValue M S xSeq ySeq hT + desEpsilon J Ltilde T) ∧
    (∀ y : Convexity.StdSimplex ℝ J,
      desEmpiricalValue M S xSeq ySeq hT - desEpsilon J Ltilde T ≤
        expectedGamePayoff (defenderPayoffMatrix M S) (empiricalStrategy xSeq hT) y) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have h := desEmpirical_saddleGap_le M S hnorm hT hLpos hdes hLtilde
      x (empiricalStrategy ySeq hT)
    rw [desEmpiricalValue_def]
    linarith
  · have h := desEmpirical_saddleGap_le M S hnorm hT hLpos hdes hLtilde
      (empiricalStrategy xSeq hT) y
    rw [desEmpiricalValue_def]
    linarith

/-- **Remark 3 (`orientationScheduling.tex:116-120`)**: under a $[0, 1]$-normalized payoff matrix
$A^{\mathcal{S}}$, the coarse upper bound $\tilde{L} = T$ automatically satisfies
$\min_{j \in J} \sum_{t < T} \ell_t(j) \le T$. -/
theorem inf_sum_intruderLoss_le_T [Nonempty J]
    (M : SensingModel Q Θ J) (S : Finset Q)
    (hnorm : ∀ (i : S → Θ) (j : J), defenderPayoffMatrix M S i j ≤ 1)
    (xSeq : ℕ → Convexity.StdSimplex ℝ (S → Θ)) (T : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ ∑ t ∈ Finset.range T,
        intruderLoss (defenderPayoffMatrix M S) (xSeq t) j) ≤ (T : ℝ) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine (Finset.inf'_le _ (Finset.mem_univ j₀)).trans ?_
  calc
    ∑ t ∈ Finset.range T, intruderLoss (defenderPayoffMatrix M S) (xSeq t) j₀
        ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦
            (intruderLoss_mem_Icc (defenderPayoffMatrix_nonneg M S) hnorm (xSeq t) j₀).2
    _ = (T : ℝ) := by simp

end DistributedEquilibriumSeeking

/-! ### Section 3.3: Runtime complexity scaling comparison -/

section RuntimeAnalysis

/-- **Centralized interior-point LP runtime scaling factor $T_{\mathrm{LP}}(\epsilon)$
(`orientationScheduling.tex:124`)**:
$$((|\Theta|^{|\mathcal{S}|} + |J|)^3) \log(1 / \epsilon).$$ -/
@[expose] noncomputable def lpRuntimeScale (cardTheta cardS cardJ : ℕ) (ε : ℝ) : ℝ :=
  (((cardTheta ^ cardS + cardJ : ℕ) : ℝ) ^ 3) * Real.log (1 / ε)

/-- Definitional formula for `lpRuntimeScale`. -/
theorem lpRuntimeScale_def (cardTheta cardS cardJ : ℕ) (ε : ℝ) :
    lpRuntimeScale cardTheta cardS cardJ ε =
      (((cardTheta ^ cardS + cardJ : ℕ) : ℝ) ^ 3) * Real.log (1 / ε) :=
  rfl

/-- **Distributed Equilibrium Seeking (Algorithm 1) runtime scaling factor
$T_{\mathrm{alg}}(\epsilon)$ (`orientationScheduling.tex:128`)**:
$$|\mathcal{S}| \, |\Theta|^3 / \epsilon^2.$$ -/
@[expose] noncomputable def desRuntimeScale (cardTheta cardS : ℕ) (ε : ℝ) : ℝ :=
  (cardS : ℝ) * ((cardTheta : ℝ) ^ 3) / (ε ^ 2)

/-- Definitional formula for `desRuntimeScale`. -/
theorem desRuntimeScale_def (cardTheta cardS : ℕ) (ε : ℝ) :
    desRuntimeScale cardTheta cardS ε = (cardS : ℝ) * ((cardTheta : ℝ) ^ 3) / (ε ^ 2) :=
  rfl

/-- **Section 3.2 orientation space example (`orientationScheduling.tex:46`)**: for
$|\mathcal{S}| = 10$ deployed sensors each having $|\Theta| = 4$ orientations, the joint pure
orientation space has $|\Theta|^{|\mathcal{S}|} = 4^{10} = 1048576$ pure strategies, whereas
Algorithm 1 solves $10$ independent size-$4$ subproblems per iteration ($10 \times 4 = 40$ scalar
variables). -/
theorem card_jointOrientations_four_ten :
    (4 : ℕ) ^ 10 = 1048576 ∧ 10 * 4 = 40 := by
  decide

end RuntimeAnalysis

/-! ### Sharpness counterexample witnesses (see `## Formalization Notes` in `README.md`) -/

section SharpnessCounterexamples

/-- Literal negative-exponent weight sequence printed in Equation `(6)`
(`algorithm1.tex:19` and `orientationScheduling.tex:50`):
$w_0(j) = 1 / |J|$ and $w_{t+1}(j) = w_t(j) \beta^{-\ell_t(j)}$. -/
noncomputable def literalNegExpWeightSeq {J : Type*} [Fintype J]
    (β : ℝ) (ℓ : ℕ → J → ℝ) : ℕ → J → ℝ
  | 0 => fun _ ↦ (Fintype.card J : ℝ)⁻¹
  | t + 1 => fun j ↦ literalNegExpWeightSeq β ℓ t j * β ^ (-ℓ t j)

/-- Genuine $[0, 1]$-normalized `SensingModel` on a single deployed sensor $Q = \mathrm{Unit}$,
two orientations $\Theta = \mathrm{Fin}\ 2$, and two intruder paths $J = \mathrm{Fin}\ 2$, with
$p_{\mathrm{detect}} = 1 - e^{-1} \in [1/2, 1 - e^{-2}] \subset (0, 1)$ (so
$-\log(1 - p_{\mathrm{detect}}) = 1$) and diagonal coverage $V_{k j} = \delta_{k j}$:
$A^{\{()\}} = \mathrm{diag}(1, 1) = I_2$, which has Nash equilibrium value
$v(\{()\}) = 1/2$. -/
noncomputable def diagonalUnitSensingModel : SensingModel Unit (Fin 2) (Fin 2) where
  pMin _ := 1 / 2
  pMax _ := 1 - Real.exp (-2)
  pDetect _ := 1 - Real.exp (-1)
  coverageCount _ k j := if k = j then 1 else 0
  pMin_pos _ := by norm_num
  pMin_lt_pMax _ := by
    have h1 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      have h2 := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  pMax_lt_one _ := sub_lt_self 1 (Real.exp_pos (-2))
  pMin_le_pDetect _ := by
    have h1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have h2 := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  pDetect_le_pMax _ := by
    have h1 : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    linarith

/-- On `diagonalUnitSensingModel`, the defender payoff matrix $A^{\{()\}}$ is the $2 \times 2$
identity matrix $A_{i j} = \delta_{i( () ), j} \in [0, 1]$. -/
theorem defenderPayoffMatrix_diagonalUnitSensingModel
    (i : ({()} : Finset Unit) → Fin 2) (j : Fin 2) :
    defenderPayoffMatrix diagonalUnitSensingModel {()} i j =
      if i ⟨(), Finset.mem_singleton_self ()⟩ = j then 1 else 0 := by
  rw [defenderPayoffMatrix_eq_sum_subGameMatrix, Finset.univ_unique,
    Finset.sum_singleton, subGameMatrix_def]
  have hlog : Real.log (1 - diagonalUnitSensingModel.pDetect ()) = -1 := by
    change Real.log (1 - (1 - Real.exp (-1))) = -1
    rw [sub_sub_cancel, Real.log_exp]
  rw [hlog]
  dsimp [diagonalUnitSensingModel]
  split_ifs <;> norm_num

/-- **Counterexample 1 (Note 1 in `## Formalization Notes` of `README.md`: sign of exponent in
Equation `(6)`)**: on the
$[0, 1]$-normalized game `diagonalUnitSensingModel`, when the defender plays pure orientation $0$
at $t = 0$ (so path $0$ incurs high detection loss $\ell_0(0) = 1$ while path $1$ incurs zero loss
$\ell_0(1) = 0$), any $\beta \in (0, 1)$ in the literal negative-exponent update
$w_1(j) = w_0(j) \beta^{-\ell_0(j)}$ assigns *strictly larger* weight and probability to the
high-loss path $0$ than to the zero-loss path $1$ ($w_1(0) = \frac{1}{2} \beta^{-1} >
\frac{1}{2} = w_1(1)$), whereas the Freund–Schapire update $w_1(j) = w_0(j) \beta^{\ell_0(j)}$
correctly downweights the high-loss path ($w_1(0) = \frac{1}{2} \beta < \frac{1}{2} = w_1(1)$). -/
theorem literalNegExpUpdate_counterexample {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let i₀ : ({()} : Finset Unit) → Fin 2 := fun _ ↦ 0
    let xSeq : ℕ → Convexity.StdSimplex ℝ (({()} : Finset Unit) → Fin 2) :=
      fun _ ↦ Convexity.StdSimplex.single i₀
    let ℓ : ℕ → Fin 2 → ℝ :=
      fun t j ↦ intruderLoss (defenderPayoffMatrix diagonalUnitSensingModel {()}) (xSeq t) j
    ℓ 0 1 < ℓ 0 0 ∧
      literalNegExpWeightSeq β ℓ 1 1 < literalNegExpWeightSeq β ℓ 1 0 ∧
      wmaWeightSeq β ℓ 1 0 < wmaWeightSeq β ℓ 1 1 := by
  intro i₀ xSeq ℓ
  have hℓ0 : ℓ 0 0 = 1 := by
    dsimp [ℓ, xSeq]
    rw [intruderLoss_def, ← expectedGamePayoff_single_right, expectedGamePayoff_single_left]
    simp [defenderPayoffMatrix_diagonalUnitSensingModel, i₀]
  have hℓ1 : ℓ 0 1 = 0 := by
    dsimp [ℓ, xSeq]
    rw [intruderLoss_def, ← expectedGamePayoff_single_right, expectedGamePayoff_single_left]
    simp [defenderPayoffMatrix_diagonalUnitSensingModel, i₀]
  refine ⟨by linarith, ?_, ?_⟩
  · simp only [literalNegExpWeightSeq, Fintype.card_fin, Nat.cast_ofNat, hℓ0, hℓ1, neg_zero,
      Real.rpow_zero, mul_one, Real.rpow_neg_one]
    have hinv : 1 < β⁻¹ := (one_lt_inv₀ hβ0).mpr hβ1
    linarith
  · simp only [wmaWeightSeq_succ, wmaWeightSeq_zero, Fintype.card_fin, Nat.cast_ofNat, hℓ0, hℓ1,
      Real.rpow_zero, Real.rpow_one, mul_one]
    linarith

/-- Genuine unnormalized `SensingModel` on $Q = \mathrm{Unit}$, $\Theta = \mathrm{Fin}\ 2$,
$J = \mathrm{Fin}\ 2$ with
$p_{\mathrm{detect}} = 1 - e^{-1200} \in [1/2, 1 - e^{-1600}] \subset (0, 1)$
and diagonal coverage counts $V_{0, 0} = 1$, $V_{1, 1} = 2$, $V_{0, 1} = V_{1, 0} = 0$, so that
$A^{\{()\}} = \mathrm{diag}(1200, 2400)$ has entries $> 1$ before the $[0, 1]$ normalization of
`experiments.tex:39` Footnote 2. -/
noncomputable def unnormalizedSensingModel : SensingModel Unit (Fin 2) (Fin 2) where
  pMin _ := 1 / 2
  pMax _ := 1 - Real.exp (-1600)
  pDetect _ := 1 - Real.exp (-1200)
  coverageCount _ k j :=
    if k = 0 ∧ j = 0 then 1 else if k = 1 ∧ j = 1 then 2 else 0
  pMin_pos _ := by norm_num
  pMin_lt_pMax _ := by
    have h1 : Real.exp (-1600) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1600) (by norm_num)]
      have h2 := Real.add_one_le_exp (1600 : ℝ)
      linarith
    linarith
  pMax_lt_one _ := sub_lt_self 1 (Real.exp_pos (-1600))
  pMin_le_pDetect _ := by
    have h1 : Real.exp (-1200) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1200) (by norm_num)]
      have h2 := Real.add_one_le_exp (1200 : ℝ)
      linarith
    linarith
  pDetect_le_pMax _ := by
    have h1 : Real.exp (-1600) ≤ Real.exp (-1200) :=
      Real.exp_le_exp.mpr (by norm_num)
    linarith

/-- Payoff matrix entries of `unnormalizedSensingModel` on $S = \{()\}$:
$A_{0, 0} = 1200$, $A_{1, 1} = 2400$, and $A_{0, 1} = A_{1, 0} = 0$. -/
theorem defenderPayoffMatrix_unnormalizedSensingModel
    (i : ({()} : Finset Unit) → Fin 2) (j : Fin 2) :
    defenderPayoffMatrix unnormalizedSensingModel {()} i j =
      if i ⟨(), Finset.mem_singleton_self ()⟩ = 0 ∧ j = 0 then 1200
      else if i ⟨(), Finset.mem_singleton_self ()⟩ = 1 ∧ j = 1 then 2400
      else 0 := by
  rw [defenderPayoffMatrix_eq_sum_subGameMatrix, Finset.univ_unique,
    Finset.sum_singleton, subGameMatrix_def]
  have hlog : Real.log (1 - unnormalizedSensingModel.pDetect ()) = -1200 := by
    change Real.log (1 - (1 - Real.exp (-1200))) = -1200
    rw [sub_sub_cancel, Real.log_exp]
  rw [hlog]
  dsimp [unnormalizedSensingModel]
  split_ifs <;> norm_num

/-- Sub-game matrix entries of `unnormalizedSensingModel`:
$A^()_{0, 0} = 1200$, $A^()_{1, 1} = 2400$, and $A^()_{0, 1} = A^()_{1, 0} = 0$. -/
theorem subGameMatrix_unnormalizedSensingModel (k j : Fin 2) :
    subGameMatrix unnormalizedSensingModel () k j =
      if k = 0 ∧ j = 0 then 1200 else if k = 1 ∧ j = 1 then 2400 else 0 := by
  rw [subGameMatrix_def]
  have hlog : Real.log (1 - unnormalizedSensingModel.pDetect ()) = -1200 := by
    change Real.log (1 - (1 - Real.exp (-1200))) = -1200
    rw [sub_sub_cancel, Real.log_exp]
  rw [hlog]
  dsimp [unnormalizedSensingModel]
  split_ifs <;> norm_num

/-- **Counterexample 2 (Note 2 in `## Formalization Notes` of `README.md`: necessity of the
$[0, 1]$ loss/payoff normalization in Theorem 2)**: on `unnormalizedSensingModel`
($A^{\{()\}} = \mathrm{diag}(1200, 2400)$, whose exact
Nash equilibrium value is $v(\{()\}) = 800$ attained at $x^\star = (2/3, 1/3)$ and
$y^\star = (2/3, 1/3)$), running the canonical Algorithm 1 trajectory for $T = 2$ iterations with
$\tilde{L} = 1200 \ge \min_j (\ell_0(j) + \ell_1(j)) = 1200$ yields empirical value
$\bar{v} < 753$, so the gap $v(\{()\}) - \bar{v} > 47$ strictly exceeds
$\epsilon_2 = \frac{\sqrt{2400 \ln 2} + \ln 2}{2} < 26$. -/
theorem unnormalizedPayoff_counterexample :
    let M := unnormalizedSensingModel
    let S : Finset Unit := {()}
    let Ltilde : ℝ := 1200
    let β := desBeta (Fin 2) Ltilde
    let xSeq := canonicalDesDefenderSeq M S β
    let ySeq := canonicalDesIntruderSeq M S β
    let ℓ : ℕ → Fin 2 → ℝ :=
      fun t j ↦ intruderLoss (defenderPayoffMatrix M S) (xSeq t) j
    IsDesTrajectory M S (desBeta_pos (Fin 2) Ltilde)
      (canonicalDesPerSensorSeq M S β) xSeq ySeq ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ ∑ t ∈ Finset.range 2, ℓ t j) ≤ Ltilde ∧
      desEpsilon (Fin 2) Ltilde 2 <
        schedulingGameValue M S - desEmpiricalValue M S xSeq ySeq (by decide : 1 ≤ 2) := by
  intro M S Ltilde β xSeq ySeq ℓ
  have hβ0 : 0 < β := desBeta_pos (Fin 2) Ltilde
  have hdes : IsDesTrajectory M S hβ0 (canonicalDesPerSensorSeq M S β) xSeq ySeq :=
    isDesTrajectory_canonical M S hβ0
  let u : ({()} : Finset Unit) := ⟨(), Finset.mem_singleton_self ()⟩
  let wNE : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  have hwNE_nonneg : ∀ a : Fin 2, 0 ≤ wNE a := by
    intro a; fin_cases a <;> norm_num [wNE]
  have hwNE_sum : ∑ a : Fin 2, wNE a = 1 := by
    rw [Fin.sum_univ_two]; norm_num [wNE]
  let yStar : Convexity.StdSimplex ℝ (Fin 2) := mkStdSimplex wNE hwNE_nonneg hwNE_sum
  let σStar : S → Convexity.StdSimplex ℝ (Fin 2) := fun _ ↦ yStar
  let xStar : Convexity.StdSimplex ℝ (S → Fin 2) := productMixedStrategy σStar
  have hprod_loss : ∀ (σ : S → Convexity.StdSimplex ℝ (Fin 2)) (j : Fin 2),
      intruderLoss (defenderPayoffMatrix M S) (productMixedStrategy σ) j =
        expectedGamePayoff (subGameMatrix M ()) (σ u) (Convexity.StdSimplex.single j) := by
    intro σ j
    have h := expectedGamePayoff_productMixedStrategy M S σ (Convexity.StdSimplex.single j)
    rw [expectedGamePayoff_single_right, ← intruderLoss_def, Finset.univ_unique,
      Finset.sum_singleton] at h
    exact h
  have hxStar_loss : ∀ j : Fin 2, intruderLoss (defenderPayoffMatrix M S) xStar j = 800 := by
    intro j
    rw [hprod_loss σStar j, expectedGamePayoff_single_right, Fin.sum_univ_two]
    fin_cases j <;> simp [M, σStar, yStar, wNE, subGameMatrix_unnormalizedSensingModel] <;> norm_num
  have hyStar_payoff : ∀ k : Fin 2,
      ∑ j : Fin 2, subGameMatrix M () k j * yStar.weights j = 800 := by
    intro k
    rw [Fin.sum_univ_two]
    fin_cases k <;> simp [M, yStar, wNE, subGameMatrix_unnormalizedSensingModel] <;> norm_num
  have hNE : IsZeroSumNashEquilibrium (defenderPayoffMatrix M S) xStar yStar := by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · classical
      rw [expectedGamePayoff_eq_sum_marginalStrategy, expectedGamePayoff_productMixedStrategy,
        Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
      have h1 : ∀ σ : Convexity.StdSimplex ℝ (Fin 2),
          expectedGamePayoff (subGameMatrix M ()) σ yStar = 800 := by
        intro σ
        calc
          expectedGamePayoff (subGameMatrix M ()) σ yStar
              = ∑ k : Fin 2, σ.weights k *
                  (∑ j : Fin 2, subGameMatrix M () k j * yStar.weights j) := by
                rw [expectedGamePayoff_def]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ k : Fin 2, σ.weights k * 800 := by simp_rw [hyStar_payoff]
          _ = 800 := by rw [← Finset.sum_mul, σ.total_of_fintype, one_mul]
      rw [h1, h1]
    · have h1 : ∀ y : Convexity.StdSimplex ℝ (Fin 2),
          expectedGamePayoff (defenderPayoffMatrix M S) xStar y = 800 := by
        intro y
        rw [expectedGamePayoff_eq_sum_intruderLoss]
        simp_rw [hxStar_loss]
        rw [← Finset.mul_sum, y.total_of_fintype, mul_one]
      rw [h1, h1]
  have hval : schedulingGameValue M S = 800 := by
    rw [schedulingGameValue_def, matrixGameValue_eq_of_isZeroSumNashEquilibrium hNE,
      expectedGamePayoff_eq_sum_intruderLoss]
    simp_rw [hxStar_loss]
    rw [← Finset.mul_sum, yStar.total_of_fintype, mul_one]
  have hy0 : ∀ j : Fin 2, (ySeq 0).weights j = 1 / 2 := by
    intro j
    rw [hdes.1 0, wmaStrategy_def, sum_wmaWeightSeq_zero, div_one, wmaWeightSeq_zero,
      Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hσ0 : canonicalDesPerSensorSeq M S β 0 u = Convexity.StdSimplex.single 1 := by
    dsimp [canonicalDesPerSensorSeq]
    let f : Fin 2 → ℝ := fun k ↦ ∑ j : Fin 2, subGameMatrix M () k j * (ySeq 0).weights j
    have hf0 : f 0 = 600 := by
      dsimp [f, M]
      rw [Fin.sum_univ_two, hy0 0, hy0 1,
        subGameMatrix_unnormalizedSensingModel 0 0,
        subGameMatrix_unnormalizedSensingModel 0 1]
      norm_num
    have hf1 : f 1 = 1200 := by
      dsimp [f, M]
      rw [Fin.sum_univ_two, hy0 0, hy0 1,
        subGameMatrix_unnormalizedSensingModel 1 0,
        subGameMatrix_unnormalizedSensingModel 1 1]
      norm_num
    have hspec := (Classical.choose_spec
      (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)).2 1 (Finset.mem_univ 1)
    set kStar := Classical.choose
      (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)
    have hkStar : kStar = 1 := by
      rcases (by omega : kStar = 0 ∨ kStar = 1) with hk | hk
      · rw [hk] at hspec; linarith
      · exact hk
    rw [perSensorBestResponse_def]
    change Convexity.StdSimplex.single kStar = Convexity.StdSimplex.single 1
    rw [hkStar]
  have hℓ0_0 : ℓ 0 0 = 0 := by
    dsimp [ℓ, xSeq, canonicalDesDefenderSeq]
    rw [hprod_loss, hσ0, expectedGamePayoff_single_left, Fin.sum_univ_two]
    simp [M, subGameMatrix_unnormalizedSensingModel]
  have hℓ0_1 : ℓ 0 1 = 2400 := by
    dsimp [ℓ, xSeq, canonicalDesDefenderSeq]
    rw [hprod_loss, hσ0, expectedGamePayoff_single_left, Fin.sum_univ_two]
    simp [M, subGameMatrix_unnormalizedSensingModel]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-1 / 2) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h2
  have hβ_lt : β < 40 / 41 := by
    dsimp [β, Ltilde]
    rw [desBeta_def, Fintype.card_fin, Nat.cast_ofNat]
    have hsqrt : (1 / 40 : ℝ) < Real.sqrt (2 * Real.log 2 / 1200) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 40)]
      refine Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hβ2400_tiny : β ^ (2400 : ℝ) < 1 / 100 := by
    rw [show (2400 : ℝ) = ((30 * 80 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul]
    have hpow30 : β ^ 30 < 1 / 2 :=
      (pow_lt_pow_left₀ hβ_lt hβ0.le (by decide)).trans (by norm_num)
    have hpow80 : (β ^ 30) ^ 80 < (1 / 2 : ℝ) ^ 80 :=
      pow_lt_pow_left₀ hpow30 (pow_nonneg hβ0.le 30) (by decide)
    exact hpow80.trans (by norm_num)
  have hβ2400_lt : β ^ (2400 : ℝ) < 1 / 2 := hβ2400_tiny.trans (by norm_num)
  have hσ1 : canonicalDesPerSensorSeq M S β 1 u = Convexity.StdSimplex.single 0 := by
    dsimp [canonicalDesPerSensorSeq]
    let f : Fin 2 → ℝ := fun k ↦ ∑ j : Fin 2, subGameMatrix M () k j * (ySeq 1).weights j
    have hy1_eq : ∀ j, (ySeq 1).weights j =
        wmaWeightSeq β ℓ 1 j / ∑ j' : Fin 2, wmaWeightSeq β ℓ 1 j' := by
      intro j
      rw [hdes.1 1, wmaStrategy_def]
    have hw1_0 : wmaWeightSeq β ℓ 1 0 = 1 / 2 := by
      simp [hℓ0_0]
    have hw1_1 : wmaWeightSeq β ℓ 1 1 = (1 / 2) * β ^ (2400 : ℝ) := by
      simp [hℓ0_1]
    have hW1_pos : 0 < ∑ j' : Fin 2, wmaWeightSeq β ℓ 1 j' := by
      rw [Fin.sum_univ_two, hw1_0, hw1_1]
      positivity
    have hf_cmp : f 1 < f 0 := by
      have hf0 : f 0 = 1200 * (ySeq 1).weights 0 := by
        dsimp [f, M]
        rw [Fin.sum_univ_two,
          subGameMatrix_unnormalizedSensingModel 0 0,
          subGameMatrix_unnormalizedSensingModel 0 1]
        norm_num
      have hf1 : f 1 = 2400 * (ySeq 1).weights 1 := by
        dsimp [f, M]
        rw [Fin.sum_univ_two,
          subGameMatrix_unnormalizedSensingModel 1 0,
          subGameMatrix_unnormalizedSensingModel 1 1]
        norm_num
      rw [hf0, hf1, hy1_eq 0, hy1_eq 1, hw1_0, hw1_1]
      rw [← mul_div_assoc, ← mul_div_assoc]
      refine div_lt_div_of_pos_right ?_ hW1_pos
      linarith
    have hspec := (Classical.choose_spec
      (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)).2 0 (Finset.mem_univ 0)
    set kStar := Classical.choose
      (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)
    have hkStar : kStar = 0 := by
      rcases (by omega : kStar = 0 ∨ kStar = 1) with hk | hk
      · exact hk
      · rw [hk] at hspec; linarith
    rw [perSensorBestResponse_def]
    change Convexity.StdSimplex.single kStar = Convexity.StdSimplex.single 0
    rw [hkStar]
  have hℓ1_0 : ℓ 1 0 = 1200 := by
    dsimp [ℓ, xSeq, canonicalDesDefenderSeq]
    rw [hprod_loss, hσ1, expectedGamePayoff_single_left, Fin.sum_univ_two]
    simp [M, subGameMatrix_unnormalizedSensingModel]
  have hℓ1_1 : ℓ 1 1 = 0 := by
    dsimp [ℓ, xSeq, canonicalDesDefenderSeq]
    rw [hprod_loss, hσ1, expectedGamePayoff_single_left, Fin.sum_univ_two]
    simp [M, subGameMatrix_unnormalizedSensingModel]
  have hLtilde :
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ t ∈ Finset.range 2, ℓ t j) ≤ Ltilde := by
    refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one, hℓ0_0, hℓ1_0]
    norm_num [Ltilde]
  have hy1_0_gt : (99 / 100 : ℝ) < (ySeq 1).weights 0 := by
    have hy1_eq : (ySeq 1).weights 0 =
        wmaWeightSeq β ℓ 1 0 / ∑ j' : Fin 2, wmaWeightSeq β ℓ 1 j' := by
      rw [hdes.1 1, wmaStrategy_def]
    have hw1_0 : wmaWeightSeq β ℓ 1 0 = 1 / 2 := by simp [hℓ0_0]
    have hw1_1 : wmaWeightSeq β ℓ 1 1 = (1 / 2) * β ^ (2400 : ℝ) := by
      simp [hℓ0_1]
    rw [hy1_eq, Fin.sum_univ_two, hw1_0, hw1_1]
    have hpos : 0 < (1 / 2 : ℝ) + 1 / 2 * β ^ (2400 : ℝ) := by positivity
    rw [lt_div_iff₀ hpos]
    linarith
  have hvbar_lt : desEmpiricalValue M S xSeq ySeq (by decide : 1 ≤ 2) < 753 := by
    rw [desEmpiricalValue_def, expectedGamePayoff_empiricalStrategy_left,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hx0_payoff : expectedGamePayoff (defenderPayoffMatrix M S) (xSeq 0)
        (empiricalStrategy ySeq (by decide : 1 ≤ 2)) =
        2400 * (empiricalStrategy ySeq (by decide : 1 ≤ 2)).weights 1 := by
      rw [expectedGamePayoff_eq_sum_intruderLoss, Fin.sum_univ_two]
      change ℓ 0 0 * _ + ℓ 0 1 * _ = _
      rw [hℓ0_0, hℓ0_1]
      ring
    have hx1_payoff : expectedGamePayoff (defenderPayoffMatrix M S) (xSeq 1)
        (empiricalStrategy ySeq (by decide : 1 ≤ 2)) =
        1200 * (empiricalStrategy ySeq (by decide : 1 ≤ 2)).weights 0 := by
      rw [expectedGamePayoff_eq_sum_intruderLoss, Fin.sum_univ_two]
      change ℓ 1 0 * _ + ℓ 1 1 * _ = _
      rw [hℓ1_0, hℓ1_1]
      ring
    rw [hx0_payoff, hx1_payoff]
    have hybar_sum : (empiricalStrategy ySeq (by decide : 1 ≤ 2)).weights 0 +
        (empiricalStrategy ySeq (by decide : 1 ≤ 2)).weights 1 = 1 := by
      have h := (empiricalStrategy ySeq (by decide : 1 ≤ 2)).total_of_fintype
      rwa [Fin.sum_univ_two] at h
    have hybar0 : (empiricalStrategy ySeq (by decide : 1 ≤ 2)).weights 0 =
        ((ySeq 0).weights 0 + (ySeq 1).weights 0) / 2 := by
      rw [weights_empiricalStrategy_apply, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.cast_ofNat]
    linarith [hy0 0]
  have heps_lt : desEpsilon (Fin 2) Ltilde 2 < 26 := by
    rw [desEpsilon_def, Fintype.card_fin]
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2]
    have hsqrt_lt : Real.sqrt (2 * Ltilde * Real.log 2) < 50 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      dsimp [Ltilde]
      linarith
    exact (add_lt_add_of_lt_of_le (div_lt_div_of_pos_right hsqrt_lt two_pos)
      (div_le_div_of_nonneg_right hlog2_le zero_le_two)).trans (by norm_num)
  refine ⟨hdes, hLtilde, ?_⟩
  linarith

end SharpnessCounterexamples

attribute [nolint defsWithUnderscore]
  intruderLoss
  desBeta
  desEpsilon
  wmaWeightSeq
  wmaStrategy
  IsDesTrajectory
  desEmpiricalValue
  canonicalDesState
  canonicalDesPerSensorSeq
  canonicalDesDefenderSeq
  canonicalDesIntruderSeq
  lpRuntimeScale
  desRuntimeScale
  literalNegExpWeightSeq
  diagonalUnitSensingModel
  unnormalizedSensingModel

end Papers.arxiv_2606_19695

end
