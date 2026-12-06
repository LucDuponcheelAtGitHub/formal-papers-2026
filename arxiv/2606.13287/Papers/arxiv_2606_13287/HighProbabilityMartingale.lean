module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Erickson, Mikael Johansson,
   "Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers",
   arXiv:2606.13287 (v1), https://arxiv.org/abs/2606.13287. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13287.ClippingAndVirtualIterates
public import Papers.arxiv_2606_13287.SubWeibullAndFreedman

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# High-Probability Martingale Concentration and Pathwise Clipped Descent

This module formalizes the martingale-difference concentration and pathwise high-probability
descent analysis for Clipped Asynchronous SGD from Samuel Erickson and Mikael Johansson,
*Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers*
(`arXiv:2606.13287v1`, Section 4 and Appendix B.2):

1. **Martingale difference sequence $Z_t$ and small-gradient masked sequence $\psi_t Z_t$**:
   `highProbMartingaleDiff`, `smallGradIndicator`, `largeGradIndicator`, `maskedMartingaleDiff`,
   and proofs that both $Z_t$ and $\psi_t Z_t$ form martingale difference sequences adapted to the
   shifted filtration $\mathcal{G}_t = \mathcal{F}_{t+1}$ (`isMartingaleDifference_sub_condExp`,
   `isMartingaleDifference_highProbMartingaleDiff`,
   `isMartingaleDifference_maskedMartingaleDiff`).
2. **High-probability one-step descent inequality and Freedman concentration**:
   `lemma_b5_high_prob_descent`, the almost-sure uniform bound
   $|\psi_t Z_t| \le \frac{3}{2} \eta c^2$ (`ae_abs_maskedMartingaleDiff_le`), the conditional
   second-moment bound on $(\psi_t Z_t)^2$ (`condExp_maskedMartingaleDiff_sq_le`), and the
   resulting Freedman concentration inequality (`freedman_maskedMartingaleDiff_sum_bound`).
3. **Case I and Case II high-probability descent sums and combined telescoping bound**:
   the Case I small-gradient high-probability sum (`case_one_high_prob_descent_sum`), the Case II
   large-gradient pathwise and high-probability sums (`case_two_pathwise_descent_step`,
   `case_two_high_prob_descent_sum`), and the combined high-probability average-gradient bound
   (`combined_high_prob_grad_norm_avg_bound`).

## Main declarations

* `Papers.arxiv_2606_13287.highProbMartingaleDiff`: the high-probability martingale difference
  term $Z_t = -\eta \langle \nabla f(x_t), g_t - \mathbb{E}_t g_t \rangle
  - \eta \langle \nabla f(\tilde{x}_t) - \nabla f(x_t), g_t - \mathbb{E}_t g_t \rangle$.
* `Papers.arxiv_2606_13287.smallGradIndicator`,
  `Papers.arxiv_2606_13287.largeGradIndicator`: complementary indicators
  $\psi_t = \mathbf{1}\{\|\nabla f(x_t)\| \le c/2\}$ and
  $1 - \psi_t = \mathbf{1}\{\|\nabla f(x_t)\| > c/2\}$.
* `Papers.arxiv_2606_13287.maskedMartingaleDiff`: the masked martingale difference $\psi_t Z_t$.
* `Papers.arxiv_2606_13287.isMartingaleDifference_maskedMartingaleDiff`,
  `Papers.arxiv_2606_13287.isMartingaleDifference_highProbMartingaleDiff`: martingale-difference
  properties of $\psi_t Z_t$ and $Z_t$.
* `Papers.arxiv_2606_13287.lemma_b5_high_prob_descent`: pathwise high-probability descent lemma
  for the virtual iterate sequence $\tilde{x}_{t+1} = \tilde{x}_t - \eta g_t$.
* `Papers.arxiv_2606_13287.ae_abs_maskedMartingaleDiff_le`,
  `Papers.arxiv_2606_13287.condExp_maskedMartingaleDiff_sq_le`,
  `Papers.arxiv_2606_13287.freedman_maskedMartingaleDiff_sum_bound`: uniform bound, conditional
  second-moment bound, and Freedman concentration inequality for $\sum_{t=0}^{T-1} \psi_t Z_t$.
* `Papers.arxiv_2606_13287.case_one_high_prob_descent_sum`,
  `Papers.arxiv_2606_13287.case_two_pathwise_descent_step`,
  `Papers.arxiv_2606_13287.case_two_high_prob_descent_sum`,
  `Papers.arxiv_2606_13287.combined_high_prob_grad_norm_avg_bound`: Case I, Case II, and combined
  high-probability convergence bounds.

## Source correspondence

* High-probability martingale difference overview (Section 4, `main.tex:616-635`):
  `highProbMartingaleDiff`, `highProbMartingaleDiff_eq_neg_eta_inner`,
  `freedman_maskedMartingaleDiff_sum_bound`.
* Lemma B.5 (`main.tex:1352-1396`):
  `lemma_b5_high_prob_descent`, `IsSmoothObjective.lemma_b5_high_prob_descent`,
  `isMartingaleDifference_highProbMartingaleDiff`.
* Theorem B.6 Case I (`main.tex:1413-1465`):
  `smallGradIndicator`, `maskedMartingaleDiff`, `isMartingaleDifference_maskedMartingaleDiff`,
  `ae_abs_maskedMartingaleDiff_le`, `condExp_maskedMartingaleDiff_sq_le`,
  `freedman_maskedMartingaleDiff_sum_bound`, `case_one_descent_sum_of_freedman_bound`,
  `case_one_high_prob_descent_sum`.
* Theorem B.6 Case II and combined rate (`main.tex:1467-1520`):
  `largeGradIndicator`, `highProbNoiseBound`, `highProbClipBiasBound`, `highProbRateRHS`,
  `case_two_pathwise_descent_step`, `case_two_high_prob_descent_sum`,
  `measureReal_inter_ge_of_nullMeasurableSet`, `measureReal_inter_ge_one_sub`,
  `combined_high_prob_telescoping_bound`, `combined_high_prob_grad_norm_avg_bound`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace RealInnerProductSpace Gradient Topology ENNReal NNReal

namespace Papers.arxiv_2606_13287

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Martingale Difference Sequence $Z_t$ and Masked Sequence $\psi_t Z_t$ -/

/-- The high-probability martingale difference term
$Z_t(\omega) = -\eta \langle \nabla f(x_t(\omega)), g_t(\omega) - \mathbb{E}_t g_t(\omega) \rangle
- \eta \langle \nabla f(\tilde{x}_t(\omega)) - \nabla f(x_t(\omega)),
  g_t(\omega) - \mathbb{E}_t g_t(\omega) \rangle$. -/
@[nolint defsWithUnderscore]
def highProbMartingaleDiff (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  -η * ⟪grad_f (x t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ -
    η * ⟪grad_f (x_tilde t ω) - grad_f (x t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ

theorem highProbMartingaleDiff_def (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η : ℝ) (t : ℕ) (ω : Ω) :
    highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω =
      -η * ⟪grad_f (x t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ -
        η * ⟪grad_f (x_tilde t ω) - grad_f (x t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ := by rfl

/-- Collapsed inner-product representation
$Z_t(\omega) = -\eta \langle \nabla f(\tilde{x}_t(\omega)),
g_t(\omega) - \mathbb{E}[g_t \mid \mathcal{F}_t](\omega) \rangle$. -/
theorem highProbMartingaleDiff_eq_neg_eta_inner (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η : ℝ) (t : ℕ) (ω : Ω) :
    highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω =
      -η * ⟪grad_f (x_tilde t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ := by
  rw [highProbMartingaleDiff_def]
  have h : grad_f (x_tilde t ω) = grad_f (x t ω) + (grad_f (x_tilde t ω) - grad_f (x t ω)) := by
    abel
  conv_rhs => rw [h, inner_add_left]
  ring

theorem highProbMartingaleDiff_eq_inner_neg_eta_smul (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η : ℝ) (t : ℕ) (ω : Ω) :
    highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω =
      ⟪(-η) • grad_f (x_tilde t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ := by
  rw [highProbMartingaleDiff_eq_neg_eta_inner, inner_smul_left, RCLike.conj_to_real]

/-- The small-gradient indicator
$\psi_t(\omega) = \mathbf{1}\{\|\nabla f(x_t(\omega))\| \le c/2\}$. -/
@[nolint defsWithUnderscore]
def smallGradIndicator (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ({ω' | ‖grad_f (x t ω')‖ ≤ c / 2} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω

omit [InnerProductSpace ℝ E] in
theorem smallGradIndicator_def (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    smallGradIndicator grad_f x c t ω =
      ({ω' | ‖grad_f (x t ω')‖ ≤ c / 2} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by rfl

/-- The large-gradient indicator
$1 - \psi_t(\omega) = \mathbf{1}\{\|\nabla f(x_t(\omega))\| > c/2\}$. -/
@[nolint defsWithUnderscore]
def largeGradIndicator (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ({ω' | c / 2 < ‖grad_f (x t ω')‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω

omit [InnerProductSpace ℝ E] in
theorem largeGradIndicator_def (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    largeGradIndicator grad_f x c t ω =
      ({ω' | c / 2 < ‖grad_f (x t ω')‖} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by rfl

omit [InnerProductSpace ℝ E] in
theorem smallGradIndicator_of_le {grad_f : E → E} {x : ℕ → Ω → E} {c : ℝ} {t : ℕ} {ω : Ω}
    (h : ‖grad_f (x t ω)‖ ≤ c / 2) : smallGradIndicator grad_f x c t ω = 1 :=
  indicator_of_mem h _

omit [InnerProductSpace ℝ E] in
theorem smallGradIndicator_of_gt {grad_f : E → E} {x : ℕ → Ω → E} {c : ℝ} {t : ℕ} {ω : Ω}
    (h : c / 2 < ‖grad_f (x t ω)‖) : smallGradIndicator grad_f x c t ω = 0 :=
  indicator_of_notMem (not_le.mpr h) _

omit [InnerProductSpace ℝ E] in
theorem largeGradIndicator_of_gt {grad_f : E → E} {x : ℕ → Ω → E} {c : ℝ} {t : ℕ} {ω : Ω}
    (h : c / 2 < ‖grad_f (x t ω)‖) : largeGradIndicator grad_f x c t ω = 1 :=
  indicator_of_mem h _

omit [InnerProductSpace ℝ E] in
theorem largeGradIndicator_of_le {grad_f : E → E} {x : ℕ → Ω → E} {c : ℝ} {t : ℕ} {ω : Ω}
    (h : ‖grad_f (x t ω)‖ ≤ c / 2) : largeGradIndicator grad_f x c t ω = 0 :=
  indicator_of_notMem (not_lt.mpr h) _

omit [InnerProductSpace ℝ E] in
theorem smallGradIndicator_nonneg (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ smallGradIndicator grad_f x c t ω := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · rw [smallGradIndicator_of_le h]; exact zero_le_one
  · rw [smallGradIndicator_of_gt (lt_of_not_ge h)]

omit [InnerProductSpace ℝ E] in
theorem smallGradIndicator_le_one (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    smallGradIndicator grad_f x c t ω ≤ 1 := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · rw [smallGradIndicator_of_le h]
  · rw [smallGradIndicator_of_gt (lt_of_not_ge h)]; exact zero_le_one

omit [InnerProductSpace ℝ E] in
theorem largeGradIndicator_nonneg (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ largeGradIndicator grad_f x c t ω := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · rw [largeGradIndicator_of_le h]
  · rw [largeGradIndicator_of_gt (lt_of_not_ge h)]; exact zero_le_one

omit [InnerProductSpace ℝ E] in
theorem largeGradIndicator_le_one (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    largeGradIndicator grad_f x c t ω ≤ 1 := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · rw [largeGradIndicator_of_le h]; exact zero_le_one
  · rw [largeGradIndicator_of_gt (lt_of_not_ge h)]

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem smallGradIndicator_mul_self (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    smallGradIndicator grad_f x c t ω * smallGradIndicator grad_f x c t ω =
      smallGradIndicator grad_f x c t ω := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · simp [smallGradIndicator_of_le h]
  · simp [smallGradIndicator_of_gt (lt_of_not_ge h)]

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem smallGradIndicator_sq (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    (smallGradIndicator grad_f x c t ω) ^ 2 = smallGradIndicator grad_f x c t ω := by
  rw [sq, smallGradIndicator_mul_self]

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem largeGradIndicator_mul_self (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    largeGradIndicator grad_f x c t ω * largeGradIndicator grad_f x c t ω =
      largeGradIndicator grad_f x c t ω := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · simp [largeGradIndicator_of_le h]
  · simp [largeGradIndicator_of_gt (lt_of_not_ge h)]

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem largeGradIndicator_sq (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    (largeGradIndicator grad_f x c t ω) ^ 2 = largeGradIndicator grad_f x c t ω := by
  rw [sq, largeGradIndicator_mul_self]

omit [InnerProductSpace ℝ E] in
/-- The small-gradient and large-gradient indicators partition unity:
$\psi_t(\omega) + (1 - \psi_t(\omega)) = 1$. -/
@[simp, grind =]
theorem smallGradIndicator_add_largeGradIndicator
    (grad_f : E → E) (x : ℕ → Ω → E) (c : ℝ) (t : ℕ) (ω : Ω) :
    smallGradIndicator grad_f x c t ω + largeGradIndicator grad_f x c t ω = 1 := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · simp [smallGradIndicator_of_le h, largeGradIndicator_of_le h]
  · have hgt : c / 2 < ‖grad_f (x t ω)‖ := lt_of_not_ge h
    simp [smallGradIndicator_of_gt hgt, largeGradIndicator_of_gt hgt]

omit [InnerProductSpace ℝ E] in
theorem smallGradIndicator_mul_norm_grad_sq_le
    {grad_f : E → E} {x : ℕ → Ω → E} {c : ℝ} (t : ℕ) (ω : Ω) :
    smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 ≤ (c / 2) ^ 2 := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · rw [smallGradIndicator_of_le h, one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · rw [smallGradIndicator_of_gt (lt_of_not_ge h), zero_mul]; exact sq_nonneg (c / 2)

omit [InnerProductSpace ℝ E] in
theorem stronglyMeasurable_smallGradIndicator {m : MeasurableSpace Ω}
    {grad_f : E → E} {x : ℕ → Ω → E} (hgrad : Continuous grad_f)
    (c : ℝ) {t : ℕ} (hx : StronglyMeasurable[m] (x t)) :
    StronglyMeasurable[m] (smallGradIndicator grad_f x c t) :=
  stronglyMeasurable_const.indicator
    (measurableSet_Iic.preimage ((hgrad.comp_stronglyMeasurable hx).norm.measurable))

omit [InnerProductSpace ℝ E] in
theorem stronglyMeasurable_largeGradIndicator {m : MeasurableSpace Ω}
    {grad_f : E → E} {x : ℕ → Ω → E} (hgrad : Continuous grad_f)
    (c : ℝ) {t : ℕ} (hx : StronglyMeasurable[m] (x t)) :
    StronglyMeasurable[m] (largeGradIndicator grad_f x c t) :=
  stronglyMeasurable_const.indicator
    (measurableSet_Ioi.preimage ((hgrad.comp_stronglyMeasurable hx).norm.measurable))

/-- The masked martingale difference term $\psi_t(\omega) Z_t(\omega)$. -/
@[nolint defsWithUnderscore]
def maskedMartingaleDiff (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η c : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  smallGradIndicator grad_f x c t ω * highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω

theorem maskedMartingaleDiff_def (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η c : ℝ) (t : ℕ) (ω : Ω) :
    maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω =
      smallGradIndicator grad_f x c t ω *
        highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω := by rfl

theorem maskedMartingaleDiff_eq_neg_eta_mul_inner (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η c : ℝ) (t : ℕ) (ω : Ω) :
    maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω =
      smallGradIndicator grad_f x c t ω *
        (-η * ⟪grad_f (x_tilde t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ) := by
  rw [maskedMartingaleDiff_def, highProbMartingaleDiff_eq_neg_eta_inner]

theorem maskedMartingaleDiff_eq_inner (grad_f : E → E) (x x_tilde g : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (η c : ℝ) (t : ℕ) (ω : Ω) :
    maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω =
      ⟪smallGradIndicator grad_f x c t ω • ((-η) • grad_f (x_tilde t ω)),
        g t ω - μ[g t | ℱ t] ω⟫_ℝ := by
  simp [maskedMartingaleDiff_def, highProbMartingaleDiff_eq_inner_neg_eta_smul, inner_smul_left]

/-- Almost-everywhere bound on the conditional expectation of a uniformly norm-bounded process:
if $\|g_t(\omega)\| \le c$ for all $\omega$, then
$\|\mathbb{E}[g_t \mid \mathcal{F}_t](\omega)\| \le c$ and
$\|g_t(\omega) - \mathbb{E}[g_t \mid \mathcal{F}_t](\omega)\| \le 2c$ almost everywhere. -/
theorem ae_norm_condExp_and_sub_le [CompleteSpace E]
    {g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {c : ℝ}
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖μ[g t | ℱ t] ω‖ ≤ c ∧ ‖g t ω - μ[g t | ℱ t] ω‖ ≤ 2 * c := by
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ t) (ae_of_all μ (hg_norm t))]
    with ω hcond
  exact ⟨hcond, (norm_sub_le _ _).trans ((add_le_add (hg_norm t ω) hcond).trans_eq (by ring))⟩

/-- For any bounded process $g_t$ strongly measurable with respect to $\mathcal{F}_{t+1}$ on a
finite measure space, the centered innovations $g_t - \mathbb{E}[g_t \mid \mathcal{F}_t]$ form a
Banach-space martingale difference sequence with respect to $(\mathcal{F}, \mu)$. -/
theorem isMartingaleDifference_sub_condExp [CompleteSpace E]
    {g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {c : ℝ}
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) :
    IsMartingaleDifference (fun t ω ↦ g t ω - μ[g t | ℱ t] ω) ℱ μ := by
  have hg_int : ∀ t, Integrable (g t) μ := fun t ↦
    Integrable.of_bound ((hg_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable c
      (ae_of_all _ (hg_norm t))
  rw [isMartingaleDifference_iff]
  refine ⟨fun t ↦ (hg_meas t).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ t))),
    fun t ↦ (hg_int t).sub integrable_condExp, fun t ↦ ?_⟩
  change μ[g t - μ[g t | ℱ t] | ℱ t] =ᵐ[μ] 0
  have hidem : μ[μ[g t | ℱ t] | ℱ t] = μ[g t | ℱ t] :=
    condExp_of_stronglyMeasurable (ℱ.le t) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [condExp_sub (hg_int t) integrable_condExp (ℱ t)] with ω hsub
  simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
  rw [hsub, hidem, sub_self]

/-- General bilinear inner-product martingale-difference lemma: if $V_t$ is strongly
$\mathcal{F}_t$-measurable and $\mu$-integrable, and $g_t$ is strongly
$\mathcal{F}_{t+1}$-measurable with $\|g_t(\omega)\| \le c$, then
$\omega \mapsto \langle V_t(\omega), g_t(\omega) - \mathbb{E}_t g_t(\omega) \rangle$
is a real martingale-difference sequence with respect to $(\mathcal{F}, \mu)$. -/
theorem isMartingaleDifference_inner_sub_condExp [CompleteSpace E]
    {V g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {c : ℝ}
    (hV_meas : ∀ t, StronglyMeasurable[ℱ t] (V t))
    (hV_int : ∀ t, Integrable (V t) μ)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) :
    IsMartingaleDifference (fun t ω ↦ ⟪V t ω, g t ω - μ[g t | ℱ t] ω⟫_ℝ) ℱ μ := by
  have hΔg := isMartingaleDifference_sub_condExp (ℱ := ℱ) (μ := μ) hg_meas hg_norm
  have hmeas_succ : ∀ t,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ⟪V t ω, g t ω - μ[g t | ℱ t] ω⟫_ℝ) := fun t ↦
    ((hV_meas t).mono (ℱ.mono (Nat.le_succ t))).inner (hΔg.stronglyMeasurable_succ t)
  have hint : ∀ t, Integrable (fun ω ↦ ⟪V t ω, g t ω - μ[g t | ℱ t] ω⟫_ℝ) μ := fun t ↦ by
    refine ((hV_int t).norm.mul_const (2 * max c 0)).mono'
      ((hmeas_succ t).mono (ℱ.le (t + 1))).aestronglyMeasurable ?_
    filter_upwards [ae_norm_condExp_and_sub_le (ℱ := ℱ) (μ := μ) hg_norm t] with ω hω
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hω.2.trans (by linarith [le_max_left c 0])) (norm_nonneg _))
  rw [isMartingaleDifference_iff]
  refine ⟨hmeas_succ, hint, fun t ↦ ?_⟩
  have hpull :
      μ[(fun ω ↦ ⟪V t ω, g t ω - μ[g t | ℱ t] ω⟫_ℝ) | ℱ t] =ᵐ[μ]
        fun ω ↦ ⟪V t ω, μ[(fun ω' ↦ g t ω' - μ[g t | ℱ t] ω') | ℱ t] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hV_meas t) (hint t) (hΔg.integrable t)
  filter_upwards [hpull, hΔg.condExp_ae_eq_zero t] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- The unmasked high-probability martingale difference sequence $Z_t$ is a martingale difference
sequence whenever $\tilde{x}_t$ is $\mathcal{F}_t$-adapted, $g_t$ is
$\mathcal{F}_{t+1}$-measurable and uniformly bounded by $c$, and $\nabla f(\tilde{x}_t)$ is
$\mu$-integrable. -/
theorem isMartingaleDifference_highProbMartingaleDiff [CompleteSpace E]
    {grad_f : E → E} {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {η c : ℝ}
    (hx_tilde : ∀ t, StronglyMeasurable[ℱ t] (x_tilde t))
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hgrad : Continuous grad_f)
    (hint : ∀ t, Integrable (fun ω ↦ grad_f (x_tilde t ω)) μ)
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) :
    IsMartingaleDifference (highProbMartingaleDiff grad_f x x_tilde g ℱ μ η) ℱ μ := by
  have heq : highProbMartingaleDiff grad_f x x_tilde g ℱ μ η =
      fun t ω ↦ ⟪(-η) • grad_f (x_tilde t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ := by
    ext t ω; exact highProbMartingaleDiff_eq_inner_neg_eta_smul grad_f x x_tilde g ℱ μ η t ω
  rw [heq]
  exact isMartingaleDifference_inner_sub_condExp
    (fun t ↦ (hgrad.comp_stronglyMeasurable (hx_tilde t)).const_smul (-η))
    (fun t ↦ (hint t).smul (-η)) hg_meas hg_norm

theorem norm_smallGradIndicator_smul_grad_tilde_le
    {grad_f : E → E} {x x_tilde : ℕ → Ω → E} {η c L : ℝ} {τ_C : ℕ}
    (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)) (t : ℕ) (ω : Ω) :
    ‖smallGradIndicator grad_f x c t ω • grad_f (x_tilde t ω)‖ ≤
      max (c / 2) 0 + |L| * |η * c * (τ_C : ℝ)| := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · rw [smallGradIndicator_of_le h, one_smul]
    have h1 := norm_le_insert' (grad_f (x_tilde t ω)) (grad_f (x t ω))
    have h2 : ‖grad_f (x_tilde t ω) - grad_f (x t ω)‖ ≤ |L| * |η * c * (τ_C : ℝ)| :=
      (hlip (x_tilde t ω) (x t ω)).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left ((hvirt t ω).trans (le_abs_self _)) (abs_nonneg L)))
    linarith [le_max_left (c / 2) 0]
  · rw [smallGradIndicator_of_gt (lt_of_not_ge h), zero_smul, norm_zero]; positivity

/-- The masked martingale difference sequence $\psi_t Z_t$ (`maskedMartingaleDiff`) is a martingale
difference sequence under the standing adaptedness, Lipschitz gradient, virtual-iterate, and
clipping bounds (requiring no extra integrability assumption on $\nabla f(\tilde{x}_t)$). -/
theorem isMartingaleDifference_maskedMartingaleDiff [CompleteSpace E]
    {grad_f : E → E} {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {η c L : ℝ} {τ_C : ℕ}
    (hx : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hx_tilde : ∀ t, StronglyMeasurable[ℱ t] (x_tilde t))
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) :
    IsMartingaleDifference (maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c) ℱ μ := by
  have hgrad : Continuous grad_f := continuous_of_norm_sub_le hlip
  let V : ℕ → Ω → E := fun t ω ↦
    smallGradIndicator grad_f x c t ω • ((-η) • grad_f (x_tilde t ω))
  have heq : maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c =
      fun t ω ↦ ⟪V t ω, g t ω - μ[g t | ℱ t] ω⟫_ℝ := by
    ext t ω; exact maskedMartingaleDiff_eq_inner grad_f x x_tilde g ℱ μ η c t ω
  rw [heq]
  have hV_meas : ∀ t, StronglyMeasurable[ℱ t] (V t) := fun t ↦
    (stronglyMeasurable_smallGradIndicator hgrad c (hx t)).smul
      ((hgrad.comp_stronglyMeasurable (hx_tilde t)).const_smul (-η))
  have hV_int : ∀ t, Integrable (V t) μ := fun t ↦ by
    refine Integrable.of_bound ((hV_meas t).mono (ℱ.le t)).aestronglyMeasurable
      (|η| * (max (c / 2) 0 + |L| * |η * c * (τ_C : ℝ)|)) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [V]; rw [smul_comm, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul_of_nonneg_left
      (norm_smallGradIndicator_smul_grad_tilde_le hlip hvirt t ω) (abs_nonneg η)
  exact isMartingaleDifference_inner_sub_condExp hV_meas hV_int hg_meas hg_norm

/-! ### 2. High-Probability Descent Lemma and Moment / Freedman Bounds on $\psi_t Z_t$ -/

/-- **High-probability one-step descent inequality**: for an $L$-smooth function
$f \colon E \to \mathbb{R}$ with gradient `grad_f`, virtual iterate sequence
$\tilde{x}_{t+1} = \tilde{x}_t - \eta g_t$, and virtual-iterate perturbation bound
$\|\tilde{x}_t - x_t\| \le \eta c \tau_C$,
$$f(\tilde{x}_{t+1}(\omega)) - f(\tilde{x}_t(\omega)) \le -\frac{\eta}{2}\|\nabla f(x_t(\omega))\|^2
+ \frac{\eta}{2}\|\mathbb{E}[g_t \mid \mathcal{F}_t](\omega) - \nabla f(x_t(\omega))\|^2
+ \frac{\eta^3 c^2 \tau_C^2 L^2}{2} + \frac{\eta^2 L}{2}\|g_t(\omega)\|^2 + Z_t(\omega).$$ -/
theorem lemma_b5_high_prob_descent [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c : ℝ} {τ_C : ℕ}
    {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hgrad : ∀ u, HasGradientAt f (grad_f u) u) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)) (t : ℕ) (ω : Ω) :
    f (x_tilde (t + 1) ω) - f (x_tilde t ω) ≤
      -(η / 2) * ‖grad_f (x t ω)‖ ^ 2 +
        (η / 2) * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 +
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 +
        (η ^ 2 * L / 2) * ‖g t ω‖ ^ 2 +
        highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω := by
  have h := high_prob_descent_step hgrad hlip hη hL (x t ω) (x_tilde t ω) (g t ω)
    (μ[g t | ℱ t] ω) (hvirt t ω)
  rw [← hstep t ω] at h; rw [highProbMartingaleDiff_def]; linarith

/-- Method wrapper for `lemma_b5_high_prob_descent` under `IsSmoothObjective`. -/
theorem IsSmoothObjective.lemma_b5_high_prob_descent [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star η c : ℝ} {τ_C : ℕ}
    {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hsmooth : IsSmoothObjective f grad_f L f_star) (hη : 0 ≤ η)
    (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)) (t : ℕ) (ω : Ω) :
    f (x_tilde (t + 1) ω) - f (x_tilde t ω) ≤
      -(η / 2) * ‖grad_f (x t ω)‖ ^ 2 +
        (η / 2) * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 +
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 +
        (η ^ 2 * L / 2) * ‖g t ω‖ ^ 2 +
        highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω :=
  Papers.arxiv_2606_13287.lemma_b5_high_prob_descent hsmooth.hasGradientAt
    hsmooth.norm_grad_sub_le hη hsmooth.L_nonneg hstep hvirt t ω

omit [InnerProductSpace ℝ E] in
/-- Pointwise bound on $\psi_t(\omega) \|\nabla f(\tilde{x}_t(\omega))\|$: when
$\eta \le 1 / (4 \tau_C L)$, we have
$\psi_t(\omega) \|\nabla f(\tilde{x}_t(\omega))\| \le \frac{3}{4} c$ for all $\omega$. -/
theorem smallGradIndicator_mul_norm_grad_tilde_le
    {grad_f : E → E} {x x_tilde : ℕ → Ω → E} {η c L : ℝ} {τ_C : ℕ}
    (hc : 0 ≤ c) (hL : 0 < L) (hτ : 1 ≤ τ_C) (hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L))
    (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)) (t : ℕ) (ω : Ω) :
    smallGradIndicator grad_f x c t ω * ‖grad_f (x_tilde t ω)‖ ≤ (3 / 4) * c := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · rw [smallGradIndicator_of_le h, one_mul]
    have hτ_pos : (0 : ℝ) < (τ_C : ℝ) := Nat.cast_pos.mpr (by omega)
    have hη_mul : η * (4 * (τ_C : ℝ) * L) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη_le
    have hdelay : ‖grad_f (x_tilde t ω) - grad_f (x t ω)‖ ≤ c / 4 := by
      calc ‖grad_f (x_tilde t ω) - grad_f (x t ω)‖
          ≤ L * ‖x_tilde t ω - x t ω‖ := hlip (x_tilde t ω) (x t ω)
        _ ≤ L * (η * c * (τ_C : ℝ)) := mul_le_mul_of_nonneg_left (hvirt t ω) hL.le
        _ = (η * (4 * (τ_C : ℝ) * L)) * (c / 4) := by ring
        _ ≤ 1 * (c / 4) := mul_le_mul_of_nonneg_right hη_mul (by linarith)
        _ = c / 4 := one_mul _
    linarith [norm_le_insert' (grad_f (x_tilde t ω)) (grad_f (x t ω))]
  · rw [smallGradIndicator_of_gt (lt_of_not_ge h), zero_mul]; linarith

/-- Almost-sure uniform bound on the masked martingale difference term: when
$\eta \le 1 / (4 \tau_C L)$ and $\|g_t(\omega)\| \le c$,
$|\psi_t(\omega) Z_t(\omega)| \le \frac{3}{2} \eta c^2$ almost surely. -/
theorem ae_abs_maskedMartingaleDiff_le [CompleteSpace E]
    {grad_f : E → E} {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {η c L : ℝ} {τ_C : ℕ}
    (hη : 0 ≤ η) (hc : 0 ≤ c) (hL : 0 < L) (hτ : 1 ≤ τ_C) (hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L))
    (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) (t : ℕ) :
    ∀ᵐ ω ∂μ, |maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω| ≤ (3 / 2) * η * c ^ 2 := by
  filter_upwards [ae_norm_condExp_and_sub_le (ℱ := ℱ) (μ := μ) hg_norm t] with ω hω
  rw [maskedMartingaleDiff_eq_neg_eta_mul_inner, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (smallGradIndicator_nonneg grad_f x c t ω), abs_of_nonneg hη]
  have hcs := (abs_real_inner_le_norm (grad_f (x_tilde t ω)) (g t ω - μ[g t | ℱ t] ω)).trans
    (mul_le_mul_of_nonneg_left hω.2 (norm_nonneg _))
  have hgrad_le := smallGradIndicator_mul_norm_grad_tilde_le hc hL hτ hη_le hlip hvirt t ω
  calc smallGradIndicator grad_f x c t ω *
        (η * |⟪grad_f (x_tilde t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ|)
      ≤ smallGradIndicator grad_f x c t ω * (η * (‖grad_f (x_tilde t ω)‖ * (2 * c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hη)
          (smallGradIndicator_nonneg grad_f x c t ω)
    _ = η * (smallGradIndicator grad_f x c t ω * ‖grad_f (x_tilde t ω)‖) * (2 * c) := by ring
    _ ≤ η * ((3 / 4) * c) * (2 * c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_le hη) (by positivity)
    _ = (3 / 2) * η * c ^ 2 := by ring

/-- Almost-sure pointwise upper bound on $(\psi_t Z_t)^2$:
$(\psi_t(\omega) Z_t(\omega))^2 \le 8 \eta^2 c^2 (\psi_t(\omega) \|\nabla f(x_t(\omega))\|^2 +
\eta^2 c^2 \tau_C^2 L^2)$. -/
theorem ae_maskedMartingaleDiff_sq_le [CompleteSpace E]
    {grad_f : E → E} {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {η c L : ℝ} {τ_C : ℕ} (hL : 0 ≤ L) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) (t : ℕ) :
    ∀ᵐ ω ∂μ,
      (maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω) ^ 2 ≤
        8 * η ^ 2 * c ^ 2 *
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) := by
  filter_upwards [ae_norm_condExp_and_sub_le (ℱ := ℱ) (μ := μ) hg_norm t] with ω hω
  let ψ := smallGradIndicator grad_f x c t ω
  have hψ_nn : 0 ≤ ψ := smallGradIndicator_nonneg grad_f x c t ω
  have hψ_le : ψ ≤ 1 := smallGradIndicator_le_one grad_f x c t ω
  have hcs_sq : ⟪grad_f (x_tilde t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ ^ 2 ≤
      ‖grad_f (x_tilde t ω)‖ ^ 2 * (2 * c) ^ 2 := by
    have h1 := (abs_real_inner_le_norm (grad_f (x_tilde t ω)) (g t ω - μ[g t | ℱ t] ω)).trans
      (mul_le_mul_of_nonneg_left hω.2 (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, mul_pow] at h2
  have hgrad_sq : ‖grad_f (x_tilde t ω)‖ ^ 2 ≤
      2 * ‖grad_f (x t ω)‖ ^ 2 + 2 * (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) := by
    have hsplit : grad_f (x_tilde t ω) =
        grad_f (x t ω) + (grad_f (x_tilde t ω) - grad_f (x t ω)) := by abel
    have hpara : ‖grad_f (x_tilde t ω)‖ ^ 2 ≤
        2 * ‖grad_f (x t ω)‖ ^ 2 + 2 * ‖grad_f (x_tilde t ω) - grad_f (x t ω)‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      exact norm_add_sq_le_two_mul_norm_sq_add _ _
    have hdiff_le := (hlip (x_tilde t ω) (x t ω)).trans (mul_le_mul_of_nonneg_left (hvirt t ω) hL)
    have hdiff_sq : ‖grad_f (x_tilde t ω) - grad_f (x t ω)‖ ^ 2 ≤
        η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2).trans_eq (by ring)
    linarith
  have hψ_grad : ψ * ‖grad_f (x_tilde t ω)‖ ^ 2 ≤
      2 * (ψ * ‖grad_f (x t ω)‖ ^ 2 + η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hgrad_sq hψ_nn
    have h2 := mul_le_mul_of_nonneg_right hψ_le
      (by positivity : 0 ≤ η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)
    linarith
  rw [maskedMartingaleDiff_eq_neg_eta_mul_inner, mul_pow, mul_pow, neg_sq,
    smallGradIndicator_sq, ← mul_assoc]
  calc ψ * η ^ 2 * ⟪grad_f (x_tilde t ω), g t ω - μ[g t | ℱ t] ω⟫_ℝ ^ 2
      ≤ ψ * η ^ 2 * (‖grad_f (x_tilde t ω)‖ ^ 2 * (2 * c) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_sq (mul_nonneg hψ_nn (sq_nonneg η))
    _ = 4 * η ^ 2 * c ^ 2 * (ψ * ‖grad_f (x_tilde t ω)‖ ^ 2) := by ring
    _ ≤ 4 * η ^ 2 * c ^ 2 *
          (2 * (ψ * ‖grad_f (x t ω)‖ ^ 2 + η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) :=
        mul_le_mul_of_nonneg_left hψ_grad (by positivity)
    _ = 8 * η ^ 2 * c ^ 2 *
          (ψ * ‖grad_f (x t ω)‖ ^ 2 + η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) := by ring

/-- Conditional second-moment bound on the masked martingale difference term:
$$\mathbb{E}\left[(\psi_t Z_t)^2 \;\middle|\; \mathcal{F}_t\right] \le
8 \eta^2 c^2 \left(\psi_t \|\nabla f(x_t)\|^2 + \eta^2 c^2 \tau_C^2 L^2\right)
\quad \text{almost surely.}$$ -/
theorem condExp_maskedMartingaleDiff_sq_le [CompleteSpace E]
    {grad_f : E → E} {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {η c L : ℝ} {τ_C : ℕ}
    (hx : ∀ t, StronglyMeasurable[ℱ t] (x t)) (hx_tilde : ∀ t, StronglyMeasurable[ℱ t] (x_tilde t))
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (hL : 0 ≤ L)
    (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) (t : ℕ) :
    μ[(fun ω ↦ (maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω) ^ 2) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ 8 * η ^ 2 * c ^ 2 *
        (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
          η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) := by
  have hgrad : Continuous grad_f := continuous_of_norm_sub_le hlip
  let R : Ω → ℝ := fun ω ↦ 8 * η ^ 2 * c ^ 2 *
    (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
      η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)
  have hR_meas : StronglyMeasurable[ℱ t] R :=
    (((stronglyMeasurable_smallGradIndicator hgrad c (hx t)).mul
      ((hgrad.comp_stronglyMeasurable (hx t)).norm.pow 2)).add
      stronglyMeasurable_const).const_mul (8 * η ^ 2 * c ^ 2)
  have hR_int : Integrable R μ := by
    refine Integrable.of_bound (hR_meas.mono (ℱ.le t)).aestronglyMeasurable
      (8 * η ^ 2 * c ^ 2 * ((c / 2) ^ 2 + η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2))
      (ae_of_all _ fun ω ↦ ?_)
    have h1 : 0 ≤ smallGradIndicator grad_f x c t ω := smallGradIndicator_nonneg grad_f x c t ω
    have hR_nn : 0 ≤ R ω := by dsimp only [R]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hR_nn]
    have hle := smallGradIndicator_mul_norm_grad_sq_le (grad_f := grad_f) (x := x) (c := c) t ω
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hZ_md := isMartingaleDifference_maskedMartingaleDiff (μ := μ)
    hx hx_tilde hg_meas hlip hvirt hg_norm
  have hZ2_meas : StronglyMeasurable
      (fun ω ↦ (maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω) ^ 2) :=
    ((hZ_md.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).pow 2
  have hpt_ae := ae_maskedMartingaleDiff_sq_le (ℱ := ℱ) (μ := μ) hL hlip hvirt hg_norm t
  have hZ2_int : Integrable
      (fun ω ↦ (maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω) ^ 2) μ := by
    refine hR_int.mono' hZ2_meas.aestronglyMeasurable ?_
    filter_upwards [hpt_ae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω
  have hmono := condExp_mono (m := ℱ t) hZ2_int hR_int hpt_ae
  rwa [condExp_of_stronglyMeasurable (ℱ.le t) hR_meas hR_int] at hmono

private lemma measureReal_mono_ae {μ : Measure Ω} [IsFiniteMeasure μ] {s t : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-- **Freedman martingale concentration bound for $\sum_{t=0}^{T-1} \psi_t Z_t$**:
applying Freedman's inequality (`freedman_inequality`) with uniform bound
$\ell = \frac{3}{2} \eta c^2$, parameter $\rho = \frac{3}{64} \in (0, 1)$, and failure probability
$\delta / 2$ yields that with probability at least $1 - \delta / 2$,
$$\sum_{t=0}^{T-1} \psi_t(\omega) Z_t(\omega) \le
\frac{1}{4} \sum_{t=0}^{T-1} \left(\eta \psi_t(\omega) \|\nabla f(x_t(\omega))\|^2
  + \eta^3 c^2 \tau_C^2 L^2\right)
+ 32 \eta c^2 \log \frac{2}{\delta}.$$ -/
theorem freedman_maskedMartingaleDiff_sum_bound [CompleteSpace E]
    {grad_f : E → E} {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {η c L δ : ℝ} {τ_C T : ℕ}
    (hx : ∀ t, StronglyMeasurable[ℱ t] (x t)) (hx_tilde : ∀ t, StronglyMeasurable[ℱ t] (x_tilde t))
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hη : 0 < η) (hc : 0 < c) (hL : 0 < L) (hτ : 1 ≤ τ_C) (hδ : 0 < δ)
    (hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L)) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c) :
    1 - δ / 2 ≤ μ.real {ω | ∑ t ∈ Finset.range T,
        maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω ≤
      (1 / 4) * (∑ t ∈ Finset.range T,
        (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
          η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) +
        32 * η * c ^ 2 * Real.log (2 / δ)} := by
  let Z := maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c
  let ℓ : ℝ := (3 / 2) * η * c ^ 2
  let ρ : ℝ := 3 / 64
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hρ0 : 0 < ρ := by norm_num [ρ]
  have hρ1 : ρ < 1 := by norm_num [ρ]
  have hZ : IsMartingaleDifference Z ℱ μ :=
    isMartingaleDifference_maskedMartingaleDiff hx hx_tilde hg_meas hlip hvirt hg_norm
  have hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |Z t ω| ≤ ℓ := fun t _ ↦
    ae_abs_maskedMartingaleDiff_le hη.le hc.le hL hτ hη_le hlip hvirt hg_norm t
  have hfreedman := freedman_inequality hZ hℓ hρ0 hρ1 (half_pos hδ) hbdd
  have hcond_all : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T,
      μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω ≤
        8 * η ^ 2 * c ^ 2 *
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun t _ ↦
      condExp_maskedMartingaleDiff_sq_le hx hx_tilde hg_meas hL.le hlip hvirt hg_norm t
  have hη_ne : η ≠ 0 := hη.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hcoeff1 : (ρ / ℓ) * (8 * η ^ 2 * c ^ 2) = (1 / 4) * η := by
    dsimp [ρ, ℓ]; field_simp; ring
  have hcoeff2 : ℓ / ρ = 32 * η * c ^ 2 := by dsimp [ρ, ℓ]; field_simp; ring
  have hlog_eq : (1 : ℝ) / (δ / 2) = 2 / δ := one_div_div δ 2
  refine hfreedman.trans (measureReal_mono_ae ?_)
  filter_upwards [hcond_all] with ω hcond hω
  change ∑ t ∈ Finset.range T, Z t ω ≤ _ at hω; change ∑ t ∈ Finset.range T, Z t ω ≤ _
  have hsum_le :
      (ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) ≤
        (1 / 4) * (∑ t ∈ Finset.range T,
          (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) := by
    calc (ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω)
        ≤ (ρ / ℓ) * (∑ t ∈ Finset.range T,
            8 * η ^ 2 * c ^ 2 *
              (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
                η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcond) (by positivity)
      _ = ((ρ / ℓ) * (8 * η ^ 2 * c ^ 2)) * (∑ t ∈ Finset.range T,
            (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
              η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) := by rw [← Finset.mul_sum]; ring
      _ = (1 / 4) * (∑ t ∈ Finset.range T,
            (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
              η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) := by
          rw [hcoeff1, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hcoeff2, hlog_eq] at hω; linarith

/-! ### 3. Case I and Case II High-Probability Descent Sums and Combined Telescoping Rate -/

/-- Clipping bias upper bound
$B_{\mathrm{clip}} = (8 \sigma^2 \Gamma(2\theta + 1) + 4 \zeta^2)
\exp\left(-\left(\frac{c - 2\zeta}{4\sigma}\right)^{1/\theta}\right)$ on
$\|\mathbb{E}_t g_t - \nabla f(x_t)\|^2$ when $\|\nabla f(x_t)\| \le c / 2$. -/
@[nolint defsWithUnderscore]
def highProbClipBiasBound (σ θ ζ c : ℝ) : ℝ :=
  (8 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) *
    Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ))

theorem highProbClipBiasBound_def (σ θ ζ c : ℝ) :
    highProbClipBiasBound σ θ ζ c =
      (8 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) *
        Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) := by rfl

theorem highProbClipBiasBound_apply (σ θ ζ c : ℝ) :
    highProbClipBiasBound σ θ ζ c =
      (8 * σ ^ 2 * Real.Gamma (2 * θ + 1) + 4 * ζ ^ 2) *
        Real.exp (-((c - 2 * ζ) / (4 * σ)) ^ (1 / θ)) := by rfl

theorem highProbClipBiasBound_nonneg {σ θ ζ c : ℝ} (hθ : 0 < θ) :
    0 ≤ highProbClipBiasBound σ θ ζ c := by
  rw [highProbClipBiasBound_def]
  have hgam : 0 < Real.Gamma (2 * θ + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- High-probability sub-Weibull noise quantile bound
$B_{\mathrm{noise}} = \sigma^2 \log^{2\theta}(4T/\delta) + \zeta^2$. -/
@[nolint defsWithUnderscore]
def highProbNoiseBound (σ θ ζ : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  σ ^ 2 * (Real.log (4 * (T : ℝ) / δ)) ^ (2 * θ) + ζ ^ 2

theorem highProbNoiseBound_def (σ θ ζ : ℝ) (T : ℕ) (δ : ℝ) :
    highProbNoiseBound σ θ ζ T δ =
      σ ^ 2 * (Real.log (4 * (T : ℝ) / δ)) ^ (2 * θ) + ζ ^ 2 := by rfl

theorem highProbNoiseBound_apply (σ θ ζ : ℝ) (T : ℕ) (δ : ℝ) :
    highProbNoiseBound σ θ ζ T δ =
      σ ^ 2 * (Real.log (4 * (T : ℝ) / δ)) ^ (2 * θ) + ζ ^ 2 := by rfl

theorem highProbNoiseBound_nonneg {σ θ ζ : ℝ} {T : ℕ} {δ : ℝ}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) :
    0 ≤ highProbNoiseBound σ θ ζ T δ := by
  rw [highProbNoiseBound_def]
  have h1 : 1 ≤ 4 * (T : ℝ) / δ := by
    rw [one_le_div hδ0]; linarith [show (1 : ℝ) ≤ (T : ℝ) from Nat.one_le_cast.mpr hT]
  have hrpow : 0 ≤ (Real.log (4 * (T : ℝ) / δ)) ^ (2 * θ) :=
    Real.rpow_nonneg (Real.log_nonneg h1) (2 * θ)
  positivity

/-- The per-step right-hand side of the combined high-probability telescoping inequality:
$$\frac{\Delta}{\eta T} + \frac{3}{4} \eta^2 c^2 \tau_C^2 L^2 + \frac{1}{2} \eta c^2 L
+ \frac{1}{2} B_{\mathrm{clip}} + \frac{32 c^2 \log(2/\delta)}{T}.$$ -/
@[nolint defsWithUnderscore]
def highProbRateRHS (Δ η c L : ℝ) (τ_C : ℕ) (B_clip δ : ℝ) (T : ℕ) : ℝ :=
  Δ / (η * (T : ℝ)) +
    (3 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 +
    (1 / 2) * η * c ^ 2 * L +
    (1 / 2) * B_clip +
    (32 * c ^ 2 * Real.log (2 / δ)) / (T : ℝ)

theorem highProbRateRHS_def (Δ η c L : ℝ) (τ_C : ℕ) (B_clip δ : ℝ) (T : ℕ) :
    highProbRateRHS Δ η c L τ_C B_clip δ T =
      Δ / (η * (T : ℝ)) + (3 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 +
        (1 / 2) * η * c ^ 2 * L + (1 / 2) * B_clip +
        (32 * c ^ 2 * Real.log (2 / δ)) / (T : ℝ) := by rfl

theorem highProbRateRHS_apply (Δ η c L : ℝ) (τ_C : ℕ) (B_clip δ : ℝ) (T : ℕ) :
    highProbRateRHS Δ η c L τ_C B_clip δ T =
      Δ / (η * (T : ℝ)) + (3 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 +
        (1 / 2) * η * c ^ 2 * L + (1 / 2) * B_clip +
        (32 * c ^ 2 * Real.log (2 / δ)) / (T : ℝ) := by rfl

/-- Deterministic pathwise Case I sum inequality (preserving $\psi_t$ on the smooth step terms). -/
theorem case_one_descent_sum_kept_indicator_of_freedman_bound [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c B_clip δ : ℝ} {τ_C T : ℕ}
    {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ω : Ω}
    (hgrad : ∀ u, HasGradientAt f (grad_f u) u) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hη : 0 < η) (hL : 0 ≤ L) (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)) (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c)
    (hclip_bias : ∀ t ∈ Finset.range T,
      smallGradIndicator grad_f x c t ω * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 ≤ B_clip)
    (hfreedman :
      ∑ t ∈ Finset.range T, maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω ≤
        (1 / 4) * (∑ t ∈ Finset.range T,
          (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) +
          32 * η * c ^ 2 * Real.log (2 / δ)) :
    (1 / 4) * (∑ t ∈ Finset.range T,
        smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) ≤
      (∑ t ∈ Finset.range T,
        smallGradIndicator grad_f x c t ω *
          ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)) +
      (T : ℝ) * ((1 / 2) * B_clip + (1 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) +
      32 * c ^ 2 * Real.log (2 / δ) := by
  have hη_ne : η ≠ 0 := hη.ne'
  let stepTerm : ℕ → ℝ := fun t ↦
    smallGradIndicator grad_f x c t ω *
      ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
        (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)
  have hterm : ∀ t ∈ Finset.range T,
      (η / 2) * (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) ≤
        η * stepTerm t + (η / 2) * B_clip +
          maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω := fun t ht ↦ by
    have hb5 := lemma_b5_high_prob_descent (ℱ := ℱ) (μ := μ)
      hgrad hlip hη.le hL hstep hvirt t ω
    have hgn : ‖g t ω‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg_norm t ω) 2
    have hgn_mul : (η ^ 2 * L / 2) * ‖g t ω‖ ^ 2 ≤ (η ^ 2 * c ^ 2 * L) / 2 := by
      linarith [mul_le_mul_of_nonneg_left hgn (by positivity : 0 ≤ η ^ 2 * L / 2)]
    have hb5' : (η / 2) * ‖grad_f (x t ω)‖ ^ 2 ≤
        (f (x_tilde t ω) - f (x_tilde (t + 1) ω)) +
          (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η ^ 2 * c ^ 2 * L) / 2 +
          (η / 2) * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 +
          highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω := by linarith [hb5, hgn_mul]
    have hmul := mul_le_mul_of_nonneg_left hb5' (smallGradIndicator_nonneg grad_f x c t ω)
    have hbias := mul_le_mul_of_nonneg_left (hclip_bias t ht) (by positivity : 0 ≤ η / 2)
    have hrew : smallGradIndicator grad_f x c t ω *
        ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) +
          (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η ^ 2 * c ^ 2 * L) / 2 +
          (η / 2) * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 +
          highProbMartingaleDiff grad_f x x_tilde g ℱ μ η t ω) =
        η * stepTerm t +
          (η / 2) * (smallGradIndicator grad_f x c t ω *
            ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2) +
          maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω := by
      dsimp only [stepTerm]; rw [maskedMartingaleDiff_def]
      have hdiv : η * ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η) =
          f (x_tilde t ω) - f (x_tilde (t + 1) ω) := mul_div_cancel₀ _ hη_ne
      linear_combination smallGradIndicator grad_f x c t ω * hdiv.symm
    have hleft : smallGradIndicator grad_f x c t ω * ((η / 2) * ‖grad_f (x t ω)‖ ^ 2) =
        (η / 2) * (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) := by ring
    linarith [hmul, hbias, hrew, hleft]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hfreedman_split :
      (1 / 4) * (∑ t ∈ Finset.range T,
          (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) =
        (η / 4) * (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) +
        (T : ℝ) * ((1 / 4) * η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : (∑ t ∈ Finset.range T,
        η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) =
        η * (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [h1]; ring
  have hcomb :
      η * ((1 / 4) * (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2)) ≤
        η * ((∑ t ∈ Finset.range T, stepTerm t) +
          (T : ℝ) * ((1 / 2) * B_clip + (1 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) +
          32 * c ^ 2 * Real.log (2 / δ)) := by
    linarith [hsum, hfreedman, hfreedman_split]
  exact le_of_mul_le_mul_left hcomb hη

/-- Deterministic pathwise Case I sum inequality: on any sample point $\omega$ where the Freedman
sum bound and the clipping bias bound hold for all $t < T$,
$$\frac{1}{4} \sum_{t=0}^{T-1} \psi_t(\omega) \|\nabla f(x_t(\omega))\|^2 \le
\sum_{t=0}^{T-1} \psi_t(\omega) \frac{f(\tilde{x}_t(\omega)) - f(\tilde{x}_{t+1}(\omega))}{\eta}
+ T \left( \frac{1}{2} B_{\mathrm{clip}} + \frac{3}{4} \eta^2 c^2 \tau_C^2 L^2
  + \frac{1}{2} \eta c^2 L \right) + 32 c^2 \log \frac{2}{\delta}.$$ -/
theorem case_one_descent_sum_of_freedman_bound [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c B_clip δ : ℝ} {τ_C T : ℕ}
    {x x_tilde g : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {ω : Ω}
    (hgrad : ∀ u, HasGradientAt f (grad_f u) u) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hη : 0 < η) (hL : 0 ≤ L) (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)) (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c)
    (hclip_bias : ∀ t ∈ Finset.range T,
      smallGradIndicator grad_f x c t ω * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 ≤ B_clip)
    (hfreedman :
      ∑ t ∈ Finset.range T, maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω ≤
        (1 / 4) * (∑ t ∈ Finset.range T,
          (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) +
          32 * η * c ^ 2 * Real.log (2 / δ)) :
    (1 / 4) * (∑ t ∈ Finset.range T,
        smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) ≤
      (∑ t ∈ Finset.range T,
        smallGradIndicator grad_f x c t ω * ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η)) +
      (T : ℝ) * ((1 / 2) * B_clip + (3 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 +
        (1 / 2) * η * c ^ 2 * L) +
      32 * c ^ 2 * Real.log (2 / δ) := by
  have hkept := case_one_descent_sum_kept_indicator_of_freedman_bound
    hgrad hlip hη hL hstep hvirt hg_norm hclip_bias hfreedman
  let C_smooth : ℝ := (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2
  have hC_nn : 0 ≤ C_smooth := by dsimp [C_smooth]; positivity
  have hsplit :
      (∑ t ∈ Finset.range T,
        smallGradIndicator grad_f x c t ω *
          ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)) =
        (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η)) +
        ∑ t ∈ Finset.range T, smallGradIndicator grad_f x c t ω * C_smooth := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by dsimp [C_smooth]; ring
  have hle_T : (∑ t ∈ Finset.range T, smallGradIndicator grad_f x c t ω * C_smooth) ≤
      (T : ℝ) * C_smooth := by
    calc (∑ t ∈ Finset.range T, smallGradIndicator grad_f x c t ω * C_smooth)
        ≤ ∑ _t ∈ Finset.range T, 1 * C_smooth :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_right (smallGradIndicator_le_one grad_f x c t ω) hC_nn
      _ = (T : ℝ) * C_smooth := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsplit] at hkept; dsimp only [C_smooth] at hle_T hkept; linarith

/-- **Case I high-probability descent sum**: under the hypotheses of Freedman's concentration
bound and the almost-sure small-gradient clipping bias bound
$\psi_t \|\mathbb{E}[g_t \mid \mathcal{F}_t] - \nabla f(x_t)\|^2 \le B_{\mathrm{clip}}$, with
probability at least $1 - \delta / 2$,
$$\frac{1}{4} \sum_{t=0}^{T-1} \psi_t(\omega) \|\nabla f(x_t(\omega))\|^2 \le
\sum_{t=0}^{T-1} \psi_t(\omega) \frac{f(\tilde{x}_t(\omega)) - f(\tilde{x}_{t+1}(\omega))}{\eta}
+ T \left( \frac{1}{2} B_{\mathrm{clip}} + \frac{3}{4} \eta^2 c^2 \tau_C^2 L^2
  + \frac{1}{2} \eta c^2 L \right) + 32 c^2 \log \frac{2}{\delta}.$$ -/
theorem case_one_high_prob_descent_sum [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {x x_tilde g : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η c L B_clip δ : ℝ} {τ_C T : ℕ}
    (hgrad : ∀ u, HasGradientAt f (grad_f u) u) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hx : ∀ t, StronglyMeasurable[ℱ t] (x t)) (hx_tilde : ∀ t, StronglyMeasurable[ℱ t] (x_tilde t))
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hη : 0 < η) (hc : 0 < c) (hL : 0 < L) (hτ : 1 ≤ τ_C) (hδ : 0 < δ)
    (hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L))
    (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hg_norm : ∀ t ω, ‖g t ω‖ ≤ c)
    (hclip_bias : ∀ t < T, ∀ᵐ ω ∂μ,
      smallGradIndicator grad_f x c t ω * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 ≤ B_clip) :
    1 - δ / 2 ≤ μ.real {ω |
      (1 / 4) * (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) ≤
        (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η)) +
        (T : ℝ) * ((1 / 2) * B_clip + (3 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 +
          (1 / 2) * η * c ^ 2 * L) +
        32 * c ^ 2 * Real.log (2 / δ)} := by
  have hfreedman := freedman_maskedMartingaleDiff_sum_bound (μ := μ) (T := T) (δ := δ)
    hx hx_tilde hg_meas hη hc hL hτ hδ hη_le hlip hvirt hg_norm
  have hbias_all : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T,
      smallGradIndicator grad_f x c t ω * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 ≤ B_clip :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun t ht ↦
      hclip_bias t (Finset.mem_range.mp ht)
  refine hfreedman.trans (measureReal_mono_ae ?_)
  filter_upwards [hbias_all] with ω hbias hω
  exact case_one_descent_sum_of_freedman_bound hgrad hlip hη hL.le hstep hvirt hg_norm hbias hω

omit [InnerProductSpace ℝ E] in
/-- Core algebraic inequality for Case II (`c / 2 < ‖v‖`): when $0 \le B_{\mathrm{noise}}$ and
$4 \sqrt{B_{\mathrm{noise}}} \le c$, setting $\alpha = \mathrm{clipScale}_c(v)$,
$$-\frac{\alpha}{2} \|v\|^2 + \frac{1}{\alpha} B_{\mathrm{noise}} \le -\frac{1}{8} c \|v\|.$$ -/
theorem case_two_clipScale_quadratic_bound {v : E} {c B_noise : ℝ}
    (hc : 0 < c) (hB_nn : 0 ≤ B_noise) (hB_le : 4 * Real.sqrt B_noise ≤ c) (hv : c / 2 < ‖v‖) :
    -(clipScale c v / 2) * ‖v‖ ^ 2 + (1 / clipScale c v) * B_noise ≤ -(1 / 8) * (c * ‖v‖) := by
  have h16B : 16 * B_noise ≤ c ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hB_le 2
    rw [mul_pow, Real.sq_sqrt hB_nn] at hsq; linarith
  have hv_pos : 0 < ‖v‖ := (half_pos hc).trans hv
  by_cases hvc : ‖v‖ ≤ c
  · rw [clipScale_of_norm_le hvc, div_one, one_mul]
    have h1 : B_noise ≤ (1 / 8) * (c * ‖v‖) := by nlinarith
    have h2 : (1 / 4) * (c * ‖v‖) ≤ (1 / 2) * ‖v‖ ^ 2 := by nlinarith
    linarith
  · push Not at hvc
    rw [clipScale_of_le_norm hc hvc.le]
    have hc_ne : c ≠ 0 := hc.ne'
    have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
    have hfirst : -((c / ‖v‖) / 2) * ‖v‖ ^ 2 = -(1 / 2) * (c * ‖v‖) := by field_simp
    have hsecond : (1 / (c / ‖v‖)) * B_noise = ‖v‖ * (B_noise / c) := by field_simp
    have hBc : B_noise / c ≤ (3 / 8) * c := by rw [div_le_iff₀ hc]; linarith
    have hmul : ‖v‖ * (B_noise / c) ≤ (3 / 8) * (c * ‖v‖) :=
      (mul_le_mul_of_nonneg_left hBc hv_pos.le).trans_eq (by ring)
    linarith

/-- **Deterministic pathwise Case II descent step**: if
$g_t(\omega) = \mathrm{clip}_c(G_t(\omega))$,
$\|G_t(\omega) - \nabla f(x_t(\omega))\|^2 \le 2 B_{\mathrm{noise}}$, and
$4 \sqrt{B_{\mathrm{noise}}} \le c$, then for every $\omega \in \Omega$,
$$\frac{1}{8} (1 - \psi_t(\omega)) c \|\nabla f(x_t(\omega))\| \le
(1 - \psi_t(\omega)) \left(
  \frac{f(\tilde{x}_t(\omega)) - f(\tilde{x}_{t+1}(\omega))}{\eta}
  + \frac{\eta^2 c^2 \tau_C^2 L^2}{2} + \frac{\eta c^2 L}{2} \right).$$ -/
theorem case_two_pathwise_descent_step [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c B_noise : ℝ} {τ_C : ℕ}
    {x x_tilde g rawGrad : ℕ → Ω → E}
    (hgrad : ∀ u, HasGradientAt f (grad_f u) u) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hη : 0 < η) (hc : 0 < c) (hL : 0 ≤ L)
    (hB_nn : 0 ≤ B_noise) (hB_le : 4 * Real.sqrt B_noise ≤ c)
    (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hg_clip : ∀ t ω, g t ω = clip c (rawGrad t ω))
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ)) (t : ℕ) (ω : Ω)
    (hnoise : ‖rawGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ 2 * B_noise) :
    (1 / 8) * (largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)) ≤
      largeGradIndicator grad_f x c t ω *
        ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
          (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2) := by
  by_cases h : ‖grad_f (x t ω)‖ ≤ c / 2
  · simp [largeGradIndicator_of_le h]
  · have hgt : c / 2 < ‖grad_f (x t ω)‖ := lt_of_not_ge h
    rw [largeGradIndicator_of_gt hgt, one_mul, one_mul]
    have hclip_step := pathwise_clipped_descent_step_of_clip hgrad hlip hη.le hc hL
      (x t ω) (x_tilde t ω) (rawGrad t ω) (hvirt t ω)
    rw [← hg_clip t ω, ← hstep t ω] at hclip_step
    have hα_pos : 0 < clipScale c (grad_f (x t ω)) := clipScale_pos hc (grad_f (x t ω))
    have hα_ne : clipScale c (grad_f (x t ω)) ≠ 0 := hα_pos.ne'
    have hstep_B :
        f (x_tilde (t + 1) ω) - f (x_tilde t ω) ≤
          η * (-(clipScale c (grad_f (x t ω)) / 2) * ‖grad_f (x t ω)‖ ^ 2 +
            (1 / clipScale c (grad_f (x t ω))) * B_noise) +
          (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η ^ 2 * c ^ 2 * L) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hnoise
        (by positivity : 0 ≤ η / (2 * clipScale c (grad_f (x t ω))))
      have h2 : -(η * clipScale c (grad_f (x t ω)) / 2) * ‖grad_f (x t ω)‖ ^ 2 +
          (η / (2 * clipScale c (grad_f (x t ω)))) * (2 * B_noise) =
          η * (-(clipScale c (grad_f (x t ω)) / 2) * ‖grad_f (x t ω)‖ ^ 2 +
            (1 / clipScale c (grad_f (x t ω))) * B_noise) := by field_simp
      linarith [hclip_step, h1, h2]
    have hquad := mul_le_mul_of_nonneg_left
      (case_two_clipScale_quadratic_bound hc hB_nn hB_le hgt) hη.le
    have hdiv : η * ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η) =
        f (x_tilde t ω) - f (x_tilde (t + 1) ω) := mul_div_cancel₀ _ hη.ne'
    have hcomb :
        η * ((1 / 8) * (c * ‖grad_f (x t ω)‖)) ≤
          η * ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2) := by
      linarith [hstep_B, hquad, hdiv]
    exact le_of_mul_le_mul_left hcomb hη

/-- Deterministic Case II sum inequality over `t ∈ Finset.range T`. -/
theorem case_two_pathwise_descent_sum [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c B_noise : ℝ} {τ_C T : ℕ}
    {x x_tilde g rawGrad : ℕ → Ω → E} {ω : Ω}
    (hgrad : ∀ u, HasGradientAt f (grad_f u) u) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hη : 0 < η) (hc : 0 < c) (hL : 0 ≤ L)
    (hB_nn : 0 ≤ B_noise) (hB_le : 4 * Real.sqrt B_noise ≤ c)
    (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hg_clip : ∀ t ω, g t ω = clip c (rawGrad t ω))
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hnoise : ∀ t < T, ‖rawGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ 2 * B_noise) :
    (1 / 8) * (∑ t ∈ Finset.range T,
        largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)) ≤
      ∑ t ∈ Finset.range T,
        largeGradIndicator grad_f x c t ω *
          ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht ↦
    case_two_pathwise_descent_step hgrad hlip hη hc hL hB_nn hB_le hstep hg_clip hvirt t ω
      (hnoise t (Finset.mem_range.mp ht))

private lemma norm_rawGrad_sub_sq_le_of_norm_sub_le
    {grad_f : E → E} {x rawGrad localGrad : ℕ → Ω → E} {θ σ ζ δ : ℝ} {T t : ℕ} {ω : Ω}
    (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hnorm : |‖rawGrad t ω - localGrad t ω‖| ≤ σ * (Real.log (4 * (T : ℝ) / δ)) ^ θ)
    (hhet : ‖localGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ ζ ^ 2) :
    ‖rawGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ 2 * highProbNoiseBound σ θ ζ T δ := by
  have h1 : 1 ≤ 4 * (T : ℝ) / δ := by
    rw [one_le_div hδ0]; linarith [show (1 : ℝ) ≤ (T : ℝ) from Nat.one_le_cast.mpr hT]
  have hlog : 0 ≤ Real.log (4 * (T : ℝ) / δ) := Real.log_nonneg h1
  have hnorm_le : ‖rawGrad t ω - localGrad t ω‖ ≤ σ * (Real.log (4 * (T : ℝ) / δ)) ^ θ := by
    simpa only [abs_norm] using hnorm
  have hsq1 : ‖rawGrad t ω - localGrad t ω‖ ^ 2 ≤
      σ ^ 2 * (Real.log (4 * (T : ℝ) / δ)) ^ (2 * θ) := by
    calc ‖rawGrad t ω - localGrad t ω‖ ^ 2
        ≤ (σ * (Real.log (4 * (T : ℝ) / δ)) ^ θ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = σ ^ 2 * ((Real.log (4 * (T : ℝ) / δ)) ^ θ) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
      _ = σ ^ 2 * (Real.log (4 * (T : ℝ) / δ)) ^ (2 * θ) := by
          rw [← Real.rpow_mul hlog, mul_comm θ 2]
  have hsplit : rawGrad t ω - grad_f (x t ω) =
      (rawGrad t ω - localGrad t ω) + (localGrad t ω - grad_f (x t ω)) := by abel
  have hpara : ‖rawGrad t ω - grad_f (x t ω)‖ ^ 2 ≤
      2 * ‖rawGrad t ω - localGrad t ω‖ ^ 2 + 2 * ‖localGrad t ω - grad_f (x t ω)‖ ^ 2 := by
    rw [hsplit]; exact norm_add_sq_le_two_mul_norm_sq_add _ _
  rw [highProbNoiseBound_def]; linarith

/-- Under sub-Weibull gradient noise and bounded heterogeneity,
`‖rawGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ 2 * highProbNoiseBound σ θ ζ T δ` holds for all `t < T` with
probability at least `1 - δ / 2`. -/
theorem measureReal_forall_lt_norm_rawGrad_sub_sq_le_ge_one_sub_half
    {grad_f : E → E} {x rawGrad localGrad : ℕ → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ σ ζ δ : ℝ} {T : ℕ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hsubW : ∀ t < T, IsSubWeibull (fun ω ↦ ‖rawGrad t ω - localGrad t ω‖) μ θ σ)
    (hhet : ∀ t < T, ∀ ω, ‖localGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ ζ ^ 2) :
    1 - δ / 2 ≤ μ.real {ω | ∀ t < T,
      ‖rawGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ 2 * highProbNoiseBound σ θ ζ T δ} := by
  have hunion := IsSubWeibull.measureReal_forall_lt_abs_le_ge_one_sub_half
    (X := fun t ω ↦ ‖rawGrad t ω - localGrad t ω‖) hT hδ0 hδ2 hsubW
  exact hunion.trans (measureReal_mono fun ω hω t ht ↦
    norm_rawGrad_sub_sq_le_of_norm_sub_le hT hδ0 hδ2 (hω t ht) (hhet t ht ω))

/-- **Case II high-probability descent sum**: under sub-Weibull noise and bounded heterogeneity
with $4 \sqrt{B_{\mathrm{noise}}} \le c$, with probability at least $1 - \delta / 2$,
$$\frac{1}{8} \sum_{t=0}^{T-1} (1 - \psi_t(\omega)) c \|\nabla f(x_t(\omega))\| \le
\sum_{t=0}^{T-1} (1 - \psi_t(\omega)) \left(
  \frac{f(\tilde{x}_t(\omega)) - f(\tilde{x}_{t+1}(\omega))}{\eta}
  + \frac{\eta^2 c^2 \tau_C^2 L^2}{2} + \frac{\eta c^2 L}{2} \right).$$ -/
theorem case_two_high_prob_descent_sum [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {x x_tilde g rawGrad localGrad : ℕ → Ω → E}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L η c θ σ ζ δ : ℝ} {τ_C T : ℕ}
    (hgrad : ∀ u, HasGradientAt f (grad_f u) u) (hlip : ∀ u v, ‖grad_f u - grad_f v‖ ≤ L * ‖u - v‖)
    (hη : 0 < η) (hc : 0 < c) (hL : 0 ≤ L) (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hB_le : 4 * Real.sqrt (highProbNoiseBound σ θ ζ T δ) ≤ c)
    (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hg_clip : ∀ t ω, g t ω = clip c (rawGrad t ω))
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hsubW : ∀ t < T, IsSubWeibull (fun ω ↦ ‖rawGrad t ω - localGrad t ω‖) μ θ σ)
    (hhet : ∀ t < T, ∀ ω, ‖localGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ ζ ^ 2) :
    1 - δ / 2 ≤ μ.real {ω |
      (1 / 8) * (∑ t ∈ Finset.range T,
          largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)) ≤
        ∑ t ∈ Finset.range T,
          largeGradIndicator grad_f x c t ω *
            ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
              (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)} := by
  have hprob := measureReal_forall_lt_norm_rawGrad_sub_sq_le_ge_one_sub_half
    hT hδ0 hδ2 hsubW hhet
  have hB_nn := highProbNoiseBound_nonneg (σ := σ) (θ := θ) (ζ := ζ)
    hT hδ0 (hδ2.trans (by norm_num))
  exact hprob.trans (measureReal_mono fun ω hω ↦
    case_two_pathwise_descent_sum hgrad hlip hη hc hL hB_nn hB_le hstep hg_clip hvirt hω)

/-- Probability union bound for the intersection of two high-probability null-measurable events on a
probability space: if $\mathbb{P}(E_1) \ge 1 - \delta_1$ and $\mathbb{P}(E_2) \ge 1 - \delta_2$,
then $\mathbb{P}(E_1 \cap E_2) \ge 1 - (\delta_1 + \delta_2)$. -/
theorem measureReal_inter_ge_of_nullMeasurableSet
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E₁ E₂ : Set Ω} {δ₁ δ₂ : ℝ}
    (hE₁_meas : NullMeasurableSet E₁ μ) (hE₂_meas : NullMeasurableSet E₂ μ)
    (hE₁ : 1 - δ₁ ≤ μ.real E₁) (hE₂ : 1 - δ₂ ≤ μ.real E₂) :
    1 - (δ₁ + δ₂) ≤ μ.real (E₁ ∩ E₂) := by
  have hprob : μ.real (E₁ ∩ E₂)ᶜ = 1 - μ.real (E₁ ∩ E₂) := by
    rw [measureReal_compl₀ (hE₁_meas.inter hE₂_meas), probReal_univ]
  have hprob1 : μ.real E₁ᶜ = 1 - μ.real E₁ := by rw [measureReal_compl₀ hE₁_meas, probReal_univ]
  have hprob2 : μ.real E₂ᶜ = 1 - μ.real E₂ := by rw [measureReal_compl₀ hE₂_meas, probReal_univ]
  have hunion : μ.real (E₁ ∩ E₂)ᶜ ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := by
    rw [compl_inter]; exact measureReal_union_le E₁ᶜ E₂ᶜ
  linarith

/-- Symmetric union bound for two events each holding with probability at least $1 - \delta / 2$:
$\mathbb{P}(E_1 \cap E_2) \ge 1 - \delta$. -/
theorem measureReal_inter_ge_one_sub
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E₁ E₂ : Set Ω} {δ : ℝ}
    (hE₁_meas : NullMeasurableSet E₁ μ) (hE₂_meas : NullMeasurableSet E₂ μ)
    (hE₁ : 1 - δ / 2 ≤ μ.real E₁) (hE₂ : 1 - δ / 2 ≤ μ.real E₂) :
    1 - δ ≤ μ.real (E₁ ∩ E₂) := by
  linarith [measureReal_inter_ge_of_nullMeasurableSet hE₁_meas hE₂_meas hE₁ hE₂]

private lemma sum_range_sub_div (a : ℕ → ℝ) (η : ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (a t - a (t + 1)) / η) = (a 0 - a T) / η := by
  induction T with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

omit [InnerProductSpace ℝ E] in
/-- Deterministic pathwise combination of Case I and Case II via $\psi_t + (1 - \psi_t) = 1$ and
telescoping $\sum_{t=0}^{T-1} (f(\tilde{x}_t) - f(\tilde{x}_{t+1})) = f(x_0) - f(\tilde{x}_T)
\le \Delta$. -/
theorem combined_pathwise_telescoping_bound
    {f : E → ℝ} {grad_f : E → E} {L η c B_clip δ : ℝ} {τ_C T : ℕ}
    {x x_tilde : ℕ → Ω → E} {ω : Ω} {f_low : ℝ}
    (hη : 0 < η) (hT : 0 < T) (hf_star : f_low ≤ f (x_tilde T ω))
    (hcase1 :
      (1 / 4) * (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2) ≤
        (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω *
            ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
              (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)) +
        (T : ℝ) * ((1 / 2) * B_clip + (1 / 4) * η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) +
        32 * c ^ 2 * Real.log (2 / δ))
    (hcase2 :
      (1 / 8) * (∑ t ∈ Finset.range T,
          largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)) ≤
        ∑ t ∈ Finset.range T,
          largeGradIndicator grad_f x c t ω *
            ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
              (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)) :
    (1 / (8 * (T : ℝ))) *
        (∑ t ∈ Finset.range T,
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖))) ≤
      highProbRateRHS (f (x_tilde 0 ω) - f_low) η c L τ_C B_clip δ T := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have h1_nn : 0 ≤ ∑ t ∈ Finset.range T,
      smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (smallGradIndicator_nonneg grad_f x c t ω) (sq_nonneg _)
  have hpart :
      (∑ t ∈ Finset.range T,
        smallGradIndicator grad_f x c t ω *
          ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)) +
      (∑ t ∈ Finset.range T,
        largeGradIndicator grad_f x c t ω *
          ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2)) =
      (f (x_tilde 0 ω) - f (x_tilde T ω)) / η +
        (T : ℝ) * ((η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2) := by
    rw [← Finset.sum_add_distrib]
    have hcombine : ∀ t ∈ Finset.range T,
        smallGradIndicator grad_f x c t ω *
          ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2) +
        largeGradIndicator grad_f x c t ω *
          ((f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
            (η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2) =
        (f (x_tilde t ω) - f (x_tilde (t + 1) ω)) / η +
          ((η ^ 2 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 + (η * c ^ 2 * L) / 2) := fun t _ ↦ by
      rw [← add_mul, smallGradIndicator_add_largeGradIndicator, one_mul, add_assoc]
    rw [Finset.sum_congr rfl hcombine, Finset.sum_add_distrib,
      sum_range_sub_div (fun t ↦ f (x_tilde t ω)) η T, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have htel : (f (x_tilde 0 ω) - f (x_tilde T ω)) / η ≤ (f (x_tilde 0 ω) - f_low) / η :=
    div_le_div_of_nonneg_right (sub_le_sub_left hf_star _) hη.le
  have hsum_bound :
      (1 / 8) * (∑ t ∈ Finset.range T,
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖))) ≤
        (T : ℝ) * highProbRateRHS (f (x_tilde 0 ω) - f_low) η c L τ_C B_clip δ T := by
    rw [Finset.sum_add_distrib, highProbRateRHS_def]
    have hη_ne : η ≠ 0 := hη.ne'
    have hdiv_T : (T : ℝ) * ((f (x_tilde 0 ω) - f_low) / (η * (T : ℝ))) =
        (f (x_tilde 0 ω) - f_low) / η := by field_simp
    have hdiv_log : (T : ℝ) * ((32 * c ^ 2 * Real.log (2 / δ)) / (T : ℝ)) =
        32 * c ^ 2 * Real.log (2 / δ) := mul_div_cancel₀ _ hT_ne
    linarith [hcase1, hcase2, h1_nn, hpart, htel, hdiv_T, hdiv_log]
  calc (1 / (8 * (T : ℝ))) *
        (∑ t ∈ Finset.range T,
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)))
      = ((1 / 8) * (∑ t ∈ Finset.range T,
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)))) / (T : ℝ) := by ring
    _ ≤ ((T : ℝ) * highProbRateRHS (f (x_tilde 0 ω) - f_low) η c L τ_C B_clip δ T) / (T : ℝ) :=
        div_le_div_of_nonneg_right hsum_bound hT_pos.le
    _ = highProbRateRHS (f (x_tilde 0 ω) - f_low) η c L τ_C B_clip δ T :=
        mul_div_cancel_left₀ _ hT_ne

omit [InnerProductSpace ℝ E] in
/-- Cauchy–Schwarz and linear conversion from the mixed quadratic-linear telescoping bound
$$\frac{1}{8T} \sum_{t=0}^{T-1}
  \left(\psi_t \|\nabla f(x_t)\|^2 + (1 - \psi_t) c \|\nabla f(x_t)\|\right) \le R$$
to the average gradient norm bound
$$\frac{1}{T} \sum_{t=0}^{T-1} \|\nabla f(x_t)\| \le \sqrt{8 R} + \frac{8 R}{c}.$$ -/
theorem avg_grad_norm_le_sqrt_add_div_of_mixed_bound
    {grad_f : E → E} {x : ℕ → Ω → E} {c R : ℝ} {T : ℕ} {ω : Ω}
    (hc : 0 < c) (hT : 0 < T)
    (hmixed :
      (1 / (8 * (T : ℝ))) *
        (∑ t ∈ Finset.range T,
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖))) ≤ R) :
    (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f (x t ω)‖) ≤
      Real.sqrt (8 * R) + (8 * R) / c := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  let S₁ : ℝ := ∑ t ∈ Finset.range T,
    smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2
  let S₂ : ℝ := ∑ t ∈ Finset.range T,
    largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun t _ ↦
    mul_nonneg (smallGradIndicator_nonneg grad_f x c t ω) (sq_nonneg _)
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun t _ ↦
    mul_nonneg (largeGradIndicator_nonneg grad_f x c t ω) (mul_nonneg hc.le (norm_nonneg _))
  have hS_sum : S₁ + S₂ ≤ 8 * (T : ℝ) * R := by
    have hmul := mul_le_mul_of_nonneg_left hmixed (by positivity : 0 ≤ 8 * (T : ℝ))
    have hcancel : (8 * (T : ℝ)) * ((1 / (8 * (T : ℝ))) * (S₁ + S₂)) = S₁ + S₂ := by field_simp
    have hsum_eq : (∑ t ∈ Finset.range T,
        (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
          largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖))) = S₁ + S₂ :=
      Finset.sum_add_distrib
    rw [hsum_eq] at hmul; exact hcancel ▸ hmul
  have hR_nn : 0 ≤ R :=
    nonneg_of_mul_nonneg_right ((add_nonneg hS₁_nn hS₂_nn).trans hS_sum) (by positivity)
  have hS₁_le : S₁ ≤ 8 * (T : ℝ) * R := by linarith
  have hS₂_le : S₂ ≤ 8 * (T : ℝ) * R := by linarith
  have hcs :
      (∑ t ∈ Finset.range T, smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) ^ 2 ≤
        ((T : ℝ) * Real.sqrt (8 * R)) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ))
      (fun t ↦ smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖)
    have hsq_eq : (∑ t ∈ Finset.range T,
        (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) ^ 2) = S₁ :=
      Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, smallGradIndicator_sq]
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hsq_eq] at h1
    calc (∑ t ∈ Finset.range T, smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) ^ 2
        ≤ (T : ℝ) * S₁ := h1
      _ ≤ (T : ℝ) * (8 * (T : ℝ) * R) := mul_le_mul_of_nonneg_left hS₁_le hT_pos.le
      _ = (T : ℝ) ^ 2 * (8 * R) := by ring
      _ = ((T : ℝ) * Real.sqrt (8 * R)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsum1_nn : 0 ≤ ∑ t ∈ Finset.range T,
      smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (smallGradIndicator_nonneg grad_f x c t ω) (norm_nonneg _)
  have hsum1_le :
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
          smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) ≤ Real.sqrt (8 * R) := by
    have habs := sq_le_sq.mp hcs
    rw [abs_of_nonneg hsum1_nn, abs_of_nonneg (by positivity)] at habs
    have hdiv := div_le_div_of_nonneg_right habs hT_pos.le
    rw [mul_div_cancel_left₀ _ hT_ne] at hdiv
    rwa [one_div_mul_eq_div]
  have hsum2_le :
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
          largeGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) ≤ (8 * R) / c := by
    have hc_ne : c ≠ 0 := hc.ne'
    have heq : (∑ t ∈ Finset.range T,
        largeGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) = S₂ / c := by
      change _ = (∑ t ∈ Finset.range T,
        largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖)) / c
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun t _ ↦ by field_simp
    rw [heq, ← mul_div_assoc]
    have hmul : (1 / (T : ℝ)) * S₂ ≤ 8 * R :=
      (mul_le_mul_of_nonneg_left hS₂_le (one_div_pos.mpr hT_pos).le).trans_eq (by field_simp)
    exact div_le_div_of_nonneg_right hmul hc.le
  have hdecomp :
      (∑ t ∈ Finset.range T, ‖grad_f (x t ω)‖) =
        (∑ t ∈ Finset.range T, smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) +
        (∑ t ∈ Finset.range T, largeGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by
      rw [← add_mul, smallGradIndicator_add_largeGradIndicator, one_mul]
  rw [hdecomp, mul_add]; exact add_le_add hsum1_le hsum2_le

/-- **Combined High-Probability Telescoping Bound**: combining Case I (`1 - δ / 2`) and Case II
(`1 - δ / 2`) via the union bound yields that with probability at least $1 - \delta$,
$$\frac{1}{8T} \sum_{t=0}^{T-1} \left(\psi_t(\omega) \|\nabla f(x_t(\omega))\|^2
  + (1 - \psi_t(\omega)) c \|\nabla f(x_t(\omega))\|\right)
\le \mathrm{highProbRateRHS}(\Delta, \eta, c, L, \tau_C, B_{\mathrm{clip}}, \delta, T).$$ -/
theorem combined_high_prob_telescoping_bound [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {x x_tilde g rawGrad localGrad : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L f_star η c θ σ ζ B_clip δ : ℝ} {τ_C T : ℕ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hx : ∀ t, StronglyMeasurable[ℱ t] (x t)) (hx_tilde : ∀ t, StronglyMeasurable[ℱ t] (x_tilde t))
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hη : 0 < η) (hc : 0 < c) (hτ : 1 ≤ τ_C) (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound σ θ ζ T δ) ≤ c)
    (hx0 : ∀ ω, x_tilde 0 ω = x₀) (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hg_clip : ∀ t ω, g t ω = clip c (rawGrad t ω))
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hclip_bias : ∀ t < T, ∀ᵐ ω ∂μ,
      smallGradIndicator grad_f x c t ω * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 ≤ B_clip)
    (hsubW : ∀ t < T, IsSubWeibull (fun ω ↦ ‖rawGrad t ω - localGrad t ω‖) μ θ σ)
    (hhet : ∀ t < T, ∀ ω, ‖localGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ ζ ^ 2) :
    1 - δ ≤ μ.real {ω |
      (1 / (8 * (T : ℝ))) *
        (∑ t ∈ Finset.range T,
          (smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            largeGradIndicator grad_f x c t ω * (c * ‖grad_f (x t ω)‖))) ≤
      highProbRateRHS (initialGap f f_star x₀) η c L τ_C B_clip δ T} := by
  have hL : 0 < L := hsmooth.L_pos
  have hgrad_cont : Continuous grad_f := hsmooth.continuous_grad
  have hg_norm : ∀ t ω, ‖g t ω‖ ≤ c := fun t ω ↦ by
    rw [hg_clip t ω]; exact norm_clip_le hc.le (rawGrad t ω)
  let E_freedman : Set Ω := {ω | ∑ t ∈ Finset.range T,
      maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω ≤
    (1 / 4) * (∑ t ∈ Finset.range T,
      (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
        η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) +
      32 * η * c ^ 2 * Real.log (2 / δ)}
  let q : ℝ := σ * (Real.log (4 * (T : ℝ) / δ)) ^ θ
  let E_subW : Set Ω := {ω | ∀ t < T, |‖rawGrad t ω - localGrad t ω‖| ≤ q}
  have hZ_md := isMartingaleDifference_maskedMartingaleDiff (μ := μ) hx hx_tilde hg_meas
    hsmooth.norm_grad_sub_le hvirt hg_norm
  have hE1_meas : NullMeasurableSet E_freedman μ := by
    have hLHS : StronglyMeasurable
        (fun ω ↦ ∑ t ∈ Finset.range T, maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω) := by
      rw [show (fun ω ↦ ∑ t ∈ Finset.range T,
          maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t ω) =
          ∑ t ∈ Finset.range T, maskedMartingaleDiff grad_f x x_tilde g ℱ μ η c t by ext ω; simp]
      exact Finset.stronglyMeasurable_sum (Finset.range T) fun t _ ↦
        (hZ_md.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))
    have hRHS : StronglyMeasurable
        (fun ω ↦ (1 / 4) * (∑ t ∈ Finset.range T,
          (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
            η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) +
          32 * η * c ^ 2 * Real.log (2 / δ)) := by
      have hsum : StronglyMeasurable
          (fun ω ↦ ∑ t ∈ Finset.range T,
            (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
              η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) := by
        rw [show (fun ω ↦ ∑ t ∈ Finset.range T,
            (η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
              η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2)) =
            ∑ t ∈ Finset.range T, fun ω ↦
              η * smallGradIndicator grad_f x c t ω * ‖grad_f (x t ω)‖ ^ 2 +
                η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2 by ext ω; simp]
        refine Finset.stronglyMeasurable_sum (Finset.range T) fun t _ ↦ ?_
        have hψ := (stronglyMeasurable_smallGradIndicator hgrad_cont c (hx t)).mono (ℱ.le t)
        have hgn := ((hgrad_cont.comp_stronglyMeasurable ((hx t).mono (ℱ.le t))).norm).pow 2
        exact ((hψ.const_mul η).mul hgn).add stronglyMeasurable_const
      exact (hsum.const_mul (1 / 4)).add stronglyMeasurable_const
    exact (measurableSet_le hLHS.measurable hRHS.measurable).nullMeasurableSet
  have hE2_meas : NullMeasurableSet E_subW μ := by
    have heq : E_subW =
        ⋂ t ∈ (Finset.range T : Set ℕ), {ω | |‖rawGrad t ω - localGrad t ω‖| ≤ q} := by
      ext ω; simp only [E_subW, mem_ofPred_eq, mem_iInter, Finset.mem_coe, Finset.mem_range]
    rw [heq]
    exact NullMeasurableSet.biInter (Finset.countable_toSet (Finset.range T)) fun t ht ↦
      (hsubW t (Finset.mem_range.mp ht)).aemeasurable_abs.nullMeasurable measurableSet_Iic
  have hinter := measureReal_inter_ge_one_sub hE1_meas hE2_meas
    (freedman_maskedMartingaleDiff_sum_bound hx hx_tilde hg_meas hη hc hL hτ hδ0 hη_le
      hsmooth.norm_grad_sub_le hvirt hg_norm)
    (IsSubWeibull.measureReal_forall_lt_abs_le_ge_one_sub_half hT hδ0 hδ2 hsubW)
  have hbias_all : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T,
      smallGradIndicator grad_f x c t ω * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 ≤ B_clip :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun t ht ↦
      hclip_bias t (Finset.mem_range.mp ht)
  have hB_nn := highProbNoiseBound_nonneg (σ := σ) (θ := θ) (ζ := ζ)
    hT hδ0 (hδ2.trans (by norm_num))
  refine hinter.trans (measureReal_mono_ae ?_)
  filter_upwards [hbias_all] with ω hbias ⟨hω1, hω2⟩
  have hcase1 := case_one_descent_sum_kept_indicator_of_freedman_bound
    hsmooth.hasGradientAt hsmooth.norm_grad_sub_le hη hL.le hstep hvirt hg_norm hbias hω1
  have hcase2 := case_two_pathwise_descent_sum hsmooth.hasGradientAt hsmooth.norm_grad_sub_le
    hη hc hL.le hB_nn hB_le hstep hg_clip hvirt fun t ht ↦
      norm_rawGrad_sub_sq_le_of_norm_sub_le hT hδ0 hδ2 (hω2 t ht) (hhet t ht ω)
  simpa only [hx0 ω, initialGap_def] using
    combined_pathwise_telescoping_bound hη hT (hsmooth.f_star_le (x_tilde T ω)) hcase1 hcase2

/-- **Combined High-Probability Average-Gradient Bound**: under the standing smoothness,
sub-Weibull noise, bounded heterogeneity, and step-size / clipping conditions, with probability
at least $1 - \delta$,
$$\frac{1}{T} \sum_{t=0}^{T-1} \|\nabla f(x_t(\omega))\| \le
\sqrt{8 R} + \frac{8 R}{c},$$
where $R = \mathrm{highProbRateRHS}(\Delta, \eta, c, L, \tau_C, B_{\mathrm{clip}}, \delta, T)$. -/
theorem combined_high_prob_grad_norm_avg_bound [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {x x_tilde g rawGrad localGrad : ℕ → Ω → E}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L f_star η c θ σ ζ B_clip δ : ℝ} {τ_C T : ℕ} {x₀ : E}
    (hsmooth : IsSmoothObjective f grad_f L f_star)
    (hx : ∀ t, StronglyMeasurable[ℱ t] (x t)) (hx_tilde : ∀ t, StronglyMeasurable[ℱ t] (x_tilde t))
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t))
    (hη : 0 < η) (hc : 0 < c) (hτ : 1 ≤ τ_C) (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hη_le : η ≤ 1 / (4 * (τ_C : ℝ) * L))
    (hB_le : 4 * Real.sqrt (highProbNoiseBound σ θ ζ T δ) ≤ c)
    (hx0 : ∀ ω, x_tilde 0 ω = x₀) (hstep : ∀ t ω, x_tilde (t + 1) ω = x_tilde t ω - η • g t ω)
    (hg_clip : ∀ t ω, g t ω = clip c (rawGrad t ω))
    (hvirt : ∀ t ω, ‖x_tilde t ω - x t ω‖ ≤ η * c * (τ_C : ℝ))
    (hclip_bias : ∀ t < T, ∀ᵐ ω ∂μ,
      smallGradIndicator grad_f x c t ω * ‖μ[g t | ℱ t] ω - grad_f (x t ω)‖ ^ 2 ≤ B_clip)
    (hsubW : ∀ t < T, IsSubWeibull (fun ω ↦ ‖rawGrad t ω - localGrad t ω‖) μ θ σ)
    (hhet : ∀ t < T, ∀ ω, ‖localGrad t ω - grad_f (x t ω)‖ ^ 2 ≤ ζ ^ 2) :
    1 - δ ≤ μ.real {ω |
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ‖grad_f (x t ω)‖) ≤
        Real.sqrt (8 * highProbRateRHS (initialGap f f_star x₀) η c L τ_C B_clip δ T) +
          (8 * highProbRateRHS (initialGap f f_star x₀) η c L τ_C B_clip δ T) / c} :=
  (combined_high_prob_telescoping_bound hsmooth hx hx_tilde hg_meas
    hη hc hτ hT hδ0 hδ2 hη_le hB_le hx0 hstep hg_clip hvirt hclip_bias hsubW hhet).trans
    (measureReal_mono fun _ hω ↦ avg_grad_norm_le_sqrt_add_div_of_mixed_bound hc hT hω)

end Papers.arxiv_2606_13287

end
