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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Gradient Clipping, Virtual Iterates, and Pathwise Descent for Asynchronous SGD

This module formalizes the deterministic optimization geometry, gradient clipping operator,
asynchronous worker-pool dynamics, virtual iterate sequences, and pathwise descent inequalities
from Samuel Erickson and Mikael Johansson, *Clipping Makes Distributed and Federated Asynchronous
SGD Robust to Stragglers* (`arXiv:2606.13287v1`).

## Main declarations

* `Papers.arxiv_2606_13287.EuclideanVec`: specialization of the ambient Hilbert space to
  $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`).
* `Papers.arxiv_2606_13287.IsSmoothObjective`: $L$-smoothness and lower-boundedness assumption
  on the objective function $f \colon E \to \mathbb{R}$.
* `Papers.arxiv_2606_13287.initialGap`: initial suboptimality gap $\Delta = f(x_0) - f^\star$.
* `Papers.arxiv_2606_13287.IsBoundedHeterogeneity`: first-order gradient heterogeneity bound
  $\|\nabla f_i(x) - \nabla f(x)\|^2 \leq \zeta^2$ for distributed objectives.
* `Papers.arxiv_2606_13287.smooth_quadratic_upper_bound`: quadratic upper bound
  $f(x) \leq f(y) + \langle x - y, \nabla f(y) \rangle + \frac{L}{2}\|x - y\|^2$ for $L$-smooth
  functions, proved via the Fundamental Theorem of Calculus along the line segment $[y, x]$.
* `Papers.arxiv_2606_13287.inner_le_half_norm_sq_add_half_norm_sq`: Young's inequality
  $\langle x, y \rangle \leq \frac{1}{2}\|x\|^2 + \frac{1}{2}\|y\|^2$ and companion polarization
  and parallelogram inequalities (`neg_inner_le_half_norm_sq_add_half_norm_sq`,
  `neg_inner_eq_half_norm_sub_sq_sub`, `norm_add_sq_le_two_mul_norm_sq_add`,
  `norm_sub_sq_le_two_mul_norm_sq_add`).
* `Papers.arxiv_2606_13287.clipScale` and `Papers.arxiv_2606_13287.clip`: the scaling factor
  $\alpha(x) = \min\{1, c / \|x\|\}$ and clipping operator
  $\mathrm{clip}_c(x) = \min\{1, c / \|x\|\} x$, together with metric projection onto the closed
  ball of radius $c$ and $1$-Lipschitz nonexpansiveness (`norm_clip_sub_clip_le`).
* `Papers.arxiv_2606_13287.updateActiveWorkers`: active-worker set transition
  $\mathcal{C}_{t+1} = (\mathcal{C}_t \setminus \{i_t\}) \cup \{j_t\}$ preserving concurrency
  $\tau_C$.
* `Papers.arxiv_2606_13287.virtualSeqEq557` and `Papers.arxiv_2606_13287.virtualSeq`:
  virtual iterate sequences $\{\tilde{x}_t\}_t$ and the delay-independent perturbation bounds
  $\|\tilde{x}_t - x_t\| \leq \eta c \tau_C$ (`norm_virtualSeqEq557_sub_le`,
  `norm_virtualSeq_sub_le`, `AsyncBufferRun.norm_virtualSeq_sub_le`, and
  `AsyncBufferRun.ofSingleCompletion`).
* `Papers.arxiv_2606_13287.neg_eta_inner_grad_tilde_le`,
  `Papers.arxiv_2606_13287.pathwise_clipped_descent_step`, and
  `Papers.arxiv_2606_13287.high_prob_descent_step`: deterministic pathwise descent inequalities
  underlying convergence in expectation and convergence with high probability.
* `Papers.arxiv_2606_13287.harmonicStepTime`: average wall-clock time per oracle call
  $(\sum_{i \in \mathcal{C}} 1 / s_i)^{-1}$ under the fixed computation model and comparison with
  synchronous minibatch SGD.

## Source correspondence

* Problem setup (Eq. (1), `main.tex:356-366`) & Assumption 3.1 (`main.tex:368-372`):
  `IsSmoothObjective`, `initialGap`.
* Clipping operator (`main.tex:373-380`): `clipScale`, `clip`, `inner_sub_clip_le_zero`,
  `norm_sub_clip_le_of_norm_le`, `norm_clip_sub_clip_le`.
* Algorithm 1 (`main.tex:496-519`), Algorithm 2 (`main.tex:668-684`), Virtual sequence (Eq. (2),
  `main.tex:554-561`), Lemma 4.1 (`main.tex:563-570`), and Lemma B.1 (`main.tex:1046-1068`):
  `updateActiveWorkers`, `virtualSeqEq557`, `virtualSeq`, `AsyncBufferRun`,
  `AsyncBufferRun.ofSingleCompletion`, `AsyncSchedule`, `AsyncSchedule.ofSingleCompletion`,
  `norm_virtualSeqEq557_sub_le`, `norm_virtualSeq_sub_le`.
* Fixed computation model wall-clock rate (Section 4, `main.tex:536-541`, and Remark 4.1,
  `main.tex:637-653`): `harmonicStepTime`, `minibatchStepTime`, `harmonicStepTime_le_div_card`,
  `harmonicStepTime_le_minibatchStepTime`.
* Assumption 5.1 (`main.tex:697-700`): `IsBoundedHeterogeneity`,
  `isBoundedHeterogeneity_homogeneous`.
* Lemma A.3 (`main.tex:1003-1009`): `smooth_quadratic_upper_bound`,
  `IsSmoothObjective.le_add_inner_add_half_mul_norm_sq`.
* Lemma A.4 (`main.tex:1011-1017`): `inner_le_half_norm_sq_add_half_norm_sq`,
  `neg_inner_le_half_norm_sq_add_half_norm_sq`, `neg_inner_eq_half_norm_sub_sq_sub`,
  `norm_add_sq_le_two_mul_norm_sq_add`, `norm_sub_sq_le_two_mul_norm_sq_add`.
* Lemma B.3 (Eq. (8), `main.tex:1179-1214`) & Theorem B.6 Case II (`main.tex:1467-1476`):
  `neg_eta_inner_grad_tilde_le`, `condExp_descent_step_of_smooth_bound`,
  `pathwise_clipped_descent_step`, `pathwise_clipped_descent_step_of_clip`.
* Lemma B.5 (Eq. (11), `main.tex:1352-1396`):
  `high_prob_descent_step`.

## Formalization Notes

* Eq. (1) (`main.tex:360`) writes $f(x) = \sum_{i=1}^n \mathbb{E}[F_i(x, \xi)]$ without the
  $1/n$ averaging factor, which is inconsistent with the homogeneous special case
  $F_1 = \dots = F_n, \mathcal{D}_1 = \dots = \mathcal{D}_n$ (Section 4, `main.tex:521-524`) and
  unbiased uniform worker sampling $j_t \sim \mathrm{Uniform}\{1, \dots, n\}$ (Algorithm 2,
  `main.tex:680`; Lemma B.2, `main.tex:1128`) whenever $n \ge 2$
  (`not_literal_eq1_sum_homogeneous`). Accordingly, `IsBoundedHeterogeneity` encodes the
  $1/n$-averaged objective $\sum_{i=1}^n \nabla f_i(x) = n \nabla f(x)$.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace Gradient Topology Finset
open MeasureTheory Set Filter

noncomputable section

namespace Papers.arxiv_2606_13287

/-- The Euclidean space $\mathbb{R}^d$ equipped with its standard inner product and $L^2$ norm. -/
@[nolint defsWithUnderscore]
abbrev EuclideanVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Section 1: Smoothness Assumption, Young's Inequality, and Quadratic Upper Bound -/

/-- Smoothness and lower-boundedness of the objective function $f \colon E \to \mathbb{R}$:
$f$ is everywhere Fréchet differentiable with gradient `grad_f`, `grad_f` is $L$-Lipschitz with
$L > 0$, and $f$ is bounded from below by $f^\star$. -/
@[nolint defsWithUnderscore]
def IsSmoothObjective [CompleteSpace E] (f : E → ℝ) (grad_f : E → E) (L f_star : ℝ) : Prop :=
  (∀ x, HasGradientAt f (grad_f x) x) ∧ 0 < L ∧
    (∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖) ∧ (∀ x, f_star ≤ f x)

theorem isSmoothObjective_def [CompleteSpace E] (f : E → ℝ) (grad_f : E → E) (L f_star : ℝ) :
    IsSmoothObjective f grad_f L f_star =
      ((∀ x, HasGradientAt f (grad_f x) x) ∧ 0 < L ∧
        (∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖) ∧ (∀ x, f_star ≤ f x)) := by rfl

theorem isSmoothObjective_iff [CompleteSpace E] {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ} :
    IsSmoothObjective f grad_f L f_star ↔
      (∀ x, HasGradientAt f (grad_f x) x) ∧ 0 < L ∧
        (∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖) ∧ (∀ x, f_star ≤ f x) := by rfl

theorem IsSmoothObjective.hasGradientAt [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) (x : E) : HasGradientAt f (grad_f x) x := h.1 x

theorem IsSmoothObjective.L_pos [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) : 0 < L := h.2.1

theorem IsSmoothObjective.L_nonneg [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) : 0 ≤ L := h.L_pos.le

theorem IsSmoothObjective.norm_grad_sub_le [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) (x y : E) :
    ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖ := h.2.2.1 x y

theorem IsSmoothObjective.f_star_le [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) (x : E) : f_star ≤ f x := h.2.2.2 x

theorem IsSmoothObjective.gradient_eq [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) : ∇ f = grad_f :=
  _root_.gradient_eq h.hasGradientAt

theorem IsSmoothObjective.differentiable [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) : Differentiable ℝ f :=
  fun x => (h.hasGradientAt x).differentiableAt

theorem IsSmoothObjective.continuous [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) : Continuous f :=
  h.differentiable.continuous

omit [InnerProductSpace ℝ E] in
theorem continuous_of_norm_sub_le {grad_f : E → E} {L : ℝ}
    (hlip : ∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖) :
    Continuous grad_f := by
  have hlip' : LipschitzWith (Real.toNNReal L) grad_f :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_eq_norm]
      exact (hlip x y).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg (x - y)))
  exact hlip'.continuous

theorem IsSmoothObjective.continuous_grad [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) : Continuous grad_f :=
  continuous_of_norm_sub_le h.norm_grad_sub_le

/-- The initial suboptimality gap $\Delta = f(x_0) - f^\star$. -/
@[nolint defsWithUnderscore]
def initialGap (f : E → ℝ) (f_star : ℝ) (x₀ : E) : ℝ := f x₀ - f_star

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem initialGap_def (f : E → ℝ) (f_star : ℝ) (x₀ : E) :
    initialGap f f_star x₀ = f x₀ - f_star := by rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem initialGap_apply (f : E → ℝ) (f_star : ℝ) (x₀ : E) :
    initialGap f f_star x₀ = f x₀ - f_star := by rfl

theorem IsSmoothObjective.initialGap_nonneg [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) (x₀ : E) :
    0 ≤ initialGap f f_star x₀ :=
  sub_nonneg.mpr (h.f_star_le x₀)

/-- Bounded first-order heterogeneity across $n$ workers: the local gradients $\nabla f_i$ average
to $\nabla f$ and satisfy $\|\nabla f_i(x) - \nabla f(x)\|^2 \leq \zeta^2$ for all $i$ and $x$. -/
@[nolint defsWithUnderscore]
def IsBoundedHeterogeneity {n : ℕ} (grad_f : E → E) (grad_fi : Fin n → E → E) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧ (∀ x : E, (∑ i : Fin n, grad_fi i x) = (n : ℝ) • grad_f x) ∧
    ∀ (i : Fin n) (x : E), ‖grad_fi i x - grad_f x‖ ^ 2 ≤ ζ ^ 2

theorem isBoundedHeterogeneity_def {n : ℕ} (grad_f : E → E) (grad_fi : Fin n → E → E) (ζ : ℝ) :
    IsBoundedHeterogeneity grad_f grad_fi ζ =
      (0 ≤ ζ ∧ (∀ x : E, (∑ i : Fin n, grad_fi i x) = (n : ℝ) • grad_f x) ∧
        ∀ (i : Fin n) (x : E), ‖grad_fi i x - grad_f x‖ ^ 2 ≤ ζ ^ 2) := by rfl

theorem isBoundedHeterogeneity_iff {n : ℕ} {grad_f : E → E} {grad_fi : Fin n → E → E} {ζ : ℝ} :
    IsBoundedHeterogeneity grad_f grad_fi ζ ↔
      0 ≤ ζ ∧ (∀ x : E, (∑ i : Fin n, grad_fi i x) = (n : ℝ) • grad_f x) ∧
        ∀ (i : Fin n) (x : E), ‖grad_fi i x - grad_f x‖ ^ 2 ≤ ζ ^ 2 := by rfl

theorem IsBoundedHeterogeneity.zeta_nonneg {n : ℕ}
    {grad_f : E → E} {grad_fi : Fin n → E → E} {ζ : ℝ}
    (h : IsBoundedHeterogeneity grad_f grad_fi ζ) : 0 ≤ ζ := h.1

theorem IsBoundedHeterogeneity.sum_grad_fi {n : ℕ}
    {grad_f : E → E} {grad_fi : Fin n → E → E} {ζ : ℝ}
    (h : IsBoundedHeterogeneity grad_f grad_fi ζ) (x : E) :
    (∑ i : Fin n, grad_fi i x) = (n : ℝ) • grad_f x := h.2.1 x

theorem IsBoundedHeterogeneity.norm_grad_fi_sub_sq_le {n : ℕ}
    {grad_f : E → E} {grad_fi : Fin n → E → E} {ζ : ℝ}
    (h : IsBoundedHeterogeneity grad_f grad_fi ζ) (i : Fin n) (x : E) :
    ‖grad_fi i x - grad_f x‖ ^ 2 ≤ ζ ^ 2 := h.2.2 i x

theorem IsBoundedHeterogeneity.norm_grad_fi_sub_le {n : ℕ}
    {grad_f : E → E} {grad_fi : Fin n → E → E} {ζ : ℝ}
    (h : IsBoundedHeterogeneity grad_f grad_fi ζ) (i : Fin n) (x : E) :
    ‖grad_fi i x - grad_f x‖ ≤ ζ := by
  have habs : |‖grad_fi i x - grad_f x‖| ≤ |ζ| := sq_le_sq.mp (h.norm_grad_fi_sub_sq_le i x)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg h.zeta_nonneg] at habs

/-- In the homogeneous setting where every worker shares the global objective gradient
($\nabla f_i = \nabla f$), bounded heterogeneity holds with $\zeta = 0$. -/
theorem isBoundedHeterogeneity_homogeneous {n : ℕ} (grad_f : E → E) :
    IsBoundedHeterogeneity grad_f (fun (_ : Fin n) => grad_f) 0 := by
  refine ⟨le_rfl, fun x => ?_, fun _ _ => by simp⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

/-- **Counterexample to the omitted $1/n$ factor in Eq. (1)** (`main.tex:360`):
under the homogeneous assignment $\nabla f_i = \nabla f$ (Section 4), if $n \ge 2$ and
$\nabla f(x) \ne 0$, then the un-averaged literal equation
$\sum_{i=1}^n \nabla f_i(x) = \nabla f(x)$ fails. -/
theorem not_literal_eq1_sum_homogeneous {n : ℕ} (hn : 2 ≤ n) {grad_f : E → E} {x : E}
    (hx : grad_f x ≠ 0) :
    (∑ _i : Fin n, grad_f x) ≠ grad_f x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  intro h
  have h1 : ((n : ℝ) - 1) • grad_f x = 0 := by
    rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul ℝ]
    exact sub_eq_zero.mpr h
  rcases smul_eq_zero.mp h1 with hn1 | hx0
  · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · exact hx hx0

/-- Under unbiased uniform worker sampling
$\frac{1}{n}\sum_{i=1}^n \nabla f_i(x) = \nabla f(x)$ (Algorithm 2), if $n \ge 2$ and
$\nabla f(x) \ne 0$, then the un-averaged literal sum $\sum_{i=1}^n \nabla f_i(x) = \nabla f(x)$
likewise fails. -/
theorem not_literal_eq1_sum_uniform_sampling {n : ℕ} (hn : 2 ≤ n)
    {grad_f : E → E} {grad_fi : Fin n → E → E} {x : E}
    (hunif : (1 / (n : ℝ)) • (∑ i : Fin n, grad_fi i x) = grad_f x)
    (hx : grad_f x ≠ 0) :
    (∑ i : Fin n, grad_fi i x) ≠ grad_f x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum : (∑ i : Fin n, grad_fi i x) = (n : ℝ) • grad_f x := by
    calc ∑ i : Fin n, grad_fi i x
        = (n : ℝ) • ((1 / (n : ℝ)) • ∑ i : Fin n, grad_fi i x) := by
            rw [smul_smul, mul_one_div_cancel hn_pos.ne', one_smul]
      _ = (n : ℝ) • grad_f x := by rw [hunif]
  intro h
  have h1 : ((n : ℝ) - 1) • grad_f x = 0 := by
    rw [sub_smul, one_smul, ← hsum, h, sub_self]
  rcases smul_eq_zero.mp h1 with hn1 | hx0
  · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · exact hx hx0

/-- Concrete non-vacuous witness (`n = 2`, `f(x) = x² / 2` on `ℝ`, `1`-smooth with `f⋆ = 0`)
showing that homogeneous local gradients $\nabla f_i = \nabla f$ violate the literal un-averaged
Eq. (1) sum $\sum_{i=1}^2 \nabla f_i(x) = \nabla f(x)$ at $x = 1$. -/
theorem not_literal_eq1_sum_witness :
    let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x ^ 2
    let grad_f : ℝ → ℝ := id
    IsSmoothObjective f grad_f 1 0 ∧
      ∃ x : ℝ, (∑ _i : Fin 2, grad_f x) ≠ grad_f x := by
  refine ⟨⟨fun x => ?_, zero_lt_one, fun x y => by simp [one_mul], fun x => by positivity⟩,
    1, not_literal_eq1_sum_homogeneous (n := 2) (by decide) one_ne_zero⟩
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).hasFDerivAt
  convert hd using 1
  ext; simp [id]

theorem IsBoundedHeterogeneity.mono {n : ℕ}
    {grad_f : E → E} {grad_fi : Fin n → E → E} {ζ ζ' : ℝ}
    (h : IsBoundedHeterogeneity grad_f grad_fi ζ) (hζ : ζ ≤ ζ') :
    IsBoundedHeterogeneity grad_f grad_fi ζ' := by
  refine ⟨h.zeta_nonneg.trans hζ, h.sum_grad_fi, fun i x => (h.norm_grad_fi_sub_sq_le i x).trans ?_⟩
  exact pow_le_pow_left₀ h.zeta_nonneg hζ 2

/-- **Smoothness inequality**: if $f \colon E \to \mathbb{R}$ is everywhere differentiable with
$L$-Lipschitz gradient `grad_f`, then for all $x, y \in E$,
$$f(x) \leq f(y) + \langle x - y, \nabla f(y) \rangle + \frac{L}{2}\|x - y\|^2.$$ -/
theorem smooth_quadratic_upper_bound [CompleteSpace E] {f : E → ℝ} {grad_f : E → E} {L : ℝ}
    (hgrad : ∀ x, HasGradientAt f (grad_f x) x)
    (hlip : ∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖) (x y : E) :
    f x ≤ f y + ⟪x - y, grad_f y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 := by
  let γ : ℝ → E := fun t => y + t • (x - y)
  let g : ℝ → ℝ := fun t => f (γ t) - f y - t * ⟪x - y, grad_f y⟫_ℝ
  let g' : ℝ → ℝ := fun t => ⟪x - y, grad_f (γ t) - grad_f y⟫_ℝ
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t => by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    simpa only [one_smul] using (hid.smul_const (x - y)).const_add y
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hfγ : HasDerivAt (fun s : ℝ => f (γ s)) ⟪grad_f (γ t), x - y⟫_ℝ t :=
      (hgrad (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hlin : HasDerivAt (fun s : ℝ => s * ⟪x - y, grad_f y⟫_ℝ) ⟪x - y, grad_f y⟫_ℝ t :=
      hasDerivAt_mul_const ⟪x - y, grad_f y⟫_ℝ
    convert (hfγ.sub_const (f y)).sub hlin using 1
    rw [real_inner_comm (x - y) (grad_f (γ t)), ← inner_sub_right]
  have hcont_grad : Continuous grad_f := continuous_of_norm_sub_le hlip
  have hcont_γ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hcont_g' : Continuous g' :=
    continuous_const.inner ((hcont_grad.comp hcont_γ).sub continuous_const)
  have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t)
      (hcont_g'.intervalIntegrable 0 1)
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = f x - f y - ⟪x - y, grad_f y⟫_ℝ := by simp [g, γ]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ (L * ‖x - y‖ ^ 2) * t := fun t ht => by
    have h1 : g' t ≤ ‖x - y‖ * ‖grad_f (γ t) - grad_f y‖ := real_inner_le_norm _ _
    have h2 : ‖grad_f (γ t) - grad_f y‖ ≤ L * (t * ‖x - y‖) := by
      have hlip_t := hlip (γ t) y
      have hγ_sub : γ t - y = t • (x - y) := add_sub_cancel_left y (t • (x - y))
      rwa [hγ_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hlip_t
    calc
      g' t ≤ ‖x - y‖ * (L * (t * ‖x - y‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (L * ‖x - y‖ ^ 2) * t := by ring
  have hpoly_cont : Continuous (fun t : ℝ => (L * ‖x - y‖ ^ 2) * t) :=
    continuous_const.mul continuous_id
  have hint_le : (∫ t in (0 : ℝ)..1, g' t) ≤ ∫ t in (0 : ℝ)..1, (L * ‖x - y‖ ^ 2) * t :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_g'.intervalIntegrable 0 1)
      (hpoly_cont.intervalIntegrable 0 1) hbound
  have hpoly_int : (∫ t in (0 : ℝ)..1, (L * ‖x - y‖ ^ 2) * t) = (L / 2) * ‖x - y‖ ^ 2 := by
    let P : ℝ → ℝ := fun t => (L / 2) * ‖x - y‖ ^ 2 * t ^ 2
    have hP : ∀ t : ℝ, HasDerivAt P ((L * ‖x - y‖ ^ 2) * t) t := fun t => by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul ((L / 2) * ‖x - y‖ ^ 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t)
      (hpoly_cont.intervalIntegrable 0 1)]
    simp [P]
  linarith [hftc, hg0, hg1, hint_le, hpoly_int]

/-- Method wrapper for the $L$-smoothness quadratic upper bound under `IsSmoothObjective`. -/
theorem IsSmoothObjective.le_add_inner_add_half_mul_norm_sq [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) (x y : E) :
    f x ≤ f y + ⟪x - y, grad_f y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 :=
  smooth_quadratic_upper_bound h.hasGradientAt h.norm_grad_sub_le x y

/-- Standard gradient norm bound $\frac{1}{2L}\|\nabla f(x)\|^2 \leq f(x) - f^\star$ for an
$L$-smooth function bounded below by $f^\star$. -/
theorem IsSmoothObjective.norm_grad_sq_le_two_mul_L_mul_sub [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L f_star : ℝ}
    (h : IsSmoothObjective f grad_f L f_star) (x : E) :
    ‖grad_f x‖ ^ 2 ≤ 2 * L * (f x - f_star) := by
  have hL : 0 < L := h.L_pos
  have hstep := h.le_add_inner_add_half_mul_norm_sq (x - L⁻¹ • grad_f x) x
  have hsub : x - L⁻¹ • grad_f x - x = -(L⁻¹ • grad_f x) :=
    sub_right_comm x (L⁻¹ • grad_f x) x |>.trans (by simp)
  rw [hsub, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL)] at hstep
  have hlow : f_star ≤ f (x - L⁻¹ • grad_f x) := h.f_star_le _
  have hLne : L ≠ 0 := hL.ne'
  have hsimp :
      -(L⁻¹ * ‖grad_f x‖ ^ 2) + L / 2 * (L⁻¹ * ‖grad_f x‖) ^ 2 =
        -(1 / (2 * L)) * ‖grad_f x‖ ^ 2 := by
    field_simp; ring
  have h1 : (1 / (2 * L)) * ‖grad_f x‖ ^ 2 ≤ f x - f_star := by linarith [hstep, hlow, hsimp]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L)
  have h3 : 2 * L * (1 / (2 * L) * ‖grad_f x‖ ^ 2) = ‖grad_f x‖ ^ 2 := by field_simp
  linarith

/-- **Young's inequality**: for any vectors $x, y \in E$,
$$\langle x, y \rangle \leq \frac{1}{2}\|x\|^2 + \frac{1}{2}\|y\|^2.$$ -/
theorem inner_le_half_norm_sq_add_half_norm_sq (x y : E) :
    ⟪x, y⟫_ℝ ≤ (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 := by
  have h0 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at h0
  linarith

/-- Negated form of Young's inequality:
$$-\langle x, y \rangle \leq \frac{1}{2}\|x\|^2 + \frac{1}{2}\|y\|^2.$$ -/
theorem neg_inner_le_half_norm_sq_add_half_norm_sq (x y : E) :
    -⟪x, y⟫_ℝ ≤ (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 := by
  simpa only [inner_neg_left, norm_neg] using inner_le_half_norm_sq_add_half_norm_sq (-x) y

/-- Polarization identity for the negated inner product:
$$-\langle x, y \rangle = -\frac{1}{2}\|x\|^2 - \frac{1}{2}\|y\|^2 + \frac{1}{2}\|y - x\|^2.$$ -/
theorem neg_inner_eq_half_norm_sub_sq_sub (x y : E) :
    -⟪x, y⟫_ℝ = -(1 / 2) * ‖x‖ ^ 2 - (1 / 2) * ‖y‖ ^ 2 + (1 / 2) * ‖y - x‖ ^ 2 := by
  have h := norm_sub_sq_real y x
  rw [real_inner_comm x y] at h
  linarith

/-- Parallelogram bound $\|x + y\|^2 \leq 2\|x\|^2 + 2\|y\|^2$. -/
theorem norm_add_sq_le_two_mul_norm_sq_add (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith [norm_add_sq_real x y, inner_le_half_norm_sq_add_half_norm_sq x y]

/-- Difference squared-norm bound $\|x - y\|^2 \leq 2\|x\|^2 + 2\|y\|^2$. -/
theorem norm_sub_sq_le_two_mul_norm_sq_add (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul_norm_sq_add x (-y)

/-! ### Section 2: Clipping Operator and Nonexpansive Metric Projection -/

/-- The clipping scaling factor $\alpha(x) = \min\{1, c / \|x\|\}$ for $x \neq 0$ and $1$ for
$x = 0$. -/
@[nolint defsWithUnderscore]
def clipScale (c : ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 1 else min 1 (c / ‖x‖)

/-- The clipping operator $\mathrm{clip}_c(x) = \min\{1, c / \|x\|\} x$ for $x \neq 0$ and $0$
for $x = 0$. -/
@[nolint defsWithUnderscore]
def clip (c : ℝ) (x : E) : E :=
  if ‖x‖ = 0 then 0 else min 1 (c / ‖x‖) • x

omit [InnerProductSpace ℝ E] in
theorem clipScale_def (c : ℝ) (x : E) :
    clipScale c x = if ‖x‖ = 0 then 1 else min 1 (c / ‖x‖) := by rfl

theorem clip_def (c : ℝ) (x : E) :
    clip c x = if ‖x‖ = 0 then 0 else min 1 (c / ‖x‖) • x := by rfl

omit [InnerProductSpace ℝ E] in
theorem clipScale_eq_ite (c : ℝ) (x : E) [Decidable (x = 0)] :
    clipScale c x = if x = 0 then 1 else min 1 (c / ‖x‖) := by
  simp only [clipScale, norm_eq_zero]

theorem clip_eq_ite (c : ℝ) (x : E) [Decidable (x = 0)] :
    clip c x = if x = 0 then 0 else min 1 (c / ‖x‖) • x := by
  simp only [clip, norm_eq_zero]

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem clipScale_zero (c : ℝ) : clipScale c (0 : E) = 1 := by simp [clipScale]

@[simp, grind =]
theorem clip_zero (c : ℝ) : clip c (0 : E) = 0 := by simp [clip]

theorem clip_eq_min_smul (c : ℝ) (x : E) :
    clip c x = min 1 (c / ‖x‖) • x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [clip, norm_ne_zero_iff.mpr hx]

theorem clip_eq_clipScale_smul (c : ℝ) (x : E) :
    clip c x = clipScale c x • x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [clip, clipScale, norm_ne_zero_iff.mpr hx]

omit [InnerProductSpace ℝ E] in
theorem clipScale_pos {c : ℝ} (hc : 0 < c) (x : E) :
    0 < clipScale c x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [clipScale, hnorm, ↓reduceIte, lt_min_iff, zero_lt_one, true_and]
    exact div_pos hc (norm_pos_iff.mpr hx)

omit [InnerProductSpace ℝ E] in
theorem clipScale_nonneg {c : ℝ} (hc : 0 ≤ c) (x : E) :
    0 ≤ clipScale c x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [clipScale, hnorm, ↓reduceIte, le_min_iff, zero_le_one, true_and]
    exact div_nonneg hc (norm_nonneg x)

omit [InnerProductSpace ℝ E] in
theorem clipScale_le_one (c : ℝ) (x : E) :
    clipScale c x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [clipScale, norm_ne_zero_iff.mpr hx]

omit [InnerProductSpace ℝ E] in
theorem clipScale_of_norm_le {c : ℝ} {x : E} (hx : ‖x‖ ≤ c) :
    clipScale c x = 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
    simp [clipScale, hpos.ne', min_eq_left ((one_le_div hpos).mpr hx)]

omit [InnerProductSpace ℝ E] in
theorem clipScale_of_le_norm {c : ℝ} (hc : 0 < c) {x : E} (hx : c ≤ ‖x‖) :
    clipScale c x = c / ‖x‖ := by
  have hpos : 0 < ‖x‖ := hc.trans_le hx
  simp [clipScale, hpos.ne', min_eq_right ((div_le_one hpos).mpr hx)]

omit [InnerProductSpace ℝ E] in
theorem clipScale_of_le_norm_of_ne_zero {c : ℝ} {x : E} (hx0 : x ≠ 0) (hx : c ≤ ‖x‖) :
    clipScale c x = c / ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  simp [clipScale, hpos.ne', min_eq_right ((div_le_one hpos).mpr hx)]

theorem clip_of_norm_le {c : ℝ} {x : E} (hx : ‖x‖ ≤ c) :
    clip c x = x := by
  rw [clip_eq_clipScale_smul, clipScale_of_norm_le hx, one_smul]

theorem clip_of_le_norm {c : ℝ} {x : E} (hx : c ≤ ‖x‖) :
    clip c x = (c / ‖x‖) • x := by
  by_cases h0 : x = 0
  · subst h0; simp
  · rw [clip_eq_clipScale_smul, clipScale_of_le_norm_of_ne_zero h0 hx]

omit [InnerProductSpace ℝ E] in
theorem clipScale_mul_norm_eq_min {c : ℝ} (hc : 0 ≤ c) (x : E) :
    clipScale c x * ‖x‖ = min ‖x‖ c := by
  by_cases hx : x = 0
  · subst hx; simp [min_eq_left hc]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [clipScale, hpos.ne', ↓reduceIte]
    rw [min_mul_of_nonneg _ _ hpos.le, one_mul, div_mul_cancel₀ c hpos.ne']

theorem norm_clip_eq_min {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ‖clip c x‖ = min ‖x‖ c := by
  rw [clip_eq_clipScale_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (clipScale_nonneg hc x), clipScale_mul_norm_eq_min hc]

theorem norm_clip_le {c : ℝ} (hc : 0 ≤ c) (x : E) : ‖clip c x‖ ≤ c := by
  rw [norm_clip_eq_min hc]; exact min_le_right ‖x‖ c

theorem norm_clip_le_norm {c : ℝ} (hc : 0 ≤ c) (x : E) : ‖clip c x‖ ≤ ‖x‖ := by
  rw [norm_clip_eq_min hc]; exact min_le_left ‖x‖ c

theorem norm_clip_of_le_norm {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : c ≤ ‖x‖) : ‖clip c x‖ = c := by
  rw [norm_clip_eq_min hc, min_eq_right hx]

theorem norm_clip_of_norm_le {c : ℝ} {x : E} (hx : ‖x‖ ≤ c) : ‖clip c x‖ = ‖x‖ := by
  rw [clip_of_norm_le hx]

theorem sub_clip_eq_one_sub_clipScale_smul (c : ℝ) (x : E) :
    x - clip c x = (1 - clipScale c x) • x := by
  rw [clip_eq_clipScale_smul, sub_smul, one_smul]

theorem clip_sub_self_of_le_norm {c : ℝ} {x : E} (hx : c ≤ ‖x‖) :
    clip c x - x = (c / ‖x‖ - 1) • x := by
  rw [clip_of_le_norm hx, sub_smul, one_smul]

theorem norm_clip_sub_self_of_le_norm {c : ℝ} (hc : 0 ≤ c) {x : E} (hx : c ≤ ‖x‖) :
    ‖clip c x - x‖ = ‖x‖ - c := by
  by_cases h0 : x = 0
  · subst h0
    have hc0 : c = 0 := le_antisymm (by simpa using hx) hc
    subst hc0; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have hdiv : c / ‖x‖ ≤ 1 := (div_le_one hpos).mpr hx
    rw [clip_sub_self_of_le_norm hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hdiv)]
    calc
      -(c / ‖x‖ - 1) * ‖x‖ = ‖x‖ - (c / ‖x‖) * ‖x‖ := by ring
      _ = ‖x‖ - c := by rw [div_mul_cancel₀ c hpos.ne']

/-- Variational inequality characterizing $\mathrm{clip}_c(x)$ as the metric projection of $x$ onto
the closed ball $\{y \in E : \|y\| \leq c\}$:
$$\langle x - \mathrm{clip}_c(x), y - \mathrm{clip}_c(x) \rangle \leq 0
\quad \forall \|y\| \leq c.$$ -/
theorem inner_sub_clip_le_zero {c : ℝ} (hc : 0 ≤ c) (x : E) {y : E} (hy : ‖y‖ ≤ c) :
    ⟪x - clip c x, y - clip c x⟫_ℝ ≤ 0 := by
  by_cases hxc : ‖x‖ ≤ c
  · rw [clip_of_norm_le hxc, sub_self, inner_zero_left]
  · push Not at hxc
    have hxpos : 0 < ‖x‖ := hc.trans_lt hxc
    have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
    rw [sub_clip_eq_one_sub_clipScale_smul, clip_of_le_norm hxc.le,
      clipScale_of_le_norm_of_ne_zero hx0 hxc.le, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have h1 : 0 ≤ 1 - c / ‖x‖ := sub_nonneg.mpr ((div_le_one hxpos).mpr hxc.le)
    have h2 : ⟪x, y - (c / ‖x‖) • x⟫_ℝ ≤ 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * c :=
        (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy hxpos.le)
      have hmul : (c / ‖x‖) * ‖x‖ ^ 2 = ‖x‖ * c := by
        calc
          (c / ‖x‖) * ‖x‖ ^ 2 = (c / ‖x‖) * ‖x‖ * ‖x‖ := by ring
          _ = c * ‖x‖ := by rw [div_mul_cancel₀ c hxpos.ne']
          _ = ‖x‖ * c := mul_comm c ‖x‖
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-- $\mathrm{clip}_c(x)$ minimizes the distance to $x$ among all vectors in the closed ball of
radius $c$. -/
theorem norm_sub_clip_le_of_norm_le {c : ℝ} (hc : 0 ≤ c) (x : E) {y : E} (hy : ‖y‖ ≤ c) :
    ‖x - clip c x‖ ≤ ‖x - y‖ := by
  have hvar := inner_sub_clip_le_zero hc x hy
  have hdecomp : (x - clip c x) - (y - clip c x) = x - y := by abel
  have hnn : 0 ≤ ‖y - clip c x‖ ^ 2 := sq_nonneg _
  have hsq : ‖x - clip c x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    calc
      ‖x - clip c x‖ ^ 2
          ≤ ‖x - clip c x‖ ^ 2 - 2 * ⟪x - clip c x, y - clip c x⟫_ℝ +
              ‖y - clip c x‖ ^ 2 := by linarith
      _ = ‖(x - clip c x) - (y - clip c x)‖ ^ 2 :=
          (norm_sub_sq_real (x - clip c x) (y - clip c x)).symm
      _ = ‖x - y‖ ^ 2 := by rw [hdecomp]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- **Nonexpansiveness of the clipping operator**: for $c \geq 0$, $\mathrm{clip}_c$ is
$1$-Lipschitz on $E$:
$$\|\mathrm{clip}_c(x) - \mathrm{clip}_c(y)\| \leq \|x - y\|.$$ -/
theorem norm_clip_sub_clip_le {c : ℝ} (hc : 0 ≤ c) (x y : E) :
    ‖clip c x - clip c y‖ ≤ ‖x - y‖ := by
  let u := clip c x
  let v := clip c y
  have hu : ‖u‖ ≤ c := norm_clip_le hc x
  have hv : ‖v‖ ≤ c := norm_clip_le hc y
  have h1 : ⟪x - u, v - u⟫_ℝ ≤ 0 := inner_sub_clip_le_zero hc x hv
  have h2 : ⟪y - v, u - v⟫_ℝ ≤ 0 := inner_sub_clip_le_zero hc y hu
  have h2' : ⟪v - y, v - u⟫_ℝ ≤ 0 := by
    have hneg : v - y = -(y - v) := by abel
    have hneg2 : v - u = -(u - v) := by abel
    rw [hneg, hneg2, inner_neg_left, inner_neg_right, neg_neg]
    exact h2
  have hsum : ⟪(x - u) + (v - y), v - u⟫_ℝ ≤ 0 := by rw [inner_add_left]; linarith
  have hrew : (x - u) + (v - y) = (x - y) + (v - u) := by abel
  rw [hrew, inner_add_left, real_inner_self_eq_norm_sq] at hsum
  have h3 : ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := by
    have hnorm : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
    have hinner : ⟪x - y, v - u⟫_ℝ = -⟪x - y, u - v⟫_ℝ := by
      have hneg : v - u = -(u - v) := by abel
      rw [hneg, inner_neg_right]
    rw [hnorm, hinner] at hsum
    linarith
  have h4 : ‖u - v‖ ^ 2 ≤ ‖x - y‖ * ‖u - v‖ := h3.trans (real_inner_le_norm (x - y) (u - v))
  by_cases huv : ‖u - v‖ = 0
  · rw [huv]; exact norm_nonneg (x - y)
  · have huv_pos : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm huv)
    nlinarith

theorem lipschitzWith_clip {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith 1 (clip c : E → E) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_clip_sub_clip_le hc x y

theorem continuous_clip {c : ℝ} (hc : 0 ≤ c) :
    Continuous (clip c : E → E) :=
  (lipschitzWith_clip hc).continuous

/-! ### Section 3: Asynchronous Worker Pool Dynamics and Virtual Iterate Sequences -/

/-- Active-worker set update in homogeneous Clipped ASGD: when worker `i_done` finishes and an
inactive worker `j_next` is scheduled, the active set updates via
$\mathcal{C}_{t+1} = (\mathcal{C}_t \setminus \{i_t\}) \cup \{j_t\}$. -/
@[nolint defsWithUnderscore]
def updateActiveWorkers {n : ℕ} (C : Finset (Fin n)) (i_done j_next : Fin n) :
    Finset (Fin n) :=
  insert j_next (C.erase i_done)

theorem updateActiveWorkers_def {n : ℕ} (C : Finset (Fin n)) (i_done j_next : Fin n) :
    updateActiveWorkers C i_done j_next = insert j_next (C.erase i_done) := by rfl

theorem updateActiveWorkers_eq_union {n : ℕ} (C : Finset (Fin n)) (i_done j_next : Fin n) :
    updateActiveWorkers C i_done j_next = C.erase i_done ∪ {j_next} := by
  rw [updateActiveWorkers, Finset.union_comm, Finset.singleton_union]

/-- The active-worker set transition preserves the concurrency cardinality `#C = τ_C` whenever
`i_done ∈ C` and `j_next ∉ C.erase i_done`. -/
theorem card_updateActiveWorkers {n : ℕ} {C : Finset (Fin n)} {i_done j_next : Fin n}
    (hi : i_done ∈ C) (hj : j_next ∉ C.erase i_done) :
    #(updateActiveWorkers C i_done j_next) = #C := by
  rw [updateActiveWorkers, Finset.card_insert_of_notMem hj, Finset.card_erase_add_one hi]

/-- Selecting an inactive worker `j_next ∉ C` after `i_done ∈ C` finishes preserves `#C`. -/
theorem card_updateActiveWorkers_of_notMem {n : ℕ} {C : Finset (Fin n)} {i_done j_next : Fin n}
    (hi : i_done ∈ C) (hj : j_next ∉ C) :
    #(updateActiveWorkers C i_done j_next) = #C :=
  card_updateActiveWorkers hi fun hmem => hj (Finset.mem_of_mem_erase hmem)

/-- The virtual iterate sequence defined by
$$\tilde{x}_0 = x_0, \quad \tilde{x}_1 = x_0 - \eta \sum_{i \in \mathcal{C}_0} g_0^i(x_0),
\quad \tilde{x}_{t+1} = \tilde{x}_t - \eta g_t^{i_t}(x_t) \quad (t \geq 1).$$ -/
@[nolint defsWithUnderscore]
def virtualSeqEq557 {n : ℕ} (x₀ : E) (η : ℝ) (C₀ : Finset (Fin n))
    (g₀ : Fin n → E) (g : ℕ → E) : ℕ → E
  | 0 => x₀
  | 1 => x₀ - η • ∑ i ∈ C₀, g₀ i
  | t + 2 => virtualSeqEq557 x₀ η C₀ g₀ g (t + 1) - η • g (t + 1)

@[simp, grind =]
theorem virtualSeqEq557_zero {n : ℕ} (x₀ : E) (η : ℝ) (C₀ : Finset (Fin n))
    (g₀ : Fin n → E) (g : ℕ → E) :
    virtualSeqEq557 x₀ η C₀ g₀ g 0 = x₀ := by rfl

@[simp, grind =]
theorem virtualSeqEq557_one {n : ℕ} (x₀ : E) (η : ℝ) (C₀ : Finset (Fin n))
    (g₀ : Fin n → E) (g : ℕ → E) :
    virtualSeqEq557 x₀ η C₀ g₀ g 1 = x₀ - η • ∑ i ∈ C₀, g₀ i := by rfl

theorem virtualSeqEq557_add_one {n : ℕ} (x₀ : E) (η : ℝ) (C₀ : Finset (Fin n))
    (g₀ : Fin n → E) (g : ℕ → E) {t : ℕ} (ht : 1 ≤ t) :
    virtualSeqEq557 x₀ η C₀ g₀ g (t + 1) = virtualSeqEq557 x₀ η C₀ g₀ g t - η • g t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

theorem virtualSeqEq557_eq_sub_sum {n : ℕ} (x₀ : E) (η : ℝ) (C₀ : Finset (Fin n))
    (g₀ : Fin n → E) (g : ℕ → E) {t : ℕ} (ht : 1 ≤ t) :
    virtualSeqEq557 x₀ η C₀ g₀ g t =
      x₀ - η • ((∑ i ∈ C₀, g₀ i) + ∑ s ∈ Finset.Ico 1 t, g s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := Nat.le_add_right 1 k
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega,
      virtualSeqEq557_add_one x₀ η C₀ g₀ g hk1, ih hk1,
      Finset.sum_Ico_succ_top hk1, smul_add, smul_add, smul_add, sub_sub, add_assoc]

/-- Helper lemma: the norm of a sum of at most $\tau_C$ vectors each of norm at most $c$, scaled
by $\eta \geq 0$, is at most $\eta c \tau_C$. -/
private theorem norm_smul_sum_le_of_card_le {TaskId : Type*} {S : Finset TaskId}
    {taskGrad : TaskId → E} {η c : ℝ} {τ_C : ℕ}
    (hη : 0 ≤ η) (hc : 0 ≤ c) (hcard : #S ≤ τ_C) (hnorm : ∀ k ∈ S, ‖taskGrad k‖ ≤ c) :
    ‖η • ∑ k ∈ S, taskGrad k‖ ≤ η * c * (τ_C : ℝ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
  have hsum : ‖∑ k ∈ S, taskGrad k‖ ≤ (#S : ℝ) * c := by
    calc
      ‖∑ k ∈ S, taskGrad k‖ ≤ ∑ k ∈ S, ‖taskGrad k‖ := norm_sum_le S taskGrad
      _ ≤ ∑ _k ∈ S, c := Finset.sum_le_sum hnorm
      _ = (#S : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_r : (#S : ℝ) ≤ (τ_C : ℝ) := Nat.cast_le.mpr hcard
  calc
    η * ‖∑ k ∈ S, taskGrad k‖ ≤ η * ((#S : ℝ) * c) := mul_le_mul_of_nonneg_left hsum hη
    _ ≤ η * ((τ_C : ℝ) * c) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_r hc) hη
    _ = η * c * (τ_C : ℝ) := by ring

/-- **Virtual iterate bound (initial-pool formulation)**: when $x_t$ differs from
$\tilde{x}_t$ by the $\eta$-scaled sum of at most $\tau_C$ in-flight clipped gradients of norm at
most $c$, we have $\|\tilde{x}_t - x_t\| \leq \eta c \tau_C$. -/
theorem norm_virtualSeqEq557_sub_le {n : ℕ} {x₀ : E} {η c : ℝ} {τ_C : ℕ}
    {C₀ : Finset (Fin n)} {g₀ : Fin n → E} {g x : ℕ → E}
    {TaskId : Type*} {inFlight : ℕ → Finset TaskId}
    {taskGrad : TaskId → E} {t : ℕ}
    (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hdiff : x t - virtualSeqEq557 x₀ η C₀ g₀ g t = η • ∑ k ∈ inFlight t, taskGrad k)
    (hcard : #(inFlight t) ≤ τ_C)
    (hnorm : ∀ k ∈ inFlight t, ‖taskGrad k‖ ≤ c) :
    ‖virtualSeqEq557 x₀ η C₀ g₀ g t - x t‖ ≤ η * c * (τ_C : ℝ) := by
  rw [norm_sub_rev, hdiff]
  exact norm_smul_sum_le_of_card_le hη hc hcard hnorm

/-- The one-step perturbed-iterate virtual sequence $\tilde{x}_0 = x_0$,
$\tilde{x}_{t+1} = \tilde{x}_t - \eta g_t$ used in the step-by-step descent recurrences. -/
@[nolint defsWithUnderscore]
def virtualSeq (x₀ : E) (η : ℝ) (g : ℕ → E) : ℕ → E
  | 0 => x₀
  | t + 1 => virtualSeq x₀ η g t - η • g t

@[simp, grind =]
theorem virtualSeq_zero (x₀ : E) (η : ℝ) (g : ℕ → E) :
    virtualSeq x₀ η g 0 = x₀ := by rfl

@[simp, grind =]
theorem virtualSeq_succ (x₀ : E) (η : ℝ) (g : ℕ → E) (t : ℕ) :
    virtualSeq x₀ η g (t + 1) = virtualSeq x₀ η g t - η • g t := by rfl

theorem virtualSeq_eq_sub_sum (x₀ : E) (η : ℝ) (g : ℕ → E) (t : ℕ) :
    virtualSeq x₀ η g t = x₀ - η • ∑ s ∈ Finset.range t, g s := by
  induction t with
  | zero => simp
  | succ t ih => rw [virtualSeq_succ, ih, Finset.sum_range_succ, smul_add, sub_sub]

/-- **Virtual iterate bound (one-step virtual sequence formulation)**: when $x_t$ differs from
$\tilde{x}_t$ by the $\eta$-scaled sum of at most $\tau_C$ in-flight clipped gradients of norm at
most $c$, we have $\|\tilde{x}_t - x_t\| \leq \eta c \tau_C$. -/
theorem norm_virtualSeq_sub_le {x : ℕ → E} {x₀ : E} {η c : ℝ} {τ_C : ℕ}
    {g : ℕ → E} {TaskId : Type*}
    {inFlight : ℕ → Finset TaskId} {taskGrad : TaskId → E} {t : ℕ}
    (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hdiff : x t - virtualSeq x₀ η g t = η • ∑ k ∈ inFlight t, taskGrad k)
    (hcard : #(inFlight t) ≤ τ_C)
    (hnorm : ∀ k ∈ inFlight t, ‖taskGrad k‖ ≤ c) :
    ‖virtualSeq x₀ η g t - x t‖ ≤ η * c * (τ_C : ℝ) := by
  rw [norm_sub_rev, hdiff]
  exact norm_smul_sum_le_of_card_le hη hc hcard hnorm

variable (E) in
/-- A concrete asynchronous buffer execution with concurrency bound `τ_C`:
at each step `t`, task `t` is launched with clipped gradient `g t` (with `‖g t‖ ≤ c`), a subset
`completed t ⊆ insert t (inFlight t)` of finished tasks is applied to update `x (t + 1)`, and the
remaining in-flight pool `inFlight (t + 1) = (insert t (inFlight t)) \ completed t` has size at
most `τ_C`. -/
structure AsyncBufferRun (τ_C : ℕ) where
  /-- Initial model parameter $x_0$. -/
  x₀ : E
  /-- Step size $\eta$. -/
  η : ℝ
  /-- Clipping radius $c$. -/
  c : ℝ
  /-- Step size nonnegativity $\eta \geq 0$. -/
  η_nonneg : 0 ≤ η
  /-- Clipping radius nonnegativity $c \geq 0$. -/
  c_nonneg : 0 ≤ c
  /-- Actual server iterate sequence $\{x_t\}_{t \in \mathbb{N}}$. -/
  x : ℕ → E
  /-- Clipped gradient $g_t$ launched at step $t$ (evaluated at $x_t$). -/
  g : ℕ → E
  /-- Set of task indices still in flight at the start of step $t$. -/
  inFlight : ℕ → Finset ℕ
  /-- Set of in-flight task indices that complete and are applied at step $t$. -/
  completed : ℕ → Finset ℕ
  /-- Initialization $x_0$. -/
  x_zero : x 0 = x₀
  /-- Initially no prior step tasks are in flight. -/
  inFlight_zero : inFlight 0 = ∅
  /-- Every clipped gradient satisfies $\|g_t\| \leq c$. -/
  norm_g_le : ∀ t, ‖g t‖ ≤ c
  /-- Completed tasks at step $t$ come from the active pool `insert t (inFlight t)`. -/
  completed_subset : ∀ t, completed t ⊆ insert t (inFlight t)
  /-- In-flight tasks at step $t + 1$ are the active tasks at step $t$ that did not complete. -/
  inFlight_succ : ∀ t, inFlight (t + 1) = insert t (inFlight t) \ completed t
  /-- Server parameter update applying the completed clipped gradients at step $t$. -/
  x_succ : ∀ t, x (t + 1) = x t - η • ∑ s ∈ completed t, g s
  /-- Concurrency bound: at most $\tau_C$ tasks are in flight at any step $t$. -/
  card_inFlight_le : ∀ t, #(inFlight t) ≤ τ_C

attribute [nolint defsWithUnderscore]
  AsyncBufferRun.x₀ AsyncBufferRun.η AsyncBufferRun.c AsyncBufferRun.x
  AsyncBufferRun.g AsyncBufferRun.inFlight AsyncBufferRun.completed

namespace AsyncBufferRun

variable {τ_C : ℕ} (run : AsyncBufferRun E τ_C)

/-- Every task index in `run.inFlight t` was launched strictly before step `t`. -/
theorem lt_of_mem_inFlight (t : ℕ) : ∀ (s : ℕ), s ∈ run.inFlight t → s < t := by
  induction t with
  | zero =>
    intro s hs; simp [run.inFlight_zero] at hs
  | succ t ih =>
    intro s hs
    rw [run.inFlight_succ t] at hs
    have hmem : s ∈ insert t (run.inFlight t) := (Finset.mem_sdiff.mp hs).1
    rcases Finset.mem_insert.mp hmem with rfl | hprev
    · exact Nat.lt_succ_self s
    · exact Nat.lt_succ_of_lt (ih s hprev)

theorem notMem_inFlight_self (t : ℕ) : t ∉ run.inFlight t :=
  fun h => (run.lt_of_mem_inFlight t t h).false

/-- Exact conservation invariant between the server iterate $x_t$, the virtual iterate
$\tilde{x}_t$, and the sum of currently in-flight clipped gradients. -/
theorem sub_virtualSeq_eq_smul_sum_inFlight (t : ℕ) :
    run.x t - virtualSeq run.x₀ run.η run.g t =
      run.η • ∑ s ∈ run.inFlight t, run.g s := by
  induction t with
  | zero => simp [run.x_zero, run.inFlight_zero]
  | succ t ih =>
    have hnot : t ∉ run.inFlight t := run.notMem_inFlight_self t
    have hpart :
        (∑ s ∈ run.inFlight (t + 1), run.g s) + ∑ s ∈ run.completed t, run.g s =
          run.g t + ∑ s ∈ run.inFlight t, run.g s := by
      rw [run.inFlight_succ t, Finset.sum_sdiff (run.completed_subset t),
        Finset.sum_insert hnot]
    have hpart_sub :
        (∑ s ∈ run.inFlight t, run.g s) + run.g t - ∑ s ∈ run.completed t, run.g s =
          ∑ s ∈ run.inFlight (t + 1), run.g s := by
      rw [add_comm (∑ s ∈ run.inFlight t, run.g s) (run.g t), ← hpart, add_sub_cancel_right]
    calc
      run.x (t + 1) - virtualSeq run.x₀ run.η run.g (t + 1)
          = (run.x t - virtualSeq run.x₀ run.η run.g t) +
              run.η • run.g t - run.η • ∑ s ∈ run.completed t, run.g s := by
        rw [run.x_succ t, virtualSeq_succ]; abel
      _ = run.η •
            ((∑ s ∈ run.inFlight t, run.g s) + run.g t -
              ∑ s ∈ run.completed t, run.g s) := by
        rw [ih, smul_sub, smul_add]
      _ = run.η • ∑ s ∈ run.inFlight (t + 1), run.g s := by rw [hpart_sub]

/-- For any `AsyncBufferRun`, the virtual sequence and actual sequence satisfy
$\|\tilde{x}_t - x_t\| \leq \eta c \tau_C$ for all $t \in \mathbb{N}$. -/
theorem norm_virtualSeq_sub_le (t : ℕ) :
    ‖virtualSeq run.x₀ run.η run.g t - run.x t‖ ≤ run.η * run.c * (τ_C : ℝ) :=
  Papers.arxiv_2606_13287.norm_virtualSeq_sub_le run.η_nonneg run.c_nonneg
    (run.sub_virtualSeq_eq_smul_sum_inFlight t) (run.card_inFlight_le t)
    (fun s _ => run.norm_g_le s)

/-- Construct an `AsyncBufferRun` from a step-by-step single-completion asynchronous queue where at
each step `t` task `t` is inserted into `inFlight t` and one completed task
`done t ∈ insert t (inFlight t)` finishes (`x (t + 1) = x t - η • g (done t)` and
`inFlight (t + 1) = (insert t (inFlight t)).erase (done t)`). -/
@[nolint defsWithUnderscore]
def ofSingleCompletion {τ_C : ℕ} (x₀ : E) (η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (x g : ℕ → E) (inFlight : ℕ → Finset ℕ) (done : ℕ → ℕ)
    (hx0 : x 0 = x₀) (hflt0 : inFlight 0 = ∅) (hnorm : ∀ t, ‖g t‖ ≤ c)
    (hdone : ∀ t, done t ∈ insert t (inFlight t))
    (hflt_succ : ∀ t, inFlight (t + 1) = (insert t (inFlight t)).erase (done t))
    (hx_succ : ∀ t, x (t + 1) = x t - η • g (done t)) :
    AsyncBufferRun E τ_C where
  x₀ := x₀
  η := η
  c := c
  η_nonneg := hη
  c_nonneg := hc
  x := x
  g := g
  inFlight := inFlight
  completed := fun t => {done t}
  x_zero := hx0
  inFlight_zero := hflt0
  norm_g_le := hnorm
  completed_subset := fun t => Finset.singleton_subset_iff.mpr (hdone t)
  inFlight_succ := fun t => by rw [hflt_succ t, Finset.sdiff_singleton_eq_erase]
  x_succ := fun t => by simp [hx_succ t]
  card_inFlight_le := fun t => by
    have h0 : #(inFlight t) = 0 := by
      induction t with
      | zero => simp [hflt0]
      | succ t ih =>
        rw [hflt_succ t, Finset.card_erase_of_mem (hdone t)]
        have hle : #(insert t (inFlight t)) ≤ #(inFlight t) + 1 := Finset.card_insert_le _ _
        omega
    omega

end AsyncBufferRun

variable (E) in
/-- Concrete asynchronous schedule for Clipped ASGD where at each step $t$ worker
`worker t : Fin n` launches a clipped gradient $g_t = \mathrm{clip}_c(G_t)$ and completed
in-flight tasks update $x_{t+1}$, while the remaining in-flight pool `inFlight t` has size at most
$\tau_C$. -/
structure AsyncSchedule (n τ_C : ℕ) extends AsyncBufferRun E τ_C where
  /-- Worker selected at step $t$. -/
  worker : ℕ → Fin n
  /-- Unclipped stochastic gradient $G_t$ evaluated at $x_t$ by `worker t`. -/
  rawGrad : ℕ → E
  /-- The step gradient is obtained by clipping $G_t$ at radius $c$. -/
  g_eq_clip : ∀ t, g t = clip c (rawGrad t)

attribute [nolint defsWithUnderscore] AsyncSchedule.worker AsyncSchedule.rawGrad

namespace AsyncSchedule

variable {n τ_C : ℕ} (sched : AsyncSchedule E n τ_C)

/-- For any `AsyncSchedule`, the virtual and actual iterate sequences satisfy
$\|\tilde{x}_t - x_t\| \leq \eta c \tau_C$ for all $t \in \mathbb{N}$. -/
theorem norm_virtualSeq_sub_le (t : ℕ) :
    ‖virtualSeq sched.x₀ sched.η sched.g t - sched.x t‖ ≤ sched.η * sched.c * (τ_C : ℝ) :=
  sched.toAsyncBufferRun.norm_virtualSeq_sub_le t

/-- Canonical constructor for an `AsyncSchedule` from a single-completion schedule of workers
`worker : ℕ → Fin n` and unclipped stochastic gradients `rawGrad : ℕ → E`. -/
@[nolint defsWithUnderscore]
def ofSingleCompletion {n τ_C : ℕ} (x₀ : E) (η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (worker : ℕ → Fin n) (rawGrad : ℕ → E) (x : ℕ → E)
    (inFlight : ℕ → Finset ℕ) (done : ℕ → ℕ)
    (hx0 : x 0 = x₀) (hflt0 : inFlight 0 = ∅)
    (hdone : ∀ t, done t ∈ insert t (inFlight t))
    (hflt_succ : ∀ t, inFlight (t + 1) = (insert t (inFlight t)).erase (done t))
    (hx_succ : ∀ t, x (t + 1) = x t - η • clip c (rawGrad (done t))) :
    AsyncSchedule E n τ_C where
  toAsyncBufferRun :=
    AsyncBufferRun.ofSingleCompletion x₀ η c hη hc x (fun t => clip c (rawGrad t))
      inFlight done hx0 hflt0 (fun t => norm_clip_le hc (rawGrad t)) hdone hflt_succ hx_succ
  worker := worker
  rawGrad := rawGrad
  g_eq_clip := fun _ => rfl

end AsyncSchedule

/-! ### Section 4: Deterministic Pathwise Descent Identities and Wall-Clock Rate -/

/-- Core inner-product estimate for perturbed-iterate clipped gradient descent:
for any $x_t, \tilde{x}_t, v \in E$ with $\|\nabla f(x_t) - \nabla f(\tilde{x}_t)\| \leq
L \|x_t - \tilde{x}_t\|$ and $\|\tilde{x}_t - x_t\| \leq \eta c \tau_C$, setting
$\alpha_t = \mathrm{clipScale}_c(\nabla f(x_t)) = \min\{1, c / \|\nabla f(x_t)\|\}$,
$$-\eta \langle \nabla f(\tilde{x}_t), v \rangle \leq -\frac{\eta \alpha_t}{2}\|\nabla f(x_t)\|^2
+ \frac{\eta}{2\alpha_t}\|v - \mathrm{clip}_c(\nabla f(x_t))\|^2
+ \frac{\eta^3 c^2 \tau_C^2 L^2}{2}.$$ -/
theorem neg_eta_inner_grad_tilde_le {grad_f : E → E} {x_t x_tilde_t v : E}
    {η c L : ℝ} {τ_C : ℕ}
    (hη : 0 ≤ η) (hc : 0 < c) (hL : 0 ≤ L)
    (hlip : ‖grad_f x_t - grad_f x_tilde_t‖ ≤ L * ‖x_t - x_tilde_t‖)
    (hvirt : ‖x_tilde_t - x_t‖ ≤ η * c * (τ_C : ℝ)) :
    -η * ⟪grad_f x_tilde_t, v⟫_ℝ ≤
      -(η * clipScale c (grad_f x_t) / 2) * ‖grad_f x_t‖ ^ 2 +
        (η / (2 * clipScale c (grad_f x_t))) * ‖v - clip c (grad_f x_t)‖ ^ 2 +
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 := by
  let α_t := clipScale c (grad_f x_t)
  have hα_pos : 0 < α_t := clipScale_pos hc (grad_f x_t)
  have hα_le : α_t ≤ 1 := clipScale_le_one c (grad_f x_t)
  have hα_ne : α_t ≠ 0 := hα_pos.ne'
  have hsplit :
      -η * ⟪grad_f x_tilde_t, v⟫_ℝ =
        -η * ⟪grad_f x_t, v⟫_ℝ + η * ⟪grad_f x_t - grad_f x_tilde_t, v⟫_ℝ := by
    rw [inner_sub_left]; ring
  have hyoung :
      η * ⟪grad_f x_t - grad_f x_tilde_t, v⟫_ℝ ≤
        (η / 2) * ‖grad_f x_t - grad_f x_tilde_t‖ ^ 2 + (η / 2) * ‖v‖ ^ 2 := by
    have h := inner_le_half_norm_sq_add_half_norm_sq (grad_f x_t - grad_f x_tilde_t) v
    linarith [mul_le_mul_of_nonneg_left h hη]
  have hdelay :
      (η / 2) * ‖grad_f x_t - grad_f x_tilde_t‖ ^ 2 ≤
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 := by
    have hnorm_le : ‖grad_f x_t - grad_f x_tilde_t‖ ≤ L * (η * c * (τ_C : ℝ)) := by
      rw [norm_sub_rev x_t x_tilde_t] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hvirt hL)
    have hsq_le : ‖grad_f x_t - grad_f x_tilde_t‖ ^ 2 ≤ (L * (η * c * (τ_C : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ η / 2)]
  have hclip_inner :
      -η * ⟪grad_f x_t, v⟫_ℝ =
        -(η * α_t / 2) * ‖grad_f x_t‖ ^ 2 - (η / (2 * α_t)) * ‖v‖ ^ 2 +
          (η / (2 * α_t)) * ‖v - clip c (grad_f x_t)‖ ^ 2 := by
    have hclip_eq : clip c (grad_f x_t) = α_t • grad_f x_t :=
      clip_eq_clipScale_smul c (grad_f x_t)
    have hnorm_clip : ‖clip c (grad_f x_t)‖ ^ 2 = α_t ^ 2 * ‖grad_f x_t‖ ^ 2 := by
      rw [hclip_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
    have hinner_clip : ⟪clip c (grad_f x_t), v⟫_ℝ = α_t * ⟪grad_f x_t, v⟫_ℝ := by
      rw [hclip_eq, inner_smul_left, RCLike.conj_to_real]
    have hpol := neg_inner_eq_half_norm_sub_sq_sub (clip c (grad_f x_t)) v
    rw [hinner_clip, hnorm_clip] at hpol
    have hmul := congrArg (fun z : ℝ => (η / α_t) * z) hpol
    have h1 : (η / α_t) * -(α_t * ⟪grad_f x_t, v⟫_ℝ) = -η * ⟪grad_f x_t, v⟫_ℝ := by field_simp
    have h2 :
        (η / α_t) *
            (-(1 / 2) * (α_t ^ 2 * ‖grad_f x_t‖ ^ 2) - 1 / 2 * ‖v‖ ^ 2 +
              1 / 2 * ‖v - clip c (grad_f x_t)‖ ^ 2) =
          -(η * α_t / 2) * ‖grad_f x_t‖ ^ 2 - (η / (2 * α_t)) * ‖v‖ ^ 2 +
            (η / (2 * α_t)) * ‖v - clip c (grad_f x_t)‖ ^ 2 := by field_simp
    linarith [hmul, h1, h2]
  have hv_drop : (η / 2) * ‖v‖ ^ 2 ≤ (η / (2 * α_t)) * ‖v‖ ^ 2 := by
    have hdiv : η / 2 ≤ η / (2 * α_t) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 2 * α_t)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg ‖v‖)
  linarith [hsplit, hyoung, hdelay, hclip_inner, hv_drop]

/-- Conditional expectation descent inequality: given any expected step value `Ef_next`,
conditional expectation vector `eg_t`, and conditional second moment `eg_norm_sq` satisfying
`Ef_next - f x_tilde_t ≤ -η * ⟪eg_t, grad_f x_tilde_t⟫_ℝ + (η ^ 2 * L / 2) * eg_norm_sq`,
we obtain the main one-step descent inequality in expectation. -/
theorem condExp_descent_step_of_smooth_bound {f : E → ℝ} {grad_f : E → E}
    {x_t x_tilde_t eg_t : E} {Ef_next eg_norm_sq η c L : ℝ} {τ_C : ℕ}
    (hη : 0 ≤ η) (hc : 0 < c) (hL : 0 ≤ L)
    (hsmooth :
      Ef_next - f x_tilde_t ≤ -η * ⟪eg_t, grad_f x_tilde_t⟫_ℝ + (η ^ 2 * L / 2) * eg_norm_sq)
    (hlip : ‖grad_f x_t - grad_f x_tilde_t‖ ≤ L * ‖x_t - x_tilde_t‖)
    (hvirt : ‖x_tilde_t - x_t‖ ≤ η * c * (τ_C : ℝ)) :
    Ef_next - f x_tilde_t ≤
      -(η * clipScale c (grad_f x_t) / 2) * ‖grad_f x_t‖ ^ 2 +
        (η / (2 * clipScale c (grad_f x_t))) * ‖eg_t - clip c (grad_f x_t)‖ ^ 2 +
        (η ^ 2 * L / 2) * (η * c ^ 2 * (τ_C : ℝ) ^ 2 * L + eg_norm_sq) := by
  have hinner := neg_eta_inner_grad_tilde_le (v := eg_t) hη hc hL hlip hvirt
  rw [real_inner_comm (grad_f x_tilde_t) eg_t] at hsmooth
  linarith

/-- Pathwise descent inequality with clipping scaling
$\alpha_t = \mathrm{clipScale}_c(\nabla f(x_t))$:
$$f(\tilde{x}_t - \eta g_t) - f(\tilde{x}_t) \leq -\frac{\eta \alpha_t}{2}\|\nabla f(x_t)\|^2
+ \frac{\eta}{2\alpha_t}\|g_t - \mathrm{clip}_c(\nabla f(x_t))\|^2
+ \frac{\eta^3 c^2 \tau_C^2 L^2}{2} + \frac{\eta^2 L}{2}\|g_t\|^2.$$ -/
theorem pathwise_clipped_descent_step [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c : ℝ} {τ_C : ℕ}
    (hgrad : ∀ x, HasGradientAt f (grad_f x) x)
    (hlip : ∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖)
    (hη : 0 ≤ η) (hc : 0 < c) (hL : 0 ≤ L)
    (x_t x_tilde_t g_t : E)
    (hvirt : ‖x_tilde_t - x_t‖ ≤ η * c * (τ_C : ℝ)) :
    f (x_tilde_t - η • g_t) - f x_tilde_t ≤
      -(η * clipScale c (grad_f x_t) / 2) * ‖grad_f x_t‖ ^ 2 +
        (η / (2 * clipScale c (grad_f x_t))) * ‖g_t - clip c (grad_f x_t)‖ ^ 2 +
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 +
        (η ^ 2 * L / 2) * ‖g_t‖ ^ 2 := by
  have hquad := smooth_quadratic_upper_bound hgrad hlip (x_tilde_t - η • g_t) x_tilde_t
  have hsub : (x_tilde_t - η • g_t) - x_tilde_t = -(η • g_t) :=
    sub_right_comm _ _ _ |>.trans (by simp)
  rw [hsub, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη,
    real_inner_comm (grad_f x_tilde_t) g_t] at hquad
  have hinner := neg_eta_inner_grad_tilde_le (v := g_t) hη hc hL (hlip x_t x_tilde_t) hvirt
  linarith

/-- Pathwise descent inequality when $g_t = \mathrm{clip}_c(G_t)$, using $\|g_t\| \leq c$ and
$1$-Lipschitz nonexpansiveness
$\|\mathrm{clip}_c(G_t) - \mathrm{clip}_c(\nabla f(x_t))\| \leq \|G_t - \nabla f(x_t)\|$. -/
theorem pathwise_clipped_descent_step_of_clip [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c : ℝ} {τ_C : ℕ}
    (hgrad : ∀ x, HasGradientAt f (grad_f x) x)
    (hlip : ∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖)
    (hη : 0 ≤ η) (hc : 0 < c) (hL : 0 ≤ L)
    (x_t x_tilde_t G_t : E)
    (hvirt : ‖x_tilde_t - x_t‖ ≤ η * c * (τ_C : ℝ)) :
    f (x_tilde_t - η • clip c G_t) - f x_tilde_t ≤
      -(η * clipScale c (grad_f x_t) / 2) * ‖grad_f x_t‖ ^ 2 +
        (η / (2 * clipScale c (grad_f x_t))) * ‖G_t - grad_f x_t‖ ^ 2 +
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 +
        (η ^ 2 * c ^ 2 * L) / 2 := by
  have hstep := pathwise_clipped_descent_step hgrad hlip hη hc hL x_t x_tilde_t (clip c G_t) hvirt
  have hα_pos : 0 < clipScale c (grad_f x_t) := clipScale_pos hc (grad_f x_t)
  have hnonexp : ‖clip c G_t - clip c (grad_f x_t)‖ ^ 2 ≤ ‖G_t - grad_f x_t‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_clip_sub_clip_le hc.le G_t (grad_f x_t)) 2
  have hnorm_c : ‖clip c G_t‖ ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le hc.le G_t) 2
  have h1 :
      (η / (2 * clipScale c (grad_f x_t))) * ‖clip c G_t - clip c (grad_f x_t)‖ ^ 2 ≤
        (η / (2 * clipScale c (grad_f x_t))) * ‖G_t - grad_f x_t‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hnonexp (by positivity)
  have h2 : (η ^ 2 * L / 2) * ‖clip c G_t‖ ^ 2 ≤ (η ^ 2 * c ^ 2 * L) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hnorm_c (by positivity : 0 ≤ η ^ 2 * L / 2)]
  linarith

/-- Pathwise descent inequality decomposing the inner product into deterministic descent, delay
error, and martingale difference terms:
$$f(\tilde{x}_t - \eta g_t) - f(\tilde{x}_t) \leq -\frac{\eta}{2}\|\nabla f(x_t)\|^2
+ \frac{\eta}{2}\|\mathbb{E}_t g_t - \nabla f(x_t)\|^2 + \frac{\eta^3 c^2 \tau_C^2 L^2}{2}
+ \frac{\eta^2 L}{2}\|g_t\|^2 - \eta \langle \nabla f(x_t), g_t - \mathbb{E}_t g_t \rangle
- \eta \langle \nabla f(\tilde{x}_t) - \nabla f(x_t), g_t - \mathbb{E}_t g_t \rangle.$$ -/
theorem high_prob_descent_step [CompleteSpace E]
    {f : E → ℝ} {grad_f : E → E} {L η c : ℝ} {τ_C : ℕ}
    (hgrad : ∀ x, HasGradientAt f (grad_f x) x)
    (hlip : ∀ x y, ‖grad_f x - grad_f y‖ ≤ L * ‖x - y‖)
    (hη : 0 ≤ η) (hL : 0 ≤ L)
    (x_t x_tilde_t g_t eg_t : E)
    (hvirt : ‖x_tilde_t - x_t‖ ≤ η * c * (τ_C : ℝ)) :
    f (x_tilde_t - η • g_t) - f x_tilde_t ≤
      -(η / 2) * ‖grad_f x_t‖ ^ 2 +
        (η / 2) * ‖eg_t - grad_f x_t‖ ^ 2 +
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 +
        (η ^ 2 * L / 2) * ‖g_t‖ ^ 2 -
        η * ⟪grad_f x_t, g_t - eg_t⟫_ℝ -
        η * ⟪grad_f x_tilde_t - grad_f x_t, g_t - eg_t⟫_ℝ := by
  have hquad := smooth_quadratic_upper_bound hgrad hlip (x_tilde_t - η • g_t) x_tilde_t
  have hsub : (x_tilde_t - η • g_t) - x_tilde_t = -(η • g_t) :=
    sub_right_comm _ _ _ |>.trans (by simp)
  rw [hsub, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη,
    real_inner_comm (grad_f x_tilde_t) g_t] at hquad
  have hexpand :
      -η * ⟪grad_f x_tilde_t, g_t⟫_ℝ =
        -η * ⟪grad_f x_t, eg_t⟫_ℝ -
          η * ⟪grad_f x_tilde_t - grad_f x_t, eg_t⟫_ℝ -
          η * ⟪grad_f x_t, g_t - eg_t⟫_ℝ -
          η * ⟪grad_f x_tilde_t - grad_f x_t, g_t - eg_t⟫_ℝ := by
    have h1 : grad_f x_tilde_t = grad_f x_t + (grad_f x_tilde_t - grad_f x_t) := by abel
    have h2 : g_t = eg_t + (g_t - eg_t) := by abel
    conv_lhs => rw [h1, h2]
    simp only [inner_add_left, inner_add_right]
    ring
  have h1st :
      -η * ⟪grad_f x_t, eg_t⟫_ℝ =
        -(η / 2) * ‖grad_f x_t‖ ^ 2 - (η / 2) * ‖eg_t‖ ^ 2 +
          (η / 2) * ‖eg_t - grad_f x_t‖ ^ 2 := by
    have hpol := neg_inner_eq_half_norm_sub_sq_sub (grad_f x_t) eg_t
    linarith [congrArg (fun z : ℝ => η * z) hpol]
  have h2nd :
      -η * ⟪grad_f x_tilde_t - grad_f x_t, eg_t⟫_ℝ ≤
        (η / 2) * ‖grad_f x_tilde_t - grad_f x_t‖ ^ 2 + (η / 2) * ‖eg_t‖ ^ 2 := by
    have hy := neg_inner_le_half_norm_sq_add_half_norm_sq (grad_f x_tilde_t - grad_f x_t) eg_t
    linarith [mul_le_mul_of_nonneg_left hy hη]
  have hdelay :
      (η / 2) * ‖grad_f x_tilde_t - grad_f x_t‖ ^ 2 ≤
        (η ^ 3 * c ^ 2 * (τ_C : ℝ) ^ 2 * L ^ 2) / 2 := by
    have hnorm_le : ‖grad_f x_tilde_t - grad_f x_t‖ ≤ L * (η * c * (τ_C : ℝ)) :=
      (hlip x_tilde_t x_t).trans (mul_le_mul_of_nonneg_left hvirt hL)
    have hsq_le : ‖grad_f x_tilde_t - grad_f x_t‖ ^ 2 ≤ (L * (η * c * (τ_C : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ η / 2)]
  linarith [hquad, hexpand, h1st, h2nd, hdelay]

/-- Average wall-clock time per oracle call $(\sum_{i \in \mathcal{C}} 1 / s_i)^{-1}$ under the
fixed computation model where worker $i$ takes at most $s_i > 0$ seconds per gradient evaluation. -/
@[nolint defsWithUnderscore]
def harmonicStepTime {n : ℕ} (s : Fin n → ℝ) (C : Finset (Fin n)) : ℝ :=
  (∑ i ∈ C, 1 / s i)⁻¹

/-- Average wall-clock time per oracle call $\frac{1}{|\mathcal{C}|} \max_{i \in \mathcal{C}} s_i$
for synchronous Minibatch SGD over worker set $\mathcal{C}$. -/
@[nolint defsWithUnderscore]
def minibatchStepTime {n : ℕ} (s : Fin n → ℝ) (C : Finset (Fin n)) (hne : C.Nonempty) : ℝ :=
  C.sup' hne s / (#C : ℝ)

theorem harmonicStepTime_def {n : ℕ} (s : Fin n → ℝ) (C : Finset (Fin n)) :
    harmonicStepTime s C = (∑ i ∈ C, 1 / s i)⁻¹ := by rfl

theorem harmonicStepTime_pos {n : ℕ} {s : Fin n → ℝ} {C : Finset (Fin n)}
    (hne : C.Nonempty) (hs : ∀ i ∈ C, 0 < s i) :
    0 < harmonicStepTime s C := by
  rw [harmonicStepTime, inv_pos]
  exact Finset.sum_pos (fun i hi => one_div_pos.mpr (hs i hi)) hne

/-- If every active worker $i \in \mathcal{C}$ has computation time $0 < s_i \leq s_{\max}$, then
the asynchronous harmonic step time is at most $s_{\max} / |\mathcal{C}|$. -/
theorem harmonicStepTime_le_div_card {n : ℕ} {s : Fin n → ℝ} {C : Finset (Fin n)} {s_max : ℝ}
    (hne : C.Nonempty) (hs_pos : ∀ i ∈ C, 0 < s i) (hs_le : ∀ i ∈ C, s i ≤ s_max) :
    harmonicStepTime s C ≤ s_max / (#C : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hsmax_pos : 0 < s_max := (hs_pos i₀ hi₀).trans_le (hs_le i₀ hi₀)
  have hcard_pos : (0 : ℝ) < (#C : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀⟩)
  have hsum_ge : (#C : ℝ) / s_max ≤ ∑ i ∈ C, 1 / s i := by
    calc
      (#C : ℝ) / s_max = ∑ _i ∈ C, 1 / s_max := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ i ∈ C, 1 / s i :=
        Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (hs_pos i hi) (hs_le i hi)
  have hinv := inv_anti₀ (div_pos hcard_pos hsmax_pos) hsum_ge
  simpa only [harmonicStepTime, inv_div] using hinv

/-- Under the fixed computation model, asynchronous SGD (`harmonicStepTime`) is at least as fast per
oracle call as synchronous Minibatch SGD (`minibatchStepTime`). -/
theorem harmonicStepTime_le_minibatchStepTime {n : ℕ} {s : Fin n → ℝ} {C : Finset (Fin n)}
    (hne : C.Nonempty) (hs_pos : ∀ i ∈ C, 0 < s i) :
    harmonicStepTime s C ≤ minibatchStepTime s C hne :=
  harmonicStepTime_le_div_card hne hs_pos fun _ hi => Finset.le_sup' s hi

end Papers.arxiv_2606_13287
