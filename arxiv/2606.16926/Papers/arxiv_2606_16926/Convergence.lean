module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Csillag, Rodrigo Schuller, Pedro
   Dall'Antonia, Leonidas Guibas, Luiz Velho, Tiago Novello, "Functional Gradient Descent with
   Adaptive Representations", arXiv:2606.16926, https://arxiv.org/abs/2606.16926v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of Functional Gradient Descent with Adaptive Representations

This module formalizes the functional-analytic background, approximate functional gradient descent
(FGD) convergence theory, adaptive gradient-refinement guarantees, and the $L^2([0, 1]^2)$ function
fitting benchmark from Daniel Csillag, Rodrigo Schuller, Pedro Dall'Antonia, Leonidas Guibas, Luiz
Velho, and Tiago Novello, *Functional Gradient Descent with Adaptive Representations*
(`arXiv:2606.16926v1`), under standard Lean axioms.

## Main declarations

* `lineDeriv_eq_inner_gradient`, `existsUnique_functional_gradient`,
  `norm_fderiv_eq_norm_gradient`: Riesz representation, uniqueness, and dual-norm isometry of the
  functional gradient $\nabla L(f) \in \mathcal{H}$ on a real Hilbert space.
* `approxFGDStep`, `approxFGDIterates`: approximate FGD update $f - \eta g$ and recurrence
  $f_{t+1} = f_t - \eta g_t$ on a real Banach space.
* `IsExtendedFunctionalGradient`, `IsKSmooth`, `DescendsInBanach`, `IsGradientCompatible`,
  `IsPolyakLojasiewicz`: Banach extension, smoothness, descent, dual-norm compatibility, and
  Polyak–Łojasiewicz conditions, plus Hilbert self-compatibility (`isExtendedFunctionalGradient_id`,
  `descendsInBanach_gradient`, `isGradientCompatible_gradient`).
* `relErr`, `sufficient_descent`, `hilbert_exact_step_descent`: `[0, ∞]`-valued relative error
  implementing $0 / 0 = 0$ and $a / 0 = +\infty$ ($a > 0$), single-step sufficient descent, and
  tightness at $\eta = 1 / K$.
* `descentRate`, `convergence_to_stationary_point`, `pl_contraction_factor_nonneg`,
  `convergence_to_global_minimizer`: stationary-point $O(1 / T)$ convergence and linear global
  convergence under the Polyak–Łojasiewicz condition.
* `IsApproxErrorBound`, `exists_approx_relErr_ratio_le`, `IsAdaptiveFGDTrace`,
  `adaptiveFGD_relErr_le`, `adaptiveFGD_stationary_convergence`,
  `adaptiveFGD_global_convergence`: adaptive inner-loop termination away from stationary points and
  outer-loop convergence guarantees.
* `unitSquare`, `UnitSquareL2`, `functionFittingLoss`, `gradient_functionFittingLoss`,
  `isKSmooth_functionFittingLoss`, `isPolyakLojasiewicz_functionFittingLoss`,
  `unitSquareL2_adaptiveFGD_global_convergence_witness`: $L^2([0, 1]^2)$ function-fitting theory.

## Source correspondence

* `main.tex` (`arXiv:2606.16926v1`):
  * Section 2 (`main.tex:157–184`):
    `tendsto_right_slope_eq_lineDeriv`, `fderiv_apply_eq_inner_gradient`,
    `lineDeriv_eq_inner_gradient`, `eq_gradient_of_fderiv_eq_inner`,
    `existsUnique_functional_gradient`, `norm_fderiv_eq_norm_gradient`.
  * Section 3.1 (Assumptions 3.1–3.4 & 3.7, Lemma 3.5, Propositions 3.6 & 3.8, `main.tex:227–308`):
    `approxFGDStep`, `approxFGDIterates`, `IsExtendedFunctionalGradient`, `IsKSmooth`,
    `DescendsInBanach`, `IsGradientCompatible`, `sufficient_descent`, `hilbert_exact_step_descent`,
    `convergence_to_stationary_point_avg`, `convergence_to_stationary_point`,
    `not_convergence_to_stationary_point_at_boundary_eta`, `IsPolyakLojasiewicz`,
    `pl_contraction_factor_nonneg`, `convergence_to_global_minimizer`,
    `not_convergence_to_global_minimizer_without_hLower`.
  * Section 3.2 (Lemma 3.9, Theorem 3.10, `main.tex:310–358`):
    `IsApproxErrorBound`, `eventually_approx_relErr_ratio_le`, `exists_approx_relErr_ratio_le`,
    `not_exists_approx_relErr_at_stationary_point`, `IsAdaptiveFGDTrace`, `adaptiveFGD_relErr_le`,
    `adaptiveFGD_stationary_convergence_tight`, `adaptiveFGD_stationary_convergence`,
    `adaptiveFGD_global_convergence_tight`, `adaptiveFGD_global_convergence`.
  * Appendix A.1.1 (Proposition A.1, function fitting on $L^2([0, 1]^2)$, `main.tex:700–732`):
    `unitSquare`, `UnitSquareL2`, `functionFittingLoss`, `hasGradientAt_functionFittingLoss`,
    `gradient_functionFittingLoss`, `isKSmooth_functionFittingLoss`,
    `isPolyakLojasiewicz_functionFittingLoss`,
    `unitSquareL2_adaptiveFGD_global_convergence_witness`.

## Formalization Notes

Three statement-level boundary and domain conditions in Section 3 of `arXiv:2606.16926v1` are
made explicit and paired with compiling counterexamples:

1. **Strict step-size upper bound** (Proposition 3.6, `main.tex:285`, and Theorem 3.10(ii),
   `main.tex:349`): the statement writes
   $\eta \le 2(\alpha - (\alpha + \beta)\epsilon) / (K(2\epsilon + 1))$, whereas its proof
   (`main.tex:625–635`) and Proposition 3.8 (`main.tex:303`) require strict inequality so that
   $r > 0$; on $\mathcal{H} = \mathcal{B} = \mathbb{R}$ with $L(x) = \frac{1}{2}x^2$, at
   $\eta = 2$, $\epsilon = 0$, $f_0 = 1$, exact iterates oscillate as $f_t = (-1)^t$ with
   $\lVert \nabla L(f_t) \rVert = 1$ (`not_convergence_to_stationary_point_at_boundary_eta`).
2. **Non-stationary gradient in inner-loop termination** (Lemma 3.9, `main.tex:324–332`, and
   Algorithm 1, `main.tex:199`): when $\nabla L(f) = 0$, $g_n = \frac{1}{n + 1} \to 0$ satisfies
   $U(g_n, 0) = \lvert g_n \rvert \to 0$ yet $\mathrm{RelErr}(g_n, 0) = 1$ for all $n$, and no $v$
   satisfies $(1 + \epsilon) U(v, 0) < \epsilon \lVert v \rVert$
   (`not_exists_approx_relErr_at_stationary_point`); assuming $\nabla L(f) \neq 0$ restores both
   bounds (`exists_approx_relErr_ratio_le`).
3. **Global lower bound by $L^\star = \inf_{f' \in \mathcal{H}} L(f')$ in Polyak–Łojasiewicz
   convergence** (Proposition 3.8, `main.tex:301–308`, and Theorem 3.10(iii), `main.tex:352–356`):
   Proposition 3.8 inherits from Proposition 3.6 (`main.tex:282`) the assumption that the extended
   loss $L : \mathcal{B} \to \mathbb{R}$ is lower bounded by $L^\star$, which in Assumption 3.7
   (`main.tex:296`) is $L^\star = \inf_{f' \in \mathcal{H}} L(f')$. When
   $\mathcal{H} \subsetneq \mathcal{B}$, `IsPolyakLojasiewicz` alone does not imply
   $\forall f \in \mathcal{B},\, L^\star \le L(f)$; `hLower` makes this inherited hypothesis
   explicit and is required for non-negativity of the contraction factor
   $1 - 2\eta\beta^{-2}\mu r$ (`pl_contraction_factor_nonneg`,
   `not_convergence_to_global_minimizer_without_hLower`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_2606_16926

/-! ### Section 2: Directional derivatives and functional gradients -/

section FunctionalGradients

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Right-hand difference quotient `(L (f + δ • v) - L f) / δ` converging to `lineDeriv ℝ L f v`. -/
theorem tendsto_right_slope_eq_lineDeriv {L : B → ℝ} {f : B} (hL : DifferentiableAt ℝ L f)
    (v : B) :
    Tendsto (fun δ : ℝ ↦ (L (f + δ • v) - L f) / δ) (𝓝[>] 0) (𝓝 (lineDeriv ℝ L f v)) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using
    hL.lineDifferentiableAt.hasLineDerivAt.tendsto_slope_zero_right (v := v)

/-- Fréchet derivative representation `fderiv ℝ L f v = ⟪gradient L f, v⟫_ℝ` on a Hilbert space. -/
theorem fderiv_apply_eq_inner_gradient (L : H → ℝ) (f v : H) :
    fderiv ℝ L f v = ⟪gradient L f, v⟫_ℝ := inner_gradient_left.symm

/-- Directional derivative representation `lineDeriv ℝ L f v = ⟪gradient L f, v⟫_ℝ` at a Fréchet
differentiable point `f : H`. -/
theorem lineDeriv_eq_inner_gradient {L : H → ℝ} {f : H} (hL : DifferentiableAt ℝ L f) (v : H) :
    lineDeriv ℝ L f v = ⟪gradient L f, v⟫_ℝ := by
  rw [hL.lineDeriv_eq_fderiv, inner_gradient_left]

/-- Riesz uniqueness: if `∀ v, fderiv ℝ L f v = ⟪g, v⟫_ℝ`, then `g = gradient L f`. -/
theorem eq_gradient_of_fderiv_eq_inner {L : H → ℝ} {f g : H}
    (hg : ∀ v : H, fderiv ℝ L f v = ⟪g, v⟫_ℝ) : g = gradient L f := by
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
  rw [inner_sub_left, ← hg (g - gradient L f), inner_gradient_left, sub_self]

/-- Existence and uniqueness of `g : H` satisfying `lineDeriv ℝ L f v = ⟪g, v⟫_ℝ` for all `v`. -/
theorem existsUnique_functional_gradient {L : H → ℝ} {f : H} (hL : DifferentiableAt ℝ L f) :
    ∃! g : H, ∀ v : H, lineDeriv ℝ L f v = ⟪g, v⟫_ℝ :=
  ⟨gradient L f, lineDeriv_eq_inner_gradient hL, fun _ hg ↦
    eq_gradient_of_fderiv_eq_inner fun v ↦ by rw [← hL.lineDeriv_eq_fderiv, hg v]⟩

/-- Dual operator norm identity `‖fderiv ℝ L f‖ = ‖gradient L f‖` on a real Hilbert space. -/
theorem norm_fderiv_eq_norm_gradient (L : H → ℝ) (f : H) :
    ‖fderiv ℝ L f‖ = ‖gradient L f‖ := by rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

end FunctionalGradients

/-! ### Section 3.1: Approximate FGD updates and Assumptions 3.1–3.4 -/

section Assumptions

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single approximate functional gradient descent update `f - η • g` in a Banach space `B`. -/
def approxFGDStep (η : ℝ) (f g : B) : B := f - η • g

/-- Definitional unfolding of `approxFGDStep`. -/
theorem approxFGDStep_def : approxFGDStep (B := B) = fun η f g ↦ f - η • g := by rfl

/-- Evaluation of `approxFGDStep η f g`. -/
@[simp, grind =]
theorem approxFGDStep_apply (η : ℝ) (f g : B) : approxFGDStep η f g = f - η • g := by rfl

/-- Approximate functional gradient descent iterates `f_{t+1} = f_t - η • g_t` from `f₀ : B`. -/
def approxFGDIterates (η : ℝ) (f₀ : B) (g : ℕ → B) : ℕ → B
  | 0 => f₀
  | t + 1 => approxFGDStep η (approxFGDIterates η f₀ g t) (g t)

/-- Initial iterate `approxFGDIterates η f₀ g 0 = f₀`. -/
@[simp, grind =]
theorem approxFGDIterates_zero (η : ℝ) (f₀ : B) (g : ℕ → B) :
    approxFGDIterates η f₀ g 0 = f₀ := by rfl

/-- Successor step `approxFGDIterates η f₀ g (t + 1) = approxFGDStep η (f_t) (g t)`. -/
@[simp, grind =]
theorem approxFGDIterates_succ (η : ℝ) (f₀ : B) (g : ℕ → B) (t : ℕ) :
    approxFGDIterates η f₀ g (t + 1) = approxFGDStep η (approxFGDIterates η f₀ g t) (g t) := by
  rfl

/-- Extension of `L_H : H → ℝ` and `gradient L_H` along `ι : H → B` to a Fréchet-differentiable
`L : B → ℝ` and operator `gradExt : B → B`. -/
def IsExtendedFunctionalGradient (ι : H → B) (L_H : H → ℝ) (L : B → ℝ) (gradExt : B → B) :
    Prop :=
  Differentiable ℝ L ∧ (∀ f : H, L (ι f) = L_H f) ∧ (∀ f : H, gradExt (ι f) = ι (gradient L_H f))

/-- Definitional unfolding of `IsExtendedFunctionalGradient`. -/
theorem isExtendedFunctionalGradient_def (ι : H → B) (L_H : H → ℝ) (L : B → ℝ)
    (gradExt : B → B) :
    IsExtendedFunctionalGradient ι L_H L gradExt =
      (Differentiable ℝ L ∧ (∀ f : H, L (ι f) = L_H f) ∧
        (∀ f : H, gradExt (ι f) = ι (gradient L_H f))) := by rfl

/-- Equivalence characterization of `IsExtendedFunctionalGradient`. -/
@[grind =]
theorem isExtendedFunctionalGradient_iff {ι : H → B} {L_H : H → ℝ} {L : B → ℝ}
    {gradExt : B → B} :
    IsExtendedFunctionalGradient ι L_H L gradExt ↔
      Differentiable ℝ L ∧ (∀ f : H, L (ι f) = L_H f) ∧
        (∀ f : H, gradExt (ι f) = ι (gradient L_H f)) := by rfl

/-- Smoothness with constant `K` on `B`: `Differentiable ℝ L` and
`∀ f f', L f ≤ L f' + fderiv ℝ L f' (f - f') + (K / 2) * ‖f - f'‖ ^ 2`. -/
def IsKSmooth (L : B → ℝ) (K : ℝ) : Prop :=
  Differentiable ℝ L ∧ ∀ f f' : B, L f ≤ L f' + fderiv ℝ L f' (f - f') + (K / 2) * ‖f - f'‖ ^ 2

/-- Definitional unfolding of `IsKSmooth`. -/
theorem isKSmooth_def (L : B → ℝ) (K : ℝ) :
    IsKSmooth L K =
      (Differentiable ℝ L ∧
        ∀ f f' : B, L f ≤ L f' + fderiv ℝ L f' (f - f') + (K / 2) * ‖f - f'‖ ^ 2) := by
  rfl

/-- Equivalence characterization of `IsKSmooth`. -/
@[grind =]
theorem isKSmooth_iff {L : B → ℝ} {K : ℝ} :
    IsKSmooth L K ↔
      Differentiable ℝ L ∧
        ∀ f f' : B, L f ≤ L f' + fderiv ℝ L f' (f - f') + (K / 2) * ‖f - f'‖ ^ 2 := by
  rfl

/-- Formulation of `IsKSmooth` via `lineDeriv` for Fréchet-differentiable `L : B → ℝ`. -/
theorem isKSmooth_iff_lineDeriv {L : B → ℝ} {K : ℝ} (hL : Differentiable ℝ L) :
    IsKSmooth L K ↔
      ∀ f f' : B, L f ≤ L f' + lineDeriv ℝ L f' (f - f') + (K / 2) * ‖f - f'‖ ^ 2 := by
  rw [isKSmooth_iff, and_iff_right hL]
  exact forall_congr' fun f ↦ forall_congr' fun f' ↦ by rw [(hL f').lineDeriv_eq_fderiv]

/-- Banach descent (`H` descends in `B`) with `α > 0`: `Differentiable ℝ L`, `0 < α`, and
`∀ f : B, α * ‖gradExt f‖ ^ 2 ≤ fderiv ℝ L f (gradExt f)`. -/
def DescendsInBanach (L : B → ℝ) (gradExt : B → B) (α : ℝ) : Prop :=
  Differentiable ℝ L ∧ 0 < α ∧ ∀ f : B, α * ‖gradExt f‖ ^ 2 ≤ fderiv ℝ L f (gradExt f)

/-- Definitional unfolding of `DescendsInBanach`. -/
theorem descendsInBanach_def (L : B → ℝ) (gradExt : B → B) (α : ℝ) :
    DescendsInBanach L gradExt α =
      (Differentiable ℝ L ∧ 0 < α ∧
        ∀ f : B, α * ‖gradExt f‖ ^ 2 ≤ fderiv ℝ L f (gradExt f)) := by rfl

/-- Equivalence characterization of `DescendsInBanach`. -/
@[grind =]
theorem descendsInBanach_iff {L : B → ℝ} {gradExt : B → B} {α : ℝ} :
    DescendsInBanach L gradExt α ↔
      Differentiable ℝ L ∧ 0 < α ∧
        ∀ f : B, α * ‖gradExt f‖ ^ 2 ≤ fderiv ℝ L f (gradExt f) := by rfl

/-- Formulation of `DescendsInBanach` via `lineDeriv` for Fréchet-differentiable `L : B → ℝ`. -/
theorem descendsInBanach_iff_lineDeriv {L : B → ℝ} {gradExt : B → B} {α : ℝ}
    (hL : Differentiable ℝ L) :
    DescendsInBanach L gradExt α ↔
      0 < α ∧ ∀ f : B, α * ‖gradExt f‖ ^ 2 ≤ lineDeriv ℝ L f (gradExt f) := by
  rw [descendsInBanach_iff, and_iff_right hL]
  exact and_congr_right' <| forall_congr' fun f ↦ by rw [(hL f).lineDeriv_eq_fderiv]

/-- Gradient compatibility with `β > 0`: `Differentiable ℝ L`, `0 < β`, and
`∀ f : B, ‖fderiv ℝ L f‖ ≤ β * ‖gradExt f‖`. -/
def IsGradientCompatible (L : B → ℝ) (gradExt : B → B) (β : ℝ) : Prop :=
  Differentiable ℝ L ∧ 0 < β ∧ ∀ f : B, ‖fderiv ℝ L f‖ ≤ β * ‖gradExt f‖

/-- Definitional unfolding of `IsGradientCompatible`. -/
theorem isGradientCompatible_def (L : B → ℝ) (gradExt : B → B) (β : ℝ) :
    IsGradientCompatible L gradExt β =
      (Differentiable ℝ L ∧ 0 < β ∧ ∀ f : B, ‖fderiv ℝ L f‖ ≤ β * ‖gradExt f‖) := by
  rfl

/-- Equivalence characterization of `IsGradientCompatible`. -/
@[grind =]
theorem isGradientCompatible_iff {L : B → ℝ} {gradExt : B → B} {β : ℝ} :
    IsGradientCompatible L gradExt β ↔
      Differentiable ℝ L ∧ 0 < β ∧ ∀ f : B, ‖fderiv ℝ L f‖ ≤ β * ‖gradExt f‖ := by
  rfl

/-- Trivial self-extension `IsExtendedFunctionalGradient id L L (gradient L)` when `B = H`. -/
theorem isExtendedFunctionalGradient_id {L : H → ℝ} (hL : Differentiable ℝ L) :
    IsExtendedFunctionalGradient id L L (gradient L) := ⟨hL, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Hilbert self-descent `DescendsInBanach L (gradient L) 1` on `H`. -/
theorem descendsInBanach_gradient {L : H → ℝ} (hL : Differentiable ℝ L) :
    DescendsInBanach L (gradient L) 1 :=
  ⟨hL, zero_lt_one, fun f ↦ by rw [one_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq]⟩

/-- Hilbert gradient self-compatibility `IsGradientCompatible L (gradient L) 1` on `H`. -/
theorem isGradientCompatible_gradient {L : H → ℝ} (hL : Differentiable ℝ L) :
    IsGradientCompatible L (gradient L) 1 :=
  ⟨hL, zero_lt_one, fun f ↦ by rw [one_mul, norm_fderiv_eq_norm_gradient]⟩

end Assumptions

/-! ### Relative error in `[0, ∞]` and Lemma 3.5 -/

section RelativeError

variable {B : Type*} [NormedAddCommGroup B]

/-- Extended-nonnegative-real relative error `‖g - u‖ / ‖g‖` in `ℝ≥0∞`, implementing `0 / 0 = 0`
and `a / 0 = +∞` for `a > 0`. -/
def relErr (g u : B) : ℝ≥0∞ := ENNReal.ofReal ‖g - u‖ / ENNReal.ofReal ‖g‖

/-- Definitional unfolding of `relErr`. -/
theorem relErr_def (g u : B) :
    relErr g u = ENNReal.ofReal ‖g - u‖ / ENNReal.ofReal ‖g‖ := by rfl

/-- Convention `0 / 0 = 0`: `relErr (0 : B) 0 = 0`. -/
theorem relErr_zero_zero : relErr (0 : B) 0 = 0 := by simp [relErr]

/-- Convention `a / 0 = +∞` for `u ≠ 0`: `relErr (0 : B) u = ⊤`. -/
theorem relErr_zero_of_ne_zero {u : B} (hu : u ≠ 0) : relErr (0 : B) u = ⊤ := by
  rw [relErr, zero_sub, norm_neg, norm_zero, ENNReal.ofReal_zero]
  exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hu)).ne'

/-- For `g ≠ 0`, `relErr g u = ENNReal.ofReal (‖g - u‖ / ‖g‖)`. -/
theorem relErr_of_ne_zero {g : B} (hg : g ≠ 0) (u : B) :
    relErr g u = ENNReal.ofReal (‖g - u‖ / ‖g‖) := by
  rw [relErr, ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hg)]

/-- Zero relative error of any vector against itself: `relErr g g = 0`. -/
@[simp, grind =]
theorem relErr_self (g : B) : relErr g g = 0 := by simp [relErr]

/-- For `c ≥ 0`, `relErr g u ≤ ENNReal.ofReal c` holds iff `‖g - u‖ ≤ c * ‖g‖`. -/
theorem relErr_le_ofReal_iff {g u : B} {c : ℝ} (hc : 0 ≤ c) :
    relErr g u ≤ ENNReal.ofReal c ↔ ‖g - u‖ ≤ c * ‖g‖ := by
  by_cases hg : g = 0
  · subst hg
    by_cases hu : u = 0
    · subst hu; simp
    · rw [relErr_zero_of_ne_zero hu, top_le_iff]
      simp only [ENNReal.ofReal_ne_top, zero_sub, norm_neg, norm_zero, mul_zero, false_iff, not_le]
      exact norm_pos_iff.mpr hu
  · rw [relErr_of_ne_zero hg, ENNReal.ofReal_le_ofReal_iff hc, div_le_iff₀ (norm_pos_iff.mpr hg)]

/-- Real projection `(relErr g u).toReal`, equal to `‖g - u‖ / ‖g‖` whenever `relErr g u < ⊤`. -/
def relErrReal (g u : B) : ℝ := (relErr g u).toReal

/-- Definitional unfolding of `relErrReal`. -/
theorem relErrReal_def (g u : B) : relErrReal g u = (relErr g u).toReal := by rfl

private theorem toReal_relErr_le_of_le_ofReal {g u : B} {c : ℝ} (hc : 0 ≤ c)
    (h : relErr g u ≤ ENNReal.ofReal c) : (relErr g u).toReal ≤ c := by
  simpa only [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem toReal_relErr_eq_div_of_ne_zero {g : B} (hg : g ≠ 0) (u : B) :
    (relErr g u).toReal = ‖g - u‖ / ‖g‖ := by
  rw [relErr_of_ne_zero hg, ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (norm_nonneg _))]

end RelativeError

section SufficientDescent

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem div_one_sub_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by rw [div_le_div_iff₀ (by linarith) (sub_pos.mpr hb)]; nlinarith

/-- Sufficient descent inequality for a single approximate FGD step under `IsKSmooth L K`
(`K ≥ 0`), `DescendsInBanach L gradExt α`, `IsGradientCompatible L gradExt β`, `η > 0`, and
`relErr g (gradExt f) ≤ ENNReal.ofReal (1 / 2)`. -/
theorem sufficient_descent {L : B → ℝ} {gradExt : B → B} {K α β η : ℝ} {f g : B}
    (hSmooth : IsKSmooth L K) (hK : 0 ≤ K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hη : 0 < η)
    (hRel : relErr g (gradExt f) ≤ ENNReal.ofReal (1 / 2)) :
    L (approxFGDStep η f g) ≤
      L f - η * (α - K * η / 2 - (β + (3 / 2) * K * η) *
        ((relErr g (gradExt f)).toReal / (1 - (relErr g (gradExt f)).toReal))) *
        ‖gradExt f‖ ^ 2 := by
  set u : B := gradExt f
  have hNormRel : ‖g - u‖ ≤ (1 / 2 : ℝ) * ‖g‖ := (relErr_le_ofReal_iff (by positivity)).mp hRel
  by_cases hu : u = 0
  · have hg0 : g = 0 := norm_eq_zero.mp (by rw [hu, sub_zero] at hNormRel; linarith [norm_nonneg g])
    simp [u, hu, hg0, approxFGDStep]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hg : g ≠ 0 := fun hg0 ↦ by
      rw [hg0, zero_sub, norm_neg, norm_zero, mul_zero] at hNormRel; linarith
    set r : ℝ := (relErr g u).toReal
    have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
    have hr_le_half : r ≤ 1 / 2 := toReal_relErr_le_of_le_ofReal (by positivity) hRel
    have h1r_pos : 0 < 1 - r := by linarith
    set e : B := u - g
    have he_eq_rg : ‖e‖ = r * ‖g‖ := by
      dsimp only [r]
      rw [norm_sub_rev u g, toReal_relErr_eq_div_of_ne_zero hg u,
        div_mul_cancel₀ _ (norm_pos_iff.mpr hg).ne']
    have hu_lower : (1 - r) * ‖g‖ ≤ ‖u‖ := by
      have hrg : ‖g - u‖ = r * ‖g‖ := by rw [← norm_sub_rev u g, he_eq_rg]
      linarith [norm_sub_norm_le g u]
    set q : ℝ := ‖e‖ / ‖u‖
    have hq_nonneg : 0 ≤ q := div_nonneg (norm_nonneg e) hu_pos.le
    have he_eq_qu : ‖e‖ = q * ‖u‖ := (div_mul_cancel₀ ‖e‖ hu_pos.ne').symm
    have hq_le_ratio : q ≤ r / (1 - r) := by
      rw [div_le_div_iff₀ hu_pos h1r_pos]
      exact (by rw [he_eq_rg]; ring : ‖e‖ * (1 - r) = r * ((1 - r) * ‖g‖)).trans_le
        (mul_le_mul_of_nonneg_left hu_lower hr_nonneg)
    have hq_sq_le : q ^ 2 ≤ q := by
      have : q ≤ 1 := hq_le_ratio.trans (by rw [div_le_one h1r_pos]; linarith)
      nlinarith
    have hStepSmooth : L (f - η • g) ≤ L f - η * fderiv ℝ L f g + (K * η ^ 2 / 2) * ‖g‖ ^ 2 := by
      have h1 := hSmooth.2 (f - η • g) f
      rw [sub_right_comm f (η • g) f |>.trans (by simp : f - f - η • g = -(η • g)),
        map_neg, map_smul, smul_eq_mul, norm_neg, norm_smul, Real.norm_of_nonneg hη.le,
        mul_pow] at h1
      linarith
    have hg_decomp : g = u - e := (sub_sub_cancel u g).symm
    have hCompat_e : fderiv ℝ L f e ≤ β * ‖u‖ * ‖e‖ :=
      (le_abs_self _).trans <| (ContinuousLinearMap.le_opNorm (fderiv ℝ L f) e).trans <|
        mul_le_mul_of_nonneg_right (hCompat.2.2 f) (norm_nonneg e)
    have hQuad : -η * fderiv ℝ L f g + (K * η ^ 2 / 2) * ‖g‖ ^ 2 ≤
        -η * α * ‖u‖ ^ 2 + η * β * ‖u‖ * ‖e‖ + (K * η ^ 2 / 2) * (‖u‖ + ‖e‖) ^ 2 := by
      have h1 := mul_le_mul_of_nonpos_left (hDesc.2.2 f) (by linarith : -η ≤ 0)
      have h2 := mul_le_mul_of_nonneg_left hCompat_e hη.le
      have h3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg g) (hg_decomp ▸ norm_sub_le u e) 2)
        (by positivity : 0 ≤ K * η ^ 2 / 2)
      have hfderiv_g : fderiv ℝ L f g = fderiv ℝ L f u - fderiv ℝ L f e := by
        rw [hg_decomp, map_sub]
      rw [hfderiv_g]; linarith
    have hFactor :
        -η * α * ‖u‖ ^ 2 + η * β * ‖u‖ * ‖e‖ + (K * η ^ 2 / 2) * (‖u‖ + ‖e‖) ^ 2 =
          -η * (α - K * η / 2 - (β + K * η) * q - (K * η / 2) * q ^ 2) * ‖u‖ ^ 2 := by
      rw [he_eq_qu]; ring
    have hCoeff :
        (β + K * η) * q + (K * η / 2) * q ^ 2 ≤ (β + (3 / 2) * K * η) * (r / (1 - r)) := by
      have hβ := hCompat.2.1
      have h1 : (β + K * η) * q + (K * η / 2) * q ^ 2 ≤ (β + (3 / 2) * K * η) * q := by
        linarith [mul_le_mul_of_nonneg_left hq_sq_le (by positivity : 0 ≤ K * η / 2)]
      exact h1.trans (mul_le_mul_of_nonneg_left hq_le_ratio (by positivity))
    have hFinalTerm :
        -η * (α - K * η / 2 - (β + K * η) * q - (K * η / 2) * q ^ 2) * ‖u‖ ^ 2 ≤
          -η * (α - K * η / 2 - (β + (3 / 2) * K * η) * (r / (1 - r))) * ‖u‖ ^ 2 := by
      have hηu : 0 ≤ η * ‖u‖ ^ 2 := by positivity
      nlinarith
    rw [approxFGDStep_apply]; linarith

/-- Tightness of sufficient descent on a Hilbert space (`g = gradient L f`, `η = 1 / K`):
`L (f - η • gradient L f) ≤ L f - (η / 2) * ‖gradient L f‖ ^ 2`. -/
theorem hilbert_exact_step_descent {L : H → ℝ} {K η : ℝ} (hSmooth : IsKSmooth L K) (hK : 0 < K)
    (hη_eq : η = 1 / K) (f : H) :
    L (f - η • gradient L f) ≤ L f - (η / 2) * ‖gradient L f‖ ^ 2 := by
  have hη : 0 < η := by rw [hη_eq]; positivity
  have hRel : relErr (gradient L f) (gradient L f) ≤ ENNReal.ofReal (1 / 2) := by simp
  have hDesc := sufficient_descent hSmooth hK.le (descendsInBanach_gradient hSmooth.1)
    (isGradientCompatible_gradient hSmooth.1) hη hRel
  rw [approxFGDStep_apply, relErr_self, ENNReal.toReal_zero, zero_div, mul_zero, sub_zero] at hDesc
  have hKη : K * η = 1 := by rw [hη_eq]; exact mul_one_div_cancel hK.ne'
  exact hDesc.trans_eq (by rw [hKη]; ring)

end SufficientDescent

/-! ### Proposition 3.6: Convergence to a stationary point and strict step-size bound -/

section StationaryConvergence

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Per-step descent rate coefficient
`r = α - K * η / 2 - (β + (3 / 2) * K * η) * (ε / (1 - ε))`. -/
def descentRate (α β K η ε : ℝ) : ℝ :=
  α - K * η / 2 - (β + (3 / 2) * K * η) * (ε / (1 - ε))

/-- Definitional unfolding of `descentRate`. -/
theorem descentRate_def (α β K η ε : ℝ) :
    descentRate α β K η ε = α - K * η / 2 - (β + (3 / 2) * K * η) * (ε / (1 - ε)) := by rfl

private theorem two_mul_one_sub_mul_descentRate {α β K η ε : ℝ} (hε : 1 - ε ≠ 0) :
    2 * (1 - ε) * descentRate α β K η ε =
      2 * (α - (α + β) * ε) - K * (2 * ε + 1) * η := by
  rw [descentRate_def]; field_simp [hε]; ring

/-- For `0 ≤ ε < 1 / 2` and `K > 0`, `0 < descentRate α β K η ε` iff
`η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1))`. -/
theorem descentRate_pos_iff {α β K η ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2) (hK : 0 < K) :
    0 < descentRate α β K η ε ↔ η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hKε : 0 < K * (2 * ε + 1) := by positivity
  rw [← mul_pos_iff_of_pos_left (by positivity : 0 < 2 * (1 - ε)),
    two_mul_one_sub_mul_descentRate h1ε.ne', sub_pos, lt_div_iff₀ hKε, mul_comm (K * (2 * ε + 1)) η]

/-- At the threshold step size `η = 2 * (α - (α + β) * ε) / (K * (2 * ε + 1))`, `descentRate` is
`0`. -/
theorem descentRate_at_threshold {α β K ε : ℝ} (hε : 1 - ε ≠ 0) (hKε : K * (2 * ε + 1) ≠ 0) :
    descentRate α β K (2 * (α - (α + β) * ε) / (K * (2 * ε + 1))) ε = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hε)
  rw [two_mul_one_sub_mul_descentRate hε, mul_zero, mul_div_cancel₀ _ hKε, sub_self]

private theorem descentRate_antitone_eps {α β K η r ε : ℝ} (hβ : 0 < β) (hK : 0 ≤ K)
    (hη : 0 < η) (hrε : r ≤ ε) (hε1 : ε < 1) :
    descentRate α β K η ε ≤ descentRate α β K η r := by
  have hMul := mul_le_mul_of_nonneg_left (div_one_sub_mono hrε hε1)
    (by positivity : 0 ≤ β + (3 / 2) * K * η)
  rw [descentRate_def, descentRate_def]; linarith

private theorem single_step_descent_of_relErr_le {L : B → ℝ} {gradExt : B → B}
    {K α β η ε : ℝ} {f g : B}
    (hSmooth : IsKSmooth L K) (hK : 0 ≤ K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hη₀ : 0 < η) (hε₀ : 0 ≤ ε)
    (hε_half : ε ≤ 1 / 2) (hε1 : ε < 1)
    (hRel : relErr g (gradExt f) ≤ ENNReal.ofReal ε) :
    L (approxFGDStep η f g) ≤ L f - η * descentRate α β K η ε * ‖gradExt f‖ ^ 2 := by
  have hStep := sufficient_descent hSmooth hK hDesc hCompat hη₀
    (hRel.trans (ENNReal.ofReal_le_ofReal hε_half))
  rw [← descentRate_def α β K η (relErr g (gradExt f)).toReal] at hStep
  have hd_le := descentRate_antitone_eps (α := α) hCompat.2.1 hK hη₀
    (toReal_relErr_le_of_le_ofReal hε₀ hRel) hε1
  have hηNorm : 0 ≤ η * ‖gradExt f‖ ^ 2 := by positivity
  nlinarith

/-- Average squared-gradient bound over `T > 0` approximate FGD iterations under uniform relative
error `0 ≤ ε < min (1 / 2) (α / (α + β))` and `0 < η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1))`.
-/
theorem convergence_to_stationary_point_avg {L : B → ℝ} {gradExt : B → B}
    {K α β L_star ε η : ℝ} {f₀ : B} {g : ℕ → B} {T : ℕ}
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hLower : ∀ f : B, L_star ≤ L f)
    (hT : 0 < T) (hε₀ : 0 ≤ ε) (hε : ε < min (1 / 2) (α / (α + β)))
    (hη₀ : 0 < η) (hη : η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1)))
    (hRel : ∀ t < T, relErr (g t) (gradExt (approxFGDIterates η f₀ g t)) ≤ ENNReal.ofReal ε) :
    0 < descentRate α β K η ε ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gradExt (approxFGDIterates η f₀ g t)‖ ^ 2 ≤
        (L f₀ - L_star) / ((T : ℝ) * η * descentRate α β K η ε) := by
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε (min_le_left _ _)
  have hr_pos : 0 < descentRate α β K η ε := (descentRate_pos_iff hε₀ hε_half hK).mpr hη
  refine ⟨hr_pos, ?_⟩
  set f : ℕ → B := approxFGDIterates η f₀ g
  have hSumStep : ∑ t ∈ Finset.range T, (L (f (t + 1)) - L (f t)) ≤
      ∑ t ∈ Finset.range T, (-η * descentRate α β K η ε * ‖gradExt (f t)‖ ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hStep := single_step_descent_of_relErr_le hSmooth hK.le hDesc hCompat hη₀ hε₀
      hε_half.le (by linarith) (hRel t (Finset.mem_range.mp ht))
    change L (f (t + 1)) ≤ L (f t) - η * descentRate α β K η ε * ‖gradExt (f t)‖ ^ 2 at hStep
    linarith
  rw [Finset.sum_range_sub (fun t ↦ L (f t)) T, ← Finset.mul_sum] at hSumStep
  have hBound :
      η * descentRate α β K η ε * ∑ t ∈ Finset.range T, ‖gradExt (f t)‖ ^ 2 ≤ L f₀ - L_star := by
    have hf0 : f 0 = f₀ := rfl
    rw [hf0] at hSumStep; linarith [hLower (f T)]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hT_pos (by positivity)]
  calc
    (∑ t ∈ Finset.range T, ‖gradExt (f t)‖ ^ 2) * ((T : ℝ) * η * descentRate α β K η ε)
      = (T : ℝ) * (η * descentRate α β K η ε * ∑ t ∈ Finset.range T, ‖gradExt (f t)‖ ^ 2) := by
          ring
    _ ≤ (T : ℝ) * (L f₀ - L_star) := mul_le_mul_of_nonneg_left hBound hT_pos.le
    _ = (L f₀ - L_star) * (T : ℝ) := mul_comm _ _

/-- Stationary-point convergence of approximate FGD: under `K`-smoothness (`K > 0`), Banach descent,
gradient compatibility, lower bound `L_star`, `0 ≤ ε < min (1 / 2) (α / (α + β))`, and strict step
bound `0 < η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1))`, the minimum squared gradient norm over
`t < T` is at most `(L f₀ - L_star) / (T * η * descentRate α β K η ε)`. -/
theorem convergence_to_stationary_point {L : B → ℝ} {gradExt : B → B}
    {K α β L_star ε η : ℝ} {f₀ : B} {g : ℕ → B} {T : ℕ}
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hLower : ∀ f : B, L_star ≤ L f)
    (hT : 0 < T) (hε₀ : 0 ≤ ε) (hε : ε < min (1 / 2) (α / (α + β)))
    (hη₀ : 0 < η) (hη : η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1)))
    (hRel : ∀ t < T, relErr (g t) (gradExt (approxFGDIterates η f₀ g t)) ≤ ENNReal.ofReal ε) :
    0 < descentRate α β K η ε ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ ‖gradExt (approxFGDIterates η f₀ g t)‖ ^ 2) ≤
        (L f₀ - L_star) / ((T : ℝ) * η * descentRate α β K η ε) := by
  obtain ⟨hr_pos, hAvg⟩ := convergence_to_stationary_point_avg hSmooth hK hDesc hCompat hLower
    hT hε₀ hε hη₀ hη hRel
  refine ⟨hr_pos, ?_⟩
  set hne := Finset.nonempty_range_iff.mpr hT.ne'
  set m : ℝ := (Finset.range T).inf' hne (fun t ↦ ‖gradExt (approxFGDIterates η f₀ g t)‖ ^ 2)
  have hm_sum : (T : ℝ) * m ≤
      ∑ t ∈ Finset.range T, ‖gradExt (approxFGDIterates η f₀ g t)‖ ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum fun t ht ↦ Finset.inf'_le _ ht : ∑ _t ∈ Finset.range T, m ≤ _)
  exact ((one_div (T : ℝ)) ▸ (le_inv_mul_iff₀ (Nat.cast_pos.mpr hT)).mpr hm_sum).trans hAvg

/-- One-dimensional quadratic functional `L(x) = (1 / 2) * x ^ 2` on `ℝ`. -/
def quadraticLoss (x : ℝ) : ℝ := (1 / 2) * x ^ 2

/-- Definitional unfolding of `quadraticLoss`. -/
theorem quadraticLoss_def (x : ℝ) : quadraticLoss x = (1 / 2) * x ^ 2 := by rfl

private theorem hasGradientAt_quadraticLoss (x : ℝ) : HasGradientAt quadraticLoss x x := by
  refine HasDerivAt.hasGradientAt' ?_
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y * y)) ((1 / 2 : ℝ) * (1 * x + x * 1)) x :=
    ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (1 / 2 : ℝ)
  convert h1 using 1 <;> [ext y; skip] <;> [rw [quadraticLoss_def, sq]; ring]

private theorem differentiable_quadraticLoss : Differentiable ℝ quadraticLoss :=
  fun x ↦ (hasGradientAt_quadraticLoss x).differentiableAt

private theorem gradient_quadraticLoss (x : ℝ) : gradient quadraticLoss x = x :=
  (hasGradientAt_quadraticLoss x).gradient

private theorem isKSmooth_quadraticLoss : IsKSmooth quadraticLoss 1 :=
  ⟨differentiable_quadraticLoss, fun x y ↦ by
    rw [quadraticLoss_def, quadraticLoss_def, fderiv_apply_eq_inner_gradient,
      gradient_quadraticLoss, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real, Real.norm_eq_abs, sq_abs]
    linarith⟩

/-- Boundary step-size counterexample on `ℝ` (`quadraticLoss`, `K = α = β = 1`, `L_star = 0`,
`ε = 0`, `f₀ = 1`): at `η = 2`, exact gradient iterates oscillate as `(-1) ^ t` with constant
squared gradient norm `1`, refuting `O(1 / T)` decay for every `r > 0`. -/
theorem not_convergence_to_stationary_point_at_boundary_eta :
    let g : ℕ → ℝ := fun t ↦ (-1 : ℝ) ^ t
    IsExtendedFunctionalGradient id quadraticLoss quadraticLoss (gradient quadraticLoss) ∧
      IsKSmooth quadraticLoss 1 ∧
      DescendsInBanach quadraticLoss (gradient quadraticLoss) 1 ∧
      IsGradientCompatible quadraticLoss (gradient quadraticLoss) 1 ∧
      (∀ x : ℝ, 0 ≤ quadraticLoss x) ∧
      (∀ t : ℕ, relErr (g t) (gradient quadraticLoss (approxFGDIterates 2 1 g t)) ≤ 0) ∧
      (2 : ℝ) = 2 * (1 - (1 + 1) * 0) / (1 * (2 * 0 + 1)) ∧
      descentRate 1 1 1 2 0 = 0 ∧
      ∀ r : ℝ, 0 < r → ∃ T : ℕ, ∃ hT : 0 < T,
        (quadraticLoss 1 - 0) / ((T : ℝ) * 2 * r) <
          (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ ‖gradient quadraticLoss (approxFGDIterates 2 1 g t)‖ ^ 2) := by
  intro g
  have hIter : ∀ t : ℕ, approxFGDIterates 2 (1 : ℝ) g t = (-1 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [approxFGDIterates_succ, approxFGDStep_apply, ih, pow_succ]; dsimp [g]; ring
  refine ⟨isExtendedFunctionalGradient_id differentiable_quadraticLoss, isKSmooth_quadraticLoss,
    descendsInBanach_gradient differentiable_quadraticLoss,
    isGradientCompatible_gradient differentiable_quadraticLoss,
    fun x ↦ by rw [quadraticLoss_def]; positivity,
    fun t ↦ by rw [hIter t, gradient_quadraticLoss]; simp [g],
    by norm_num, by simp [descentRate_def], fun r hr ↦ ⟨Nat.floor (1 / (4 * r)) + 1,
      Nat.succ_pos _, ?_⟩⟩
  set T : ℕ := Nat.floor (1 / (4 * r)) + 1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hConst : ∀ t : ℕ, ‖gradient quadraticLoss (approxFGDIterates 2 1 g t)‖ ^ 2 = 1 := fun t ↦ by
    rw [hIter t, gradient_quadraticLoss, norm_pow, norm_neg, norm_one, one_pow, one_pow]
  simp_rw [hConst, Finset.inf'_const, quadraticLoss_def, one_pow, mul_one, sub_zero]
  rw [div_lt_one (by positivity)]
  have hFloor : 1 / (4 * r) < (T : ℝ) := by
    simpa only [T, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / (4 * r))
  linarith [(div_lt_iff₀ (by positivity : 0 < 4 * r)).mp hFloor]

end StationaryConvergence

/-! ### Assumption 3.7 & Proposition 3.8: Global convergence under Polyak–Łojasiewicz -/

section GlobalConvergence

variable {H B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Polyak–Łojasiewicz condition with `μ > 0` for `L : B → ℝ` over `ι : H → B`:
`Differentiable ℝ L`, `Nonempty H`, `0 < μ`, `BddBelow (Set.range (L ∘ ι))`, and
`∀ f, L f - sInf (Set.range (L ∘ ι)) ≤ (1 / (2 * μ)) * ‖D L f‖²`. -/
def IsPolyakLojasiewicz (ι : H → B) (L : B → ℝ) (μ : ℝ) : Prop :=
  Differentiable ℝ L ∧ Nonempty H ∧ 0 < μ ∧ BddBelow (Set.range (L ∘ ι)) ∧
    ∀ f : B, L f - sInf (Set.range (L ∘ ι)) ≤ (1 / (2 * μ)) * ‖fderiv ℝ L f‖ ^ 2

/-- Definitional unfolding of `IsPolyakLojasiewicz`. -/
theorem isPolyakLojasiewicz_def (ι : H → B) (L : B → ℝ) (μ : ℝ) :
    IsPolyakLojasiewicz ι L μ =
      (Differentiable ℝ L ∧ Nonempty H ∧ 0 < μ ∧ BddBelow (Set.range (L ∘ ι)) ∧
        ∀ f : B, L f - sInf (Set.range (L ∘ ι)) ≤ (1 / (2 * μ)) * ‖fderiv ℝ L f‖ ^ 2) := by rfl

/-- Equivalence characterization of `IsPolyakLojasiewicz`. -/
@[grind =]
theorem isPolyakLojasiewicz_iff {ι : H → B} {L : B → ℝ} {μ : ℝ} :
    IsPolyakLojasiewicz ι L μ ↔
      Differentiable ℝ L ∧ Nonempty H ∧ 0 < μ ∧ BddBelow (Set.range (L ∘ ι)) ∧
        ∀ f : B, L f - sInf (Set.range (L ∘ ι)) ≤ (1 / (2 * μ)) * ‖fderiv ℝ L f‖ ^ 2 := by rfl

private theorem single_step_pl_contraction {ι : H → B} {L : B → ℝ} {gradExt : B → B}
    {K α β μ ε η : ℝ} {f g : B}
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hPL : IsPolyakLojasiewicz ι L μ)
    (hε₀ : 0 ≤ ε) (hε : ε < min (1 / 2) (α / (α + β)))
    (hη₀ : 0 < η) (hη : η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1)))
    (hRel : relErr g (gradExt f) ≤ ENNReal.ofReal ε) :
    L (approxFGDStep η f g) - sInf (Set.range (L ∘ ι)) ≤
      (1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η ε) *
        (L f - sInf (Set.range (L ∘ ι))) := by
  set L_star : ℝ := sInf (Set.range (L ∘ ι))
  set r : ℝ := descentRate α β K η ε
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε (min_le_left _ _)
  have hr_pos : 0 < r := (descentRate_pos_iff hε₀ hε_half hK).mpr hη
  have hStep := single_step_descent_of_relErr_le hSmooth hK.le hDesc hCompat hη₀ hε₀
    hε_half.le (by linarith) hRel
  have hβ_pos : 0 < β := hCompat.2.1
  have hDualSq : β⁻¹ ^ 2 * ‖fderiv ℝ L f‖ ^ 2 ≤ ‖gradExt f‖ ^ 2 := by
    have hDual : β⁻¹ * ‖fderiv ℝ L f‖ ≤ ‖gradExt f‖ := (inv_mul_le_iff₀ hβ_pos).mpr (hCompat.2.2 f)
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hDual 2
  have hμ_pos : 0 < μ := hPL.2.2.1
  have hPL_f : 2 * μ * (L f - L_star) ≤ ‖fderiv ℝ L f‖ ^ 2 := by
    have h1 := hPL.2.2.2.2 f; rwa [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at h1
  have hChain : 2 * η * β⁻¹ ^ 2 * μ * r * (L f - L_star) ≤ η * r * ‖gradExt f‖ ^ 2 := calc
    2 * η * β⁻¹ ^ 2 * μ * r * (L f - L_star)
      = (η * r * β⁻¹ ^ 2) * (2 * μ * (L f - L_star)) := by ring
    _ ≤ (η * r * β⁻¹ ^ 2) * ‖fderiv ℝ L f‖ ^ 2 := mul_le_mul_of_nonneg_left hPL_f (by positivity)
    _ = (η * r) * (β⁻¹ ^ 2 * ‖fderiv ℝ L f‖ ^ 2) := by ring
    _ ≤ (η * r) * ‖gradExt f‖ ^ 2 := mul_le_mul_of_nonneg_left hDualSq (by positivity)
  linarith

/-- If `sInf (Set.range (L ∘ ι)) < L f₀`, the smoothness, Banach descent, gradient compatibility,
and Polyak–Łojasiewicz hypotheses automatically imply `μ ≤ K`, `α ≤ β`, and
`0 ≤ 1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η ε`. -/
theorem pl_contraction_factor_nonneg {ι : H → B} {L : B → ℝ} {gradExt : B → B}
    {K α β μ ε η : ℝ} {f₀ : B}
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hPL : IsPolyakLojasiewicz ι L μ)
    (hLower : ∀ f : B, sInf (Set.range (L ∘ ι)) ≤ L f)
    (hε₀ : 0 ≤ ε) (hε : ε < min (1 / 2) (α / (α + β)))
    (hη₀ : 0 < η) (hη : η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1)))
    (hf₀ : sInf (Set.range (L ∘ ι)) < L f₀) :
    μ ≤ K ∧ α ≤ β ∧ 0 ≤ 1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η ε := by
  set L_star : ℝ := sInf (Set.range (L ∘ ι))
  have hSubPos : 0 < L f₀ - L_star := sub_pos.mpr hf₀
  have hμ_pos : 0 < μ := hPL.2.2.1
  have hβ_pos : 0 < β := hCompat.2.1
  have hContrNonneg : 0 ≤ 1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η ε := by
    have hRel0 : relErr (gradExt f₀) (gradExt f₀) ≤ ENNReal.ofReal ε := by simp
    have h1 := single_step_pl_contraction hSmooth hK hDesc hCompat hPL hε₀ hε hη₀ hη hRel0
    exact nonneg_of_mul_nonneg_left
      ((sub_nonneg.mpr (hLower (approxFGDStep η f₀ (gradExt f₀)))).trans h1) hSubPos
  have hPL₀ : L f₀ - L_star ≤ (1 / (2 * μ)) * ‖fderiv ℝ L f₀‖ ^ 2 := hPL.2.2.2.2 f₀
  have hFderivSqPos : 0 < ‖fderiv ℝ L f₀‖ ^ 2 := by
    have h1 := hPL₀; rw [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at h1
    exact (by positivity : 0 < 2 * μ * (L f₀ - L_star)).trans_le h1
  have hFderivPos : 0 < ‖fderiv ℝ L f₀‖ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (norm_nonneg _), zero_pow two_ne_zero] at hFderivSqPos
    exact lt_irrefl 0 hFderivSqPos
  have hGradPos : 0 < ‖gradExt f₀‖ :=
    pos_of_mul_pos_right (hFderivPos.trans_le (hCompat.2.2 f₀)) hβ_pos.le
  have hα_le_β : α ≤ β := le_of_mul_le_mul_right
    ((hDesc.2.2 f₀).trans <| (le_abs_self _).trans <|
      (ContinuousLinearMap.le_opNorm (fderiv ℝ L f₀) (gradExt f₀)).trans <|
        (mul_le_mul_of_nonneg_right (hCompat.2.2 f₀) hGradPos.le).trans_eq (by ring))
    (pow_pos hGradPos 2)
  have hOpBound : ‖fderiv ℝ L f₀‖ ≤ Real.sqrt (2 * K * (L f₀ - L_star)) := by
    refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ L f₀) (Real.sqrt_nonneg _) fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_sq_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
      set φv : ℝ := fderiv ℝ L f₀ v
      set s : ℝ := -φv / (K * ‖v‖ ^ 2)
      have hSm := hSmooth.2 (f₀ + s • v) f₀
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hSm
      change L (f₀ + s • v) ≤ L f₀ + s * φv + K / 2 * (s ^ 2 * ‖v‖ ^ 2) at hSm
      have hKv : K * ‖v‖ ^ 2 ≠ 0 := (mul_pos hK hv_sq_pos).ne'
      have hQuadEq :
          L f₀ + s * φv + K / 2 * (s ^ 2 * ‖v‖ ^ 2) = L f₀ - φv ^ 2 / (2 * (K * ‖v‖ ^ 2)) := by
        dsimp only [s]; field_simp [hKv]; ring
      rw [hQuadEq] at hSm
      have hSqLe : φv ^ 2 ≤ (Real.sqrt (2 * K * (L f₀ - L_star)) * ‖v‖) ^ 2 := by
        have h2Kv : 0 < 2 * (K * ‖v‖ ^ 2) := by positivity
        have hDiv : φv ^ 2 / (2 * (K * ‖v‖ ^ 2)) ≤ L f₀ - L_star := by
          linarith [hLower (f₀ + s • v)]
        have hMul := (div_le_iff₀ h2Kv).mp hDiv
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      rw [Real.norm_eq_abs]; exact abs_le_of_sq_le_sq hSqLe (by positivity)
  have hμ_le_K : μ ≤ K := by
    have hSq : ‖fderiv ℝ L f₀‖ ^ 2 ≤ 2 * K * (L f₀ - L_star) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hOpBound 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hComb : 1 * ‖fderiv ℝ L f₀‖ ^ 2 ≤ (K / μ) * ‖fderiv ℝ L f₀‖ ^ 2 := by
      rw [one_mul]
      exact hSq.trans <| (mul_le_mul_of_nonneg_left hPL₀ (by positivity)).trans_eq
        (by rw [one_div, mul_inv_rev]; ring)
    exact (one_le_div hμ_pos).mp (le_of_mul_le_mul_right hComb hFderivSqPos)
  exact ⟨hμ_le_K, hα_le_β, hContrNonneg⟩

/-- Linear global convergence of approximate FGD under `IsPolyakLojasiewicz ι L μ`:
`L (approxFGDIterates η f₀ g T) - L_star ≤ (1 - 2 * η * β⁻¹ ^ 2 * μ * r) ^ T * (L f₀ - L_star)`. -/
theorem convergence_to_global_minimizer {ι : H → B} {L : B → ℝ} {gradExt : B → B}
    {K α β μ ε η : ℝ} {f₀ : B} {g : ℕ → B} {T : ℕ}
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hPL : IsPolyakLojasiewicz ι L μ)
    (hLower : ∀ f : B, sInf (Set.range (L ∘ ι)) ≤ L f)
    (hε₀ : 0 ≤ ε) (hε : ε < min (1 / 2) (α / (α + β)))
    (hη₀ : 0 < η) (hη : η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1)))
    (hRel : ∀ t < T, relErr (g t) (gradExt (approxFGDIterates η f₀ g t)) ≤ ENNReal.ofReal ε) :
    L (approxFGDIterates η f₀ g T) - sInf (Set.range (L ∘ ι)) ≤
      (1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η ε) ^ T *
        (L f₀ - sInf (Set.range (L ∘ ι))) := by
  set L_star : ℝ := sInf (Set.range (L ∘ ι))
  set c : ℝ := 1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η ε
  by_cases hf₀ : L_star < L f₀
  · have hc_nonneg : 0 ≤ c :=
      (pl_contraction_factor_nonneg hSmooth hK hDesc hCompat hPL hLower hε₀ hε hη₀ hη hf₀).2.2
    have hInd : ∀ t ≤ T, L (approxFGDIterates η f₀ g t) - L_star ≤ c ^ t * (L f₀ - L_star) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_lt : t < T := Nat.lt_of_succ_le ht
        exact (single_step_pl_contraction hSmooth hK hDesc hCompat hPL hε₀ hε hη₀ hη
          (hRel t ht_lt)).trans <| (mul_le_mul_of_nonneg_left (ih ht_lt.le) hc_nonneg).trans_eq
            (by rw [pow_succ']; ring)
    exact hInd T le_rfl
  · push Not at hf₀
    have hf₀_eq : L f₀ = L_star := le_antisymm hf₀ (hLower f₀)
    have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε (min_le_left _ _)
    have hr_pos : 0 < descentRate α β K η ε := (descentRate_pos_iff hε₀ hε_half hK).mpr hη
    have hMono : ∀ t ≤ T, L (approxFGDIterates η f₀ g t) ≤ L f₀ := fun t ht ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_lt : t < T := Nat.lt_of_succ_le ht
        have hStep := single_step_descent_of_relErr_le hSmooth hK.le hDesc hCompat hη₀ hε₀
          hε_half.le (by linarith) (hRel t ht_lt)
        have hNonneg :
            0 ≤ η * descentRate α β K η ε * ‖gradExt (approxFGDIterates η f₀ g t)‖ ^ 2 := by
          positivity
        have hLe : L (approxFGDIterates η f₀ g (t + 1)) ≤ L (approxFGDIterates η f₀ g t) := by
          change L (approxFGDStep η (approxFGDIterates η f₀ g t) (g t)) ≤ _; linarith
        exact hLe.trans (ih ht_lt.le)
    rw [le_antisymm ((hMono T le_rfl).trans_eq hf₀_eq) (hLower _), hf₀_eq, sub_self, mul_zero]

/-- Counterexample showing that when `H` is strictly smaller than `B` (`EuclideanSpace ℝ (Fin 0)`
embedded at `0` in `ℝ`), dropping the lower-bound hypothesis
`∀ f : B, sInf (Set.range (L ∘ ι)) ≤ L f` falsifies both `convergence_to_global_minimizer` and
`pl_contraction_factor_nonneg`: on `L(x) = -(1 / 2) * x ^ 2` with `gradExt(x) = -x`,
`K = α = β = 1`, `μ = 1000`, `ε = 0`, `η = 1`, `f₀ = 1`, and `T = 2`, all other hypotheses
hold while the contraction inequality fails. -/
theorem not_convergence_to_global_minimizer_without_hLower :
    let ι : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 0
    let L_H : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 0
    let L : ℝ → ℝ := fun x ↦ -(1 / 2) * x ^ 2
    let gradExt : ℝ → ℝ := fun x ↦ -x
    let g : ℕ → ℝ := fun t ↦ -(2 : ℝ) ^ t
    Set.range ι ≠ Set.univ ∧
      IsExtendedFunctionalGradient ι L_H L gradExt ∧
      IsKSmooth L 1 ∧
      DescendsInBanach L gradExt 1 ∧
      IsGradientCompatible L gradExt 1 ∧
      IsPolyakLojasiewicz ι L 1000 ∧
      (∀ t < 2, relErr (g t) (gradExt (approxFGDIterates 1 1 g t)) ≤ ENNReal.ofReal 0) ∧
      ¬ (L (approxFGDIterates 1 1 g 2) - sInf (Set.range (L ∘ ι)) ≤
        (1 - 2 * (1 : ℝ) * (1 : ℝ)⁻¹ ^ 2 * 1000 * descentRate 1 1 1 1 0) ^ 2 *
          (L 1 - sInf (Set.range (L ∘ ι)))) := by
  intro ι L_H L gradExt g
  have hDeriv : ∀ x : ℝ, HasDerivAt L (-x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * (y * y))
        (-(1 / 2 : ℝ) * (1 * x + x * 1)) x :=
      ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (-(1 / 2 : ℝ))
    have hEq : (fun y : ℝ ↦ -(1 / 2 : ℝ) * (y * y)) = L := by
      ext y; dsimp [L]; ring
    rw [hEq] at h1
    exact h1.congr_deriv (by ring)
  have hDiffL : Differentiable ℝ L := fun x ↦ (hDeriv x).differentiableAt
  have hFderivL : ∀ x v : ℝ, fderiv ℝ L x v = (-x) * v := fun x v ↦ by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, (hDeriv x).deriv, mul_comm]
  have hOpNormL : ∀ x : ℝ, ‖fderiv ℝ L x‖ = ‖gradExt x‖ := fun x ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [hFderivL x v, Real.norm_eq_abs, abs_mul]; rfl
    · have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ L x) 1
      simpa [hFderivL x 1, gradExt, Real.norm_eq_abs] using h1
  have hRangeInf : sInf (Set.range (L ∘ ι)) = 0 := by
    have hSet : Set.range (L ∘ ι) = {(0 : ℝ)} := by
      ext y; simp [ι, L, eq_comm]
    rw [hSet, csInf_singleton]
  have hIter : ∀ t : ℕ, approxFGDIterates 1 (1 : ℝ) g t = (2 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [approxFGDIterates_succ, approxFGDStep_apply, ih, pow_succ]
      dsimp [g]; ring
  refine ⟨fun hEq ↦ by
    have hMem : (1 : ℝ) ∈ Set.range ι := hEq ▸ Set.mem_univ 1
    obtain ⟨_, hx⟩ := hMem; norm_num [ι] at hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hDiffL, fun f ↦ by simp [ι, L_H, L], fun f ↦ ?_⟩
    have hG0 : gradient L_H f = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [← fderiv_apply_eq_inner_gradient, fderiv_const_apply, zero_apply, inner_zero_left]
    simp [ι, gradExt, hG0]
  · refine ⟨hDiffL, fun x y ↦ ?_⟩
    rw [hFderivL y (x - y), Real.norm_eq_abs, sq_abs]
    dsimp [L]; linarith [sq_nonneg (x - y)]
  · refine ⟨hDiffL, zero_lt_one, fun x ↦ ?_⟩
    rw [one_mul, hFderivL x (gradExt x)]
    dsimp [gradExt]; rw [sq_abs]; linarith
  · exact ⟨hDiffL, zero_lt_one, fun x ↦ by rw [one_mul, hOpNormL x]⟩
  · refine ⟨hDiffL, inferInstance, by norm_num, ⟨0, ?_⟩, fun x ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩; simp [ι, L]
    · rw [hRangeInf, sub_zero, hOpNormL x]
      have h1 : 0 ≤ (1 / (2 * 1000 : ℝ)) * ‖gradExt x‖ ^ 2 := by positivity
      have h2 : L x ≤ 0 := by dsimp [L]; nlinarith [sq_nonneg x]
      linarith
  · intro t _
    rw [hIter t]
    have hEq : gradExt ((2 : ℝ) ^ t) = g t := rfl
    rw [hEq, relErr_self]
    exact zero_le
  · rw [hIter 2, hRangeInf, sub_zero, sub_zero]
    norm_num [L, descentRate_def]

end GlobalConvergence

/-! ### Section 3.2: Adaptive gradient representations, Lemma 3.9 & Theorem 3.10 -/

section ApproxErrorBound

variable {B : Type*} [NormedAddCommGroup B]

/-- Upper-bound predicate `∀ g f : B, ‖g - gradExt f‖ ≤ U g (gradExt f)`. -/
def IsApproxErrorBound (gradExt : B → B) (U : B → B → ℝ) : Prop :=
  ∀ g f : B, ‖g - gradExt f‖ ≤ U g (gradExt f)

/-- Definitional unfolding of `IsApproxErrorBound`. -/
theorem isApproxErrorBound_def (gradExt : B → B) (U : B → B → ℝ) :
    IsApproxErrorBound gradExt U = ∀ g f : B, ‖g - gradExt f‖ ≤ U g (gradExt f) := by rfl

/-- Equivalence characterization of `IsApproxErrorBound`. -/
@[simp, grind =]
theorem isApproxErrorBound_iff {gradExt : B → B} {U : B → B → ℝ} :
    IsApproxErrorBound gradExt U ↔ ∀ g f : B, ‖g - gradExt f‖ ≤ U g (gradExt f) := by rfl

private theorem relErr_and_ratio_le_of_stopping {g u : B} {uBound ε : ℝ} (hε : 0 < ε)
    (hErr : ‖g - u‖ ≤ uBound) (hStop : (1 + ε) * uBound < ε * ‖g‖) :
    relErr g u ≤ ENNReal.ofReal (ε / (1 + ε)) ∧
      (relErr g u).toReal / (1 - (relErr g u).toReal) ≤ ε := by
  have h1ε : 0 < 1 + ε := by linarith
  have hεDivNonneg : 0 ≤ ε / (1 + ε) := by positivity
  have hRel : relErr g u ≤ ENNReal.ofReal (ε / (1 + ε)) :=
    (relErr_le_ofReal_iff hεDivNonneg).mpr <| by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1ε]; linarith [mul_le_mul_of_nonneg_left hErr h1ε.le]
  refine ⟨hRel, ?_⟩
  exact (div_one_sub_mono (toReal_relErr_le_of_le_ofReal hεDivNonneg hRel)
    (by rw [div_lt_one h1ε]; linarith)).trans_eq (by field_simp [h1ε.ne']; ring)

/-- Eventual stopping-test and relative-error ratio guarantee at `gradExt f ≠ 0` when
`U (g n) (gradExt f) → 0`. -/
theorem eventually_approx_relErr_ratio_le {gradExt : B → B} {U : B → B → ℝ} {f : B} {ε : ℝ}
    {g : ℕ → B} (hf : gradExt f ≠ 0) (hε : 0 < ε) (hU : IsApproxErrorBound gradExt U)
    (hTendsto : Tendsto (fun n ↦ U (g n) (gradExt f)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (1 + ε) * U (g n) (gradExt f) < ε * ‖g n‖ ∧
        relErr (g n) (gradExt f) ≤ ENNReal.ofReal (ε / (1 + ε)) ∧
        (relErr (g n) (gradExt f)).toReal / (1 - (relErr (g n) (gradExt f)).toReal) ≤ ε := by
  have hNormDiff := squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hU (g n) f) hTendsto
  have hNormG : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 ‖gradExt f‖) :=
    (tendsto_iff_norm_sub_tendsto_zero.mpr hNormDiff).norm
  have hLHS : Tendsto (fun n ↦ (1 + ε) * U (g n) (gradExt f)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTendsto.const_mul (1 + ε)
  have hPos : (0 : ℝ) < ε * ‖gradExt f‖ - 0 := by
    simpa only [sub_zero] using mul_pos hε (norm_pos_iff.mpr hf)
  have hEventStop : ∀ᶠ n in atTop, (1 + ε) * U (g n) (gradExt f) < ε * ‖g n‖ :=
    ((tendsto_order.mp ((hNormG.const_mul ε).sub hLHS)).1 0 hPos).mono fun _ hn ↦ sub_pos.mp hn
  exact hEventStop.mono fun n hn ↦ ⟨hn, relErr_and_ratio_le_of_stopping hε (hU (g n) f) hn⟩

/-- Existence of a refinement index `n` satisfying the stopping test and `r / (1 - r) ≤ ε` whenever
`gradExt f ≠ 0` and `U (g n) (gradExt f) → 0`. -/
theorem exists_approx_relErr_ratio_le {gradExt : B → B} {U : B → B → ℝ} {f : B} {ε : ℝ}
    {g : ℕ → B} (hf : gradExt f ≠ 0) (hε : 0 < ε) (hU : IsApproxErrorBound gradExt U)
    (hTendsto : Tendsto (fun n ↦ U (g n) (gradExt f)) atTop (𝓝 0)) :
    ∃ n : ℕ,
      (1 + ε) * U (g n) (gradExt f) < ε * ‖g n‖ ∧
        relErr (g n) (gradExt f) ≤ ENNReal.ofReal (ε / (1 + ε)) ∧
        (relErr (g n) (gradExt f)).toReal / (1 - (relErr (g n) (gradExt f)).toReal) ≤ ε :=
  (eventually_approx_relErr_ratio_le hf hε hU hTendsto).exists

end ApproxErrorBound

section AdaptiveRepresentations

variable {H B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Stationary-point counterexample on `ℝ` (`quadraticLoss` at `0`, `U g u = ‖g - u‖`,
`g n = 1 / (n + 1)`): `U (g n) 0 → 0` yet `relErr (g n) 0 = 1` for every `n` (so its `ℝ≥0∞` ratio
`r / (1 - r)` is `⊤`), and no `v : ℝ` satisfies `(1 + ε) * U v 0 < ε * ‖v‖`. -/
theorem not_exists_approx_relErr_at_stationary_point :
    let U : ℝ → ℝ → ℝ := fun g u ↦ ‖g - u‖
    let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    IsExtendedFunctionalGradient id quadraticLoss quadraticLoss (gradient quadraticLoss) ∧
      IsApproxErrorBound (gradient quadraticLoss) U ∧
      Tendsto (fun n ↦ U (g n) (gradient quadraticLoss 0)) atTop (𝓝 0) ∧
      (∀ n : ℕ, relErr (g n) (gradient quadraticLoss 0) = 1) ∧
      (∀ (n : ℕ) (ε : ℝ),
        ¬ (relErr (g n) (gradient quadraticLoss 0) /
            (1 - relErr (g n) (gradient quadraticLoss 0)) ≤ ENNReal.ofReal ε)) ∧
      ∀ (v : ℝ) (ε : ℝ), ¬ ((1 + ε) * U v (gradient quadraticLoss 0) < ε * ‖v‖) := by
  intro U g
  have hGrad0 : gradient quadraticLoss 0 = 0 := gradient_quadraticLoss 0
  have hgPos : ∀ n : ℕ, 0 < g n := fun n ↦ by dsimp only [g]; positivity
  have hRelOne : ∀ n : ℕ, relErr (g n) (gradient quadraticLoss 0) = 1 := fun n ↦ by
    have hgn : g n ≠ 0 := (hgPos n).ne'
    rw [hGrad0, relErr_of_ne_zero hgn, sub_zero, div_self (norm_pos_iff.mpr hgn).ne',
      ENNReal.ofReal_one]
  refine ⟨isExtendedFunctionalGradient_id differentiable_quadraticLoss, fun _ _ ↦ le_rfl, ?_,
    hRelOne, fun n ε ↦ ?_, fun v ε ↦ ?_⟩
  · have hEq :
        (fun n : ℕ ↦ U (g n) (gradient quadraticLoss 0)) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n; dsimp only [U, g]; rw [hGrad0, sub_zero, Real.norm_of_nonneg (hgPos n).le]
    rw [hEq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [hRelOne n, tsub_self, ENNReal.div_zero one_ne_zero, top_le_iff]; exact ENNReal.ofReal_ne_top
  · dsimp only [U]; rw [hGrad0, sub_zero, not_lt]; linarith [norm_nonneg v]

/-- Execution trace of adaptive functional gradient descent over `T` outer iterations from `f₀`
with learning rate `η` and tolerance `ε`. -/
structure IsAdaptiveFGDTrace (η ε : ℝ) (gradExt : B → B) (f₀ : B) (T : ℕ)
    (f g : ℕ → B) (U : ℕ → ℝ) : Prop where
  /-- Initial iterate `f 0 = f₀`. -/
  init : f 0 = f₀
  /-- Update `f (t + 1) = f t - η • g t` for `t < T`. -/
  step : ∀ t < T, f (t + 1) = approxFGDStep η (f t) (g t)
  /-- Error upper bound `‖g t - gradExt (f t)‖ ≤ U t` for `t < T`. -/
  error_le : ∀ t < T, ‖g t - gradExt (f t)‖ ≤ U t
  /-- Stopping criterion `(1 + ε) * U t < ε * ‖g t‖` for `t < T`. -/
  stopping : ∀ t < T, (1 + ε) * U t < ε * ‖g t‖

/-- Agreement `f t = approxFGDIterates η f₀ g t` for all `t ≤ T` along an adaptive FGD trace. -/
theorem IsAdaptiveFGDTrace.f_eq_approxFGDIterates {η ε : ℝ} {gradExt : B → B} {f₀ : B} {T : ℕ}
    {f g : ℕ → B} {U : ℕ → ℝ} (hTrace : IsAdaptiveFGDTrace η ε gradExt f₀ T f g U) :
    ∀ t ≤ T, f t = approxFGDIterates η f₀ g t := fun t ht ↦ by
  induction t with
  | zero => exact hTrace.init
  | succ t ih =>
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    rw [hTrace.step t ht_lt, approxFGDIterates_succ, ih ht_lt.le]

/-- Relative error bound for adaptive FGD with `ε ∈ (0, 1)`: `ε / (1 + ε) < 1 / 2` and
`relErr (g t) (gradExt (f t)) ≤ ENNReal.ofReal (ε / (1 + ε))` for all `t < T`. -/
theorem adaptiveFGD_relErr_le {η ε : ℝ} {gradExt : B → B} {f₀ : B} {T : ℕ}
    {f g : ℕ → B} {U : ℕ → ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hTrace : IsAdaptiveFGDTrace η ε gradExt f₀ T f g U) :
    ε / (1 + ε) < 1 / 2 ∧
      ∀ t < T, relErr (g t) (gradExt (f t)) ≤ ENNReal.ofReal (ε / (1 + ε)) := by
  have h1ε : 0 < 1 + ε := by linarith [hε.1]
  refine ⟨(div_lt_div_iff₀ h1ε zero_lt_two).mpr (by linarith [hε.2]), fun t ht ↦ ?_⟩
  exact (relErr_and_ratio_le_of_stopping hε.1 (hTrace.error_le t ht) (hTrace.stopping t ht)).1

private theorem eps_div_one_add_params {K α β ε η : ℝ} (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε_ab : ε < α / β)
    (hη : η < 2 * (α - β * ε) / (K * (3 * ε + 1))) :
    0 ≤ ε / (1 + ε) ∧
      ε / (1 + ε) < min (1 / 2) (α / (α + β)) ∧
      η < 2 * (α - (α + β) * (ε / (1 + ε))) / (K * (2 * (ε / (1 + ε)) + 1)) := by
  have hε₀ : 0 < ε := hε.1
  have h1ε : 0 < 1 + ε := by linarith
  have hHalf : ε / (1 + ε) < 1 / 2 := (div_lt_div_iff₀ h1ε zero_lt_two).mpr (by linarith [hε.2])
  have hAb : ε / (1 + ε) < α / (α + β) := by
    rw [div_lt_div_iff₀ h1ε (by positivity)]; linarith [(lt_div_iff₀ hβ).mp hε_ab]
  have h3ε1 : 3 * ε + 1 ≠ 0 := (by positivity : 0 < 3 * ε + 1).ne'
  have hThresh :
      2 * (α - (α + β) * (ε / (1 + ε))) / (K * (2 * (ε / (1 + ε)) + 1)) =
        2 * (α - β * ε) / (K * (3 * ε + 1)) := by field_simp [h1ε.ne', hK.ne', h3ε1]; ring
  exact ⟨by positivity, lt_min hHalf hAb, hThresh.symm ▸ hη⟩

private theorem trace_relErr_iterates {η ε c : ℝ} {gradExt : B → B} {f₀ : B} {T : ℕ}
    {f g : ℕ → B} {U : ℕ → ℝ} (hTrace : IsAdaptiveFGDTrace η ε gradExt f₀ T f g U)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hc : ε / (1 + ε) ≤ c) :
    ∀ t < T, relErr (g t) (gradExt (approxFGDIterates η f₀ g t)) ≤ ENNReal.ofReal c := by
  intro t ht
  rw [← hTrace.f_eq_approxFGDIterates t ht.le]
  exact ((adaptiveFGD_relErr_le hε hTrace).2 t ht).trans (ENNReal.ofReal_le_ofReal hc)

/-- Tight stationary-point convergence for adaptive FGD using `ε' = ε / (1 + ε)` under
`ε ∈ (0, 1)`, `ε < α / β`, and `0 < η < 2 * (α - β * ε) / (K * (3 * ε + 1))`. -/
theorem adaptiveFGD_stationary_convergence_tight {L : B → ℝ} {gradExt : B → B}
    {K α β L_star ε η : ℝ} {f₀ : B} {T : ℕ} {f g : ℕ → B} {U : ℕ → ℝ}
    (hTrace : IsAdaptiveFGDTrace η ε gradExt f₀ T f g U)
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hLower : ∀ x : B, L_star ≤ L x)
    (hT : 0 < T) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε_ab : ε < α / β)
    (hη₀ : 0 < η) (hη : η < 2 * (α - β * ε) / (K * (3 * ε + 1))) :
    0 < descentRate α β K η (ε / (1 + ε)) ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ ‖gradExt (f t)‖ ^ 2) ≤
        (L f₀ - L_star) / ((T : ℝ) * η * descentRate α β K η (ε / (1 + ε))) := by
  obtain ⟨hε'₀, hε'_min, hη'⟩ := eps_div_one_add_params hK hDesc.2.1 hCompat.2.1 hε hε_ab hη
  obtain ⟨hr_pos, hConv⟩ := convergence_to_stationary_point hSmooth hK hDesc hCompat hLower hT
    hε'₀ hε'_min hη₀ hη' (trace_relErr_iterates hTrace hε le_rfl)
  refine ⟨hr_pos, ?_⟩
  rwa [Finset.inf'_congr _ rfl fun t ht ↦ by
    rw [hTrace.f_eq_approxFGDIterates t (Finset.mem_range.mp ht).le]]

/-- Stationary-point convergence for adaptive FGD stated directly in terms of `ε` under
`ε ∈ (0, 1)`, `ε < min (1 / 2) (α / (α + β))`, and
`0 < η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1))`. -/
theorem adaptiveFGD_stationary_convergence {L : B → ℝ} {gradExt : B → B}
    {K α β L_star ε η : ℝ} {f₀ : B} {T : ℕ} {f g : ℕ → B} {U : ℕ → ℝ}
    (hTrace : IsAdaptiveFGDTrace η ε gradExt f₀ T f g U)
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hLower : ∀ x : B, L_star ≤ L x)
    (hT : 0 < T) (hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1) (hε : ε < min (1 / 2) (α / (α + β)))
    (hη₀ : 0 < η) (hη : η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1))) :
    0 < descentRate α β K η ε ∧
      (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ ‖gradExt (f t)‖ ^ 2) ≤
        (L f₀ - L_star) / ((T : ℝ) * η * descentRate α β K η ε) := by
  have hDivLe : ε / (1 + ε) ≤ ε := div_le_self hε_Ioo.1.le (by linarith [hε_Ioo.1])
  obtain ⟨hr_pos, hConv⟩ := convergence_to_stationary_point hSmooth hK hDesc hCompat hLower hT
    hε_Ioo.1.le hε hη₀ hη (trace_relErr_iterates hTrace hε_Ioo hDivLe)
  refine ⟨hr_pos, ?_⟩
  rwa [Finset.inf'_congr _ rfl fun t ht ↦ by
    rw [hTrace.f_eq_approxFGDIterates t (Finset.mem_range.mp ht).le]]

/-- Tight linear global convergence for adaptive FGD under `IsPolyakLojasiewicz` using
`ε' = ε / (1 + ε)`. -/
theorem adaptiveFGD_global_convergence_tight {ι : H → B} {L : B → ℝ} {gradExt : B → B}
    {K α β μ ε η : ℝ} {f₀ : B} {T : ℕ} {f g : ℕ → B} {U : ℕ → ℝ}
    (hTrace : IsAdaptiveFGDTrace η ε gradExt f₀ T f g U)
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hPL : IsPolyakLojasiewicz ι L μ)
    (hLower : ∀ x : B, sInf (Set.range (L ∘ ι)) ≤ L x)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε_ab : ε < α / β)
    (hη₀ : 0 < η) (hη : η < 2 * (α - β * ε) / (K * (3 * ε + 1))) :
    L (f T) - sInf (Set.range (L ∘ ι)) ≤
      (1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η (ε / (1 + ε))) ^ T *
        (L f₀ - sInf (Set.range (L ∘ ι))) := by
  obtain ⟨hε'₀, hε'_min, hη'⟩ := eps_div_one_add_params hK hDesc.2.1 hCompat.2.1 hε hε_ab hη
  rw [hTrace.f_eq_approxFGDIterates T le_rfl]
  exact convergence_to_global_minimizer hSmooth hK hDesc hCompat hPL hLower
    hε'₀ hε'_min hη₀ hη' (trace_relErr_iterates hTrace hε le_rfl)

/-- Linear global convergence for adaptive FGD under `IsPolyakLojasiewicz` stated directly in terms
of `ε`. -/
theorem adaptiveFGD_global_convergence {ι : H → B} {L : B → ℝ} {gradExt : B → B}
    {K α β μ ε η : ℝ} {f₀ : B} {T : ℕ} {f g : ℕ → B} {U : ℕ → ℝ}
    (hTrace : IsAdaptiveFGDTrace η ε gradExt f₀ T f g U)
    (hSmooth : IsKSmooth L K) (hK : 0 < K) (hDesc : DescendsInBanach L gradExt α)
    (hCompat : IsGradientCompatible L gradExt β) (hPL : IsPolyakLojasiewicz ι L μ)
    (hLower : ∀ x : B, sInf (Set.range (L ∘ ι)) ≤ L x)
    (hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1) (hε : ε < min (1 / 2) (α / (α + β)))
    (hη₀ : 0 < η) (hη : η < 2 * (α - (α + β) * ε) / (K * (2 * ε + 1))) :
    L (f T) - sInf (Set.range (L ∘ ι)) ≤
      (1 - 2 * η * β⁻¹ ^ 2 * μ * descentRate α β K η ε) ^ T *
        (L f₀ - sInf (Set.range (L ∘ ι))) := by
  have hDivLe : ε / (1 + ε) ≤ ε := div_le_self hε_Ioo.1.le (by linarith [hε_Ioo.1])
  rw [hTrace.f_eq_approxFGDIterates T le_rfl]
  exact convergence_to_global_minimizer hSmooth hK hDesc hCompat hPL hLower
    hε_Ioo.1.le hε hη₀ hη (trace_relErr_iterates hTrace hε_Ioo hDivLe)

end AdaptiveRepresentations

/-! ### Appendix A.1.1: Function fitting on $L^2([0, 1]^2)$ -/

section FunctionFitting

/-- The closed unit square `[0, 1]^2` inside `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Real Hilbert space $L^2([0, 1]^2)$ of square-integrable functions on `unitSquare`. -/
abbrev UnitSquareL2 : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict unitSquare)

/-- Lebesgue volume of `unitSquare` in `EuclideanSpace ℝ (Fin 2)` equals `1`. -/
theorem volume_unitSquare : MeasureTheory.volume unitSquare = 1 := by
  have hEq : unitSquare = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc (0 : Fin 2 → ℝ) 1 := by
    ext x
    simp only [mem_unitSquare_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  rw [hEq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    isClosed_Icc.measurableSet.nullMeasurableSet, Real.volume_Icc_pi]
  simp

private theorem restrict_unitSquare_univ_ne_top :
    (MeasureTheory.volume.restrict unitSquare) Set.univ ≠ ∞ := by
  simp [Measure.restrict_apply, volume_unitSquare]

private def unitSquareConstOne : UnitSquareL2 :=
  MeasureTheory.indicatorConstLp 2 MeasurableSet.univ restrict_unitSquare_univ_ne_top (1 : ℝ)

private theorem inner_unitSquareConstOne_self :
    ⟪unitSquareConstOne, unitSquareConstOne⟫_ℝ = 1 := by
  unfold unitSquareConstOne
  rw [MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    MeasurableSet.univ MeasurableSet.univ
    restrict_unitSquare_univ_ne_top restrict_unitSquare_univ_ne_top]
  simp [Measure.real, Measure.restrict_apply, volume_unitSquare]

/-- Nontriviality of `UnitSquareL2` ($L^2([0, 1]^2)$), witnessed by the constant function `1`. -/
theorem nontrivial_unitSquareL2 : Nontrivial UnitSquareL2 :=
  ⟨⟨unitSquareConstOne, 0, fun h0 ↦ by
    have h1 := inner_unitSquareConstOne_self; rw [h0, inner_zero_left] at h1; exact zero_ne_one h1⟩⟩

/-- Function-fitting objective `L_FIT(f) = (1 / 2) * ‖f - fStar‖ ^ 2` on `UnitSquareL2`. -/
def functionFittingLoss (fStar f : UnitSquareL2) : ℝ := (1 / 2) * ‖f - fStar‖ ^ 2

/-- Definitional unfolding of `functionFittingLoss`. -/
theorem functionFittingLoss_def (fStar f : UnitSquareL2) :
    functionFittingLoss fStar f = (1 / 2) * ‖f - fStar‖ ^ 2 := by rfl

/-- Evaluation of `functionFittingLoss fStar f`. -/
@[simp, grind =]
theorem functionFittingLoss_apply (fStar f : UnitSquareL2) :
    functionFittingLoss fStar f = (1 / 2) * ‖f - fStar‖ ^ 2 := by rfl

/-- Hilbert gradient `HasGradientAt (functionFittingLoss fStar) (f - fStar) f` on `UnitSquareL2`. -/
theorem hasGradientAt_functionFittingLoss (fStar f : UnitSquareL2) :
    HasGradientAt (functionFittingLoss fStar) (f - fStar) f := by
  rw [hasGradientAt_iff_tendsto]
  have hEq :
      (fun g : UnitSquareL2 ↦
        ‖g - f‖⁻¹ * ‖functionFittingLoss fStar g - functionFittingLoss fStar f -
          ⟪f - fStar, g - f⟫_ℝ‖) =
        fun g : UnitSquareL2 ↦ (1 / 2) * ‖g - f‖ := by
    ext g
    have hQuad : functionFittingLoss fStar g - functionFittingLoss fStar f -
        ⟪f - fStar, g - f⟫_ℝ = (1 / 2) * ‖g - f‖ ^ 2 := by
      have hSplit : g - fStar = (f - fStar) + (g - f) := by abel
      rw [functionFittingLoss_apply, functionFittingLoss_apply, hSplit, norm_add_sq_real]; ring
    rw [hQuad, Real.norm_of_nonneg (by positivity)]
    by_cases hgf : ‖g - f‖ = 0 <;> [simp [hgf]; field_simp [hgf]]
  rw [hEq]
  have hNorm : Tendsto (fun g : UnitSquareL2 ↦ ‖g - f‖) (𝓝 f) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  simpa only [mul_zero] using hNorm.const_mul (1 / 2 : ℝ)

/-- Fréchet differentiability of `functionFittingLoss fStar` on `UnitSquareL2`. -/
theorem differentiable_functionFittingLoss (fStar : UnitSquareL2) :
    Differentiable ℝ (functionFittingLoss fStar) :=
  fun f ↦ (hasGradientAt_functionFittingLoss fStar f).differentiableAt

/-- Functional gradient identity `gradient (functionFittingLoss fStar) f = f - fStar`. -/
@[simp, grind =]
theorem gradient_functionFittingLoss (fStar f : UnitSquareL2) :
    gradient (functionFittingLoss fStar) f = f - fStar :=
  (hasGradientAt_functionFittingLoss fStar f).gradient

/-- Directional derivative `lineDeriv ℝ (functionFittingLoss fStar) f v = ⟪f - fStar, v⟫_ℝ`. -/
theorem lineDeriv_functionFittingLoss (fStar f v : UnitSquareL2) :
    lineDeriv ℝ (functionFittingLoss fStar) f v = ⟪f - fStar, v⟫_ℝ := by
  rw [lineDeriv_eq_inner_gradient (differentiable_functionFittingLoss fStar f),
    gradient_functionFittingLoss]

/-- Global infimum `sInf (Set.range (functionFittingLoss fStar)) = 0` on `UnitSquareL2`. -/
@[simp, grind =]
theorem sInf_range_functionFittingLoss (fStar : UnitSquareL2) :
    sInf (Set.range (functionFittingLoss fStar)) = 0 := by
  refine IsLeast.csInf_eq ⟨⟨fStar, by simp [functionFittingLoss]⟩, ?_⟩
  rintro _ ⟨f, rfl⟩; rw [functionFittingLoss_apply]; positivity

/-- Smoothness `IsKSmooth (functionFittingLoss fStar) 1` on `UnitSquareL2`. -/
theorem isKSmooth_functionFittingLoss (fStar : UnitSquareL2) :
    IsKSmooth (functionFittingLoss fStar) 1 :=
  ⟨differentiable_functionFittingLoss fStar, fun f f' ↦ by
    rw [functionFittingLoss_apply, functionFittingLoss_apply, fderiv_apply_eq_inner_gradient,
      gradient_functionFittingLoss]
    have hSplit : f - fStar = (f' - fStar) + (f - f') := by abel
    rw [hSplit, norm_add_sq_real]; linarith⟩

/-- Polyak–Łojasiewicz property `IsPolyakLojasiewicz id (functionFittingLoss fStar) 1`. -/
theorem isPolyakLojasiewicz_functionFittingLoss (fStar : UnitSquareL2) :
    IsPolyakLojasiewicz id (functionFittingLoss fStar) 1 := by
  refine ⟨differentiable_functionFittingLoss fStar, inferInstance, zero_lt_one, ⟨0, ?_⟩, fun f ↦ ?_⟩
  · rintro _ ⟨g, rfl⟩; simp only [Function.comp_apply, id_eq, functionFittingLoss_apply]; positivity
  · simp only [Function.comp_id, sInf_range_functionFittingLoss, sub_zero,
      norm_fderiv_eq_norm_gradient, gradient_functionFittingLoss, functionFittingLoss_apply]
    linarith

/-- Joint non-vacuity witness on `UnitSquareL2` ($L^2([0, 1]^2)$) instantiating all convergence and
adaptive-trace hypotheses with strictly positive initial loss and linear convergence to `0`. -/
theorem unitSquareL2_adaptiveFGD_global_convergence_witness (fStar : UnitSquareL2) (T : ℕ) :
    ∃ (f₀ : UnitSquareL2) (f g : ℕ → UnitSquareL2) (U : ℕ → ℝ),
      0 < functionFittingLoss fStar f₀ ∧
      IsExtendedFunctionalGradient id (functionFittingLoss fStar) (functionFittingLoss fStar)
        (gradient (functionFittingLoss fStar)) ∧
      IsKSmooth (functionFittingLoss fStar) 1 ∧
      DescendsInBanach (functionFittingLoss fStar) (gradient (functionFittingLoss fStar)) 1 ∧
      IsGradientCompatible (functionFittingLoss fStar) (gradient (functionFittingLoss fStar)) 1 ∧
      IsPolyakLojasiewicz id (functionFittingLoss fStar) 1 ∧
      IsAdaptiveFGDTrace (1 / 2) (1 / 4) (gradient (functionFittingLoss fStar)) f₀ T f g U ∧
      functionFittingLoss fStar (f T) ≤
        (1 - 2 * (1 / 2 : ℝ) * (1 : ℝ)⁻¹ ^ 2 * 1 *
          descentRate 1 1 1 (1 / 2) ((1 / 4) / (1 + 1 / 4))) ^ T *
          functionFittingLoss fStar f₀ := by
  set f₀ : UnitSquareL2 := fStar + unitSquareConstOne
  set f : ℕ → UnitSquareL2 := fun t ↦ fStar + ((1 / 2 : ℝ) ^ t) • unitSquareConstOne
  set g : ℕ → UnitSquareL2 := fun t ↦ gradient (functionFittingLoss fStar) (f t)
  set U : ℕ → ℝ := fun _ ↦ 0
  have hUnitNorm : ‖unitSquareConstOne‖ = 1 := by
    have hSq : ‖unitSquareConstOne‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_unitSquareConstOne_self, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hSq
  have hf₀Pos : 0 < functionFittingLoss fStar f₀ := by
    dsimp only [f₀]; rw [functionFittingLoss_apply, add_sub_cancel_left, hUnitNorm]; norm_num
  have hTrace :
      IsAdaptiveFGDTrace (1 / 2) (1 / 4) (gradient (functionFittingLoss fStar)) f₀ T f g U := by
    refine ⟨by simp [f, f₀], fun t _ ↦ ?_, fun t _ ↦ by simp [g, U], fun t _ ↦ ?_⟩
    · dsimp only [f, g]
      rw [approxFGDStep_apply, gradient_functionFittingLoss, add_sub_cancel_left, add_sub_assoc]
      congr 1; rw [smul_smul, ← sub_smul, pow_succ]; congr 1; ring
    · dsimp only [f, g, U]
      rw [mul_zero, gradient_functionFittingLoss, add_sub_cancel_left, norm_smul, hUnitNorm,
        mul_one, Real.norm_of_nonneg (by positivity)]
      positivity
  refine ⟨f₀, f, g, U, hf₀Pos,
    isExtendedFunctionalGradient_id (differentiable_functionFittingLoss fStar),
    isKSmooth_functionFittingLoss fStar,
    descendsInBanach_gradient (differentiable_functionFittingLoss fStar),
    isGradientCompatible_gradient (differentiable_functionFittingLoss fStar),
    isPolyakLojasiewicz_functionFittingLoss fStar, hTrace, ?_⟩
  have hLower : ∀ x : UnitSquareL2, sInf (Set.range (functionFittingLoss fStar ∘ id)) ≤
      functionFittingLoss fStar x := fun x ↦ by
    rw [Function.comp_id, sInf_range_functionFittingLoss, functionFittingLoss_apply]; positivity
  simpa only [Function.comp_id, sInf_range_functionFittingLoss, sub_zero] using
    adaptiveFGD_global_convergence_tight hTrace (isKSmooth_functionFittingLoss fStar) zero_lt_one
      (descendsInBanach_gradient (differentiable_functionFittingLoss fStar))
      (isGradientCompatible_gradient (differentiable_functionFittingLoss fStar))
      (isPolyakLojasiewicz_functionFittingLoss fStar) hLower
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)

end FunctionFitting

end Papers.arxiv_2606_16926
