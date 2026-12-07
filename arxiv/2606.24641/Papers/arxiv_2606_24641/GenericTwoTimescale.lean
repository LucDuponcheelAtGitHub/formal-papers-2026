module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24641.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Two-Timescale Discrete-Time Lyapunov Stability

This module proves the generic discrete-time two-timescale Lyapunov decrease theorem for
interconnected slow-fast systems, both in a perturbed form accommodating `O(δ)` equilibrium
manifold mismatch and higher-order Lyapunov error terms and in the exact unperturbed form of
Appendix A of `arXiv:2606.24641`, together with discrete-time exponential stability from quadratic
Lyapunov decay.

## Main declarations

- `Papers.arxiv_2606_24641.genericTwoTimescale_perturbed_lyap_decrease`
- `Papers.arxiv_2606_24641.genericTwoTimescale_lyap_decrease`
- `Papers.arxiv_2606_24641.exp_decay_of_lyap_decrease`
- `Papers.arxiv_2606_24641.exp_decay_of_lyap_norm_decrease`

## Source correspondence

- `1st_sbm_arxiv_subopt_mpc.tex` Appendix A (`sec:generic`, `th:theorem_generic`, L2531–L3005):
  - `genericTwoTimescale_perturbed_lyap_decrease`: perturbed generalization of the composite
    Lyapunov decrease estimate (`eq:deltaV_generic`–`eq:conditions_generic`).
  - `genericTwoTimescale_lyap_decrease`: exact Appendix A theorem (`th:theorem_generic`) with
    uniform boundary-layer constants `b₁, b₂, b₃ > 0`.
  - `exp_decay_of_lyap_decrease`, `exp_decay_of_lyap_norm_decrease`: exponential stability on a
    forward-invariant set from quadratic Lyapunov bounds and one-step contraction.

## Formalization notes

In `th:theorem_generic` of `arXiv:2606.24641v2`, the boundary-layer constants `b₁, b₂, b₃ > 0` are
formally quantified uniformly over `δ ∈ (0, δ_bar₂)` (hoisted outside `∀ δ`); see
`Papers/arxiv_2606_24641/README.md` (`## Formalization Notes`). In the proof of
`th:theorem_generic`, the linear cross-term coefficient `k₁` from the slow increment bound is
`c₄ * L_f` (rather than `c₄ * L_f_tilde`). All results in this module are proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2606_24641

/-! ### 1. Perturbed and Exact Generic Two-Timescale Lyapunov Decrease -/

section GenericTwoTimescale

/-- Pure algebraic step-size threshold yielding positive definiteness of the two-timescale
`2 × 2` Lyapunov quadratic form `Q(δ)` via the Sylvester criterion. -/
private theorem twoTimescale_sylvester_threshold
    {c₃ b₃ δ_min k_x2 k_uv1 k_uv2 k_v1 k_v2 : ℝ}
    (hc₃ : 0 < c₃) (hb₃ : 0 < b₃) (hδ_min : 0 < δ_min)
    (hk_x2 : 0 ≤ k_x2) (hk_uv1 : 0 ≤ k_uv1) (hk_uv2 : 0 ≤ k_uv2)
    (hk_v1 : 0 ≤ k_v1) (hk_v2 : 0 ≤ k_v2) :
    ∃ δ_bar > 0, δ_bar ≤ δ_min ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar →
        ∃ lam > 0, ∀ u v : ℝ,
          lam * (u ^ 2 + v ^ 2) ≤
            (δ * c₃ - δ ^ 2 * k_x2) * u ^ 2 -
              (δ * k_uv1 + δ ^ 2 * k_uv2) * u * v +
              (b₃ - δ * k_v1 - δ ^ 2 * k_v2) * v ^ 2 := by
  let δ_a : ℝ := c₃ / (2 * (k_x2 + 1))
  let δ_d : ℝ := b₃ / (2 * (k_v1 + k_v2 + 1))
  let δ_det : ℝ := (c₃ * b₃) / ((k_uv1 + k_uv2) ^ 2 + 1)
  have hδ_a : 0 < δ_a := by positivity
  have hδ_d : 0 < δ_d := by positivity
  have hδ_det : 0 < δ_det := by positivity
  let δ_bar : ℝ := min δ_min (min 1 (min δ_a (min δ_d δ_det)))
  have hδ_bar_pos : 0 < δ_bar :=
    lt_min hδ_min (lt_min zero_lt_one (lt_min hδ_a (lt_min hδ_d hδ_det)))
  refine ⟨δ_bar, hδ_bar_pos, min_le_left _ _, fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ_rest : δ < min 1 (min δ_a (min δ_d δ_det)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_rest (min_le_left _ _)
  have hδ_lt_a : δ < δ_a := lt_of_lt_of_le hδ_rest ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_d : δ < δ_d :=
    lt_of_lt_of_le hδ_rest ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_lt_det : δ < δ_det :=
    lt_of_lt_of_le hδ_rest
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_lt_one]
  let a : ℝ := δ * c₃ - δ ^ 2 * k_x2
  let b : ℝ := -(δ * k_uv1 + δ ^ 2 * k_uv2) / 2
  let d : ℝ := b₃ - δ * k_v1 - δ ^ 2 * k_v2
  have ha_lower : δ * (c₃ / 2) < a := by
    have hden : 0 < 2 * (k_x2 + 1) := by positivity
    have hmul : δ * (2 * (k_x2 + 1)) < c₃ := (lt_div_iff₀ hden).mp hδ_lt_a
    have h1 : δ * k_x2 < c₃ / 2 := by linarith only [hmul, hδ_pos]
    have h2 : δ * (δ * k_x2) < δ * (c₃ / 2) := mul_lt_mul_of_pos_left h1 hδ_pos
    have hsq : δ ^ 2 * k_x2 = δ * (δ * k_x2) := by ring
    dsimp only [a]
    linarith only [h2, hsq]
  have ha_pos : 0 < a := lt_trans (by positivity) ha_lower
  have hd_lower : b₃ / 2 < d := by
    have hden : 0 < 2 * (k_v1 + k_v2 + 1) := by positivity
    have hmul : δ * (2 * (k_v1 + k_v2 + 1)) < b₃ := (lt_div_iff₀ hden).mp hδ_lt_d
    have h1 : δ * (k_v1 + k_v2) < b₃ / 2 := by linarith only [hmul, hδ_pos]
    have h2 : δ ^ 2 * k_v2 ≤ δ * k_v2 := mul_le_mul_of_nonneg_right hδ_sq_le hk_v2
    dsimp only [d]
    linarith only [h1, h2]
  have hdet : b ^ 2 < a * d := by
    have hb2 : δ ^ 2 * k_uv2 ≤ δ * k_uv2 := mul_le_mul_of_nonneg_right hδ_sq_le hk_uv2
    have hb_le : δ * k_uv1 + δ ^ 2 * k_uv2 ≤ δ * (k_uv1 + k_uv2) := by linarith only [hb2]
    have hb_nonneg : 0 ≤ δ * k_uv1 + δ ^ 2 * k_uv2 := by positivity
    have hsq : (δ * k_uv1 + δ ^ 2 * k_uv2) ^ 2 ≤ (δ * (k_uv1 + k_uv2)) ^ 2 :=
      sq_le_sq' (by linarith only [hb_nonneg, hb_le]) hb_le
    have hb_eq : b ^ 2 = (δ * k_uv1 + δ ^ 2 * k_uv2) ^ 2 / 4 := by dsimp only [b]; ring
    have hb_sq_le : b ^ 2 ≤ (δ * (k_uv1 + k_uv2)) ^ 2 / 4 := by linarith only [hsq, hb_eq]
    have hden : 0 < (k_uv1 + k_uv2) ^ 2 + 1 := by positivity
    have hmul : δ * ((k_uv1 + k_uv2) ^ 2 + 1) < c₃ * b₃ := (lt_div_iff₀ hden).mp hδ_lt_det
    have hstep : δ * (k_uv1 + k_uv2) ^ 2 < c₃ * b₃ := by linarith only [hmul, hδ_pos]
    have hstep' : (δ / 4) * (δ * (k_uv1 + k_uv2) ^ 2) < (δ / 4) * (c₃ * b₃) :=
      mul_lt_mul_of_pos_left hstep (by positivity)
    have hmid_lhs : (δ * (k_uv1 + k_uv2)) ^ 2 / 4 = (δ / 4) * (δ * (k_uv1 + k_uv2) ^ 2) := by ring
    have hmid_rhs : δ * (c₃ / 2) * (b₃ / 2) = (δ / 4) * (c₃ * b₃) := by ring
    have hmid : (δ * (k_uv1 + k_uv2)) ^ 2 / 4 < δ * (c₃ / 2) * (b₃ / 2) := by
      linarith only [hstep', hmid_lhs, hmid_rhs]
    have hprod : δ * (c₃ / 2) * (b₃ / 2) < a * d :=
      mul_lt_mul'' ha_lower hd_lower (by positivity) (by positivity)
    exact lt_of_le_of_lt hb_sq_le (lt_trans hmid hprod)
  obtain ⟨lam, hlam_pos, hquad⟩ := quadForm_ge_of_sylvester_pos ha_pos hdet
  refine ⟨lam, hlam_pos, fun u v ↦ ?_⟩
  have hq := hquad u v
  have hrhs : a * u ^ 2 + 2 * b * u * v + d * v ^ 2 =
      (δ * c₃ - δ ^ 2 * k_x2) * u ^ 2 - (δ * k_uv1 + δ ^ 2 * k_uv2) * u * v +
        (b₃ - δ * k_v1 - δ ^ 2 * k_v2) * v ^ 2 := by
    dsimp only [a, b, d]
    ring
  linarith only [hq, hrhs]

/-- Generic discrete-time two-timescale composite Lyapunov decrease under bounded `O(δ)`
equilibrium-manifold perturbation `c_eq` and higher-order descent remainders
`c_err_x, c_err_ψ, c_err_w`.

For sufficiently small `δ > 0` (bounded by `min δ_bar₁ (min δ_bar₂ (min δ_bar₃ δ_bar₄))`), the
composite Lyapunov function `V(x, y) := W x + U (y - eq x)` decreases strictly quadratically in
`‖x - xStar‖` and `‖y - eq x‖` along one step of `(slow, fast)` on `domX0 × domY`. Note that
`slow xStar (eq xStar) δ = xStar` on `(0, δ_bar₁)` is already implied by `hslow_red` at `xStar`,
and `U 0 = 0`, `W xStar = 0` follow from `hU_bounds`, `hW_bounds` without positivity of
`b₁, b₂, c₁, c₂`. -/
theorem genericTwoTimescale_perturbed_lyap_decrease
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {domX0 : Set E} {domY : Set F}
    {slow : E → F → ℝ → E} {fast : E → F → ℝ → F} {eq : E → F} {xStar : E}
    {U : F → ℝ} {U_grad : F → F} {W : E → ℝ} {W_grad : E → E}
    {L_eq L_f L_G L_f_tilde : ℝ}
    {b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℝ}
    {δ_bar₁ δ_bar₂ δ_bar₃ δ_bar₄ : ℝ}
    {c_eq c_err_x c_err_ψ c_err_w : ℝ}
    (hL_eq : 0 ≤ L_eq) (hL_f : 0 ≤ L_f) (hL_G : 0 ≤ L_G) (hL_f_tilde : 0 ≤ L_f_tilde)
    (hb₃ : 0 < b₃) (hb₄ : 0 ≤ b₄)
    (hc₃ : 0 < c₃) (hc₄ : 0 ≤ c₄)
    (hδ₁ : 0 < δ_bar₁) (hδ₂ : 0 < δ_bar₂) (hδ₃ : 0 < δ_bar₃) (hδ₄ : 0 < δ_bar₄)
    (hc_eq : 0 ≤ c_eq) (hc_err_x : 0 ≤ c_err_x) (hc_err_ψ : 0 ≤ c_err_ψ) (hc_err_w : 0 ≤ c_err_w)
    (heq_mem : ∀ ⦃x : E⦄, x ∈ domX0 → eq x ∈ domY)
    (heq_lip : ∀ ⦃x x' : E⦄, x ∈ domX0 → x' ∈ domX0 → ‖eq x - eq x'‖ ≤ L_eq * ‖x - x'‖)
    (hxStar_mem : xStar ∈ domX0)
    (hfast_eq : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ‖fast x (eq x) δ - eq x‖ ≤ c_eq * δ * ‖x - xStar‖)
    (hslow_lip : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃y y' : F⦄, y ∈ domY → y' ∈ domY → ‖slow x y δ - slow x y' δ‖ ≤ δ * L_f * ‖y - y'‖)
    (hfast_lip : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃y y' : F⦄, y ∈ domY → y' ∈ domY → ‖fast x y δ - fast x y' δ‖ ≤ L_G * ‖y - y'‖)
    (hslow_red : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ‖slow x (eq x) δ - x‖ ≤ δ * L_f_tilde * ‖x - xStar‖)
    (hU_nonneg : ∀ ψ : F, 0 ≤ U ψ)
    (hU_deriv : ∀ ψ : F, HasFDerivAt U (innerSL ℝ (U_grad ψ)) ψ)
    (hU_grad_lip : ∀ ψ ψ' : F, ‖U_grad ψ - U_grad ψ'‖ ≤ b₄ * ‖ψ - ψ'‖)
    (hU_bounds : ∀ ⦃x : E⦄, x ∈ domX0 → ∀ ⦃ψ : F⦄, ψ + eq x ∈ domY →
      b₁ * ‖ψ‖ ^ 2 ≤ U ψ ∧ U ψ ≤ b₂ * ‖ψ‖ ^ 2)
    (hU_descent : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₂ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃ψ : F⦄, ψ + eq x ∈ domY →
        U (fast x (ψ + eq x) δ - eq x) - U ψ ≤
          -b₃ * ‖ψ‖ ^ 2 + c_err_x * δ ^ 2 * ‖x - xStar‖ ^ 2 + c_err_ψ * δ * ‖ψ‖ ^ 2)
    (hW_nonneg : ∀ x : E, 0 ≤ W x)
    (hW_deriv : ∀ x : E, HasFDerivAt W (innerSL ℝ (W_grad x)) x)
    (hW_grad_lip : ∀ x x' : E, ‖W_grad x - W_grad x'‖ ≤ c₄ * ‖x - x'‖)
    (hW_bounds : ∀ ⦃x : E⦄, x ∈ domX0 →
      c₁ * ‖x - xStar‖ ^ 2 ≤ W x ∧ W x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hW_descent : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₃ → ∀ ⦃x : E⦄, x ∈ domX0 →
      W (slow x (eq x) δ) - W x ≤ -δ * c₃ * ‖x - xStar‖ ^ 2 + c_err_w * δ ^ 2 * ‖x - xStar‖ ^ 2)
    (hslow_mem : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₄ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃y : F⦄, y ∈ domY → slow x y δ ∈ domX0) :
    ∃ δ_bar > 0, δ_bar ≤ min δ_bar₁ (min δ_bar₂ (min δ_bar₃ δ_bar₄)) ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar → ∃ lam > 0,
        ∀ ⦃x : E⦄, x ∈ domX0 → ∀ ⦃y : F⦄, y ∈ domY →
          W (slow x y δ) + U (fast x y δ - eq (slow x y δ)) - W x - U (y - eq x) ≤
            -lam * (‖x - xStar‖ ^ 2 + ‖y - eq x‖ ^ 2) := by
  have hU0 : U 0 = 0 := by
    have hmem0 : (0 : F) + eq xStar ∈ domY := by simpa using heq_mem hxStar_mem
    have hbd := hU_bounds hxStar_mem hmem0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hbd
    linarith only [hbd.1, hbd.2]
  have hW0 : W xStar = 0 := by
    have hbd := hW_bounds hxStar_mem
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hbd
    linarith only [hbd.1, hbd.2]
  have hU_diff : ∀ ψ ψ' : F, |U ψ - U ψ'| ≤ (b₄ / 2) * ‖ψ - ψ'‖ * (‖ψ‖ + ‖ψ'‖) := by
    intro ψ ψ'
    have h := (abs_sub_le_of_fderiv_lipschitz_min hb₄ hU_nonneg hU0 hU_deriv hU_grad_lip ψ ψ').2
    simpa only [sub_zero] using h
  have hW_diff : ∀ x x' : E,
      |W x - W x'| ≤ (c₄ / 2) * ‖x - x'‖ * (‖x - xStar‖ + ‖x' - xStar‖) :=
    fun x x' ↦ (abs_sub_le_of_fderiv_lipschitz_min hc₄ hW_nonneg hW0 hW_deriv hW_grad_lip x x').2
  -- Aggregate nonnegative quadratic-form error coefficients
  let A : ℝ := L_eq * L_f_tilde
  let B : ℝ := L_eq * L_f
  have hA : 0 ≤ A := mul_nonneg hL_eq hL_f_tilde
  have hB : 0 ≤ B := mul_nonneg hL_eq hL_f
  let k_x2 : ℝ := c_err_w + c_err_x + (b₄ / 2) * A ^ 2 + b₄ * A * c_eq
  let k_uv1 : ℝ := c₄ * L_f + b₄ * A * L_G
  let k_uv2 : ℝ := c₄ * L_f * L_f_tilde + b₄ * A * B + b₄ * B * c_eq
  let k_v1 : ℝ := c_err_ψ + b₄ * B * L_G
  let k_v2 : ℝ := (c₄ / 2) * L_f ^ 2 + (b₄ / 2) * B ^ 2
  have hk_x2 : 0 ≤ k_x2 := by positivity
  have hk_uv1 : 0 ≤ k_uv1 := by positivity
  have hk_uv2 : 0 ≤ k_uv2 := by positivity
  have hk_v1 : 0 ≤ k_v1 := by positivity
  have hk_v2 : 0 ≤ k_v2 := by positivity
  let δ_min : ℝ := min δ_bar₁ (min δ_bar₂ (min δ_bar₃ δ_bar₄))
  have hδ_min : 0 < δ_min := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄))
  obtain ⟨δ_bar, hδ_bar_pos, hδ_bar_le, hsylv⟩ :=
    twoTimescale_sylvester_threshold hc₃ hb₃ hδ_min hk_x2 hk_uv1 hk_uv2 hk_v1 hk_v2
  refine ⟨δ_bar, hδ_bar_pos, hδ_bar_le, fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ_lt_min : δ < δ_min := lt_of_lt_of_le hδ_lt hδ_bar_le
  have hδ_lt1 : δ < δ_bar₁ := lt_of_lt_of_le hδ_lt_min (min_le_left _ _)
  have hδ_lt2 : δ < δ_bar₂ :=
    lt_of_lt_of_le hδ_lt_min ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt3 : δ < δ_bar₃ :=
    lt_of_lt_of_le hδ_lt_min
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_lt4 : δ < δ_bar₄ :=
    lt_of_lt_of_le hδ_lt_min
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨lam, hlam_pos, hquad⟩ := hsylv hδ_pos hδ_lt
  refine ⟨lam, hlam_pos, fun x hx y hy ↦ ?_⟩
  let u : ℝ := ‖x - xStar‖
  let ψ : F := y - eq x
  let v : ℝ := ‖ψ‖
  let x_plus : E := slow x y δ
  let x_red : E := slow x (eq x) δ
  let y_plus : F := fast x y δ
  let Δeq : F := eq x - eq x_plus
  let w : F := y_plus - eq x
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have heqx_mem : eq x ∈ domY := heq_mem hx
  have hx_plus_mem : x_plus ∈ domX0 := hslow_mem hδ_pos hδ_lt4 hx hy
  have hψ_add : ψ + eq x = y := sub_add_cancel y (eq x)
  have hψ_mem : ψ + eq x ∈ domY := hψ_add ▸ hy
  -- Norm bounds on slow increments
  have hdiff_slow : ‖x_plus - x_red‖ ≤ δ * L_f * v :=
    hslow_lip hδ_pos hδ_lt1 hx hy heqx_mem
  have hred_step : ‖x_red - x‖ ≤ δ * L_f_tilde * u :=
    hslow_red hδ_pos hδ_lt1 hx
  have hx_red_dist : ‖x_red - xStar‖ ≤ (1 + δ * L_f_tilde) * u := by
    calc ‖x_red - xStar‖
      _ = ‖(x_red - x) + (x - xStar)‖ := by congr 1; abel
      _ ≤ ‖x_red - x‖ + ‖x - xStar‖ := norm_add_le _ _
      _ ≤ δ * L_f_tilde * u + u := by linarith only [hred_step]
      _ = (1 + δ * L_f_tilde) * u := by ring
  have hx_plus_dist : ‖x_plus - xStar‖ ≤ (1 + δ * L_f_tilde) * u + δ * L_f * v := by
    calc ‖x_plus - xStar‖
      _ = ‖(x_plus - x_red) + (x_red - xStar)‖ := by congr 1; abel
      _ ≤ ‖x_plus - x_red‖ + ‖x_red - xStar‖ := norm_add_le _ _
      _ ≤ δ * L_f * v + (1 + δ * L_f_tilde) * u := by linarith only [hdiff_slow, hx_red_dist]
      _ = (1 + δ * L_f_tilde) * u + δ * L_f * v := by ring
  -- Bound on ΔW = W(slow x y δ) - W x
  have hΔW : W x_plus - W x ≤
      (-δ * c₃ + c_err_w * δ ^ 2) * u ^ 2 +
        (δ * (c₄ * L_f) + δ ^ 2 * (c₄ * L_f * L_f_tilde)) * u * v +
        δ ^ 2 * ((c₄ / 2) * L_f ^ 2) * v ^ 2 := by
    have h1 : W x_red - W x ≤ -δ * c₃ * u ^ 2 + c_err_w * δ ^ 2 * u ^ 2 :=
      hW_descent hδ_pos hδ_lt3 hx
    have h2 : W x_plus - W x_red ≤
        (c₄ / 2) * (δ * L_f * v) * (2 * (1 + δ * L_f_tilde) * u + δ * L_f * v) := by
      have habs := (abs_le.mp (hW_diff x_plus x_red)).2
      have hsum : ‖x_plus - xStar‖ + ‖x_red - xStar‖ ≤
          2 * (1 + δ * L_f_tilde) * u + δ * L_f * v := by
        linarith only [hx_plus_dist, hx_red_dist]
      have hprod1 : (c₄ / 2) * ‖x_plus - x_red‖ ≤ (c₄ / 2) * (δ * L_f * v) :=
        mul_le_mul_of_nonneg_left hdiff_slow (by positivity)
      have hprod2 : (c₄ / 2) * ‖x_plus - x_red‖ * (‖x_plus - xStar‖ + ‖x_red - xStar‖) ≤
          (c₄ / 2) * (δ * L_f * v) * (2 * (1 + δ * L_f_tilde) * u + δ * L_f * v) :=
        mul_le_mul hprod1 hsum (by positivity) (by positivity)
      exact habs.trans hprod2
    have halg :
        (-δ * c₃ * u ^ 2 + c_err_w * δ ^ 2 * u ^ 2) +
            (c₄ / 2) * (δ * L_f * v) * (2 * (1 + δ * L_f_tilde) * u + δ * L_f * v) =
          (-δ * c₃ + c_err_w * δ ^ 2) * u ^ 2 +
            (δ * (c₄ * L_f) + δ ^ 2 * (c₄ * L_f * L_f_tilde)) * u * v +
            δ ^ 2 * ((c₄ / 2) * L_f ^ 2) * v ^ 2 := by ring
    linarith only [h1, h2, halg]
  -- Norm bounds on Δeq and w = fast x y δ - eq x
  have hΔeq_norm : ‖Δeq‖ ≤ δ * (A * u + B * v) := by
    have hstep : ‖x_plus - x‖ ≤ δ * L_f_tilde * u + δ * L_f * v := by
      calc ‖x_plus - x‖
        _ = ‖(x_plus - x_red) + (x_red - x)‖ := by congr 1; abel
        _ ≤ ‖x_plus - x_red‖ + ‖x_red - x‖ := norm_add_le _ _
        _ ≤ δ * L_f * v + δ * L_f_tilde * u := by linarith only [hdiff_slow, hred_step]
        _ = δ * L_f_tilde * u + δ * L_f * v := by ring
    calc ‖Δeq‖
      _ ≤ L_eq * ‖x - x_plus‖ := heq_lip hx hx_plus_mem
      _ = L_eq * ‖x_plus - x‖ := by rw [norm_sub_rev]
      _ ≤ L_eq * (δ * L_f_tilde * u + δ * L_f * v) := mul_le_mul_of_nonneg_left hstep hL_eq
      _ = δ * (A * u + B * v) := by dsimp only [A, B]; ring
  have hw_norm : ‖w‖ ≤ c_eq * δ * u + L_G * v := by
    have hlip : ‖fast x y δ - fast x (eq x) δ‖ ≤ L_G * v :=
      hfast_lip hδ_pos hδ_lt1 hx hy heqx_mem
    have heq0 : ‖fast x (eq x) δ - eq x‖ ≤ c_eq * δ * u :=
      hfast_eq hδ_pos hδ_lt1 hx
    calc ‖w‖
      _ = ‖(fast x y δ - fast x (eq x) δ) + (fast x (eq x) δ - eq x)‖ := by
          dsimp only [w, y_plus]; congr 1; abel
      _ ≤ ‖fast x y δ - fast x (eq x) δ‖ + ‖fast x (eq x) δ - eq x‖ := norm_add_le _ _
      _ ≤ L_G * v + c_eq * δ * u := by linarith only [hlip, heq0]
      _ = c_eq * δ * u + L_G * v := by ring
  -- Bound on ΔU = U(fast x y δ - eq (slow x y δ)) - U(y - eq x)
  have hΔU : U (y_plus - eq x_plus) - U ψ ≤
      δ ^ 2 * (c_err_x + (b₄ / 2) * A ^ 2 + b₄ * A * c_eq) * u ^ 2 +
        (δ * (b₄ * A * L_G) + δ ^ 2 * (b₄ * A * B + b₄ * B * c_eq)) * u * v +
        (-b₃ + δ * (c_err_ψ + b₄ * B * L_G) + δ ^ 2 * ((b₄ / 2) * B ^ 2)) * v ^ 2 := by
    have h1 : U w - U ψ ≤ -b₃ * v ^ 2 + c_err_x * δ ^ 2 * u ^ 2 + c_err_ψ * δ * v ^ 2 := by
      have hdesc := hU_descent hδ_pos hδ_lt2 hx hψ_mem
      simpa only [hψ_add] using hdesc
    have hsplit : y_plus - eq x_plus = w + Δeq := by dsimp only [w, Δeq]; abel
    have h2 : U (y_plus - eq x_plus) - U w ≤
        (b₄ / 2) * ‖Δeq‖ ^ 2 + b₄ * ‖Δeq‖ * ‖w‖ := by
      rw [hsplit]
      have habs := (abs_le.mp (hU_diff (w + Δeq) w)).2
      have hsub_eq : (w + Δeq) - w = Δeq := add_sub_cancel_left w Δeq
      rw [hsub_eq] at habs
      have htri : ‖w + Δeq‖ + ‖w‖ ≤ 2 * ‖w‖ + ‖Δeq‖ := by linarith only [norm_add_le w Δeq]
      have hmul : (b₄ / 2) * ‖Δeq‖ * (‖w + Δeq‖ + ‖w‖) ≤
          (b₄ / 2) * ‖Δeq‖ * (2 * ‖w‖ + ‖Δeq‖) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
      have hexp : (b₄ / 2) * ‖Δeq‖ * (2 * ‖w‖ + ‖Δeq‖) =
          (b₄ / 2) * ‖Δeq‖ ^ 2 + b₄ * ‖Δeq‖ * ‖w‖ := by ring
      linarith only [habs, hmul, hexp]
    have hbound_nonneg : 0 ≤ δ * (A * u + B * v) := by positivity
    have hsq : ‖Δeq‖ ^ 2 ≤ (δ * (A * u + B * v)) ^ 2 :=
      sq_le_sq' (by linarith only [norm_nonneg Δeq, hbound_nonneg]) hΔeq_norm
    have hcross : ‖Δeq‖ * ‖w‖ ≤ (δ * (A * u + B * v)) * (c_eq * δ * u + L_G * v) :=
      mul_le_mul hΔeq_norm hw_norm (norm_nonneg w) hbound_nonneg
    have hm1 : (b₄ / 2) * ‖Δeq‖ ^ 2 ≤ (b₄ / 2) * (δ * (A * u + B * v)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hm2 : b₄ * (‖Δeq‖ * ‖w‖) ≤
        b₄ * ((δ * (A * u + B * v)) * (c_eq * δ * u + L_G * v)) :=
      mul_le_mul_of_nonneg_left hcross hb₄
    have hexpand :
        (-b₃ * v ^ 2 + c_err_x * δ ^ 2 * u ^ 2 + c_err_ψ * δ * v ^ 2) +
            ((b₄ / 2) * (δ * (A * u + B * v)) ^ 2 +
              b₄ * ((δ * (A * u + B * v)) * (c_eq * δ * u + L_G * v))) =
          δ ^ 2 * (c_err_x + (b₄ / 2) * A ^ 2 + b₄ * A * c_eq) * u ^ 2 +
            (δ * (b₄ * A * L_G) + δ ^ 2 * (b₄ * A * B + b₄ * B * c_eq)) * u * v +
            (-b₃ + δ * (c_err_ψ + b₄ * B * L_G) + δ ^ 2 * ((b₄ / 2) * B ^ 2)) * v ^ 2 := by ring
    have hmul_assoc : b₄ * ‖Δeq‖ * ‖w‖ = b₄ * (‖Δeq‖ * ‖w‖) := mul_assoc _ _ _
    linarith only [h1, h2, hm1, hm2, hexpand, hmul_assoc]
  -- Combine ΔW and ΔU into the negative quadratic form and apply Sylvester lower bound
  have hcomb :
      ((-δ * c₃ + c_err_w * δ ^ 2) * u ^ 2 +
          (δ * (c₄ * L_f) + δ ^ 2 * (c₄ * L_f * L_f_tilde)) * u * v +
          δ ^ 2 * ((c₄ / 2) * L_f ^ 2) * v ^ 2) +
        (δ ^ 2 * (c_err_x + (b₄ / 2) * A ^ 2 + b₄ * A * c_eq) * u ^ 2 +
          (δ * (b₄ * A * L_G) + δ ^ 2 * (b₄ * A * B + b₄ * B * c_eq)) * u * v +
          (-b₃ + δ * (c_err_ψ + b₄ * B * L_G) + δ ^ 2 * ((b₄ / 2) * B ^ 2)) * v ^ 2) =
        -((δ * c₃ - δ ^ 2 * k_x2) * u ^ 2 - (δ * k_uv1 + δ ^ 2 * k_uv2) * u * v +
          (b₃ - δ * k_v1 - δ ^ 2 * k_v2) * v ^ 2) := by
    dsimp only [k_x2, k_uv1, k_uv2, k_v1, k_v2]
    ring
  have hq := hquad u v
  linarith only [hΔW, hΔU, hcomb, hq]

/-- Generic discrete-time two-timescale Lyapunov decrease theorem for an interconnected slow-fast
system with exact fast equilibrium manifold `fast x (eq x) δ = eq x` and uniform boundary-layer
quadratic Lyapunov constants `b₁, b₂, b₃`. -/
theorem genericTwoTimescale_lyap_decrease
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {domX0 : Set E} {domY : Set F}
    {slow : E → F → ℝ → E} {fast : E → F → ℝ → F} {eq : E → F} {xStar : E}
    {U : F → ℝ} {U_grad : F → F} {W : E → ℝ} {W_grad : E → E}
    {L_eq L_f L_G L_f_tilde : ℝ}
    {b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℝ}
    {δ_bar₁ δ_bar₂ δ_bar₃ δ_bar₄ : ℝ}
    (hL_eq : 0 < L_eq) (hL_f : 0 < L_f) (hL_G : 0 < L_G) (hL_f_tilde : 0 < L_f_tilde)
    (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hδ₁ : 0 < δ_bar₁) (hδ₂ : 0 < δ_bar₂) (hδ₃ : 0 < δ_bar₃) (hδ₄ : 0 < δ_bar₄)
    (heq_mem : ∀ ⦃x : E⦄, x ∈ domX0 → eq x ∈ domY)
    (heq_lip : ∀ ⦃x x' : E⦄, x ∈ domX0 → x' ∈ domX0 → ‖eq x - eq x'‖ ≤ L_eq * ‖x - x'‖)
    (hxStar_mem : xStar ∈ domX0)
    (hfast_eq : ∀ ⦃δ : ℝ⦄, 0 < δ → ∀ ⦃x : E⦄, x ∈ domX0 → fast x (eq x) δ = eq x)
    (hslow_lip : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃y y' : F⦄, y ∈ domY → y' ∈ domY → ‖slow x y δ - slow x y' δ‖ ≤ δ * L_f * ‖y - y'‖)
    (hfast_lip : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃y y' : F⦄, y ∈ domY → y' ∈ domY → ‖fast x y δ - fast x y' δ‖ ≤ L_G * ‖y - y'‖)
    (hslow_red : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₁ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ‖slow x (eq x) δ - x‖ ≤ δ * L_f_tilde * ‖x - xStar‖)
    (hU_nonneg : ∀ ψ : F, 0 ≤ U ψ)
    (hU_deriv : ∀ ψ : F, HasFDerivAt U (innerSL ℝ (U_grad ψ)) ψ)
    (hU_grad_lip : ∀ ψ ψ' : F, ‖U_grad ψ - U_grad ψ'‖ ≤ b₄ * ‖ψ - ψ'‖)
    (hU_bounds : ∀ ⦃x : E⦄, x ∈ domX0 → ∀ ⦃ψ : F⦄, ψ + eq x ∈ domY →
      b₁ * ‖ψ‖ ^ 2 ≤ U ψ ∧ U ψ ≤ b₂ * ‖ψ‖ ^ 2)
    (hU_descent : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₂ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃ψ : F⦄, ψ + eq x ∈ domY → U (fast x (ψ + eq x) δ - eq x) - U ψ ≤ -b₃ * ‖ψ‖ ^ 2)
    (hW_nonneg : ∀ x : E, 0 ≤ W x)
    (hW_deriv : ∀ x : E, HasFDerivAt W (innerSL ℝ (W_grad x)) x)
    (hW_grad_lip : ∀ x x' : E, ‖W_grad x - W_grad x'‖ ≤ c₄ * ‖x - x'‖)
    (hW_bounds : ∀ ⦃x : E⦄, x ∈ domX0 →
      c₁ * ‖x - xStar‖ ^ 2 ≤ W x ∧ W x ≤ c₂ * ‖x - xStar‖ ^ 2)
    (hW_descent : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₃ → ∀ ⦃x : E⦄, x ∈ domX0 →
      W (slow x (eq x) δ) - W x ≤ -δ * c₃ * ‖x - xStar‖ ^ 2)
    (hslow_mem : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₄ → ∀ ⦃x : E⦄, x ∈ domX0 →
      ∀ ⦃y : F⦄, y ∈ domY → slow x y δ ∈ domX0) :
    ∃ δ_bar > 0, δ_bar ≤ min δ_bar₁ (min δ_bar₂ (min δ_bar₃ δ_bar₄)) ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar → ∃ lam > 0,
        ∀ ⦃x : E⦄, x ∈ domX0 → ∀ ⦃y : F⦄, y ∈ domY →
          W (slow x y δ) + U (fast x y δ - eq (slow x y δ)) - W x - U (y - eq x) ≤
            -lam * (‖x - xStar‖ ^ 2 + ‖y - eq x‖ ^ 2) :=
  genericTwoTimescale_perturbed_lyap_decrease
    hL_eq.le hL_f.le hL_G.le hL_f_tilde.le
    hb₃ hb₄.le hc₃ hc₄.le
    hδ₁ hδ₂ hδ₃ hδ₄
    le_rfl le_rfl le_rfl le_rfl
    heq_mem heq_lip hxStar_mem
    (fun δ hδ _ x hx ↦ by rw [hfast_eq hδ hx, sub_self, norm_zero]; ring_nf; exact le_rfl)
    hslow_lip hfast_lip hslow_red
    hU_nonneg hU_deriv hU_grad_lip hU_bounds
    (fun δ hδ hδ2 x hx ψ hψ ↦ by
      have h := hU_descent hδ hδ2 hx hψ
      linarith)
    hW_nonneg hW_deriv hW_grad_lip hW_bounds
    (fun δ hδ hδ3 x hx ↦ by
      have h := hW_descent hδ hδ3 hx
      linarith)
    hslow_mem

end GenericTwoTimescale

/-! ### 2. Discrete-Time Exponential Stability from Quadratic Lyapunov Decay -/

section ExponentialDecay

open PaperLib

/-- Discrete-time exponential stability from quadratic Lyapunov bounds and one-step contraction:
if `Ω` is forward-invariant under `step`, contains `sStar`, and admits `V : S → ℝ` satisfying
`m_lo * ‖s - sStar‖ ^ 2 ≤ V s ≤ m_hi * ‖s - sStar‖ ^ 2` and `V (step s) - V s ≤ -α * V s` with
`0 < α ≤ 1`, then `sStar` is exponentially stable in `Ω`. -/
theorem exp_decay_of_lyap_decrease
    {S : Type*} [NormedAddCommGroup S]
    {step : S → S} {Ω : Set S} {sStar : S} {V : S → ℝ}
    {m_lo m_hi α : ℝ}
    (hm_lo : 0 < m_lo) (hm_hi : 0 < m_hi) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hsStar : sStar ∈ Ω)
    (hΩ_inv : ∀ ⦃s : S⦄, s ∈ Ω → step s ∈ Ω)
    (hV_bounds : ∀ ⦃s : S⦄, s ∈ Ω → m_lo * ‖s - sStar‖ ^ 2 ≤ V s ∧ V s ≤ m_hi * ‖s - sStar‖ ^ 2)
    (hV_dec : ∀ ⦃s : S⦄, s ∈ Ω → V (step s) - V s ≤ -α * V s) :
    IsExpStableIn step Ω sStar := by
  have hVsStar : V sStar = 0 := by
    have hbd := hV_bounds hsStar
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hbd
    linarith
  have hstep_fix : step sStar = sStar := by
    have hstep_mem : step sStar ∈ Ω := hΩ_inv hsStar
    have hdec := hV_dec hsStar
    rw [hVsStar] at hdec
    have hlo := (hV_bounds hstep_mem).1
    have hsq_nonpos : ‖step sStar - sStar‖ ^ 2 ≤ 0 := by nlinarith
    have hsq_zero : ‖step sStar - sStar‖ ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
    have hnorm_zero : ‖step sStar - sStar‖ = 0 := by nlinarith [norm_nonneg (step sStar - sStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  refine ⟨hstep_fix, fun s hs ↦ hΩ_inv hs, ?_⟩
  let M_bound : ℝ := Real.sqrt (m_hi / m_lo)
  let ρ : ℝ := Real.sqrt (1 - α)
  have hM_pos : 0 < M_bound := Real.sqrt_pos.mpr (div_pos hm_hi hm_lo)
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt_one : ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  refine ⟨M_bound, hM_pos, ρ, hρ_nonneg, hρ_lt_one, fun s₀ hs₀ t ↦ ?_⟩
  have htraj : ∀ k : ℕ,
      Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) k ∈ Ω ∧
      V (Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) k) ≤
        (1 - α) ^ k * V s₀ := by
    intro k
    induction k with
    | zero =>
      rw [Dynamics.stateRollout_zero, pow_zero, one_mul]
      exact ⟨hs₀, le_rfl⟩
    | succ k ih =>
      rw [Dynamics.stateRollout_succ]
      have hmem' : step (Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) k) ∈ Ω :=
        hΩ_inv ih.1
      have hstep_dec :
          V (step (Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) k)) ≤
            (1 - α) * V (Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) k) := by
        have hd := hV_dec ih.1
        linarith
      have hmul :
          (1 - α) * V (Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) k) ≤
            (1 - α) * ((1 - α) ^ k * V s₀) :=
        mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hα_le)
      refine ⟨hmem', hstep_dec.trans ?_⟩
      simpa only [pow_succ', mul_assoc] using hmul
  have ht := htraj t
  have hlo := (hV_bounds ht.1).1
  have hhi := (hV_bounds hs₀).2
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hpow_nonneg : 0 ≤ (1 - α) ^ t := pow_nonneg h1mα t
  have hV_chain :
      m_lo * ‖Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) t - sStar‖ ^ 2 ≤
        (1 - α) ^ t * (m_hi * ‖s₀ - sStar‖ ^ 2) :=
    hlo.trans (ht.2.trans (mul_le_mul_of_nonneg_left hhi hpow_nonneg))
  have hsq :
      ‖Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) t - sStar‖ ^ 2 ≤
        (M_bound * ρ ^ t * ‖s₀ - sStar‖) ^ 2 := by
    have hrhs : (M_bound * ρ ^ t * ‖s₀ - sStar‖) ^ 2 =
        (m_hi / m_lo) * (1 - α) ^ t * ‖s₀ - sStar‖ ^ 2 := by
      have hMsq : M_bound ^ 2 = m_hi / m_lo := Real.sq_sqrt (div_nonneg hm_hi.le hm_lo.le)
      have hρsq : ρ ^ 2 = 1 - α := Real.sq_sqrt h1mα
      calc (M_bound * ρ ^ t * ‖s₀ - sStar‖) ^ 2
        _ = M_bound ^ 2 * (ρ ^ 2) ^ t * ‖s₀ - sStar‖ ^ 2 := by
            rw [mul_pow, mul_pow, pow_right_comm]
        _ = (m_hi / m_lo) * (1 - α) ^ t * ‖s₀ - sStar‖ ^ 2 := by rw [hMsq, hρsq]
    rw [hrhs]
    have hdiv :
        ‖Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) t - sStar‖ ^ 2 ≤
          ((1 - α) ^ t * (m_hi * ‖s₀ - sStar‖ ^ 2)) / m_lo :=
      (le_div_iff₀' hm_lo).mpr hV_chain
    calc ‖Dynamics.stateRollout (fun _ s _ ↦ step s) s₀ (fun _ ↦ ()) t - sStar‖ ^ 2
      _ ≤ ((1 - α) ^ t * (m_hi * ‖s₀ - sStar‖ ^ 2)) / m_lo := hdiv
      _ = (m_hi / m_lo) * (1 - α) ^ t * ‖s₀ - sStar‖ ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Corollary of `exp_decay_of_lyap_decrease` when the one-step Lyapunov decrease is stated in
terms of the squared norm `V (step s) - V s ≤ -lam * ‖s - sStar‖ ^ 2` with `lam > 0`. -/
theorem exp_decay_of_lyap_norm_decrease
    {S : Type*} [NormedAddCommGroup S]
    {step : S → S} {Ω : Set S} {sStar : S} {V : S → ℝ}
    {m_lo m_hi lam : ℝ}
    (hm_lo : 0 < m_lo) (hm_hi : 0 < m_hi) (hlam : 0 < lam)
    (hsStar : sStar ∈ Ω)
    (hΩ_inv : ∀ ⦃s : S⦄, s ∈ Ω → step s ∈ Ω)
    (hV_bounds : ∀ ⦃s : S⦄, s ∈ Ω → m_lo * ‖s - sStar‖ ^ 2 ≤ V s ∧ V s ≤ m_hi * ‖s - sStar‖ ^ 2)
    (hV_dec : ∀ ⦃s : S⦄, s ∈ Ω → V (step s) - V s ≤ -lam * ‖s - sStar‖ ^ 2) :
    IsExpStableIn step Ω sStar := by
  let α : ℝ := min (lam / m_hi) 1
  have hα_pos : 0 < α := lt_min (div_pos hlam hm_hi) zero_lt_one
  have hα_le : α ≤ 1 := min_le_right _ _
  refine exp_decay_of_lyap_decrease hm_lo hm_hi hα_pos hα_le hsStar hΩ_inv hV_bounds ?_
  intro s hs
  have hV_nonneg : 0 ≤ V s := le_trans (by positivity) (hV_bounds hs).1
  have hαV : α * V s ≤ lam * ‖s - sStar‖ ^ 2 := by
    calc α * V s
      _ ≤ (lam / m_hi) * V s := mul_le_mul_of_nonneg_right (min_le_left _ _) hV_nonneg
      _ ≤ (lam / m_hi) * (m_hi * ‖s - sStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hV_bounds hs).2 (div_nonneg hlam.le hm_hi.le)
      _ = lam * ‖s - sStar‖ ^ 2 := by field_simp [hm_hi.ne']
  linarith [hV_dec hs]

end ExponentialDecay

end Papers.arxiv_2606_24641
