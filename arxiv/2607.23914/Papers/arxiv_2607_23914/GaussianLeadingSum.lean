module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Papers.arxiv_2607_23914.ComponentIndependence
public import Papers.arxiv_2607_23914.SphereInitLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Leading Gaussian Fluctuations at the Subcritical Boundary

Deterministic scaling asymptotics, Lyapunov central limit theorem for the simplified martingale
sum, and independent-sum Gaussian convergence for the leading terms of
`lemma:exact_behavior_rho_subcritical` in Apratim Dey, *The Phase Transition in Online PCA Depends
on $n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `subcriticalIndex`, `subcriticalIndex_def`, `tendsto_subcriticalIndex_abs_sub_le`:
  the boundary step index $n_- = \lfloor \gamma_* d \log d - t_d d \rfloor$ and its eventual
  unit-distance approximation to $\gamma_* d \log d - t_d d$.
* `tendsto_exp_mul_c_pow_div_sqrt`, `tendsto_geometric_variance_sum`,
  `tendsto_lyapunov_cube_sum`: deterministic scaling limits for the initial term, variance sum,
  and cubic Lyapunov sum.
* `simpleMartTerm`, `simpleMartTerm_def`, `tendstoInDistribution_simplifiedMartingale_sum`:
  Lyapunov central limit theorem for the weighted simplified martingale sum $W_d$.
* `tendstoInDistribution_init_plus_simplifiedMartingale`: joint Gaussian limit
  $U_d + W_d \stackrel{d}{\to} \mathcal{N}(0, 1 + \gamma_* \delta^2 (\theta^2 + 1))$ via
  independence and Lévy's continuity theorem.

## Source correspondence

* `sections/proofs.tex` (lines 278–313, proof of `lemma:exact_behavior_rho_subcritical`).

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2607_23914

/-! ### 1. Subcritical Boundary Index and Deterministic Scaling Asymptotics -/

/-- The subcritical boundary iteration index
$n_- = \lfloor \gamma_* d \log d - t_d d \rfloor$. -/
noncomputable def subcriticalIndex (θ δ : ℝ) (t : ℕ → ℝ) (d : ℕ) : ℕ :=
  Nat.floor (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ))

theorem subcriticalIndex_def (θ δ : ℝ) (t : ℕ → ℝ) (d : ℕ) :
    subcriticalIndex θ δ t d =
      Nat.floor (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)) := by rfl

/-- Eventually `gammaStar θ δ * d * log d - t d * d ≥ 0` and the integer index `subcriticalIndex`
stays within `1` of the real target. -/
private lemma eventually_target_nonneg {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop,
      0 ≤ gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ) := by
  have hγ : 0 < gammaStar θ δ := gammaStar_pos hδ hδ2
  have hlog : ∀ᶠ d : ℕ in atTop, 0 < Real.log (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    have h1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    exact Real.log_pos h1
  have hsmall : ∀ᶠ d : ℕ in atTop, t d / Real.log (d : ℝ) < gammaStar θ δ :=
    (tendsto_order.mp ht_log).2 (gammaStar θ δ) hγ
  filter_upwards [hlog, hsmall] with d hlog_pos hlt
  have htd : t d < gammaStar θ δ * Real.log (d : ℝ) := (div_lt_iff₀ hlog_pos).mp hlt
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdiff : 0 ≤ (gammaStar θ δ * Real.log (d : ℝ) - t d) * (d : ℝ) :=
    mul_nonneg (sub_nonneg.mpr htd.le) hd_nonneg
  linarith

/-- Eventual approximation $|n_- - (\gamma_* d \log d - t_d d)| \le 1$ for
`subcriticalIndex θ δ t d`. -/
theorem tendsto_subcriticalIndex_abs_sub_le {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop,
      |(subcriticalIndex θ δ t d : ℝ) -
        (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ))| ≤ 1 := by
  filter_upwards [eventually_target_nonneg hδ hδ2 ht_log] with d hnn
  rw [subcriticalIndex_def]
  set x : ℝ := gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)
  have hle : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hnn
  have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Elementary logarithm lower bound $x - x^2 / 2 \le \log(1 + x)$ for $x \ge 0$. -/
private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hf_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt f ((1 + u)⁻¹ - (1 - u)) (Set.Ici 0) u := by
    intro u hu
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + u)) u :=
      h1.log (by linarith [Set.mem_Ici.mp hu])
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    have hpoly : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2) (1 - u) u :=
      (hasDerivAt_id u).sub hsq
    have hsub := hlog.sub hpoly
    rw [one_div] at hsub
    exact hsub.hasDerivWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u ↦ (1 + u)⁻¹ - (1 - u))
      (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu ↦ (hf_deriv u hu).continuousWithinAt
    · exact fun u hu ↦ (hf_deriv u (interior_subset hu)).mono interior_subset
    · intro u hu
      have hu0 : 0 ≤ u := Set.mem_Ici.mp (interior_subset hu)
      have hpos : 0 < 1 + u := by linarith
      rw [sub_nonneg, ← mul_le_mul_iff_right₀ hpos, mul_inv_cancel₀ hpos.ne']
      nlinarith
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0
  rw [add_zero, Real.log_one] at h0
  linarith

/-- Convergence of $\log(d) / d \to 0$ as $d \to \infty$ along `ℕ`. -/
private lemma tendsto_log_div_nat :
    Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  have h' : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using h
  exact h'.comp tendsto_natCast_atTop_atTop

/-- Deterministic exponent convergence:
$n_- \log(1 + \alpha/d) + \alpha t_d - \frac{1}{2}\log d \to 0$. -/
private lemma tendsto_exponent_sub_zero {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun d : ℕ ↦
        (subcriticalIndex θ δ t d : ℝ) * Real.log (1 + alpha θ δ / (d : ℝ)) +
          alpha θ δ * t d - Real.log (d : ℝ) / 2)
      atTop (𝓝 0) := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hγ : 0 < gammaStar θ δ := gammaStar_pos hδ hδ2
  have h2αγ : 2 * alpha θ δ * gammaStar θ δ = 1 := two_mul_alpha_mul_gammaStar hα.ne'
  have h_inv : Tendsto (fun d : ℕ ↦ alpha θ δ / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_upper : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h_lower : Tendsto
      (fun d : ℕ ↦ -(alpha θ δ / (d : ℝ) +
        (alpha θ δ ^ 2 * gammaStar θ δ / 2) * (Real.log (d : ℝ) / (d : ℝ)))) atTop (𝓝 0) := by
    have hterm2 : Tendsto
        (fun d : ℕ ↦ (alpha θ δ ^ 2 * gammaStar θ δ / 2) * (Real.log (d : ℝ) / (d : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_log_div_nat.const_mul (alpha θ δ ^ 2 * gammaStar θ δ / 2)
    simpa using (h_inv.add hterm2).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, eventually_target_nonneg hδ hδ2 ht_log,
      ht_top.eventually_ge_atTop 0] with d hd hnn ht_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hαd_nn : 0 ≤ alpha θ δ / (d : ℝ) := div_nonneg hα.le hd_pos.le
    set x : ℝ := gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)
    set n : ℝ := (subcriticalIndex θ δ t d : ℝ)
    have hn_nn : 0 ≤ n := Nat.cast_nonneg _
    have hn_le_x : n ≤ x := Nat.floor_le hnn
    have hx_lt_n1 : x < n + 1 := Nat.lt_floor_add_one x
    have hlog_ge : alpha θ δ / (d : ℝ) - (alpha θ δ / (d : ℝ)) ^ 2 / 2 ≤
        Real.log (1 + alpha θ δ / (d : ℝ)) := sub_sq_div_two_le_log_one_add hαd_nn
    have hx_le : x ≤ gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) := by
      dsimp only [x]; nlinarith
    have hn_le : n ≤ gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) := hn_le_x.trans hx_le
    have hmul_log : n * (alpha θ δ / (d : ℝ) - (alpha θ δ / (d : ℝ)) ^ 2 / 2) ≤
        n * Real.log (1 + alpha θ δ / (d : ℝ)) := mul_le_mul_of_nonneg_left hlog_ge hn_nn
    have hterm_quad : n * ((alpha θ δ / (d : ℝ)) ^ 2 / 2) ≤
        (alpha θ δ ^ 2 * gammaStar θ δ / 2) * (Real.log (d : ℝ) / (d : ℝ)) := by
      have h1 : n * ((alpha θ δ / (d : ℝ)) ^ 2 / 2) ≤
          (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ)) * ((alpha θ δ / (d : ℝ)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hn_le (by positivity)
      have h2 : (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ)) * ((alpha θ δ / (d : ℝ)) ^ 2 / 2) =
          (alpha θ δ ^ 2 * gammaStar θ δ / 2) * (Real.log (d : ℝ) / (d : ℝ)) := by
        field_simp [hd_pos.ne']
      exact h1.trans_eq h2
    have hlin : x * (alpha θ δ / (d : ℝ)) + alpha θ δ * t d - Real.log (d : ℝ) / 2 = 0 := by
      dsimp only [x]
      have hαγ : alpha θ δ * gammaStar θ δ = 1 / 2 := by linarith
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      calc (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)) * (alpha θ δ / (d : ℝ)) +
              alpha θ δ * t d - Real.log (d : ℝ) / 2
          = (alpha θ δ * gammaStar θ δ) * Real.log (d : ℝ) - Real.log (d : ℝ) / 2 := by
            field_simp [hd_ne]; ring
        _ = 0 := by rw [hαγ]; ring
    have hn_lin : (x - 1) * (alpha θ δ / (d : ℝ)) ≤ n * (alpha θ δ / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hαd_nn
    linarith
  · filter_upwards [eventually_ge_atTop 2, eventually_target_nonneg hδ hδ2 ht_log] with d hd hnn
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hαd_nn : 0 ≤ alpha θ δ / (d : ℝ) := div_nonneg hα.le hd_pos.le
    set x : ℝ := gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)
    set n : ℝ := (subcriticalIndex θ δ t d : ℝ)
    have hn_nn : 0 ≤ n := Nat.cast_nonneg _
    have hn_le_x : n ≤ x := Nat.floor_le hnn
    have hlog_le : Real.log (1 + alpha θ δ / (d : ℝ)) ≤ alpha θ δ / (d : ℝ) := by
      have hpos : 0 < 1 + alpha θ δ / (d : ℝ) := by linarith
      simpa [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hpos
    have h1 : n * Real.log (1 + alpha θ δ / (d : ℝ)) ≤ x * (alpha θ δ / (d : ℝ)) :=
      (mul_le_mul_of_nonneg_left hlog_le hn_nn).trans (mul_le_mul_of_nonneg_right hn_le_x hαd_nn)
    have hlin : x * (alpha θ δ / (d : ℝ)) + alpha θ δ * t d - Real.log (d : ℝ) / 2 = 0 := by
      dsimp only [x]
      have hαγ : alpha θ δ * gammaStar θ δ = 1 / 2 := by linarith
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      calc (gammaStar θ δ * (d : ℝ) * Real.log (d : ℝ) - t d * (d : ℝ)) * (alpha θ δ / (d : ℝ)) +
              alpha θ δ * t d - Real.log (d : ℝ) / 2
          = (alpha θ δ * gammaStar θ δ) * Real.log (d : ℝ) - Real.log (d : ℝ) / 2 := by
            field_simp [hd_ne]; ring
        _ = 0 := by rw [hαγ]; ring
    linarith

/-- Deterministic scaling limit for the initialization prefactor:
$e^{\alpha t_d} (1 + \alpha/d)^{n_-} / \sqrt{d} \to 1$. -/
theorem tendsto_exp_mul_c_pow_div_sqrt {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun d : ℕ ↦
        Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) /
          Real.sqrt (d : ℝ))
      atTop (𝓝 1) := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hexp : Tendsto
      (fun d : ℕ ↦
        Real.exp ((subcriticalIndex θ δ t d : ℝ) * Real.log (1 + alpha θ δ / (d : ℝ)) +
          alpha θ δ * t d - Real.log (d : ℝ) / 2))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (tendsto_exponent_sub_zero hδ hδ2 ht_top ht_log)
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1c : 0 < 1 + alpha θ δ / (d : ℝ) := by positivity
  have hsqrt : Real.exp (Real.log (d : ℝ) / 2) = Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd_pos, div_eq_mul_inv, one_div]
  rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_log h1c, hsqrt, mul_comm]

/-- Deterministic variance scaling limit for the simplified martingale sum:
$\frac{e^{2\alpha t_d}}{d^2} \sum_{k=0}^{n_- - 1} (1 + \alpha/d)^{2(n_- - 1 - k)} \to \gamma_*$. -/
theorem tendsto_geometric_variance_sum {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun d : ℕ ↦
        Real.exp (2 * alpha θ δ * t d) / (d : ℝ) ^ 2 *
          ∑ k ∈ Finset.range (subcriticalIndex θ δ t d),
            (1 + alpha θ δ / (d : ℝ)) ^ (2 * (subcriticalIndex θ δ t d - 1 - k)))
      atTop (𝓝 (gammaStar θ δ)) := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hscale := tendsto_exp_mul_c_pow_div_sqrt hδ hδ2 ht_top ht_log
  have hscale_sq : Tendsto
      (fun d : ℕ ↦
        (Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) /
          Real.sqrt (d : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    simpa only [one_pow] using hscale.pow 2
  have hsub : Tendsto
      (fun d : ℕ ↦ Real.exp (2 * alpha θ δ * t d) / (d : ℝ)) atTop (𝓝 0) := by
    have hlog_sub : Tendsto (fun d : ℕ ↦ 2 * alpha θ δ * t d - Real.log (d : ℝ)) atTop atBot := by
      have hfact : ∀ᶠ d : ℕ in atTop,
          2 * alpha θ δ * t d - Real.log (d : ℝ) =
            Real.log (d : ℝ) * (2 * alpha θ δ * (t d / Real.log (d : ℝ)) - 1) := by
        filter_upwards [eventually_ge_atTop 2] with d hd
        have h1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
        have hlog_ne : Real.log (d : ℝ) ≠ 0 := (Real.log_pos h1).ne'
        field_simp [hlog_ne]
      have hlog_top : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hfac_lim : Tendsto (fun d : ℕ ↦ 2 * alpha θ δ * (t d / Real.log (d : ℝ)) - 1)
          atTop (𝓝 (-1)) := by
        simpa using (ht_log.const_mul (2 * alpha θ δ)).sub_const 1
      exact (Tendsto.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) hlog_top hfac_lim).congr'
        (hfact.mono fun _ h ↦ h.symm)
    have hexp0 : Tendsto (fun d : ℕ ↦ Real.exp (2 * alpha θ δ * t d - Real.log (d : ℝ)))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlog_sub
    refine hexp0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [Real.exp_sub, Real.exp_log hd_pos]
  have hden : Tendsto (fun d : ℕ ↦ 2 * alpha θ δ + alpha θ δ ^ 2 / (d : ℝ))
      atTop (𝓝 (2 * alpha θ δ)) := by
    have h0 : Tendsto (fun d : ℕ ↦ alpha θ δ ^ 2 / (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using (tendsto_const_nhds (x := 2 * alpha θ δ)).add h0
  have hquot : Tendsto
      (fun d : ℕ ↦
        ((Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) /
            Real.sqrt (d : ℝ)) ^ 2 -
          Real.exp (2 * alpha θ δ * t d) / (d : ℝ)) /
        (2 * alpha θ δ + alpha θ δ ^ 2 / (d : ℝ)))
      atTop (𝓝 (gammaStar θ δ)) := by
    have hnum := hscale_sq.sub hsub
    rw [sub_zero] at hnum
    have hdiv := hnum.div hden (mul_ne_zero two_ne_zero hα.ne')
    rwa [← gammaStar_def] at hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  set n := subcriticalIndex θ δ t d
  set c : ℝ := 1 + alpha θ δ / (d : ℝ)
  have hc_gt : 1 < c := by dsimp only [c]; linarith [div_pos hα hd_pos]
  have hc2_ne : c ^ 2 - 1 ≠ 0 := by nlinarith
  have hrev : ∑ k ∈ Finset.range n, c ^ (2 * (n - 1 - k)) =
      ∑ j ∈ Finset.range n, (c ^ 2) ^ j := by
    rw [← Finset.sum_range_reflect (fun j ↦ (c ^ 2) ^ j) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul]
  have hgeom : ∑ j ∈ Finset.range n, (c ^ 2) ^ j = ((c ^ 2) ^ n - 1) / (c ^ 2 - 1) := by
    have h := geom_sum_mul (c ^ 2) n
    exact eq_div_of_mul_eq hc2_ne h
  have hc2_sub : (d : ℝ) * (c ^ 2 - 1) = 2 * alpha θ δ + alpha θ δ ^ 2 / (d : ℝ) := by
    dsimp only [c]; field_simp [hd_ne]; ring
  have hden_ne : 2 * alpha θ δ + alpha θ δ ^ 2 / (d : ℝ) ≠ 0 := by positivity
  rw [hrev, hgeom, ← pow_mul, mul_comm 2 n, pow_mul, div_pow, mul_pow,
    Real.sq_sqrt hd_pos.le, ← Real.exp_nat_mul]
  have h2αt : (2 : ℕ) * (alpha θ δ * t d) = 2 * alpha θ δ * t d := by push_cast; ring
  rw [h2αt]
  have hsub_eq : Real.exp (2 * alpha θ δ * t d) * (c ^ n) ^ 2 / (d : ℝ) -
      Real.exp (2 * alpha θ δ * t d) / (d : ℝ) =
      Real.exp (2 * alpha θ δ * t d) / (d : ℝ) * ((c ^ n) ^ 2 - 1) := by ring
  rw [hsub_eq, ← hc2_sub]
  field_simp [hd_ne, hc2_ne]

/-- Deterministic cubic Lyapunov sum limit:
$\frac{e^{3\alpha t_d}}{d^3} \sum_{k=0}^{n_- - 1} (1 + \alpha/d)^{3(n_- - 1 - k)} \to 0$. -/
theorem tendsto_lyapunov_cube_sum {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun d : ℕ ↦
        Real.exp (3 * alpha θ δ * t d) / (d : ℝ) ^ 3 *
          ∑ k ∈ Finset.range (subcriticalIndex θ δ t d),
            (1 + alpha θ δ / (d : ℝ)) ^ (3 * (subcriticalIndex θ δ t d - 1 - k)))
      atTop (𝓝 0) := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hscale := tendsto_exp_mul_c_pow_div_sqrt hδ hδ2 ht_top ht_log
  have hscale_cube : Tendsto
      (fun d : ℕ ↦
        (Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) /
          Real.sqrt (d : ℝ)) ^ 3)
      atTop (𝓝 1) := by
    simpa only [one_pow] using hscale.pow 3
  have hinv_sqrt : Tendsto (fun d : ℕ ↦ (Real.sqrt (d : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hdom : Tendsto
      (fun d : ℕ ↦
        (3 * alpha θ δ)⁻¹ * (Real.sqrt (d : ℝ))⁻¹ *
          (Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) /
            Real.sqrt (d : ℝ)) ^ 3)
      atTop (𝓝 0) := by
    simpa using ((hinv_sqrt.const_mul (3 * alpha θ δ)⁻¹).mul hscale_cube)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1c : 0 ≤ 1 + alpha θ δ / (d : ℝ) := by positivity
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg h1c _)
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    set n := subcriticalIndex θ δ t d
    set c : ℝ := 1 + alpha θ δ / (d : ℝ)
    have hc_gt : 1 < c := by dsimp only [c]; linarith [div_pos hα hd_pos]
    have hc3_gt : 1 < c ^ 3 := one_lt_pow₀ hc_gt (by decide : 3 ≠ 0)
    have hc3_sub_pos : 0 < c ^ 3 - 1 := sub_pos.mpr hc3_gt
    have hc3_lb : 3 * alpha θ δ / (d : ℝ) ≤ c ^ 3 - 1 := by
      dsimp only [c]
      have h1 : 0 ≤ 3 * (alpha θ δ / (d : ℝ)) ^ 2 + (alpha θ δ / (d : ℝ)) ^ 3 := by positivity
      linarith [show (1 + alpha θ δ / (d : ℝ)) ^ 3 - 1 =
        3 * (alpha θ δ / (d : ℝ)) + 3 * (alpha θ δ / (d : ℝ)) ^ 2 + (alpha θ δ / (d : ℝ)) ^ 3
        by ring, show 3 * alpha θ δ / (d : ℝ) = 3 * (alpha θ δ / (d : ℝ)) by ring]
    have hrev : ∑ k ∈ Finset.range n, c ^ (3 * (n - 1 - k)) =
        ∑ j ∈ Finset.range n, (c ^ 3) ^ j := by
      rw [← Finset.sum_range_reflect (fun j ↦ (c ^ 3) ^ j) n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_mul]
    have hgeom : ∑ j ∈ Finset.range n, (c ^ 3) ^ j = ((c ^ 3) ^ n - 1) / (c ^ 3 - 1) :=
      eq_div_of_mul_eq hc3_sub_pos.ne' (geom_sum_mul (c ^ 3) n)
    have hsum_le : ∑ j ∈ Finset.range n, (c ^ 3) ^ j ≤ (c ^ 3) ^ n / (3 * alpha θ δ / (d : ℝ)) := by
      rw [hgeom]
      have h1 : ((c ^ 3) ^ n - 1) / (c ^ 3 - 1) ≤ (c ^ 3) ^ n / (c ^ 3 - 1) :=
        div_le_div_of_nonneg_right (by linarith) hc3_sub_pos.le
      have h2 : (c ^ 3) ^ n / (c ^ 3 - 1) ≤ (c ^ 3) ^ n / (3 * alpha θ δ / (d : ℝ)) :=
        div_le_div_of_nonneg_left (pow_nonneg (by linarith) n) (by positivity) hc3_lb
      exact h1.trans h2
    have h3αt : Real.exp (3 * alpha θ δ * t d) = Real.exp (alpha θ δ * t d) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc Real.exp (3 * alpha θ δ * t d) / (d : ℝ) ^ 3 * ∑ k ∈ Finset.range n, c ^ (3 * (n - 1 - k))
        ≤ Real.exp (3 * alpha θ δ * t d) / (d : ℝ) ^ 3 *
            ((c ^ 3) ^ n / (3 * alpha θ δ / (d : ℝ))) := by
          rw [hrev]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (3 * alpha θ δ)⁻¹ * (Real.sqrt (d : ℝ))⁻¹ *
            (Real.exp (alpha θ δ * t d) * c ^ n / Real.sqrt (d : ℝ)) ^ 3 := by
          rw [h3αt, ← pow_mul, mul_comm 3 n, pow_mul, div_pow, mul_pow]
          have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          have hα_ne : alpha θ δ ≠ 0 := hα.ne'
          field_simp [hd_ne, hsqrt_ne, hα_ne]
          rw [show Real.sqrt (d : ℝ) ^ 4 = (Real.sqrt (d : ℝ) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hd_pos.le]

/-! ### 2. Lyapunov CLT for the Simplified Martingale Sum $W_d$ -/

/-- The simplified martingale increment $\tilde M_k = \delta \langle X_k, v_0 \rangle
\langle X_k, e(u_k) \rangle$ on dimension $d \ge 2$. -/
noncomputable def simpleMartTerm {Ω : {d : ℕ // 2 ≤ d} → Type*} (δ : ℝ)
    (v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d))
    (X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d))
    (u : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (d : {d : ℕ // 2 ≤ d}) (k : ℕ) (ω : Ω d) : ℝ :=
  δ * ⟪X d k ω, v₀ d⟫ * ⟪X d k ω, orthoUnitVec d.2 (v₀ d) (u d k ω)⟫

theorem simpleMartTerm_def {Ω : {d : ℕ // 2 ≤ d} → Type*} (δ : ℝ)
    (v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d))
    (X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d))
    (u : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (d : {d : ℕ // 2 ≤ d}) (k : ℕ) (ω : Ω d) :
    simpleMartTerm δ v₀ X u d k ω =
      δ * ⟪X d k ω, v₀ d⟫ * ⟪X d k ω, orthoUnitVec d.2 (v₀ d) (u d k ω)⟫ := by
  rfl

/-- **Lyapunov CLT for the simplified martingale sum** (`sections/proofs.tex:289-313`):
for any adapted unit-vector sequence `u`,
$W_d = \frac{e^{\alpha t_d}}{d} \sum_{k=0}^{n_- - 1} (1 + \alpha/d)^{n_- - 1 - k} \tilde M_k
\stackrel{d}{\to} \mathcal{N}(0, \gamma_* \delta^2 (\theta^2 + 1))$. -/
theorem tendstoInDistribution_simplifiedMartingale_sum
    {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d k,
      HasLaw (X d k) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {u : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ d k,
      Measurable[streamingFiltration (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d) k] (u d k))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
        mul_nonneg (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity)⟩) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        (Real.exp (alpha θ δ * t d) / (d : ℝ)) *
          ∑ k ∈ Finset.range (subcriticalIndex θ δ t d),
            (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d - 1 - k) *
              simpleMartTerm δ v₀ X u d k ω)
      atTop Z P P' := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hγ : 0 < gammaStar θ δ := gammaStar_pos hδ hδ2
  let dOf : ℕ → {d : ℕ // 2 ≤ d} := fun m ↦ ⟨m + 2, Nat.le_add_left 2 m⟩
  have hdOf_top : Tendsto (fun m : ℕ ↦ (dOf m : ℕ)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 2).mpr tendsto_id
  let kLen : ℕ → ℕ := fun m ↦ subcriticalIndex θ δ t (dOf m)
  let coeff : ℕ → ℕ → ℝ := fun m k ↦
    (Real.exp (alpha θ δ * t (dOf m)) / ((dOf m : ℕ) : ℝ)) *
      (1 + alpha θ δ / ((dOf m : ℕ) : ℝ)) ^ (kLen m - 1 - k)
  let Ωm : ℕ → Type _ := fun m ↦ Ω (dOf m)
  let Pm : ∀ m, Measure (Ωm m) := fun m ↦ P (dOf m)
  let Y : (m : ℕ) → ℕ → Ωm m → ℝ := fun m k ω ↦
    coeff m k * simpleMartTerm δ v₀ X u (dOf m) k ω
  have hcoeff_nn : ∀ m k, 0 ≤ coeff m k := by
    intro m k
    dsimp only [coeff]
    have h1 : 0 ≤ 1 + alpha θ δ / ((dOf m : ℕ) : ℝ) := by positivity
    positivity
  have hmeas : ∀ m, ∀ k < kLen m, AEStronglyMeasurable (Y m k) (Pm m) := by
    intro m k _
    have hM := (identDistrib_simplifiedMartingale (dOf m).2 θ δ (hv₀ (dOf m))
      (hvHat₀_meas (dOf m)) (hX_meas (dOf m)) (hX_indep (dOf m)) (hv₀_indep (dOf m))
      (hX_law (dOf m)) (hu (dOf m)) k).1
    exact hM.aemeasurable.aestronglyMeasurable.const_mul (coeff m k)
  have hrpow3 : ∀ x : ℝ, |x| ^ ((2 : ℝ) + 1) = |x| ^ (3 : ℕ) := fun x ↦ by
    norm_num only
    exact Real.rpow_natCast |x| 3
  have hint : ∀ m, ∀ k < kLen m, Integrable (fun ω ↦ |Y m k ω| ^ ((2 : ℝ) + 1)) (Pm m) := by
    intro m k _
    have hmom3 := ((identDistrib_simplifiedMartingale (dOf m).2 θ δ (hv₀ (dOf m))
      (hvHat₀_meas (dOf m)) (hX_meas (dOf m)) (hX_indep (dOf m)) (hv₀_indep (dOf m))
      (hX_law (dOf m)) (hu (dOf m)) k).2.2.2 3).1
    have hEq : (fun ω ↦ |Y m k ω| ^ ((2 : ℝ) + 1)) = fun ω ↦
        coeff m k ^ 3 * |simpleMartTerm δ v₀ X u (dOf m) k ω| ^ 3 := by
      funext ω
      rw [hrpow3]
      simp only [Y, abs_mul, abs_of_nonneg (hcoeff_nn m k), mul_pow]
    rw [hEq]
    exact hmom3.const_mul _
  have hlyap : Tendsto
      (fun m ↦ ∑ k ∈ Finset.range (kLen m), ∫ ω, |Y m k ω| ^ ((2 : ℝ) + 1) ∂Pm m)
      atTop (𝓝 0) := by
    set m3 : ℝ := ∫ x, |x| ^ (3 : ℕ) ∂simplifiedMartingaleLaw θ δ
    have hcube := (tendsto_lyapunov_cube_sum hδ hδ2 ht_top ht_log).comp hdOf_top
    have hlim : Tendsto
        (fun m : ℕ ↦
          m3 * (Real.exp (3 * alpha θ δ * t (dOf m)) / ((dOf m : ℕ) : ℝ) ^ 3 *
            ∑ k ∈ Finset.range (kLen m),
              (1 + alpha θ δ / ((dOf m : ℕ) : ℝ)) ^ (3 * (kLen m - 1 - k))))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using hcube.const_mul m3
    refine hlim.congr fun m ↦ ?_
    have hterm : ∀ k ∈ Finset.range (kLen m),
        ∫ ω, |Y m k ω| ^ ((2 : ℝ) + 1) ∂Pm m =
          m3 * (Real.exp (3 * alpha θ δ * t (dOf m)) / ((dOf m : ℕ) : ℝ) ^ 3 *
            (1 + alpha θ δ / ((dOf m : ℕ) : ℝ)) ^ (3 * (kLen m - 1 - k))) := by
      intro k _
      have hmom3 := ((identDistrib_simplifiedMartingale (dOf m).2 θ δ (hv₀ (dOf m))
        (hvHat₀_meas (dOf m)) (hX_meas (dOf m)) (hX_indep (dOf m)) (hv₀_indep (dOf m))
        (hX_law (dOf m)) (hu (dOf m)) k).2.2.2 3).2
      have hEq : (fun ω ↦ |Y m k ω| ^ ((2 : ℝ) + 1)) = fun ω ↦
          coeff m k ^ 3 * |simpleMartTerm δ v₀ X u (dOf m) k ω| ^ 3 := by
        funext ω
        rw [hrpow3]
        simp only [Y, abs_mul, abs_of_nonneg (hcoeff_nn m k), mul_pow]
      rw [hEq, integral_const_mul]
      simp_rw [simpleMartTerm_def]
      rw [hmom3]
      dsimp only [coeff, m3]
      rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm (kLen m - 1 - k) 3]
      have h3αt : (3 : ℕ) * (alpha θ δ * t (dOf m)) = 3 * alpha θ δ * t (dOf m) := by
        push_cast; ring
      rw [h3αt]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  have hindep : ∀ m, iIndepFun ((Finset.range (kLen m)).restrict (Y m)) (Pm m) := by
    intro m
    have hind := (iIndepFun_simplifiedMartingale_with_init (dOf m).2 θ δ (hv₀ (dOf m))
      (hvHat₀_meas (dOf m)) (hX_meas (dOf m)) (hX_indep (dOf m)) (hv₀_indep (dOf m))
      (hX_law (dOf m)) (hu (dOf m)) (kLen m)).2
    have hcomp := hind.comp (fun (j : ↥(Finset.range (kLen m))) (x : ℝ) ↦ coeff m j.1 * x)
      (fun _ ↦ by fun_prop)
    refine hcomp.congr fun j ↦ .of_forall fun ω ↦ ?_
    simp [Y, simpleMartTerm_def]
  have hmean : ∀ m, ∀ k < kLen m, ∫ ω, Y m k ω ∂Pm m = 0 := by
    intro m k _
    have hm := (identDistrib_simplifiedMartingale (dOf m).2 θ δ (hv₀ (dOf m))
      (hvHat₀_meas (dOf m)) (hX_meas (dOf m)) (hX_indep (dOf m)) (hv₀_indep (dOf m))
      (hX_law (dOf m)) (hu (dOf m)) k).2.1
    change ∫ ω, coeff m k * simpleMartTerm δ v₀ X u (dOf m) k ω ∂Pm m = 0
    rw [integral_const_mul]
    simp_rw [simpleMartTerm_def]
    rw [hm, mul_zero]
  have hvar : Tendsto (fun m ↦ ∑ k ∈ Finset.range (kLen m), ∫ ω, Y m k ω ^ 2 ∂Pm m)
      atTop (𝓝 ((⟨gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
        mul_nonneg (mul_nonneg hγ.le (sq_nonneg δ)) (by positivity)⟩ : ℝ≥0) : ℝ)) := by
    have hgeom := (tendsto_geometric_variance_sum hδ hδ2 ht_top ht_log).comp hdOf_top
    have hlim : Tendsto
        (fun m : ℕ ↦
          (δ ^ 2 * (θ ^ 2 + 1)) * (Real.exp (2 * alpha θ δ * t (dOf m)) / ((dOf m : ℕ) : ℝ) ^ 2 *
            ∑ k ∈ Finset.range (kLen m),
              (1 + alpha θ δ / ((dOf m : ℕ) : ℝ)) ^ (2 * (kLen m - 1 - k))))
        atTop (𝓝 (gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1))) := by
      have hmul := hgeom.const_mul (δ ^ 2 * (θ ^ 2 + 1))
      have hval : (δ ^ 2 * (θ ^ 2 + 1)) * gammaStar θ δ =
          gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1) := by ring
      simpa only [Function.comp_def, hval] using hmul
    refine hlim.congr fun m ↦ ?_
    have hterm : ∀ k ∈ Finset.range (kLen m),
        ∫ ω, Y m k ω ^ 2 ∂Pm m =
          (δ ^ 2 * (θ ^ 2 + 1)) * (Real.exp (2 * alpha θ δ * t (dOf m)) / ((dOf m : ℕ) : ℝ) ^ 2 *
            (1 + alpha θ δ / ((dOf m : ℕ) : ℝ)) ^ (2 * (kLen m - 1 - k))) := by
      intro k _
      have hid := identDistrib_simplifiedMartingale (dOf m).2 θ δ (hv₀ (dOf m))
        (hvHat₀_meas (dOf m)) (hX_meas (dOf m)) (hX_indep (dOf m)) (hv₀_indep (dOf m))
        (hX_law (dOf m)) (hu (dOf m)) k
      have hsq_eq : ∫ ω, (simpleMartTerm δ v₀ X u (dOf m) k ω) ^ 2 ∂Pm m =
          δ ^ 2 * (θ ^ 2 + 1) := by
        have hvar_k := hid.2.2.1
        have hmem2 : MemLp
            (fun ω ↦ δ * ⟪X (dOf m) k ω, v₀ (dOf m)⟫ *
              ⟪X (dOf m) k ω, orthoUnitVec (dOf m).2 (v₀ (dOf m)) (u (dOf m) k ω)⟫)
            2 (Pm m) := by
          refine (memLp_two_iff_integrable_sq hid.1.aemeasurable.aestronglyMeasurable).mpr ?_
          simpa only [sq_abs] using (hid.2.2.2 2).1
        rw [variance_eq_sub hmem2, hid.2.1, zero_pow two_ne_zero, sub_zero] at hvar_k
        exact hvar_k
      have hEq : (fun ω ↦ Y m k ω ^ 2) = fun ω ↦
          coeff m k ^ 2 * (simpleMartTerm δ v₀ X u (dOf m) k ω) ^ 2 := by
        funext ω; simp only [Y, mul_pow]
      rw [hEq, integral_const_mul, hsq_eq]
      dsimp only [coeff]
      rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm (kLen m - 1 - k) 2]
      have h2αt : (2 : ℕ) * (alpha θ δ * t (dOf m)) = 2 * alpha θ δ * t (dOf m) := by
        push_cast; ring
      rw [h2αt]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  have hclt := tendstoInDistribution_sum_of_lyapunov one_pos hmeas hint hlyap hindep hmean hvar hZ
  let S : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ := fun d ω ↦
    (Real.exp (alpha θ δ * t d) / (d : ℝ)) *
      ∑ k ∈ Finset.range (subcriticalIndex θ δ t d),
        (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d - 1 - k) *
          simpleMartTerm δ v₀ X u d k ω
  have hS_aem : ∀ d : {d : ℕ // 2 ≤ d}, AEMeasurable (S d) (P d) := by
    intro d
    refine AEMeasurable.const_mul ?_ _
    refine Finset.aemeasurable_fun_sum (Finset.range (subcriticalIndex θ δ t d)) fun k _ ↦ ?_
    have hM := (identDistrib_simplifiedMartingale d.2 θ δ (hv₀ d) (hvHat₀_meas d)
      (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d) (hu d) k).1.aemeasurable
    exact hM.const_mul _
  let μS : {d : ℕ // 2 ≤ d} → ProbabilityMeasure ℝ :=
    fun d ↦ ⟨(P d).map (S d), inferInstance⟩
  have hμ_nat : Tendsto (fun m : ℕ ↦ μS (dOf m)) atTop (𝓝 ⟨P'.map Z, inferInstance⟩) := by
    refine hclt.tendsto.congr fun m ↦ ?_
    refine ProbabilityMeasure.toMeasure_injective ?_
    dsimp only [ProbabilityMeasure.coe_mk, μS, Pm]
    refine congrArg (fun f ↦ (P (dOf m)).map f) (funext fun ω ↦ ?_)
    dsimp only [S, Y, coeff, kLen]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  let toIdx : {d : ℕ // 2 ≤ d} → ℕ := fun d ↦ d.1 - 2
  have htoIdx : Tendsto toIdx atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨b + 2, by omega⟩, fun d (hd : b + 2 ≤ d.1) ↦ by dsimp [toIdx]; omega⟩
  refine ⟨hS_aem, hZ.aemeasurable, ?_⟩
  exact (hμ_nat.comp htoIdx).congr fun d ↦
    congrArg μS (Subtype.ext (Nat.sub_add_cancel d.2))

/-! ### 3. Independent Sum Convergence for $U_d + W_d$ -/

/-- Convergence in distribution for the scaled initialization term
$U_d = e^{\alpha t_d} (1 + \alpha/d)^{n_-} \langle \hat v_0, v_0 \rangle \stackrel{d}{\to}
\mathcal{N}(0, 1)$. -/
private theorem tendstoInDistribution_scaled_init_overlap
    {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvHat₀ : ∀ d,
      HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d)) :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) *
          ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  have hbase := tendstoInDistribution_sqrt_mul_init_overlap hv₀ hvHat₀
    (HasLaw.id (μ := gaussianReal 0 1))
  let s : {d : ℕ // 2 ≤ d} → ℝ := fun d ↦
    Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) /
      Real.sqrt (d : ℝ)
  have hs_lim : Tendsto s atTop (𝓝 1) :=
    (tendsto_exp_mul_c_pow_div_sqrt hδ hδ2 ht_top ht_log).comp tendsto_coe_dim_atTop
  have hsmul : TendstoInDistribution
      (fun d ω ↦ s d * (Real.sqrt (d : ℝ) * ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫))
      atTop (fun x : ℝ ↦ (1 : ℝ) * x) P (gaussianReal 0 1) := by
    refine hbase.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (1 : ℝ))
      (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hs_lim) ε hε] with d hd
    have hempty : {ω : Ω d | ε ≤ dist (s d) 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hd
    rw [hempty, measureReal_empty]
  have hid_eq : (fun x : ℝ ↦ (1 : ℝ) * x) = (id : ℝ → ℝ) := funext fun x ↦ one_mul x
  have hsmul' : TendstoInDistribution
      (fun d ω ↦ s d * (Real.sqrt (d : ℝ) * ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := hid_eq ▸ hsmul
  have hU_aem : ∀ d : {d : ℕ // 2 ≤ d}, AEMeasurable
      (fun ω ↦
        Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) *
          ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫) (P d) := by
    intro d
    have hcont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) *
          ⟪(u : EuclideanSpace ℝ (Fin d)), v₀ d⟫) := by fun_prop
    exact hcont.measurable.comp_aemeasurable (hvHat₀ d).aemeasurable
  refine ⟨hU_aem, aemeasurable_id, hsmul'.tendsto.congr fun d ↦ ?_⟩
  refine ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.2
    linarith
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  refine congrArg (fun f ↦ (P d).map f) (funext fun ω ↦ ?_)
  dsimp only [s]
  field_simp [hsqrt_ne]

/-- **Joint Gaussian limit for the leading sum** (`sections/proofs.tex:278-288`):
the independent sum of the scaled initialization term $U_d$ and the simplified martingale sum $W_d$
converges in distribution to $\mathcal{N}(0, 1 + \gamma_* \delta^2 (\theta^2 + 1))$. -/
theorem tendstoInDistribution_init_plus_simplifiedMartingale
    {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ht_log : Tendsto (fun d : ℕ ↦ t d / Real.log (d : ℝ)) atTop (𝓝 0))
    {Ω : {d : ℕ // 2 ≤ d} → Type*} [∀ d, MeasurableSpace (Ω d)]
    {P : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    {v₀ : ∀ d : {d : ℕ // 2 ≤ d}, EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ d, ‖v₀ d‖ = 1)
    {vHat₀ : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → EuclideanSpace ℝ (Fin d)}
    (hvHat₀ : ∀ d,
      HasLaw (vHat₀ d) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (P d))
    (hvHat₀_meas : ∀ d, Measurable (vHat₀ d))
    (hX_meas : ∀ d j, Measurable (X d j))
    (hX_indep : ∀ d, iIndepFun (X d) (P d))
    (hv₀_indep : ∀ d, IndepFun (vHat₀ d) (fun ω j ↦ X d j ω) (P d))
    (hX_law : ∀ d k,
      HasLaw (X d k) (multivariateGaussian 0 (spikedCov θ (v₀ d))) (P d))
    {u : ∀ d : {d : ℕ // 2 ≤ d}, ℕ → Ω d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ d k,
      Measurable[streamingFiltration (vHat₀ d) (X d) (hvHat₀_meas d) (hX_meas d) k] (u d k))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
        add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg (gammaStar_pos hδ hδ2).le (sq_nonneg δ)) (by positivity))⟩) P') :
    TendstoInDistribution
      (fun (d : {d : ℕ // 2 ≤ d}) ω ↦
        Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) *
            ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫ +
          (Real.exp (alpha θ δ * t d) / (d : ℝ)) *
            ∑ k ∈ Finset.range (subcriticalIndex θ δ t d),
              (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d - 1 - k) *
                simpleMartTerm δ v₀ X u d k ω)
      atTop Z P P' := by
  have hγ : 0 < gammaStar θ δ := gammaStar_pos hδ hδ2
  let vW : ℝ≥0 := ⟨gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
    mul_nonneg (mul_nonneg hγ.le (sq_nonneg δ)) (by positivity)⟩
  let vZ : ℝ≥0 := ⟨1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1),
    add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg hγ.le (sq_nonneg δ)) (by positivity))⟩
  let U : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ := fun d ω ↦
    Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d) *
      ⟪(vHat₀ d ω : EuclideanSpace ℝ (Fin d)), v₀ d⟫
  let W : ∀ d : {d : ℕ // 2 ≤ d}, Ω d → ℝ := fun d ω ↦
    (Real.exp (alpha θ δ * t d) / (d : ℝ)) *
      ∑ k ∈ Finset.range (subcriticalIndex θ δ t d),
        (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d - 1 - k) *
          simpleMartTerm δ v₀ X u d k ω
  have hU_dist : TendstoInDistribution U atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
    tendstoInDistribution_scaled_init_overlap hδ hδ2 ht_top ht_log hv₀ hvHat₀
  have hW_dist : TendstoInDistribution W atTop (id : ℝ → ℝ) P (gaussianReal 0 vW) :=
    tendstoInDistribution_simplifiedMartingale_sum hδ hδ2 ht_top ht_log hv₀ hvHat₀_meas
      hX_meas hX_indep hv₀_indep hX_law hu (HasLaw.id (μ := gaussianReal 0 vW))
  refine tendstoInDistribution_dim_of_tendsto_charFun
    (fun d ↦ (hU_dist.forall_aemeasurable d).add (hW_dist.forall_aemeasurable d))
    hZ.aemeasurable fun s ↦ ?_
  have hcfU : Tendsto (fun d ↦ charFun ((P d).map (U d)) s) atTop
      (𝓝 (Complex.exp (-(s : ℂ) ^ 2 / 2))) := by
    simpa [Measure.map_id, charFun_gaussianReal, neg_div] using
      tendsto_charFun_dim_of_tendstoInDistribution hU_dist s
  have hcfW : Tendsto (fun d ↦ charFun ((P d).map (W d)) s) atTop
      (𝓝 (Complex.exp (-((vW : ℂ) * (s : ℂ) ^ 2 / 2)))) := by
    simpa [Measure.map_id, charFun_gaussianReal] using
      tendsto_charFun_dim_of_tendstoInDistribution hW_dist s
  have hcf_prod : Tendsto (fun d ↦ charFun ((P d).map (U d)) s * charFun ((P d).map (W d)) s)
      atTop (𝓝 (charFun (P'.map Z) s)) := by
    have hmul := hcfU.mul hcfW
    have hlim_eq : Complex.exp (-(s : ℂ) ^ 2 / 2) *
        Complex.exp (-((vW : ℂ) * (s : ℂ) ^ 2 / 2)) = charFun (P'.map Z) s := by
      have hZeq : P'.map Z = gaussianReal 0 vZ := hZ.map_eq
      rw [hZeq, charFun_gaussianReal, ← Complex.exp_add]
      congr 1
      have hvZ_eq : (vZ : ℝ) = 1 + (vW : ℝ) := rfl
      rw [hvZ_eq]
      push_cast
      ring
    rwa [hlim_eq] at hmul
  refine hcf_prod.congr fun d ↦ ?_
  have hind_vec := (iIndepFun_simplifiedMartingale_with_init d.2 θ δ (hv₀ d)
    (hvHat₀_meas d) (hX_meas d) (hX_indep d) (hv₀_indep d) (hX_law d)
    (hu d) (subcriticalIndex θ δ t d)).1
  let fW : (Fin (subcriticalIndex θ δ t d) → ℝ) → ℝ := fun y ↦
    (Real.exp (alpha θ δ * t d) / (d : ℝ)) *
      ∑ j : Fin (subcriticalIndex θ δ t d),
        (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d - 1 - j.1) * y j
  have hfW_meas : Measurable fW := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    exact measurable_const.mul (measurable_pi_apply j)
  have hUW_indep : IndepFun (U d) (W d) (P d) := by
    have hcomp := hind_vec.comp
      (measurable_const_mul
        (Real.exp (alpha θ δ * t d) * (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d)))
      hfW_meas
    refine hcomp.congr (.of_forall fun _ ↦ rfl) (.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def, fW, W]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (1 + alpha θ δ / (d : ℝ)) ^ (subcriticalIndex θ δ t d - 1 - k) *
        (δ * ⟪X d k ω, v₀ d⟫ * ⟪X d k ω, orthoUnitVec d.2 (v₀ d) (u d k ω)⟫))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [simpleMartTerm_def]
  have hcf_add := hUW_indep.charFun_map_fun_add_eq_mul
    (hU_dist.forall_aemeasurable d) (hW_dist.forall_aemeasurable d)
  exact (congrFun hcf_add s).symm

end Papers.arxiv_2607_23914
