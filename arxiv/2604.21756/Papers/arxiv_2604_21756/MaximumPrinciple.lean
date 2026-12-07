module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gossrin Jean-Marc Bomisso, Ali Ouattara
   Kouma, Marie Esther Anassé, "Maximum principle and local stability for a class of coupled
   nonlinear thermo--reaction--phase systems", arXiv:2604.21756,
   https://arxiv.org/abs/2604.21756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21756.Preliminaries

import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Maximum Principle and Admissible Domain Invariance

Formalizes Section 3 (`sec:max`) of `arXiv:2604.21756`:
* **Theorem 3.1 (`thm:theta_pos`)**: Positivity of the temperature $\theta(x, t) \ge
  \underline{\theta}(t) = \theta_* - \frac{C_0}{\rho c_p} t > 0$ on $[0, T_0)$, where
  $T_0 = \frac{\rho c_p \theta_*}{C_0}$ (with $T_0 = +\infty$ when $C_0 = 0$), and the uniform
  lower bound $\underline{\theta}_{\mathcal{T}} > 0$ on $[0, \mathcal{T}]$ for $\mathcal{T} < T_0$.
* **Remark 3.2 (`rem:theta_global`)**: Global-in-time positivity $\theta(x, t) \ge \theta_* > 0$
  when $C_0 = 0$ (nonnegative total thermal source).
* **Corollary 3.3 (`cor:Arrhenius`)**: Pointwise-in-time upper bound $\theta(x, t) \le
  \overline{\theta}(t) = M_0 + \frac{t}{\rho c_p} M_S \le M'$ on $Q_{\mathcal{T}}$ via the affine
  super-solution $\overline{\theta}(t) = \|\theta_0\|_{L^\infty(\Omega)} +
  \frac{t}{\rho c_p} \|S\|_{L^\infty(Q_{\mathcal{T}})}$ and uniform bounds $0 \le K_d(\theta),
  K_r(\theta) \le M$ on $Q_{\mathcal{T}}$.
* **Theorem 3.4 (`thm:c_bounds`)**: Confinement of the chemical fraction $c(x, t) \in [0, 1]$ a.e.
  in $Q_{\mathcal{T}}$ whenever $\theta > 0$ a.e.
* **Lemma 3.6 (`lem:F_sign`)**: Boundary sign properties of the double-well derivative
  $F'(\phi) = \frac{1}{2}\phi(1 - \phi)(1 - 2\phi)$ for $\phi < 0$ and $\phi > 1$.
* **Theorem 3.7 (`thm:phi_bounds`)**: Confinement of the phase variable $\phi(x, t) \in [0, 1]$
  a.e. in $Q_{\mathcal{T}}$ whenever $c \in [0, 1]$ a.e., together with full invariance of the
  physically admissible domain $\mathcal{D}$ (`admissible_domain_invariance`).

## Main declarations

* `Papers.arxiv_2604_21756.tempLowerBound`,
  `Papers.arxiv_2604_21756.tempPositivityHorizon`,
  `Papers.arxiv_2604_21756.tempLowerBoundOnInterval`,
  `Papers.arxiv_2604_21756.theta_positivity`,
  `Papers.arxiv_2604_21756.theta_global_positivity_of_nonneg_source`,
  `Papers.arxiv_2604_21756.tempUpperBound`,
  `Papers.arxiv_2604_21756.theta_upper_bound_and_arrhenius_bounds`.
* `Papers.arxiv_2604_21756.chemical_fraction_bounds`.
* `Papers.arxiv_2604_21756.doubleWellFDeriv_boundary_sign`,
  `Papers.arxiv_2604_21756.phase_variable_bounds`,
  `Papers.arxiv_2604_21756.admissible_domain_invariance`.

## Source correspondence

Corresponds to `english_version_trp.tex` (`arXiv:2604.21756`,
Section 3):
* `\label{thm:theta_pos}`, `\eqref{eq3.1}` — `tempLowerBound`, `tempPositivityHorizon`,
  `tempLowerBoundOnInterval`, `theta_positivity`.
* `\label{rem:theta_global}` — `theta_global_positivity_of_nonneg_source`.
* `\label{cor:Arrhenius}` — `tempUpperBound`, `theta_upper_bound_and_arrhenius_bounds`.
* `\label{thm:c_bounds}` — `chemical_fraction_bounds`.
* `\label{lem:F_sign}` — `doubleWellFDeriv_boundary_sign`.
* `\label{thm:phi_bounds}` — `phase_variable_bounds`, `admissible_domain_invariance`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_21756

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Temperature Positivity & Upper Bound (Theorem 3.1, Remark 3.2, Corollary 3.3) -/

section TemperatureBounds

variable {N : ℕ}

/-- Affine temperature sub-solution $\underline{\theta}(t) = \theta_* - \frac{C_0}{\rho c_p} t$
from Theorem 3.1. -/
def tempLowerBound (θ_star C₀ ρ c_p t : ℝ) : ℝ :=
  θ_star - (C₀ / (ρ * c_p)) * t

/-- Definitional unfolding of `tempLowerBound`. -/
theorem tempLowerBound_def (θ_star C₀ ρ c_p t : ℝ) :
    tempLowerBound θ_star C₀ ρ c_p t = θ_star - (C₀ / (ρ * c_p)) * t := rfl

/-- At $t = 0$, $\underline{\theta}(0) = \theta_*$. -/
@[simp]
theorem tempLowerBound_zero (θ_star C₀ ρ c_p : ℝ) :
    tempLowerBound θ_star C₀ ρ c_p 0 = θ_star := by
  simp [tempLowerBound]

/-- When $C_0 = 0$, $\underline{\theta}(t) = \theta_*$ for all $t$. -/
@[simp]
theorem tempLowerBound_zero_source (θ_star ρ c_p t : ℝ) :
    tempLowerBound θ_star 0 ρ c_p t = θ_star := by
  simp [tempLowerBound]

/-- When $C_0 \ge 0$ and $\rho, c_p > 0$, $\underline{\theta}(t)$ is non-increasing in $t$. -/
theorem tempLowerBound_antitone {θ_star C₀ ρ c_p : ℝ}
    (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) (hcp : 0 < c_p) :
    Antitone (tempLowerBound θ_star C₀ ρ c_p) := by
  intro s t hst
  dsimp [tempLowerBound]
  have hslope : 0 ≤ C₀ / (ρ * c_p) := div_nonneg hC₀ (mul_pos hρ hcp).le
  nlinarith

/-- Positivity horizon $T_0 = \frac{\rho c_p \theta_*}{C_0} \in (0, \infty]$ with the convention
$T_0 = +\infty$ when $C_0 \le 0$ (Theorem 3.1). -/
def tempPositivityHorizon (θ_star C₀ ρ c_p : ℝ) : ℝ≥0∞ :=
  if C₀ ≤ 0 then ⊤ else ENNReal.ofReal (ρ * c_p * θ_star / C₀)

/-- Definitional unfolding of `tempPositivityHorizon`. -/
theorem tempPositivityHorizon_def (θ_star C₀ ρ c_p : ℝ) :
    tempPositivityHorizon θ_star C₀ ρ c_p =
      if C₀ ≤ 0 then ⊤ else ENNReal.ofReal (ρ * c_p * θ_star / C₀) := rfl

/-- When $C_0 = 0$, the positivity horizon is $T_0 = +\infty$. -/
@[simp]
theorem tempPositivityHorizon_zero_source (θ_star ρ c_p : ℝ) :
    tempPositivityHorizon θ_star 0 ρ c_p = ⊤ := by
  simp [tempPositivityHorizon]

/-- When $\theta_*, \rho, c_p > 0$, the positivity horizon $T_0$ is strictly positive. -/
theorem tempPositivityHorizon_pos {θ_star C₀ ρ c_p : ℝ}
    (hθ : 0 < θ_star) (hρ : 0 < ρ) (hcp : 0 < c_p) :
    0 < tempPositivityHorizon θ_star C₀ ρ c_p := by
  dsimp [tempPositivityHorizon]
  split_ifs with hC₀
  · exact ENNReal.zero_lt_top
  · push Not at hC₀
    rw [ENNReal.ofReal_pos]
    exact div_pos (mul_pos (mul_pos hρ hcp) hθ) hC₀

/-- For every $t \ge 0$ with $t < T_0$, the sub-solution $\underline{\theta}(t)$ is strictly
positive. -/
theorem tempLowerBound_pos_of_lt_horizon {θ_star C₀ ρ c_p t : ℝ}
    (hθ : 0 < θ_star) (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) (hcp : 0 < c_p)
    (ht : 0 ≤ t) (hlt : ENNReal.ofReal t < tempPositivityHorizon θ_star C₀ ρ c_p) :
    0 < tempLowerBound θ_star C₀ ρ c_p t := by
  dsimp [tempLowerBound]
  rcases hC₀.eq_or_lt with rfl | hC₀_pos
  · simpa using hθ
  · have hnot : ¬ (C₀ ≤ 0) := not_le.mpr hC₀_pos
    have hlt' : ENNReal.ofReal t < ENNReal.ofReal (ρ * c_p * θ_star / C₀) := by
      simpa [tempPositivityHorizon, hnot] using hlt
    have ht_real : t < ρ * c_p * θ_star / C₀ :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt'
    have hρcp : 0 < ρ * c_p := mul_pos hρ hcp
    rw [lt_div_iff₀ hC₀_pos] at ht_real
    have hmul : (C₀ / (ρ * c_p)) * t < θ_star := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hρcp]
      nlinarith
    linarith

/-- Uniform lower bound $\underline{\theta}_{\mathcal{T}} = \min_{t \in [0, \mathcal{T}]}
\underline{\theta}(t) = \theta_* - \frac{C_0}{\rho c_p}\mathcal{T}$ on $[0, \mathcal{T}]$
(`\eqref{eq3.1}`). -/
def tempLowerBoundOnInterval (θ_star C₀ ρ c_p 𝒯 : ℝ) : ℝ :=
  tempLowerBound θ_star C₀ ρ c_p 𝒯

/-- Definitional unfolding of `tempLowerBoundOnInterval`. -/
theorem tempLowerBoundOnInterval_def (θ_star C₀ ρ c_p 𝒯 : ℝ) :
    tempLowerBoundOnInterval θ_star C₀ ρ c_p 𝒯 = tempLowerBound θ_star C₀ ρ c_p 𝒯 := rfl

/-- When $0 \le \mathcal{T} < T_0$, $\underline{\theta}_{\mathcal{T}} > 0$. -/
theorem tempLowerBoundOnInterval_pos {θ_star C₀ ρ c_p 𝒯 : ℝ}
    (hθ : 0 < θ_star) (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) (hcp : 0 < c_p)
    (h𝒯 : 0 ≤ 𝒯) (hlt : ENNReal.ofReal 𝒯 < tempPositivityHorizon θ_star C₀ ρ c_p) :
    0 < tempLowerBoundOnInterval θ_star C₀ ρ c_p 𝒯 :=
  tempLowerBound_pos_of_lt_horizon hθ hC₀ hρ hcp h𝒯 hlt

/-- For every $t \in [0, \mathcal{T}]$, $\underline{\theta}_{\mathcal{T}} \le
\underline{\theta}(t)$. -/
theorem tempLowerBoundOnInterval_le {θ_star C₀ ρ c_p 𝒯 t : ℝ}
    (hC₀ : 0 ≤ C₀) (hρ : 0 < ρ) (hcp : 0 < c_p) (ht : t ∈ Set.Icc 0 𝒯) :
    tempLowerBoundOnInterval θ_star C₀ ρ c_p 𝒯 ≤ tempLowerBound θ_star C₀ ρ c_p t :=
  tempLowerBound_antitone hC₀ hρ hcp ht.2

/-- **Theorem 3.1**: Under hypotheses `(H1)`–`(H6)`, for every
$\mathcal{T} > 0$ with $\mathcal{T} < T_0 = \frac{\rho c_p \theta_*}{C_0}$, any weak solution
$\theta$ satisfies $\theta(x, t) \ge \underline{\theta}(t) \ge \underline{\theta}_{\mathcal{T}} > 0$
a.e. in $\Omega$ for all $t \in [0, \mathcal{T}]$. -/
theorem theta_positivity
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_star C₀ M_S 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (h𝒯 : 0 < 𝒯)
    (h𝒯_lt : ENNReal.ofReal 𝒯 < tempPositivityHorizon θ_star C₀ ρ c_p)
    (hk : HasConductivityBounds k)
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hθ_star : 0 < θ_star) (hC₀ : 0 ≤ C₀)
    (hθ₀_lb : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))), θ_star ≤ θ₀ x)
    (hH_meas : ∀ t ∈ Set.Ioo 0 𝒯,
      AEStronglyMeasurable (H_ext t) (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (hS_bounds : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        -C₀ ≤ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x ∧
        |H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x| ≤ M_S)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ)
    (hw_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pNegPart (θ t -
        TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t)))‖ ^ 2) (Set.Icc 0 𝒯))
    (hw_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pNegPart (θ s -
          TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p s)))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (w1pNegPart (θ t -
            TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t))) x) t) :
    (∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      tempLowerBound θ_star C₀ ρ c_p t ≤ TauCeti.W1p.value (θ t) x) ∧
    (∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      tempLowerBoundOnInterval θ_star C₀ ρ c_p 𝒯 ≤ TauCeti.W1p.value (θ t) x) ∧
    (0 < tempLowerBoundOnInterval θ_star C₀ ρ c_p 𝒯) ∧
    (∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 < TauCeti.W1p.value (θ t) x) := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨_, k_star, _, hk_star, _, hk_bounds⟩ := hk
  obtain ⟨hρ, hcp, _, _, _, _, _, _, _, _, _⟩ := hparam
  have hρcp : 0 < ρ * c_p := mul_pos hρ hcp
  let w : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦
    θ t - TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t)
  let ψ : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pNegPart (w t)
  let Φ : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ t)‖ ^ 2
  let Φ' : ℝ → ℝ := fun t ↦
    -2 * ∫ x in Ω_open, (dt_θ t x - (-(C₀ / (ρ * c_p)))) * TauCeti.W1p.value (ψ t) x
  have hΦ_deriv : ∀ t ∈ Set.Ioo 0 𝒯, Φ' t ≤ 0 * Φ t := by
    intro t ht
    have hweak := h_sol.1.2.1 t ht (ψ t)
    have h_a_nonpos :
        (∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
          ⟪TauCeti.W1p.gradient (θ t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      have hgw : ⇑(TauCeti.W1p.gradient (w t)) =ᵐ[μ] ⇑(TauCeti.W1p.gradient (θ t)) := by
        have hsub : w t = θ t -
            TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t) := rfl
        have h1 : ⇑(TauCeti.W1p.gradient (w t)) =ᵐ[μ]
            TauCeti.W1p.gradient (θ t) -
              TauCeti.W1p.gradient ((TauCeti.W1p.const
                (tempLowerBound θ_star C₀ ρ c_p t) : TauCeti.W1p volume Ω_open 2)) := by
          rw [hsub]
          simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
            Lp.coeFn_sub (TauCeti.W1p.gradient (θ t))
              (TauCeti.W1p.gradient ((TauCeti.W1p.const
                (tempLowerBound θ_star C₀ ρ c_p t) : TauCeti.W1p volume Ω_open 2)))
        filter_upwards [h1,
          Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
        rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
      filter_upwards [hgw, inner_gradient_w1pNegPart_ae (w t)] with x hgx hinner
      have hk_nn : 0 ≤ k (TauCeti.W1p.value (φ t) x) :=
        le_trans hk_star.le (hk_bounds _).1
      dsimp [ψ]
      rw [← hgx, hinner]
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient (w1pNegPart (w t)) x‖]
    have hS_meas : AEStronglyMeasurable
        (fun x ↦ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) μ :=
      ((hH_meas t ht).add ((Lp.aestronglyMeasurable (dt_c t)).const_mul _)).add
        ((Lp.aestronglyMeasurable (dt_φ t)).const_mul _)
    have hint_l : Integrable (fun x ↦ (-C₀) * TauCeti.W1p.value (ψ t) x) μ :=
      ((Lp.memLp (TauCeti.W1p.value (ψ t))).integrable (by norm_num)).const_mul (-C₀)
    have hint_r : Integrable (fun x ↦
        (H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) *
          TauCeti.W1p.value (ψ t) x) μ := by
      refine (((Lp.memLp (TauCeti.W1p.value (ψ t))).integrable (by norm_num)).norm.const_mul
          M_S).mono'
        (hS_meas.mul (Lp.aestronglyMeasurable (TauCeti.W1p.value (ψ t)))) ?_
      filter_upwards [hS_bounds t ht] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
    have h_rhs_ge :
        (∫ x in Ω_open, (-C₀) * TauCeti.W1p.value (ψ t) x) ≤
        ∫ x in Ω_open,
          (H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) *
            TauCeti.W1p.value (ψ t) x := by
      refine integral_mono_ae hint_l hint_r ?_
      filter_upwards [hS_bounds t ht, w1pNegPart_nonneg_ae (w t)] with x hx hψ_nn
      exact mul_le_mul_of_nonneg_right hx.1 hψ_nn
    have hint_dt1 : Integrable (fun x ↦ (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x) μ :=
      (((Lp.memLp (dt_θ t)).const_mul (ρ * c_p)).integrable_mul
        (Lp.memLp (TauCeti.W1p.value (ψ t))))
    have hdt_split :
        (∫ x in Ω_open, (ρ * c_p) * (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (ψ t) x) =
        (∫ x in Ω_open, (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x) -
          ∫ x in Ω_open, (-C₀) * TauCeti.W1p.value (ψ t) x := by
      rw [← integral_sub hint_dt1 hint_l]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hcancel : (ρ * c_p) * (-(C₀ / (ρ * c_p))) = -C₀ := by
        field_simp [hρcp.ne']
      calc (ρ * c_p) * (dt_θ t x - -(C₀ / (ρ * c_p))) * TauCeti.W1p.value (ψ t) x
          = (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x -
              ((ρ * c_p) * -(C₀ / (ρ * c_p))) * TauCeti.W1p.value (ψ t) x := by ring
        _ = (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x -
              (-C₀) * TauCeti.W1p.value (ψ t) x := by rw [hcancel]
    have hdt_pull :
        (∫ x in Ω_open, (ρ * c_p) * (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (ψ t) x) =
        (ρ * c_p) * ∫ x in Ω_open, (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (ψ t) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have h_ge_zero :
        0 ≤ (ρ * c_p) * ∫ x in Ω_open, (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (ψ t) x := by
      linarith
    have h_int_nn :
        0 ≤ ∫ x in Ω_open, (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (ψ t) x :=
      nonneg_of_mul_nonneg_right h_ge_zero hρcp
    dsimp [Φ']
    linarith
  have hgr := le_mul_exp_of_hasDerivAt_le_mul_Ioo hw_cont hw_deriv hΦ_deriv
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ, ψ, w]
    rw [norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae]
    filter_upwards [TauCeti.W1p.value_sub_ae (θ 0)
        (TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p 0)),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (tempLowerBound θ_star C₀ ρ c_p 0),
      h_sol.1.1, hθ₀_lb] with x hsub hc hθ0 hlb
    rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply,
      tempLowerBound_zero, hθ0]
    linarith
  have h_main : ∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂μ, tempLowerBound θ_star C₀ ρ c_p t ≤ TauCeti.W1p.value (θ t) x := by
    intro t ht
    have hΦt_le : Φ t ≤ 0 := by
      have h1 : Φ t ≤ Φ 0 * Real.exp (0 * t) := hgr t ht
      rw [hΦ0, zero_mul] at h1
      exact h1
    have hΦt_zero : Φ t = 0 := le_antisymm hΦt_le (sq_nonneg _)
    have hw_nn := (norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae (w t)).mp hΦt_zero
    filter_upwards [hw_nn,
      TauCeti.W1p.value_sub_ae (θ t)
        (TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t)),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (tempLowerBound θ_star C₀ ρ c_p t)] with x hwx hsub hc
    rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply] at hwx
    linarith
  have h_min_pos := tempLowerBoundOnInterval_pos hθ_star hC₀ hρ hcp h𝒯.le h𝒯_lt
  refine ⟨h_main, ?_, h_min_pos, ?_⟩
  · intro t ht
    filter_upwards [h_main t ht] with x hx
    exact le_trans (tempLowerBoundOnInterval_le hC₀ hρ hcp ht) hx
  · intro t ht
    have hpos := tempLowerBound_pos_of_lt_horizon hθ_star hC₀ hρ hcp ht.1
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) h𝒯_lt)
    filter_upwards [h_main t ht] with x hx
    exact lt_of_lt_of_le hpos hx

/-- **Remark 3.2**: When $C_0 = 0$ (nonnegative total thermal source),
the positivity horizon is $T_0 = +\infty$, the sub-solution $\underline{\theta}(t) = \theta_*$ is
constant, and $\theta(x, t) \ge \theta_* > 0$ holds on $[0, \mathcal{T}]$ for every
$\mathcal{T} > 0$. -/
theorem theta_global_positivity_of_nonneg_source
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_star M_S 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (h𝒯 : 0 < 𝒯)
    (hk : HasConductivityBounds k)
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hθ_star : 0 < θ_star)
    (hθ₀_lb : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))), θ_star ≤ θ₀ x)
    (hH_meas : ∀ t ∈ Set.Ioo 0 𝒯,
      AEStronglyMeasurable (H_ext t) (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (hS_nonneg : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x ∧
        |H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x| ≤ M_S)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ)
    (hw_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pNegPart (θ t -
        TauCeti.W1p.const (tempLowerBound θ_star 0 ρ c_p t)))‖ ^ 2) (Set.Icc 0 𝒯))
    (hw_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pNegPart (θ s -
          TauCeti.W1p.const (tempLowerBound θ_star 0 ρ c_p s)))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (dt_θ t x - (-(0 / (ρ * c_p)))) *
          TauCeti.W1p.value (w1pNegPart (θ t -
            TauCeti.W1p.const (tempLowerBound θ_star 0 ρ c_p t))) x) t) :
    ∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      θ_star ≤ TauCeti.W1p.value (θ t) x := by
  have hS' : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        -(0 : ℝ) ≤ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x ∧
        |H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x| ≤ M_S := by
    intro t ht
    simpa only [neg_zero] using hS_nonneg t ht
  have hres := theta_positivity h𝒯
    (by simp only [tempPositivityHorizon_zero_source]; exact ENNReal.coe_lt_top)
    hk hparam hθ_star le_rfl hθ₀_lb hH_meas hS' h_sol hw_cont hw_deriv
  intro t ht
  simpa only [tempLowerBound_zero_source] using hres.1 t ht

/-- Affine temperature super-solution $\overline{\theta}(t) = M_0 + \frac{t}{\rho c_p} M_S$
from Corollary 3.3. -/
def tempUpperBound (M₀ M_S ρ c_p t : ℝ) : ℝ :=
  M₀ + (t / (ρ * c_p)) * M_S

/-- Definitional unfolding of `tempUpperBound`. -/
theorem tempUpperBound_def (M₀ M_S ρ c_p t : ℝ) :
    tempUpperBound M₀ M_S ρ c_p t = M₀ + (t / (ρ * c_p)) * M_S := rfl

/-- At $t = 0$, $\overline{\theta}(0) = M_0$. -/
@[simp]
theorem tempUpperBound_zero (M₀ M_S ρ c_p : ℝ) :
    tempUpperBound M₀ M_S ρ c_p 0 = M₀ := by
  simp [tempUpperBound]

/-- When $M_S \ge 0$ and $\rho, c_p > 0$, $\overline{\theta}(t)$ is monotone in $t$. -/
theorem tempUpperBound_monotone {M₀ M_S ρ c_p : ℝ}
    (hM_S : 0 ≤ M_S) (hρ : 0 < ρ) (hcp : 0 < c_p) :
    Monotone (tempUpperBound M₀ M_S ρ c_p) := by
  intro s t hst
  dsimp [tempUpperBound]
  have hdiv : s / (ρ * c_p) ≤ t / (ρ * c_p) :=
    div_le_div_of_nonneg_right hst (mul_pos hρ hcp).le
  nlinarith

/-- **Corollary 3.3**: For every $\mathcal{T} < T_0$, there exists $M > 0$ such that for all
$t \in [0, \mathcal{T}]$,
$0 < \underline{\theta}_{\mathcal{T}} \le \theta(x, t) \le \overline{\theta}(t) =
M_0 + \frac{t}{\rho c_p} M_S$ and
$0 \le K_d(\theta(x, t)), K_r(\theta(x, t)) \le M$ a.e. in $\Omega$. -/
theorem theta_upper_bound_and_arrhenius_bounds
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_star M₀ C₀ M_S 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (h𝒯 : 0 < 𝒯)
    (h𝒯_lt : ENNReal.ofReal 𝒯 < tempPositivityHorizon θ_star C₀ ρ c_p)
    (hk : HasConductivityBounds k)
    (hK : HasKineticRateBounds K_d K_r)
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hθ_star : 0 < θ_star) (hC₀ : 0 ≤ C₀) (_hM_S : 0 ≤ M_S)
    (hθ₀_bounds : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      θ_star ≤ θ₀ x ∧ θ₀ x ≤ M₀)
    (hH_meas : ∀ t ∈ Set.Ioo 0 𝒯,
      AEStronglyMeasurable (H_ext t) (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (hS_bounds : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        -C₀ ≤ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x ∧
        |H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x| ≤ M_S)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ)
    (hw_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pNegPart (θ t -
        TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t)))‖ ^ 2) (Set.Icc 0 𝒯))
    (hw_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pNegPart (θ s -
          TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p s)))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (w1pNegPart (θ t -
            TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t))) x) t)
    (hz_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pNegPart
        (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p t) - θ t))‖ ^ 2) (Set.Icc 0 𝒯))
    (hz_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pNegPart
          (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p s) - θ s))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (M_S / (ρ * c_p) - dt_θ t x) *
          TauCeti.W1p.value (w1pNegPart
            (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p t) - θ t)) x) t) :
    (∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      tempLowerBoundOnInterval θ_star C₀ ρ c_p 𝒯 ≤ TauCeti.W1p.value (θ t) x ∧
      TauCeti.W1p.value (θ t) x ≤ tempUpperBound M₀ M_S ρ c_p t) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ K_d (TauCeti.W1p.value (θ t) x) ∧ K_d (TauCeti.W1p.value (θ t) x) ≤ M ∧
        0 ≤ K_r (TauCeti.W1p.value (θ t) x) ∧ K_r (TauCeti.W1p.value (θ t) x) ≤ M) := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  have hθ_lb := (theta_positivity h𝒯 h𝒯_lt hk hparam hθ_star hC₀
    (hθ₀_bounds.mono fun _ h ↦ h.1) hH_meas hS_bounds h_sol hw_cont hw_deriv).2.1
  obtain ⟨_, k_star, _, hk_star, _, hk_bounds⟩ := hk
  obtain ⟨hρ, hcp, _, _, _, _, _, _, _, _, _⟩ := hparam
  have hρcp : 0 < ρ * c_p := mul_pos hρ hcp
  let z : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦
    TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p t) - θ t
  let ψ : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pNegPart (z t)
  let Φ : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ t)‖ ^ 2
  let Φ' : ℝ → ℝ := fun t ↦
    -2 * ∫ x in Ω_open, (M_S / (ρ * c_p) - dt_θ t x) * TauCeti.W1p.value (ψ t) x
  have hΦ_deriv : ∀ t ∈ Set.Ioo 0 𝒯, Φ' t ≤ 0 * Φ t := by
    intro t ht
    have hweak := h_sol.1.2.1 t ht (ψ t)
    have h_a_nonpos :
        (∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
          ⟪TauCeti.W1p.gradient (z t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [inner_gradient_w1pNegPart_ae (z t)] with x hinner
      have hk_nn : 0 ≤ k (TauCeti.W1p.value (φ t) x) :=
        le_trans hk_star.le (hk_bounds _).1
      dsimp [ψ]
      rw [hinner]
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient (w1pNegPart (z t)) x‖]
    have hgz : ⇑(TauCeti.W1p.gradient (z t)) =ᵐ[μ] -(⇑(TauCeti.W1p.gradient (θ t))) := by
      have hsub : z t =
          TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p t) - θ t := rfl
      have h1 : ⇑(TauCeti.W1p.gradient (z t)) =ᵐ[μ]
          TauCeti.W1p.gradient ((TauCeti.W1p.const
            (tempUpperBound M₀ M_S ρ c_p t) : TauCeti.W1p volume Ω_open 2)) -
            TauCeti.W1p.gradient (θ t) := by
        rw [hsub]
        simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
          Lp.coeFn_sub (TauCeti.W1p.gradient ((TauCeti.W1p.const
            (tempUpperBound M₀ M_S ρ c_p t) : TauCeti.W1p volume Ω_open 2)))
            (TauCeti.W1p.gradient (θ t))
      filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
      rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, zero_sub, Pi.neg_apply]
    have h_a_ge :
        0 ≤ ∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
          ⟪TauCeti.W1p.gradient (θ t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ := by
      have heq :
          (∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
            ⟪TauCeti.W1p.gradient (z t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) =
          -(∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
            ⟪TauCeti.W1p.gradient (θ t) x, TauCeti.W1p.gradient (ψ t) x⟫_ℝ) := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hgz] with x hgx
        rw [hgx, Pi.neg_apply, inner_neg_left, mul_neg]
      linarith
    have hS_meas : AEStronglyMeasurable
        (fun x ↦ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) μ :=
      ((hH_meas t ht).add ((Lp.aestronglyMeasurable (dt_c t)).const_mul _)).add
        ((Lp.aestronglyMeasurable (dt_φ t)).const_mul _)
    have hint_l : Integrable (fun x ↦
        (H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) *
          TauCeti.W1p.value (ψ t) x) μ := by
      refine (((Lp.memLp (TauCeti.W1p.value (ψ t))).integrable (by norm_num)).norm.const_mul
          M_S).mono'
        (hS_meas.mul (Lp.aestronglyMeasurable (TauCeti.W1p.value (ψ t)))) ?_
      filter_upwards [hS_bounds t ht] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
    have hint_r : Integrable (fun x ↦ M_S * TauCeti.W1p.value (ψ t) x) μ :=
      ((Lp.memLp (TauCeti.W1p.value (ψ t))).integrable (by norm_num)).const_mul M_S
    have h_rhs_le :
        (∫ x in Ω_open,
          (H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) *
            TauCeti.W1p.value (ψ t) x) ≤
        ∫ x in Ω_open, M_S * TauCeti.W1p.value (ψ t) x := by
      refine integral_mono_ae hint_l hint_r ?_
      filter_upwards [hS_bounds t ht, w1pNegPart_nonneg_ae (z t)] with x hx hψ_nn
      exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hx.2) hψ_nn
    have hint_dt1 : Integrable (fun x ↦ (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x) μ :=
      (((Lp.memLp (dt_θ t)).const_mul (ρ * c_p)).integrable_mul
        (Lp.memLp (TauCeti.W1p.value (ψ t))))
    have hdt_split :
        (∫ x in Ω_open, (ρ * c_p) * (M_S / (ρ * c_p) - dt_θ t x) *
          TauCeti.W1p.value (ψ t) x) =
        (∫ x in Ω_open, M_S * TauCeti.W1p.value (ψ t) x) -
          ∫ x in Ω_open, (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x := by
      rw [← integral_sub hint_r hint_dt1]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hcancel : (ρ * c_p) * (M_S / (ρ * c_p)) = M_S := by
        field_simp [hρcp.ne']
      calc (ρ * c_p) * (M_S / (ρ * c_p) - dt_θ t x) * TauCeti.W1p.value (ψ t) x
          = ((ρ * c_p) * (M_S / (ρ * c_p))) * TauCeti.W1p.value (ψ t) x -
              (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x := by ring
        _ = M_S * TauCeti.W1p.value (ψ t) x -
              (ρ * c_p) * dt_θ t x * TauCeti.W1p.value (ψ t) x := by rw [hcancel]
    have hdt_pull :
        (∫ x in Ω_open, (ρ * c_p) * (M_S / (ρ * c_p) - dt_θ t x) *
          TauCeti.W1p.value (ψ t) x) =
        (ρ * c_p) * ∫ x in Ω_open, (M_S / (ρ * c_p) - dt_θ t x) *
          TauCeti.W1p.value (ψ t) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have h_ge_zero :
        0 ≤ (ρ * c_p) * ∫ x in Ω_open, (M_S / (ρ * c_p) - dt_θ t x) *
          TauCeti.W1p.value (ψ t) x := by
      linarith
    have h_int_nn :
        0 ≤ ∫ x in Ω_open, (M_S / (ρ * c_p) - dt_θ t x) *
          TauCeti.W1p.value (ψ t) x :=
      nonneg_of_mul_nonneg_right h_ge_zero hρcp
    dsimp [Φ']
    linarith
  have hgr := le_mul_exp_of_hasDerivAt_le_mul_Ioo hz_cont hz_deriv hΦ_deriv
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ, ψ, z]
    rw [norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae]
    filter_upwards [TauCeti.W1p.value_sub_ae
        (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p 0)) (θ 0),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (tempUpperBound M₀ M_S ρ c_p 0),
      h_sol.1.1, hθ₀_bounds] with x hsub hc hθ0 hb
    rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply,
      tempUpperBound_zero, hθ0]
    linarith [hb.2]
  have h_ub : ∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂μ, TauCeti.W1p.value (θ t) x ≤ tempUpperBound M₀ M_S ρ c_p t := by
    intro t ht
    have hΦt_le : Φ t ≤ 0 := by
      have h1 : Φ t ≤ Φ 0 * Real.exp (0 * t) := hgr t ht
      rw [hΦ0, zero_mul] at h1
      exact h1
    have hΦt_zero : Φ t = 0 := le_antisymm hΦt_le (sq_nonneg _)
    have hz_nn := (norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae (z t)).mp hΦt_zero
    filter_upwards [hz_nn,
      TauCeti.W1p.value_sub_ae
        (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p t)) (θ t),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (tempUpperBound M₀ M_S ρ c_p t)] with x hzx hsub hc
    rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply] at hzx
    linarith
  have hθ_min_pos := tempLowerBoundOnInterval_pos hθ_star hC₀ hρ hcp h𝒯.le h𝒯_lt
  obtain ⟨_, _, hK_nn, hK_bdd⟩ := hK
  obtain ⟨M, hM_pos, hM_le⟩ := hK_bdd _ hθ_min_pos
  refine ⟨fun t ht ↦ ?_, ⟨M, hM_pos, fun t ht ↦ ?_⟩⟩
  · filter_upwards [hθ_lb t ht, h_ub t ht] with x h1 h2
    exact ⟨h1, h2⟩
  · filter_upwards [hθ_lb t ht] with x hx
    have hθ_pos : 0 < TauCeti.W1p.value (θ t) x := lt_of_lt_of_le hθ_min_pos hx
    exact ⟨(hK_nn _ hθ_pos).1, (hM_le _ hx).1, (hK_nn _ hθ_pos).2, (hM_le _ hx).2⟩

end TemperatureBounds

/-! ### 2. Confinement of the Chemical Fraction $c$ in $[0, 1]$ (Theorem 3.4) -/

section ChemicalBounds

variable {N : ℕ}

/-- **Theorem 3.4**: Under hypotheses `(H1)`–`(H6)`, whenever $\theta > 0$
and $0 \le K_d(\theta), K_r(\theta) \le M$ a.e. on $Q_{\mathcal{T}}$, any solution $c$ satisfies
$0 \le c(x, t) \le 1$ a.e. in $\Omega$ for all $t \in [0, \mathcal{T}]$. -/
theorem chemical_fraction_bounds
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hK_on : ∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ K_d (TauCeti.W1p.value (θ t) x) ∧ 0 ≤ K_r (TauCeti.W1p.value (θ t) x))
    (hc₀ : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value c₀ x ∧ TauCeti.W1p.value c₀ x ≤ 1)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ)
    (hv_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pPosPart (c t - TauCeti.W1p.const 1))‖ ^ 2) (Set.Icc 0 𝒯))
    (hv_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pPosPart (c s - TauCeti.W1p.const 1))‖ ^ 2)
        (2 * ∫ x in Ω_open, dt_c t x *
          TauCeti.W1p.value (w1pPosPart (c t - TauCeti.W1p.const 1)) x) t) :
    ∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ 1 := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨_, _, _, _, _, _, hβ, hγ, _, _, _⟩ := hparam
  have hc_weak := h_sol.2.1
  -- Part 1: Lower bound c ≥ 0
  let ψ_neg : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pNegPart (c t)
  let Φ_neg : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ_neg t)‖ ^ 2
  let Φ_neg' : ℝ → ℝ := fun t ↦
    -2 * ∫ x in Ω_open, dt_c t x * TauCeti.W1p.value (ψ_neg t) x
  have hΦ_neg_deriv : ∀ t ∈ Set.Ioo 0 𝒯, Φ_neg' t ≤ 0 * Φ_neg t := by
    intro t ht
    have hweak := hc_weak.2.1 t ht (ψ_neg t)
    have hdiff_nonpos :
        (∫ x in Ω_open, d_c *
          ⟪TauCeti.W1p.gradient (c t) x, TauCeti.W1p.gradient (ψ_neg t) x⟫_ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [inner_gradient_w1pNegPart_ae (c t)] with x hinner
      dsimp [ψ_neg]
      rw [hinner]
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient (w1pNegPart (c t)) x‖]
    have hreact_nonneg :
        0 ≤ ∫ x in Ω_open,
          (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
            γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
          TauCeti.W1p.value (ψ_neg t) x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hK_on t (Set.Ioo_subset_Icc_self ht), w1pNegPart_value_ae (c t)] with x hK hψ
      dsimp [ψ_neg]
      rw [hψ]
      rcases lt_or_ge (TauCeti.W1p.value (c t) x) 0 with hneg | hnn
      · have hm : max (-TauCeti.W1p.value (c t) x) 0 = -TauCeti.W1p.value (c t) x :=
          max_eq_left (by linarith)
        rw [hm]
        have h1 : 0 ≤ β * K_d (TauCeti.W1p.value (θ t) x) *
            (TauCeti.W1p.value (c t) x * TauCeti.W1p.value (c t) x) :=
          mul_nonneg (mul_nonneg hβ.le hK.1) (mul_self_nonneg _)
        have h2 : 0 ≤ γ * K_r (TauCeti.W1p.value (θ t) x) *
            ((1 - TauCeti.W1p.value (c t) x) * (-TauCeti.W1p.value (c t) x)) :=
          mul_nonneg (mul_nonneg hγ.le hK.2) (mul_nonneg (by linarith) (by linarith))
        nlinarith
      · rw [max_eq_right (neg_nonpos.mpr hnn), mul_zero]
    have hdt_eq :
        (∫ x in Ω_open, 1 * dt_c t x * TauCeti.W1p.value (ψ_neg t) x) =
        ∫ x in Ω_open, dt_c t x * TauCeti.W1p.value (ψ_neg t) x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    dsimp [Φ_neg']
    linarith
  have hgr_neg := le_mul_exp_of_hasDerivAt_le_mul_Ioo
    hc_weak.2.2.2.2.2.2.1 hc_weak.2.2.2.2.2.2.2 hΦ_neg_deriv
  have hΦ_neg0 : Φ_neg 0 = 0 := by
    dsimp [Φ_neg, ψ_neg]
    rw [norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae]
    filter_upwards [hc_weak.1, hc₀] with x hc0 hinit
    rw [hc0]; exact hinit.1
  -- Part 2: Upper bound c ≤ 1
  let v : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦
    c t - TauCeti.W1p.const 1
  let ψ_pos : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pPosPart (v t)
  let Φ_pos : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ_pos t)‖ ^ 2
  let Φ_pos' : ℝ → ℝ := fun t ↦
    2 * ∫ x in Ω_open, dt_c t x * TauCeti.W1p.value (ψ_pos t) x
  have hΦ_pos_deriv : ∀ t ∈ Set.Ioo 0 𝒯, Φ_pos' t ≤ 0 * Φ_pos t := by
    intro t ht
    have hweak := hc_weak.2.1 t ht (ψ_pos t)
    have hgv : ⇑(TauCeti.W1p.gradient (v t)) =ᵐ[μ] ⇑(TauCeti.W1p.gradient (c t)) := by
      have hsub : v t = c t - (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2) := rfl
      have h1 : ⇑(TauCeti.W1p.gradient (v t)) =ᵐ[μ]
          TauCeti.W1p.gradient (c t) -
            TauCeti.W1p.gradient
              (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2) := by
        rw [hsub]
        simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
          Lp.coeFn_sub (TauCeti.W1p.gradient (c t))
            (TauCeti.W1p.gradient
              (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2))
      filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
      rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
    have hdiff_nonneg :
        0 ≤ ∫ x in Ω_open, d_c *
          ⟪TauCeti.W1p.gradient (c t) x, TauCeti.W1p.gradient (ψ_pos t) x⟫_ℝ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hgv, inner_gradient_w1pPosPart_ae (v t)] with x hgx hinner
      dsimp [ψ_pos]
      rw [← hgx, hinner]
      nlinarith [sq_nonneg ‖TauCeti.W1p.gradient (w1pPosPart (v t)) x‖]
    have hreact_nonpos :
        (∫ x in Ω_open,
          (-β * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
            γ * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x)) *
          TauCeti.W1p.value (ψ_pos t) x) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [hK_on t (Set.Ioo_subset_Icc_self ht),
        w1pPosPart_value_ae (v t),
        TauCeti.W1p.value_sub_ae (c t) (TauCeti.W1p.const 1),
        Lp.coeFn_const (2 : ℝ≥0∞) μ (1 : ℝ)] with x hK hψ hsub hc1
      have hψ_eq : TauCeti.W1p.value (ψ_pos t) x = max (TauCeti.W1p.value (c t) x - 1) 0 := by
        dsimp [ψ_pos, v]
        rw [hψ, hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc1, Function.const_apply]
      rw [hψ_eq, Pi.zero_apply]
      rcases lt_or_ge 1 (TauCeti.W1p.value (c t) x) with hgt | hle
      · have hm : max (TauCeti.W1p.value (c t) x - 1) 0 = TauCeti.W1p.value (c t) x - 1 :=
          max_eq_left (by linarith)
        rw [hm]
        have h1 : 0 ≤ β * K_d (TauCeti.W1p.value (θ t) x) *
            (TauCeti.W1p.value (c t) x * (TauCeti.W1p.value (c t) x - 1)) :=
          mul_nonneg (mul_nonneg hβ.le hK.1) (mul_nonneg (by linarith) (by linarith))
        have h2 : 0 ≤ γ * K_r (TauCeti.W1p.value (θ t) x) *
            ((TauCeti.W1p.value (c t) x - 1) * (TauCeti.W1p.value (c t) x - 1)) :=
          mul_nonneg (mul_nonneg hγ.le hK.2) (mul_self_nonneg _)
        nlinarith
      · rw [max_eq_right (by linarith), mul_zero]
    have hdt_eq :
        (∫ x in Ω_open, 1 * dt_c t x * TauCeti.W1p.value (ψ_pos t) x) =
        ∫ x in Ω_open, dt_c t x * TauCeti.W1p.value (ψ_pos t) x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    dsimp [Φ_pos']
    linarith
  have hgr_pos := le_mul_exp_of_hasDerivAt_le_mul_Ioo hv_cont hv_deriv hΦ_pos_deriv
  have hΦ_pos0 : Φ_pos 0 = 0 := by
    dsimp [Φ_pos, ψ_pos, v]
    rw [norm_sq_w1pPosPart_eq_zero_iff_nonpos_ae]
    filter_upwards [TauCeti.W1p.value_sub_ae (c 0) (TauCeti.W1p.const 1),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (1 : ℝ), hc_weak.1, hc₀] with x hsub hc1 hc0 hinit
    rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc1, Function.const_apply, hc0]
    linarith [hinit.2]
  intro t ht
  have h1 : Φ_neg t = 0 := by
    have hle : Φ_neg t ≤ Φ_neg 0 * Real.exp (0 * t) := hgr_neg t ht
    rw [hΦ_neg0, zero_mul] at hle
    exact le_antisymm hle (sq_nonneg _)
  have h2 : Φ_pos t = 0 := by
    have hle : Φ_pos t ≤ Φ_pos 0 * Real.exp (0 * t) := hgr_pos t ht
    rw [hΦ_pos0, zero_mul] at hle
    exact le_antisymm hle (sq_nonneg _)
  have hc_nn := (norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae (c t)).mp h1
  have hv_np := (norm_sq_w1pPosPart_eq_zero_iff_nonpos_ae (v t)).mp h2
  filter_upwards [hc_nn, hv_np,
    TauCeti.W1p.value_sub_ae (c t) (TauCeti.W1p.const 1),
    Lp.coeFn_const (2 : ℝ≥0∞) μ (1 : ℝ)] with x hx_nn hx_np hsub hc1
  rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc1, Function.const_apply] at hx_np
  exact ⟨hx_nn, by linarith⟩

end ChemicalBounds

/-! ### 3. Sign of $F'$ and Confinement of $\phi$ in $[0, 1]$ (Lemma 3.6, Theorem 3.7) -/

section PhaseBounds

variable {N : ℕ}

/-- **Lemma 3.6**: For $F'(\phi) = \frac{1}{2}\phi(1 - \phi)(1 - 2\phi)$:
* For $\phi < 0$: $F'(\phi) \cdot [\phi]^- \le 0$, i.e. $F'(\phi) \cdot (-[\phi]^-) \ge 0$;
* For $\phi > 1$: $F'(\phi) \cdot [\phi - 1]^+ \ge 0$;
and both inequalities hold everywhere on $\mathbb{R}$. -/
theorem doubleWellFDeriv_boundary_sign :
    (∀ φ : ℝ, φ < 0 →
      doubleWellFDeriv φ * max (-φ) 0 ≤ 0 ∧
      0 ≤ doubleWellFDeriv φ * (-max (-φ) 0)) ∧
    (∀ φ : ℝ, 1 < φ →
      0 ≤ doubleWellFDeriv φ * max (φ - 1) 0) ∧
    (∀ φ : ℝ, doubleWellFDeriv φ * max (-φ) 0 ≤ 0) ∧
    (∀ φ : ℝ, 0 ≤ doubleWellFDeriv φ * max (φ - 1) 0) := by
  have hneg_all : ∀ φ : ℝ, doubleWellFDeriv φ * max (-φ) 0 ≤ 0 := by
    intro φ
    rw [doubleWellFDeriv_def]
    rcases lt_or_ge φ 0 with hlt | hge
    · rw [max_eq_left (by linarith)]
      have hprod : 0 < (1 - φ) * (1 - 2 * φ) * (-φ) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      nlinarith
    · rw [max_eq_right (by linarith), mul_zero]
  have hpos_all : ∀ φ : ℝ, 0 ≤ doubleWellFDeriv φ * max (φ - 1) 0 := by
    intro φ
    rw [doubleWellFDeriv_def]
    rcases lt_or_ge 1 φ with hgt | hle
    · rw [max_eq_left (by linarith)]
      have hprod : 0 < φ * (2 * φ - 1) * ((φ - 1) * (φ - 1)) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (mul_self_pos.mpr (by linarith))
      nlinarith
    · rw [max_eq_right (by linarith), mul_zero]
  refine ⟨fun φ _ ↦ ⟨hneg_all φ, by linarith [hneg_all φ]⟩,
    fun φ _ ↦ hpos_all φ, hneg_all, hpos_all⟩

/-- **Theorem 3.7**: Under hypotheses `(H1)`–`(H6)` and
$c \in [0, 1]$ a.e. on $Q_{\mathcal{T}}$ (Theorem 3.4), any solution $\phi$ satisfies
$0 \le \phi(x, t) \le 1$ a.e. in $\Omega$ for all $t \in [0, \mathcal{T}]$. -/
theorem phase_variable_bounds
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hF : IsDoubleWellPotential F)
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hc_bounds : ∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ 1)
    (hφ₀ : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value φ₀ x ∧ TauCeti.W1p.value φ₀ x ≤ 1)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ)
    (hψ_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pPosPart (φ t - TauCeti.W1p.const 1))‖ ^ 2) (Set.Icc 0 𝒯))
    (hψ_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pPosPart (φ s - TauCeti.W1p.const 1))‖ ^ 2)
        (2 * ∫ x in Ω_open, dt_φ t x *
          TauCeti.W1p.value (w1pPosPart (φ t - TauCeti.W1p.const 1)) x) t) :
    ∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value (φ t) x ∧ TauCeti.W1p.value (φ t) x ≤ 1 := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨_, _, _, hτ, hε, hlam, _, _, _, _, _⟩ := hparam
  have hφ_weak := h_sol.2.2
  have hF_deriv_eq : deriv F = doubleWellFDeriv := by
    rw [hF]
    ext y
    exact (hasDerivAt_doubleWellF y).deriv
  obtain ⟨_, _, hsign_neg, hsign_pos⟩ := doubleWellFDeriv_boundary_sign
  -- Part 1: Lower bound φ ≥ 0
  let ψ_neg : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pNegPart (φ t)
  let Φ_neg : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ_neg t)‖ ^ 2
  let Φ_neg' : ℝ → ℝ := fun t ↦
    -2 * ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_neg t) x
  have hΦ_neg_deriv : ∀ t ∈ Set.Ioo 0 𝒯, Φ_neg' t ≤ 0 * Φ_neg t := by
    intro t ht
    have hweak := hφ_weak.2.1 t ht (ψ_neg t)
    have hdiff_nonpos :
        (∫ x in Ω_open, ε ^ 2 *
          ⟪TauCeti.W1p.gradient (φ t) x, TauCeti.W1p.gradient (ψ_neg t) x⟫_ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [inner_gradient_w1pNegPart_ae (φ t)] with x hinner
      dsimp [ψ_neg]
      rw [hinner]
      nlinarith [sq_nonneg ε, sq_nonneg ‖TauCeti.W1p.gradient (w1pNegPart (φ t)) x‖]
    have hforce_nonneg :
        0 ≤ ∫ x in Ω_open,
          (lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
            deriv F (TauCeti.W1p.value (φ t) x)) *
          TauCeti.W1p.value (ψ_neg t) x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hc_bounds t (Set.Ioo_subset_Icc_self ht),
        w1pNegPart_value_ae (φ t)] with x hc hψ
      dsimp [ψ_neg]
      rw [hF_deriv_eq, hψ]
      have hF_term : 0 ≤ -(doubleWellFDeriv (TauCeti.W1p.value (φ t) x) *
          max (-TauCeti.W1p.value (φ t) x) 0) :=
        neg_nonneg.mpr (hsign_neg _)
      rcases lt_or_ge (TauCeti.W1p.value (φ t) x) 0 with hneg | hnn
      · have hm : max (-TauCeti.W1p.value (φ t) x) 0 = -TauCeti.W1p.value (φ t) x :=
          max_eq_left (by linarith)
        rw [hm] at hF_term ⊢
        have hlam_term : 0 ≤ lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) *
            (-TauCeti.W1p.value (φ t) x) :=
          mul_nonneg (mul_nonneg hlam.le (by linarith [hc.1])) (by linarith)
        linarith
      · rw [max_eq_right (by linarith), mul_zero]
    have hdt_pull :
        (∫ x in Ω_open, τ_φ * dt_φ t x * TauCeti.W1p.value (ψ_neg t) x) =
        τ_φ * ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_neg t) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have h_τ_nonneg :
        0 ≤ τ_φ * ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_neg t) x := by linarith
    have h_int_nn : 0 ≤ ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_neg t) x :=
      nonneg_of_mul_nonneg_right h_τ_nonneg hτ
    dsimp [Φ_neg']
    linarith
  have hgr_neg := le_mul_exp_of_hasDerivAt_le_mul_Ioo
    hφ_weak.2.2.2.2.2.2.1 hφ_weak.2.2.2.2.2.2.2 hΦ_neg_deriv
  have hΦ_neg0 : Φ_neg 0 = 0 := by
    dsimp [Φ_neg, ψ_neg]
    rw [norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae]
    filter_upwards [hφ_weak.1, hφ₀] with x hφ0_eq hinit
    rw [hφ0_eq]; exact hinit.1
  -- Part 2: Upper bound φ ≤ 1
  let ψ : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦
    φ t - TauCeti.W1p.const 1
  let ψ_pos : ℝ → TauCeti.W1p volume Ω_open 2 := fun t ↦ w1pPosPart (ψ t)
  let Φ_pos : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.value (ψ_pos t)‖ ^ 2
  let Φ_pos' : ℝ → ℝ := fun t ↦
    2 * ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_pos t) x
  have hΦ_pos_deriv : ∀ t ∈ Set.Ioo 0 𝒯, Φ_pos' t ≤ 0 * Φ_pos t := by
    intro t ht
    have hweak := hφ_weak.2.1 t ht (ψ_pos t)
    have hgψ : ⇑(TauCeti.W1p.gradient (ψ t)) =ᵐ[μ] ⇑(TauCeti.W1p.gradient (φ t)) := by
      have hsub : ψ t = φ t - (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2) := rfl
      have h1 : ⇑(TauCeti.W1p.gradient (ψ t)) =ᵐ[μ]
          TauCeti.W1p.gradient (φ t) -
            TauCeti.W1p.gradient
              (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2) := by
        rw [hsub]
        simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
          Lp.coeFn_sub (TauCeti.W1p.gradient (φ t))
            (TauCeti.W1p.gradient
              (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2))
      filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
      rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
    have hdiff_nonneg :
        0 ≤ ∫ x in Ω_open, ε ^ 2 *
          ⟪TauCeti.W1p.gradient (φ t) x, TauCeti.W1p.gradient (ψ_pos t) x⟫_ℝ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hgψ, inner_gradient_w1pPosPart_ae (ψ t)] with x hgx hinner
      dsimp [ψ_pos]
      rw [← hgx, hinner]
      nlinarith [sq_nonneg ε, sq_nonneg ‖TauCeti.W1p.gradient (w1pPosPart (ψ t)) x‖]
    have hforce_nonpos :
        (∫ x in Ω_open,
          (lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
            deriv F (TauCeti.W1p.value (φ t) x)) *
          TauCeti.W1p.value (ψ_pos t) x) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [hc_bounds t (Set.Ioo_subset_Icc_self ht),
        w1pPosPart_value_ae (ψ t),
        TauCeti.W1p.value_sub_ae (φ t) (TauCeti.W1p.const 1),
        Lp.coeFn_const (2 : ℝ≥0∞) μ (1 : ℝ)] with x hc hψ hsub hc1
      have hψ_eq : TauCeti.W1p.value (ψ_pos t) x = max (TauCeti.W1p.value (φ t) x - 1) 0 := by
        dsimp [ψ_pos, ψ]
        rw [hψ, hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc1, Function.const_apply]
      rw [hF_deriv_eq, hψ_eq, Pi.zero_apply]
      have hF_term : 0 ≤ doubleWellFDeriv (TauCeti.W1p.value (φ t) x) *
          max (TauCeti.W1p.value (φ t) x - 1) 0 := hsign_pos _
      rcases lt_or_ge 1 (TauCeti.W1p.value (φ t) x) with hgt | hle
      · have hm : max (TauCeti.W1p.value (φ t) x - 1) 0 = TauCeti.W1p.value (φ t) x - 1 :=
          max_eq_left (by linarith)
        rw [hm] at hF_term ⊢
        have hlam_term : lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) *
            (TauCeti.W1p.value (φ t) x - 1) ≤ 0 := by
          have h1 : TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x ≤ 0 := by linarith [hc.2]
          have h2 : 0 ≤ lam * (TauCeti.W1p.value (φ t) x - 1) :=
            mul_nonneg hlam.le (by linarith)
          nlinarith
        linarith
      · rw [max_eq_right (by linarith), mul_zero]
    have hdt_pull :
        (∫ x in Ω_open, τ_φ * dt_φ t x * TauCeti.W1p.value (ψ_pos t) x) =
        τ_φ * ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_pos t) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have h_τ_nonpos :
        τ_φ * ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_pos t) x ≤ 0 := by linarith
    have h_int_np : ∫ x in Ω_open, dt_φ t x * TauCeti.W1p.value (ψ_pos t) x ≤ 0 :=
      nonpos_of_mul_nonpos_right h_τ_nonpos hτ
    dsimp [Φ_pos']
    linarith
  have hgr_pos := le_mul_exp_of_hasDerivAt_le_mul_Ioo hψ_cont hψ_deriv hΦ_pos_deriv
  have hΦ_pos0 : Φ_pos 0 = 0 := by
    dsimp [Φ_pos, ψ_pos, ψ]
    rw [norm_sq_w1pPosPart_eq_zero_iff_nonpos_ae]
    filter_upwards [TauCeti.W1p.value_sub_ae (φ 0) (TauCeti.W1p.const 1),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (1 : ℝ), hφ_weak.1, hφ₀] with x hsub hc1 hφ0_eq hinit
    rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc1, Function.const_apply, hφ0_eq]
    linarith [hinit.2]
  intro t ht
  have h1 : Φ_neg t = 0 := by
    have hle : Φ_neg t ≤ Φ_neg 0 * Real.exp (0 * t) := hgr_neg t ht
    rw [hΦ_neg0, zero_mul] at hle
    exact le_antisymm hle (sq_nonneg _)
  have h2 : Φ_pos t = 0 := by
    have hle : Φ_pos t ≤ Φ_pos 0 * Real.exp (0 * t) := hgr_pos t ht
    rw [hΦ_pos0, zero_mul] at hle
    exact le_antisymm hle (sq_nonneg _)
  have hφ_nn := (norm_sq_w1pNegPart_eq_zero_iff_nonneg_ae (φ t)).mp h1
  have hψ_np := (norm_sq_w1pPosPart_eq_zero_iff_nonpos_ae (ψ t)).mp h2
  filter_upwards [hφ_nn, hψ_np,
    TauCeti.W1p.value_sub_ae (φ t) (TauCeti.W1p.const 1),
    Lp.coeFn_const (2 : ℝ≥0∞) μ (1 : ℝ)] with x hx_nn hx_np hsub hc1
  rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc1, Function.const_apply] at hx_np
  exact ⟨hx_nn, by linarith⟩

/-- **Combined Domain Invariance (Section 3)**: Under hypotheses `(H1)`–`(H6)`, for every
$\mathcal{T} < T_0$, the physically admissible domain
$\mathcal{D} = \{(\theta, c, \phi) : \theta > 0,\; 0 \le c \le 1,\; 0 \le \phi \le 1\}$
is invariant on $[0, \mathcal{T}]$. -/
theorem admissible_domain_invariance
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_star M₀ C₀ M_S 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (h𝒯 : 0 < 𝒯)
    (h𝒯_lt : ENNReal.ofReal 𝒯 < tempPositivityHorizon θ_star C₀ ρ c_p)
    (hk : HasConductivityBounds k)
    (hK : HasKineticRateBounds K_d K_r)
    (hF : IsDoubleWellPotential F)
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hθ_star : 0 < θ_star) (hC₀ : 0 ≤ C₀) (hM_S : 0 ≤ M_S)
    (hθ₀_bounds : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      θ_star ≤ θ₀ x ∧ θ₀ x ≤ M₀)
    (hc₀ : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value c₀ x ∧ TauCeti.W1p.value c₀ x ≤ 1)
    (hφ₀ : ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value φ₀ x ∧ TauCeti.W1p.value φ₀ x ≤ 1)
    (hH_meas : ∀ t ∈ Set.Ioo 0 𝒯,
      AEStronglyMeasurable (H_ext t) (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))))
    (hS_bounds : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        -C₀ ≤ H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x ∧
        |H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x| ≤ M_S)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ)
    (hw_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pNegPart (θ t -
        TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t)))‖ ^ 2) (Set.Icc 0 𝒯))
    (hw_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pNegPart (θ s -
          TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p s)))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (dt_θ t x - (-(C₀ / (ρ * c_p)))) *
          TauCeti.W1p.value (w1pNegPart (θ t -
            TauCeti.W1p.const (tempLowerBound θ_star C₀ ρ c_p t))) x) t)
    (hz_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pNegPart
        (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p t) - θ t))‖ ^ 2) (Set.Icc 0 𝒯))
    (hz_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pNegPart
          (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p s) - θ s))‖ ^ 2)
        (-2 * ∫ x in Ω_open, (M_S / (ρ * c_p) - dt_θ t x) *
          TauCeti.W1p.value (w1pNegPart
            (TauCeti.W1p.const (tempUpperBound M₀ M_S ρ c_p t) - θ t)) x) t)
    (hv_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pPosPart (c t - TauCeti.W1p.const 1))‖ ^ 2) (Set.Icc 0 𝒯))
    (hv_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pPosPart (c s - TauCeti.W1p.const 1))‖ ^ 2)
        (2 * ∫ x in Ω_open, dt_c t x *
          TauCeti.W1p.value (w1pPosPart (c t - TauCeti.W1p.const 1)) x) t)
    (hψ_cont : ContinuousOn (fun t ↦
      ‖TauCeti.W1p.value (w1pPosPart (φ t - TauCeti.W1p.const 1))‖ ^ 2) (Set.Icc 0 𝒯))
    (hψ_deriv : ∀ t ∈ Set.Ioo 0 𝒯,
      HasDerivAt (fun s ↦
        ‖TauCeti.W1p.value (w1pPosPart (φ s - TauCeti.W1p.const 1))‖ ^ 2)
        (2 * ∫ x in Ω_open, dt_φ t x *
          TauCeti.W1p.value (w1pPosPart (φ t - TauCeti.W1p.const 1)) x) t) :
    ∀ t ∈ Set.Icc 0 𝒯, ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      InAdmissibleDomain
        (TauCeti.W1p.value (θ t) x) (TauCeti.W1p.value (c t) x) (TauCeti.W1p.value (φ t) x) := by
  obtain ⟨hθ_bounds, _, _, hK_on⟩ := theta_upper_bound_and_arrhenius_bounds
    h𝒯 h𝒯_lt hk hK hparam hθ_star hC₀ hM_S hθ₀_bounds hH_meas hS_bounds h_sol
    hw_cont hw_deriv hz_cont hz_deriv
  have hK_nn : ∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ K_d (TauCeti.W1p.value (θ t) x) ∧ 0 ≤ K_r (TauCeti.W1p.value (θ t) x) := fun t ht ↦
    (hK_on t ht).mono fun _ h ↦ ⟨h.1, h.2.2.1⟩
  have hc_res := chemical_fraction_bounds hparam hK_nn hc₀ h_sol hv_cont hv_deriv
  have hφ_res := phase_variable_bounds hF hparam hc_res hφ₀ h_sol hψ_cont hψ_deriv
  have hθ_min_pos := tempLowerBoundOnInterval_pos hθ_star hC₀ hparam.1 hparam.2.1 h𝒯.le h𝒯_lt
  intro t ht
  filter_upwards [hθ_bounds t ht, hc_res t ht, hφ_res t ht] with x hθx hcx hφx
  exact ⟨lt_of_lt_of_le hθ_min_pos hθx.1, hcx.1, hcx.2, hφx.1, hφx.2⟩

end PhaseBounds

end Papers.arxiv_2604_21756

end
