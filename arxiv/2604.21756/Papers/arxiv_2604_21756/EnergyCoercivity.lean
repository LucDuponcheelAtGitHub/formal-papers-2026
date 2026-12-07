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

public import Papers.arxiv_2604_21756.MaximumPrinciple

import PaperLib.Analysis.EllipticPDE.C11Sobolev
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Compactness
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Perturbation System, Coercivity of Relative Energy, and Reaction Lipschitz Bounds

Formalizes the stability setup (`(H7)`–`(H10)`, `\eqref{eq:alpha0}`, `\eqref{eq:uvw}`,
`\eqref{eq:energy}`), the Poincaré–Wirtinger inequality on connected bounded $C^{1,1}$ domains,
Lemma 4.1, Lemma 4.2,
and Remark 4.4 of `arXiv:2604.21756`:
* **Perturbation system (`\eqref{eq:uvw}`)**: Weak formulation for $u = \theta - \bar\theta$,
  $v = c - \bar c$, $w = \phi - \bar\phi$ around a homogeneous equilibrium
  $(\bar\theta, \bar c, \bar\phi)$ in the free regime $H_{\mathrm{ext}} = 0$
  (`perturbation_system_weak`).
* **Poincaré–Wirtinger inequality on connected bounded $C^{1,1}$ domains**: Canonical sharp
  constant `poincareMeanZeroConst`, positivity (`poincareMeanZeroConst_pos_of_isC11Domain`), and
  the mean-zero $H^1(\Omega)$ bound (`poincare_mean_zero_of_isC11Domain`) proved via Rellich–
  Kondrachov compactness (`PaperLib.Analysis.EllipticPDE.IsC11Domain.isCompactOperator_valueL`).
* **Relative energy (`\eqref{eq:energy}`) and Lemma 4.1 (`lem:coercive`)**: Quadratic energy
  equivalence $C_1 (\|u\|_{L^2}^2 + \|v\|_{L^2}^2 + \|w\|_{H^1}^2) \le \mathcal{E}(t) \le
  C_2 (\|u\|_{L^2}^2 + \|v\|_{L^2}^2 + \|w\|_{H^1}^2)$ for $\|w\|_{L^\infty} \le \delta_0$ and
  weak coupling $\alpha < \alpha_0$ (`relativeEnergy`, `relativeEnergy_coercive`).
* **Lemma 4.2 (`lem:lipschitzR`)**: Local Lipschitz bound $|\mathcal{R}(\theta, c) -
  \mathcal{R}(\bar\theta, \bar c)| \le L_R (|u| + |v|)$ on $[\underline{\theta}_{\mathcal{T}},
  M'] \times [0, 1]$ (`reaction_lipschitz_bound`).
* **Remark 4.4 (`rem:stability_const`)**: Characterization $F''(\bar\phi) > 0 \iff \bar\phi <
  \frac{3 - \sqrt{3}}{6} \lor \bar\phi > \frac{3 + \sqrt{3}}{6}$ (`doubleWellFSecondDeriv_pos_iff`).

## Main declarations

* `Papers.arxiv_2604_21756.reactionRate`, `Papers.arxiv_2604_21756.residualPotentialG`,
  `Papers.arxiv_2604_21756.alphaThreshold`, `Papers.arxiv_2604_21756.IsBelowCouplingThreshold`,
  `Papers.arxiv_2604_21756.HasStabilityHypotheses`,
  `Papers.arxiv_2604_21756.poincareMeanZeroConst`,
  `Papers.arxiv_2604_21756.relativeEnergy`.
* `Papers.arxiv_2604_21756.exists_poincare_mean_zero_bound_of_isC11Domain`,
  `Papers.arxiv_2604_21756.poincareMeanZeroConst_pos_of_isC11Domain`,
  `Papers.arxiv_2604_21756.poincare_mean_zero_of_isC11Domain`,
  `Papers.arxiv_2604_21756.perturbation_system_weak`,
  `Papers.arxiv_2604_21756.doubleWell_residual_taylor`,
  `Papers.arxiv_2604_21756.doubleWell_deriv_taylor`,
  `Papers.arxiv_2604_21756.doubleWell_residual_bounds`,
  `Papers.arxiv_2604_21756.relativeEnergy_coercive`,
  `Papers.arxiv_2604_21756.reaction_lipschitz_bound`,
  `Papers.arxiv_2604_21756.doubleWellFSecondDeriv_pos_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_21756

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Reaction Rate, Coupling Threshold, Stability Hypotheses, and Relative Energy -/

section StabilitySetup

variable {N : ℕ}

/-- Chemical reaction term $\mathcal{R}(\theta, c) = -\beta K_d(\theta) c + \gamma K_r(\theta)
(1 - c)$ from `\eqref{eq:uvw}`. -/
def reactionRate (β γ : ℝ) (K_d K_r : ℝ → ℝ) (θ c : ℝ) : ℝ :=
  -β * K_d θ * c + γ * K_r θ * (1 - c)

/-- Definitional unfolding of `reactionRate`. -/
theorem reactionRate_def (β γ : ℝ) (K_d K_r : ℝ → ℝ) (θ c : ℝ) :
    reactionRate β γ K_d K_r θ c = -β * K_d θ * c + γ * K_r θ * (1 - c) := rfl

/-- Residual quadratic part $G(z) = F(\bar\phi + z) - F(\bar\phi) - F'(\bar\phi) z$ of the
potential near $\bar\phi$ (`\eqref{eq:energy}`). -/
def residualPotentialG (F : ℝ → ℝ) (φ_bar z : ℝ) : ℝ :=
  F (φ_bar + z) - F φ_bar - deriv F φ_bar * z

/-- Definitional unfolding of `residualPotentialG`. -/
theorem residualPotentialG_def (F : ℝ → ℝ) (φ_bar z : ℝ) :
    residualPotentialG F φ_bar z = F (φ_bar + z) - F φ_bar - deriv F φ_bar * z := rfl

/-- Weak-coupling threshold $\alpha_0$ from `\eqref{eq:alpha0}` when $L_c, L_\phi > 0$. -/
def alphaThreshold (ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ : ℝ) : ℝ :=
  min
    (min (Real.sqrt (ρ * c_p) / (Real.sqrt 2 * L_c))
      (Real.sqrt (ρ * c_p * (2 * m_F + τ_φ)) / (Real.sqrt 2 * L_φ)))
    (min (ρ * c_p * Real.sqrt (d_c * k_star) / (2 * k_sup * L_c))
      (ρ * c_p * ε * Real.sqrt k_star / (2 * k_sup * L_φ)))

/-- Definitional unfolding of `alphaThreshold`. -/
theorem alphaThreshold_def (ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ : ℝ) :
    alphaThreshold ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ =
      min
        (min (Real.sqrt (ρ * c_p) / (Real.sqrt 2 * L_c))
          (Real.sqrt (ρ * c_p * (2 * m_F + τ_φ)) / (Real.sqrt 2 * L_φ)))
        (min (ρ * c_p * Real.sqrt (d_c * k_star) / (2 * k_sup * L_c))
          (ρ * c_p * ε * Real.sqrt k_star / (2 * k_sup * L_φ))) := rfl

/-- Small-coupling absorption inequalities from Lemma 4.1 and
Theorem 4.3 Step 4(iii), well-posed for all $L_c, L_\phi \ge 0$. -/
def IsBelowCouplingThreshold (α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ : ℝ) : Prop :=
  0 ≤ α ∧
    (α * L_c) ^ 2 / (ρ * c_p) < 1 / 2 ∧
    (α * L_φ) ^ 2 / (ρ * c_p) < (2 * m_F + τ_φ) / 2 ∧
    (α * L_c * k_sup) ^ 2 / (2 * (k_star / 4) * (ρ * c_p) ^ 2) ≤ d_c / 2 ∧
    (α * L_φ * k_sup) ^ 2 / (2 * (k_star / 4) * (ρ * c_p) ^ 2) ≤ ε ^ 2 / 2

/-- Definitional characterization of `IsBelowCouplingThreshold`. -/
@[simp]
theorem isBelowCouplingThreshold_iff (α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ : ℝ) :
    IsBelowCouplingThreshold α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ ↔
      0 ≤ α ∧
        (α * L_c) ^ 2 / (ρ * c_p) < 1 / 2 ∧
        (α * L_φ) ^ 2 / (ρ * c_p) < (2 * m_F + τ_φ) / 2 ∧
        (α * L_c * k_sup) ^ 2 / (2 * (k_star / 4) * (ρ * c_p) ^ 2) ≤ d_c / 2 ∧
        (α * L_φ * k_sup) ^ 2 / (2 * (k_star / 4) * (ρ * c_p) ^ 2) ≤ ε ^ 2 / 2 := Iff.rfl

/-- Whenever $L_c, L_\phi > 0$ and $0 \le \alpha < \alpha_0$ (`\eqref{eq:alpha0}`),
`IsBelowCouplingThreshold` holds. -/
theorem isBelowCouplingThreshold_of_lt_alphaThreshold
    {α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ : ℝ}
    (hρ : 0 < ρ) (hcp : 0 < c_p) (hdc : 0 < d_c) (hτ : 0 < τ_φ) (hε : 0 < ε)
    (hk_star : 0 < k_star) (hk_sup : 0 < k_sup) (hmF : 0 < m_F)
    (hLc : 0 < L_c) (hLφ : 0 < L_φ)
    (hα0 : 0 ≤ α) (hα_lt : α < alphaThreshold ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ) :
    IsBelowCouplingThreshold α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ := by
  have hρcp : 0 < ρ * c_p := mul_pos hρ hcp
  have h1 : α < Real.sqrt (ρ * c_p) / (Real.sqrt 2 * L_c) :=
    lt_of_lt_of_le hα_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : α < Real.sqrt (ρ * c_p * (2 * m_F + τ_φ)) / (Real.sqrt 2 * L_φ) :=
    lt_of_lt_of_le hα_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 : α ≤ ρ * c_p * Real.sqrt (d_c * k_star) / (2 * k_sup * L_c) :=
    le_trans hα_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : α ≤ ρ * c_p * ε * Real.sqrt k_star / (2 * k_sup * L_φ) :=
    le_trans hα_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨hα0, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hρcp (by norm_num : (0 : ℝ) < 2)]
    rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hLc)] at h1
    have hsq := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hρcp.le] at hsq
    nlinarith
  · rw [div_lt_div_iff₀ hρcp (by norm_num : (0 : ℝ) < 2)]
    rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hLφ)] at h2
    have hpos : 0 < ρ * c_p * (2 * m_F + τ_φ) := mul_pos hρcp (by linarith)
    have hsq := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hpos.le] at hsq
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    rw [le_div_iff₀ (by positivity)] at h3
    have hsq : (α * (2 * k_sup * L_c)) ^ 2 ≤ (ρ * c_p * Real.sqrt (d_c * k_star)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    simp only [mul_pow, Real.sq_sqrt (mul_pos hdc hk_star).le] at hsq
    nlinarith [sq_nonneg (α * L_c * k_sup * ρ * c_p)]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    rw [le_div_iff₀ (by positivity)] at h4
    have hrhs_nn : 0 ≤ ρ * c_p * ε * Real.sqrt k_star :=
      mul_nonneg (mul_nonneg hρcp.le hε.le) (Real.sqrt_nonneg _)
    have hsq : (α * (2 * k_sup * L_φ)) ^ 2 ≤ (ρ * c_p * ε * Real.sqrt k_star) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    simp only [mul_pow, Real.sq_sqrt hk_star.le] at hsq
    nlinarith [sq_nonneg (α * L_φ * k_sup * ρ * c_p), hrhs_nn]

/-- Hypotheses `(H7)`–`(H10)` for local asymptotic stability of a homogeneous equilibrium
$(\bar\theta, \bar c, \bar\phi)$ (Section 1, lines 275–306). -/
def HasStabilityHypotheses (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (ρ c_p d_c τ_φ ε lam β γ α L_c L_φ k_star k_sup m_F : ℝ)
    (K_d K_r F : ℝ → ℝ) (H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_bar c_bar φ_bar : ℝ) : Prop :=
  (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), H_ext t x = 0) ∧
    (0 < θ_bar ∧ 0 ≤ c_bar ∧ c_bar ≤ 1 ∧ 0 ≤ φ_bar ∧ φ_bar ≤ 1 ∧
      reactionRate β γ K_d K_r θ_bar c_bar = 0 ∧
      deriv F φ_bar = lam * (c_bar - φ_bar)) ∧
    (0 < deriv (deriv F) φ_bar) ∧
    ((∫ x in Ω_open, (θ₀ x - θ_bar)) = 0 ∧
      IsBelowCouplingThreshold α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ)

/-- Canonical sharp Poincaré–Wirtinger constant $C_P(\Omega)$ on mean-zero $H^1(\Omega)$
functions, defined as the infimum of all $C \ge 0$ satisfying
$\|u\|_{L^2(\Omega)}^2 \le C \|\nabla u\|_{L^2(\Omega)}^2$ whenever $\int_\Omega u\,dx = 0$. -/
def poincareMeanZeroConst (Ω_open : Opens (EuclideanSpace ℝ (Fin N))) : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧ ∀ u : TauCeti.W1p volume Ω_open 2,
    (∫ x in Ω_open, TauCeti.W1p.value u x) = 0 →
      ‖TauCeti.W1p.value u‖ ^ 2 ≤ C * ‖TauCeti.W1p.gradient u‖ ^ 2 }

/-- Definitional unfolding of `poincareMeanZeroConst`. -/
theorem poincareMeanZeroConst_def (Ω_open : Opens (EuclideanSpace ℝ (Fin N))) :
    poincareMeanZeroConst Ω_open =
      sInf { C : ℝ | 0 ≤ C ∧ ∀ u : TauCeti.W1p volume Ω_open 2,
        (∫ x in Ω_open, TauCeti.W1p.value u x) = 0 →
          ‖TauCeti.W1p.value u‖ ^ 2 ≤ C * ‖TauCeti.W1p.gradient u‖ ^ 2 } := rfl

/-- **Poincaré–Wirtinger inequality on connected bounded $C^{1,1}$ domains**: On any connected
bounded $C^{1,1}$ domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), there exists $C_P > 0$ such
that $\|u\|_{L^2(\Omega)}^2 \le C_P \|\nabla u\|_{L^2(\Omega)}^2$ for every $u \in H^1(\Omega)$
with $\int_\Omega u\,dx = 0$. -/
theorem exists_poincare_mean_zero_bound_of_isC11Domain
    {N : ℕ} (hN : 0 < N)
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsC11Domain hN (Ω_open : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ u : TauCeti.W1p volume Ω_open 2,
      (∫ x in Ω_open, TauCeti.W1p.value u x) = 0 →
        ‖TauCeti.W1p.value u‖ ^ 2 ≤ C_P * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  have hK : IsCompactOperator
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω_open) (p := 2)) :=
    PaperLib.Analysis.EllipticPDE.IsC11Domain.isCompactOperator_valueL hΩ (Ω := Ω_open) (p := 2)
  have hfin : volume (Ω_open : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞ :=
    hΩ.isBounded.measure_lt_top.ne
  have hpos : volume (Ω_open : Set (EuclideanSpace ℝ (Fin N))) ≠ 0 :=
    hΩ.isOpen.measure_ne_zero volume hΩ.nonempty
  obtain ⟨C, hC_nn, hC⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator
      hK hconn hfin Subset.rfl hpos
  refine ⟨(C + 1) ^ 2, by positivity, fun u hmean ↦ ?_⟩
  have havg : ⨍ y in (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value u y = 0 := by
    rw [setAverage_eq, hmean, smul_zero]
  have hbound_e : ‖TauCeti.W1p.value u‖ₑ ≤ ENNReal.ofReal C * ‖TauCeti.W1p.gradient u‖ₑ := by
    have h1 := hC u
    simp only [havg, sub_zero] at h1
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (TauCeti.W1p.value u))]
    exact h1
  have hbound : ‖TauCeti.W1p.value u‖ ≤ C * ‖TauCeti.W1p.gradient u‖ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC_nn] at hbound_e
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (norm_nonneg _))).mp hbound_e
  have hsq : ‖TauCeti.W1p.value u‖ ^ 2 ≤ (C * ‖TauCeti.W1p.gradient u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [mul_pow] at hsq
  have hC_le : C ^ 2 ≤ (C + 1) ^ 2 := by nlinarith
  exact hsq.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))

/-- On any connected bounded $C^{1,1}$ domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$), the
canonical sharp Poincaré–Wirtinger constant `poincareMeanZeroConst Ω_open` is strictly
positive. -/
theorem poincareMeanZeroConst_pos_of_isC11Domain
    {N : ℕ} (hN : 0 < N)
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsC11Domain hN (Ω_open : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) :
    0 < poincareMeanZeroConst Ω_open := by
  let S : Set ℝ := { C : ℝ | 0 ≤ C ∧ ∀ u : TauCeti.W1p volume Ω_open 2,
    (∫ x in Ω_open, TauCeti.W1p.value u x) = 0 →
      ‖TauCeti.W1p.value u‖ ^ 2 ≤ C * ‖TauCeti.W1p.gradient u‖ ^ 2 }
  have hS_ne : S.Nonempty := by
    obtain ⟨C_P, hCP_pos, hCP⟩ := exists_poincare_mean_zero_bound_of_isC11Domain hN hΩ hconn
    exact ⟨C_P, hCP_pos.le, hCP⟩
  have : IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by simpa using hΩ.isBounded.measure_lt_top⟩
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
    (EuclideanSpace.proj ⟨0, hN⟩ : StrongDual ℝ (EuclideanSpace ℝ (Fin N)))
  obtain ⟨x_w1p, hx_val, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (p := 2) (mu := volume)
      hΩ.isBounded ℓ
  let a : ℝ := ⨍ y in (Ω_open : Set (EuclideanSpace ℝ (Fin N))), TauCeti.W1p.value x_w1p y
  let u : TauCeti.W1p volume Ω_open 2 := x_w1p - TauCeti.W1p.const a
  have hu_val : TauCeti.W1p.value u =ᵐ[μ] fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hN⟩ - a := by
    filter_upwards [TauCeti.W1p.value_sub_ae x_w1p
        (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2),
      hx_val, Lp.coeFn_const (2 : ℝ≥0∞) μ a] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, TauCeti.W1p.value_const, h3, Function.const_apply]
    rfl
  have hvol_real_ne : volume.real (Ω_open : Set (EuclideanSpace ℝ (Fin N))) ≠ 0 := by
    exact ENNReal.toReal_ne_zero.mpr
      ⟨hΩ.isOpen.measure_ne_zero volume hΩ.nonempty, hΩ.isBounded.measure_lt_top.ne⟩
  have hu_mean : (∫ x in Ω_open, TauCeti.W1p.value u x) = 0 := by
    have hsub_ae : TauCeti.W1p.value u =ᵐ[μ] fun x ↦ TauCeti.W1p.value x_w1p x - a := by
      filter_upwards [TauCeti.W1p.value_sub_ae x_w1p
          (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2),
        Lp.coeFn_const (2 : ℝ≥0∞) μ a] with x h1 h2
      rw [h1, Pi.sub_apply, TauCeti.W1p.value_const, h2, Function.const_apply]
    rw [integral_congr_ae hsub_ae,
      integral_sub ((Lp.memLp (TauCeti.W1p.value x_w1p)).integrable one_le_two)
        (integrable_const a),
      MeasureTheory.integral_const, smul_eq_mul]
    have hμreal : μ.real Set.univ = volume.real (Ω_open : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [Measure.real, Measure.restrict_apply_univ]; rfl
    rw [hμreal]
    dsimp [a]
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol_real_ne, sub_self]
  have hu_norm_pos : 0 < ‖TauCeti.W1p.value u‖ ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let x₁ : EuclideanSpace ℝ (Fin N) := x₀ + (r / 2) • e₀
    let x₂ : EuclideanSpace ℝ (Fin N) := x₀ - (r / 2) • e₀
    have hx₁_mem : x₁ ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      simp [x₁, norm_smul, he₀_norm, abs_of_pos hr_pos]
      linarith
    have hx₂_mem : x₂ ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      simp [x₂, norm_smul, he₀_norm, abs_of_pos hr_pos]
      linarith
    have hx₁_x₂ : x₁ ⟨0, hN⟩ - x₂ ⟨0, hN⟩ = r := by
      simp [x₁, x₂, e₀]
    have hex_nz : ∃ p ∈ (Ω_open : Set (EuclideanSpace ℝ (Fin N))), p ⟨0, hN⟩ - a ≠ 0 := by
      by_cases h1 : x₁ ⟨0, hN⟩ - a = 0
      · exact ⟨x₂, hx₂_mem, by linarith⟩
      · exact ⟨x₁, hx₁_mem, h1⟩
    obtain ⟨p, hp_mem, hp_nz⟩ := hex_nz
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hN⟩ - a) :=
      (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous.sub continuous_const
    have hU_open : IsOpen ((Ω_open : Set (EuclideanSpace ℝ (Fin N))) ∩
        {x : EuclideanSpace ℝ (Fin N) | x ⟨0, hN⟩ - a ≠ 0}) :=
      hΩ.isOpen.inter (isOpen_ne.preimage hcont)
    have hU_ne : ((Ω_open : Set (EuclideanSpace ℝ (Fin N))) ∩
        {x : EuclideanSpace ℝ (Fin N) | x ⟨0, hN⟩ - a ≠ 0}).Nonempty :=
      ⟨p, hp_mem, hp_nz⟩
    have hU_pos : 0 < volume ((Ω_open : Set (EuclideanSpace ℝ (Fin N))) ∩
        {x : EuclideanSpace ℝ (Fin N) | x ⟨0, hN⟩ - a ≠ 0}) :=
      hU_open.measure_pos volume hU_ne
    by_contra hle
    have hzero : ‖TauCeti.W1p.value u‖ = 0 := by
      nlinarith [sq_nonneg ‖TauCeti.W1p.value u‖, norm_nonneg (TauCeti.W1p.value u)]
    have hae0 : (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] 0 := by
      rw [norm_eq_zero] at hzero
      rw [hzero]
      exact Lp.coeFn_zero ℝ 2 μ
    have hnull : μ {x : EuclideanSpace ℝ (Fin N) | x ⟨0, hN⟩ - a ≠ 0} = 0 := by
      have hae_eq : ∀ᵐ x ∂μ, x ⟨0, hN⟩ - a = 0 := by
        filter_upwards [hu_val, hae0] with x hx1 hx2
        rw [← hx1, hx2, Pi.zero_apply]
      exact ae_iff.mp hae_eq
    have hset : IsOpen {x : EuclideanSpace ℝ (Fin N) | x ⟨0, hN⟩ - a ≠ 0} :=
      isOpen_ne.preimage hcont
    dsimp [μ] at hnull
    rw [Measure.restrict_apply hset.measurableSet, Set.inter_comm] at hnull
    exact hU_pos.ne' hnull
  have hgrad_pos : 0 < ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    obtain ⟨C, hC_nn, hC⟩ := hS_ne
    have hle := hC u hu_mean
    by_contra hle0
    have hg0 : ‖TauCeti.W1p.gradient u‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle0) (sq_nonneg _)
    rw [hg0, mul_zero] at hle
    linarith
  rw [poincareMeanZeroConst_def]
  have hlb_pos : 0 < ‖TauCeti.W1p.value u‖ ^ 2 / ‖TauCeti.W1p.gradient u‖ ^ 2 :=
    div_pos hu_norm_pos hgrad_pos
  refine lt_of_lt_of_le hlb_pos (le_csInf hS_ne fun C hC ↦ ?_)
  exact (div_le_iff₀ hgrad_pos).mpr (hC.2 u hu_mean)

/-- **Sharp Poincaré–Wirtinger inequality on connected bounded $C^{1,1}$ domains**: For every
$u \in H^1(\Omega)$ with $\int_\Omega u\,dx = 0$,
$$\|u\|_{L^2(\Omega)}^2 \le C_P(\Omega) \|\nabla u\|_{L^2(\Omega)}^2,$$
where $C_P(\Omega) = \mathrm{poincareMeanZeroConst}\;\Omega > 0$. -/
theorem poincare_mean_zero_of_isC11Domain
    {N : ℕ} (hN : 0 < N)
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsC11Domain hN (Ω_open : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.W1p volume Ω_open 2)
    (hmean : (∫ x in Ω_open, TauCeti.W1p.value u x) = 0) :
    ‖TauCeti.W1p.value u‖ ^ 2 ≤
      poincareMeanZeroConst Ω_open * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  let S : Set ℝ := { C : ℝ | 0 ≤ C ∧ ∀ v : TauCeti.W1p volume Ω_open 2,
    (∫ x in Ω_open, TauCeti.W1p.value v x) = 0 →
      ‖TauCeti.W1p.value v‖ ^ 2 ≤ C * ‖TauCeti.W1p.gradient v‖ ^ 2 }
  have hS_ne : S.Nonempty := by
    obtain ⟨C_P, hCP_pos, hCP⟩ := exists_poincare_mean_zero_bound_of_isC11Domain hN hΩ hconn
    exact ⟨C_P, hCP_pos.le, hCP⟩
  by_cases hg : ‖TauCeti.W1p.gradient u‖ ^ 2 = 0
  · obtain ⟨C, _, hC⟩ := hS_ne
    have hle := hC u hmean
    rw [hg, mul_zero] at hle ⊢
    exact hle
  · have hg_pos : 0 < ‖TauCeti.W1p.gradient u‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg)
    rw [poincareMeanZeroConst_def, ← div_le_iff₀ hg_pos]
    exact le_csInf hS_ne fun C hC ↦ (div_le_iff₀ hg_pos).mpr (hC.2 u hmean)

/-- Relative energy functional $\mathcal{E}(t)$ from `\eqref{eq:energy}`. -/
def relativeEnergy (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (ρ c_p τ_φ ε α L_c L_φ : ℝ) (F : ℝ → ℝ) (φ_bar : ℝ)
    (u v w : TauCeti.W1p volume Ω_open 2) : ℝ :=
  (ρ * c_p / 2) * ‖TauCeti.W1p.value u‖ ^ 2 +
    (1 / 2) * ‖TauCeti.W1p.value v‖ ^ 2 +
    (τ_φ / 2) * ‖TauCeti.W1p.value w‖ ^ 2 +
    (ε ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2 +
    (∫ x in Ω_open, residualPotentialG F φ_bar (TauCeti.W1p.value w x)) -
    α * L_c * (∫ x in Ω_open, TauCeti.W1p.value u x * TauCeti.W1p.value v x) -
    α * L_φ * (∫ x in Ω_open, TauCeti.W1p.value u x * TauCeti.W1p.value w x)

/-- Definitional unfolding of `relativeEnergy`. -/
theorem relativeEnergy_def (Ω_open : Opens (EuclideanSpace ℝ (Fin N)))
    (ρ c_p τ_φ ε α L_c L_φ : ℝ) (F : ℝ → ℝ) (φ_bar : ℝ)
    (u v w : TauCeti.W1p volume Ω_open 2) :
    relativeEnergy Ω_open ρ c_p τ_φ ε α L_c L_φ F φ_bar u v w =
      (ρ * c_p / 2) * ‖TauCeti.W1p.value u‖ ^ 2 +
        (1 / 2) * ‖TauCeti.W1p.value v‖ ^ 2 +
        (τ_φ / 2) * ‖TauCeti.W1p.value w‖ ^ 2 +
        (ε ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2 +
        (∫ x in Ω_open, residualPotentialG F φ_bar (TauCeti.W1p.value w x)) -
        α * L_c * (∫ x in Ω_open, TauCeti.W1p.value u x * TauCeti.W1p.value v x) -
        α * L_φ * (∫ x in Ω_open, TauCeti.W1p.value u x * TauCeti.W1p.value w x) := rfl

/-- **Perturbation system (`\eqref{eq:uvw}`)**: Under `(H3)`, `(H7)`, and `(H8)` on the invariant
domain $\phi(t, x) \in [0, 1]$, the perturbations $u(t) = \theta(t) - \bar\theta$,
$v(t) = c(t) - \bar c$, $w(t) = \phi(t) - \bar\phi$ satisfy the weak perturbation system on
$(0, \mathcal{T})$. -/
theorem perturbation_system_weak
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))]
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ θ_bar c_bar φ_bar 𝒯 : ℝ}
    {k K_d K_r F : ℝ → ℝ} {H_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    {c₀ φ₀ : TauCeti.W1p volume Ω_open 2}
    {θ c φ : ℝ → TauCeti.W1p volume Ω_open 2}
    {dt_θ dt_c dt_φ :
      ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))))}
    (hF : IsDoubleWellPotential F)
    (hH7 : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), H_ext t x = 0)
    (hH8_R : reactionRate β γ K_d K_r θ_bar c_bar = 0)
    (hH8_F : deriv F φ_bar = lam * (c_bar - φ_bar))
    (hφ_in : ∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (φ t) x ∧ TauCeti.W1p.value (φ t) x ≤ 1)
    (h_sol : IsThermoReactionPhaseSolution Ω_open ρ c_p d_c τ_φ ε lam β γ α L_c L_φ
      k K_d K_r F H_ext θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ) :
    (∀ t ∈ Set.Ioo 0 𝒯, ∀ ψ : TauCeti.W1p volume Ω_open 2,
      (∫ x in Ω_open, (ρ * c_p) * dt_θ t x * TauCeti.W1p.value ψ x) +
        (∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
          ⟪TauCeti.W1p.gradient (θ t - TauCeti.W1p.const θ_bar) x,
            TauCeti.W1p.gradient ψ x⟫_ℝ) =
        ∫ x in Ω_open,
          (α * L_c * dt_c t x + α * L_φ * dt_φ t x) * TauCeti.W1p.value ψ x) ∧
    (∀ t ∈ Set.Ioo 0 𝒯, ∀ ψ : TauCeti.W1p volume Ω_open 2,
      (∫ x in Ω_open, 1 * dt_c t x * TauCeti.W1p.value ψ x) +
        (∫ x in Ω_open, d_c *
          ⟪TauCeti.W1p.gradient (c t - TauCeti.W1p.const c_bar) x,
            TauCeti.W1p.gradient ψ x⟫_ℝ) =
        ∫ x in Ω_open,
          (reactionRate β γ K_d K_r (TauCeti.W1p.value (θ t) x) (TauCeti.W1p.value (c t) x) -
            reactionRate β γ K_d K_r θ_bar c_bar) * TauCeti.W1p.value ψ x) ∧
    (∀ t ∈ Set.Ioo 0 𝒯, ∀ ψ : TauCeti.W1p volume Ω_open 2,
      (∫ x in Ω_open, τ_φ * dt_φ t x * TauCeti.W1p.value ψ x) +
        (∫ x in Ω_open, ε ^ 2 *
          ⟪TauCeti.W1p.gradient (φ t - TauCeti.W1p.const φ_bar) x,
            TauCeti.W1p.gradient ψ x⟫_ℝ) +
        (∫ x in Ω_open,
          (deriv F (TauCeti.W1p.value (φ t) x) - deriv F φ_bar) * TauCeti.W1p.value ψ x) =
        ∫ x in Ω_open,
          lam * ((TauCeti.W1p.value (c t) x - c_bar) - (TauCeti.W1p.value (φ t) x - φ_bar)) *
            TauCeti.W1p.value ψ x) := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  have hgrad_sub : ∀ (f : TauCeti.W1p volume Ω_open 2) (a : ℝ),
      ⇑(TauCeti.W1p.gradient (f - (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2))) =ᵐ[μ]
        ⇑(TauCeti.W1p.gradient f) := by
    intro f a
    have h1 : ⇑(TauCeti.W1p.gradient
        (f - (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2))) =ᵐ[μ]
        TauCeti.W1p.gradient f -
          TauCeti.W1p.gradient (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) := by
      simpa only [← TauCeti.W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (TauCeti.W1p.gradient f)
          (TauCeti.W1p.gradient (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2))
    filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) 2 μ] with x hx hz
    rw [hx, Pi.sub_apply, TauCeti.W1p.gradient_const, hz, Pi.zero_apply, sub_zero]
  refine ⟨fun t ht ψ ↦ ?_, fun t ht ψ ↦ ?_, fun t ht ψ ↦ ?_⟩
  · have h1 := h_sol.1.2.1 t ht ψ
    have hdiff :
        (∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
          ⟪TauCeti.W1p.gradient (θ t - TauCeti.W1p.const θ_bar) x,
            TauCeti.W1p.gradient ψ x⟫_ℝ) =
        ∫ x in Ω_open, k (TauCeti.W1p.value (φ t) x) *
          ⟪TauCeti.W1p.gradient (θ t) x, TauCeti.W1p.gradient ψ x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_sub (θ t) θ_bar] with x hx
      rw [hx]
    have hrhs :
        (∫ x in Ω_open,
          (H_ext t x + α * L_c * dt_c t x + α * L_φ * dt_φ t x) * TauCeti.W1p.value ψ x) =
        ∫ x in Ω_open,
          (α * L_c * dt_c t x + α * L_φ * dt_φ t x) * TauCeti.W1p.value ψ x := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hH7 t x, zero_add]
    rw [hdiff, ← hrhs]
    exact h1
  · have h2 := h_sol.2.1.2.1 t ht ψ
    have hdiff :
        (∫ x in Ω_open, d_c *
          ⟪TauCeti.W1p.gradient (c t - TauCeti.W1p.const c_bar) x,
            TauCeti.W1p.gradient ψ x⟫_ℝ) =
        ∫ x in Ω_open, d_c *
          ⟪TauCeti.W1p.gradient (c t) x, TauCeti.W1p.gradient ψ x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_sub (c t) c_bar] with x hx
      rw [hx]
    dsimp only [reactionRate] at hH8_R ⊢
    rw [hdiff, hH8_R]
    simp only [sub_zero]
    exact h2
  · have h3 := h_sol.2.2.2.1 t ht ψ
    have hdiff :
        (∫ x in Ω_open, ε ^ 2 *
          ⟪TauCeti.W1p.gradient (φ t - TauCeti.W1p.const φ_bar) x,
            TauCeti.W1p.gradient ψ x⟫_ℝ) =
        ∫ x in Ω_open, ε ^ 2 *
          ⟪TauCeti.W1p.gradient (φ t) x, TauCeti.W1p.gradient ψ x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_sub (φ t) φ_bar] with x hx
      rw [hx]
    have hF_deriv_eq : deriv F = doubleWellFDeriv := by
      rw [hF]; ext y; exact (hasDerivAt_doubleWellF y).deriv
    have hint_F : Integrable (fun x ↦
        (deriv F (TauCeti.W1p.value (φ t) x) - deriv F φ_bar) * TauCeti.W1p.value ψ x) μ := by
      have hmeas : AEStronglyMeasurable (fun x ↦
          deriv F (TauCeti.W1p.value (φ t) x) - deriv F φ_bar) μ := by
        rw [hF_deriv_eq]
        have hcont_dw : Continuous doubleWellFDeriv := by
          have heq : doubleWellFDeriv =
              fun y : ℝ ↦ (1 / 2 : ℝ) * y * (1 - y) * (1 - 2 * y) := by
            ext y; exact doubleWellFDeriv_def y
          rw [heq]; fun_prop
        exact (hcont_dw.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.value (φ t)))).sub
          aestronglyMeasurable_const
      refine (((Lp.memLp (TauCeti.W1p.value ψ)).integrable (by norm_num)).norm.const_mul
        (1 + |deriv F φ_bar|)).mono'
        (hmeas.mul (Lp.aestronglyMeasurable (TauCeti.W1p.value ψ))) ?_
      filter_upwards [hφ_in t (Set.Ioo_subset_Icc_self ht)] with x hx
      rw [hF_deriv_eq, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have h_dw : |doubleWellFDeriv (TauCeti.W1p.value (φ t) x)| ≤ 1 := by
        rw [doubleWellFDeriv_def, abs_le]
        have hprod : 0 ≤ TauCeti.W1p.value (φ t) x * (1 - TauCeti.W1p.value (φ t) x) :=
          mul_nonneg hx.1 (by linarith)
        constructor <;> nlinarith [hx.1, hx.2, hprod]
      have h_sub_le : |doubleWellFDeriv (TauCeti.W1p.value (φ t) x) - doubleWellFDeriv φ_bar| ≤
          1 + |doubleWellFDeriv φ_bar| :=
        le_trans (abs_sub _ _) (add_le_add h_dw le_rfl)
      exact mul_le_mul_of_nonneg_right h_sub_le (abs_nonneg _)
    have hint_lam : Integrable (fun x ↦
        lam * ((TauCeti.W1p.value (c t) x - c_bar) - (TauCeti.W1p.value (φ t) x - φ_bar)) *
          TauCeti.W1p.value ψ x) μ := by
      have hmem1 : MemLp (fun x ↦ TauCeti.W1p.value (c t) x - c_bar) 2 μ :=
        (Lp.memLp (TauCeti.W1p.value (c t))).sub (memLp_const c_bar)
      have hmem2 : MemLp (fun x ↦ TauCeti.W1p.value (φ t) x - φ_bar) 2 μ :=
        (Lp.memLp (TauCeti.W1p.value (φ t))).sub (memLp_const φ_bar)
      exact ((hmem1.sub hmem2).const_mul lam).integrable_mul (Lp.memLp (TauCeti.W1p.value ψ))
    have hsplit :
        (∫ x in Ω_open,
          (lam * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
            deriv F (TauCeti.W1p.value (φ t) x)) * TauCeti.W1p.value ψ x) =
        (∫ x in Ω_open,
          lam * ((TauCeti.W1p.value (c t) x - c_bar) - (TauCeti.W1p.value (φ t) x - φ_bar)) *
            TauCeti.W1p.value ψ x) -
        (∫ x in Ω_open,
          (deriv F (TauCeti.W1p.value (φ t) x) - deriv F φ_bar) * TauCeti.W1p.value ψ x) := by
      rw [← integral_sub hint_lam hint_F]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      rw [hH8_F]
      ring
    dsimp only at h3
    rw [← hdiff, hsplit] at h3
    exact add_eq_of_eq_sub h3

end StabilitySetup

/-! ### 2. Coercivity of Relative Energy (Lemma 4.1), Reaction Lipschitz (Lemma 4.2), Remark 4.4 -/

section CoercivityAndLipschitz

variable {N : ℕ}

/-- Exact polynomial expansion $G(z) = \frac{1}{2} F''(\bar\phi) z^2 + \frac{1}{2}(2\bar\phi - 1)
z^3 + \frac{1}{4} z^4$ for the double-well potential (`\eqref{eq:F}`). -/
theorem doubleWell_residual_taylor (φ_bar z : ℝ) :
    residualPotentialG doubleWellF φ_bar z =
      (1 / 2) * doubleWellFSecondDeriv φ_bar * z ^ 2 +
        (1 / 2) * (2 * φ_bar - 1) * z ^ 3 + (1 / 4) * z ^ 4 := by
  dsimp [residualPotentialG]
  have hd : deriv doubleWellF φ_bar = doubleWellFDeriv φ_bar :=
    (hasDerivAt_doubleWellF φ_bar).deriv
  rw [hd, doubleWellF_def, doubleWellF_def, doubleWellFDeriv_def, doubleWellFSecondDeriv_def]
  ring

/-- Exact polynomial expansion $F'(\bar\phi + z) - F'(\bar\phi) = F''(\bar\phi) z +
\frac{3}{2}(2\bar\phi - 1) z^2 + z^3$ for the double-well potential. -/
theorem doubleWell_deriv_taylor (φ_bar z : ℝ) :
    doubleWellFDeriv (φ_bar + z) - doubleWellFDeriv φ_bar =
      doubleWellFSecondDeriv φ_bar * z + (3 / 2) * (2 * φ_bar - 1) * z ^ 2 + z ^ 3 := by
  rw [doubleWellFDeriv_def, doubleWellFDeriv_def, doubleWellFSecondDeriv_def]
  ring

/-- **Quantitative Taylor bounds for $G(z)$ and $F'(\bar\phi + z) - F'(\bar\phi)$**: whenever
$F''(\bar\phi) > 0$, setting $\delta_0 = \min(1, \frac{F''(\bar\phi)}{6(|2\bar\phi - 1| + 1)}) > 0$,
$m_F = \frac{1}{4} F''(\bar\phi) > 0$, and $M_F = \frac{3}{4} F''(\bar\phi) > 0$, we have
$m_F z^2 \le G(z) \le M_F z^2$ and $2 m_F z^2 \le (F'(\bar\phi + z) - F'(\bar\phi)) z$ for all
$|z| \le \delta_0$. -/
theorem doubleWell_residual_bounds {φ_bar : ℝ} (hF2 : 0 < doubleWellFSecondDeriv φ_bar) :
    ∃ δ₀ m_F M_F : ℝ, 0 < δ₀ ∧ 0 < m_F ∧ 0 < M_F ∧
      (∀ z : ℝ, |z| ≤ δ₀ →
        m_F * z ^ 2 ≤ residualPotentialG doubleWellF φ_bar z ∧
        residualPotentialG doubleWellF φ_bar z ≤ M_F * z ^ 2 ∧
        2 * m_F * z ^ 2 ≤ (doubleWellFDeriv (φ_bar + z) - doubleWellFDeriv φ_bar) * z) := by
  let A := |2 * φ_bar - 1| + 1
  have hA : 1 ≤ A := by linarith [abs_nonneg (2 * φ_bar - 1)]
  have hA_pos : 0 < A := by linarith
  refine ⟨min 1 (doubleWellFSecondDeriv φ_bar / (6 * A)),
    doubleWellFSecondDeriv φ_bar / 4,
    3 * doubleWellFSecondDeriv φ_bar / 4,
    lt_min zero_lt_one (div_pos hF2 (by linarith)),
    by linarith, by linarith, fun z hz ↦ ?_⟩
  have hz1 : |z| ≤ 1 := le_trans hz (min_le_left _ _)
  have hz2 : |z| ≤ doubleWellFSecondDeriv φ_bar / (6 * A) := le_trans hz (min_le_right _ _)
  have hz_sq : z ^ 2 ≤ |z| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg z]
  have hremG : |(1 / 2) * (2 * φ_bar - 1) * z ^ 3 + (1 / 4) * z ^ 4| ≤
      (doubleWellFSecondDeriv φ_bar / 4) * z ^ 2 := by
    have h1 : |(1 / 2) * (2 * φ_bar - 1) * z ^ 3 + (1 / 4) * z ^ 4| ≤
        (1 / 2) * |2 * φ_bar - 1| * (|z| * z ^ 2) + (1 / 4) * (z ^ 2 * z ^ 2) := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          show z ^ 3 = z * z ^ 2 by ring, abs_mul, abs_sq]
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          show z ^ 4 = z ^ 2 * z ^ 2 by ring, abs_mul, abs_sq]
    have h2 : (1 / 2) * |2 * φ_bar - 1| * (|z| * z ^ 2) + (1 / 4) * (z ^ 2 * z ^ 2) ≤
        (A * |z|) * z ^ 2 := by
      have hA1 : |2 * φ_bar - 1| ≤ A := by dsimp [A]; linarith
      have ht1 : (1 / 2) * |2 * φ_bar - 1| * (|z| * z ^ 2) ≤ ((1 / 2) * A * |z|) * z ^ 2 := by
        have : (1 / 2) * |2 * φ_bar - 1| * |z| ≤ (1 / 2) * A * |z| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg z)
        have := mul_le_mul_of_nonneg_right this (sq_nonneg z)
        linarith
      have ht2 : (1 / 4) * (z ^ 2 * z ^ 2) ≤ ((1 / 4) * |z|) * z ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sq
          (by norm_num : (0 : ℝ) ≤ 1 / 4)) (sq_nonneg z)
        linarith
      have ht3 : ((1 / 2) * A * |z| + (1 / 4) * |z|) * z ^ 2 ≤ (A * |z|) * z ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg z]) (sq_nonneg z)
      linarith
    have h3 : A * |z| ≤ doubleWellFSecondDeriv φ_bar / 4 := by
      rw [le_div_iff₀ (by positivity)] at hz2
      nlinarith
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_right h3 (sq_nonneg z))
  have hremD : |((3 / 2) * (2 * φ_bar - 1) * z ^ 2 + z ^ 3) * z| ≤
      (doubleWellFSecondDeriv φ_bar / 2) * z ^ 2 := by
    have h1 : |((3 / 2) * (2 * φ_bar - 1) * z ^ 2 + z ^ 3) * z| ≤
        ((3 / 2) * |2 * φ_bar - 1| * |z| + z ^ 2) * z ^ 2 := by
      rw [show ((3 / 2) * (2 * φ_bar - 1) * z ^ 2 + z ^ 3) * z =
          ((3 / 2) * (2 * φ_bar - 1) * z + z ^ 2) * z ^ 2 by ring,
        abs_mul, abs_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg z)
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      · rw [abs_sq]
    have h2 : (3 / 2) * |2 * φ_bar - 1| * |z| + z ^ 2 ≤ 3 * A * |z| := by
      have hA1 : |2 * φ_bar - 1| ≤ A := by dsimp [A]; linarith
      nlinarith [abs_nonneg z]
    have h3 : 3 * A * |z| ≤ doubleWellFSecondDeriv φ_bar / 2 := by
      rw [le_div_iff₀ (by positivity)] at hz2
      nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans h2 h3) (sq_nonneg z))
  rw [abs_le] at hremG hremD
  refine ⟨?_, ?_, ?_⟩
  · rw [doubleWell_residual_taylor]; linarith [hremG.1]
  · rw [doubleWell_residual_taylor]; linarith [hremG.2]
  · have hdt : (doubleWellFDeriv (φ_bar + z) - doubleWellFDeriv φ_bar) * z =
        doubleWellFSecondDeriv φ_bar * z ^ 2 +
          ((3 / 2) * (2 * φ_bar - 1) * z ^ 2 + z ^ 3) * z := by
      rw [doubleWell_deriv_taylor]; ring
    rw [hdt]; linarith [hremD.1]

/-- Cauchy–Schwarz inequality for `Lp ℝ 2 μ` functions: $|\int f g\,d\mu| \le \|f\| \|g\|$. -/
theorem abs_integral_lp_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ ‖f‖ * ‖g‖ := by
  have hinner : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  rw [← hinner]
  exact abs_real_inner_le_norm f g

/-- **Lemma 4.1 (`\label{lem:coercive}`, Local coercivity of the energy)**: For $F$ satisfying
`(H3)`, $F''(\bar\phi) > 0$, $\|w\|_{L^\infty(\Omega)} \le \delta_0$ a.e., and weak coupling
`IsBelowCouplingThreshold`, there exist $C_1, C_2 > 0$ such that
$$C_1 (\|u\|_{L^2(\Omega)}^2 + \|v\|_{L^2(\Omega)}^2 + \|w\|_{H^1(\Omega)}^2) \le
\mathcal{E} \le C_2 (\|u\|_{L^2(\Omega)}^2 + \|v\|_{L^2(\Omega)}^2 + \|w\|_{H^1(\Omega)}^2).$$ -/
theorem relativeEnergy_coercive
    {Ω_open : Opens (EuclideanSpace ℝ (Fin N))}
    {ρ c_p d_c τ_φ ε lam β γ α L_c L_φ k_star k_sup φ_bar : ℝ}
    {F : ℝ → ℝ}
    (hF : IsDoubleWellPotential F)
    (hparam : HasPositiveParameters ρ c_p d_c τ_φ ε lam β γ α L_c L_φ)
    (hF2 : 0 < deriv (deriv F) φ_bar) :
    ∃ δ₀ m_F M_F C₁ C₂ : ℝ, 0 < δ₀ ∧ 0 < m_F ∧ 0 < M_F ∧
      (IsBelowCouplingThreshold α ρ c_p d_c τ_φ ε k_star k_sup m_F L_c L_φ →
        0 < C₁ ∧ 0 < C₂ ∧
        ∀ u v w : TauCeti.W1p volume Ω_open 2,
          (∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N))),
            |TauCeti.W1p.value w x| ≤ δ₀) →
          C₁ * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.value v‖ ^ 2 +
            (‖TauCeti.W1p.value w‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2)) ≤
            relativeEnergy Ω_open ρ c_p τ_φ ε α L_c L_φ F φ_bar u v w ∧
          relativeEnergy Ω_open ρ c_p τ_φ ε α L_c L_φ F φ_bar u v w ≤
            C₂ * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.value v‖ ^ 2 +
              (‖TauCeti.W1p.value w‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2))) := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨hρ, hcp, _, hτ, hε, _, _, _, _, hLc, hLφ⟩ := hparam
  have hρcp : 0 < ρ * c_p := mul_pos hρ hcp
  have hF2' : 0 < doubleWellFSecondDeriv φ_bar := by
    have h1 : deriv F = doubleWellFDeriv := by
      rw [hF]; ext y; exact (hasDerivAt_doubleWellF y).deriv
    have h2 : deriv (deriv F) φ_bar = doubleWellFSecondDeriv φ_bar := by
      rw [h1]; exact (hasDerivAt_doubleWellFDeriv φ_bar).deriv
    rwa [← h2]
  obtain ⟨δ₀, m_F, M_F, hδ₀, hmF, hMF, hG⟩ := doubleWell_residual_bounds hF2'
  let x₁ := (α * L_c) ^ 2 / (ρ * c_p)
  let x₂ := (α * L_φ) ^ 2 / (ρ * c_p)
  let θ := (1 + max (2 * x₁) (2 * x₂ / (2 * m_F + τ_φ))) / 2
  let C₁ := min (min ((1 - θ) * (ρ * c_p / 2)) (1 / 2 - x₁ / θ))
    (min (τ_φ / 2 + m_F - x₂ / θ) (ε ^ 2 / 2))
  let C₂ := max (max (ρ * c_p / 2 + θ * (ρ * c_p / 2)) (1 / 2 + x₁ / θ))
    (max (τ_φ / 2 + M_F + x₂ / θ) (ε ^ 2 / 2))
  refine ⟨δ₀, m_F, M_F, C₁, C₂, hδ₀, hmF, hMF, fun hα ↦ ?_⟩
  rcases hα with ⟨hα0, hα1, hα2, _, _⟩
  have h2mτ : 0 < 2 * m_F + τ_φ := by linarith
  have hx₁_nn : 0 ≤ x₁ := by dsimp [x₁]; positivity
  have hx₂_nn : 0 ≤ x₂ := by dsimp [x₂]; positivity
  have hr_lt : max (2 * x₁) (2 * x₂ / (2 * m_F + τ_φ)) < 1 := by
    refine max_lt (by dsimp [x₁]; linarith) ?_
    rw [div_lt_one h2mτ]
    dsimp [x₂]; linarith
  have hr_nn : 0 ≤ max (2 * x₁) (2 * x₂ / (2 * m_F + τ_φ)) :=
    le_max_of_le_left (by positivity)
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  have hx₁_div : x₁ / θ < 1 / 2 := by
    rw [div_lt_div_iff₀ hθ_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * x₁ ≤ max (2 * x₁) (2 * x₂ / (2 * m_F + τ_φ)) := le_max_left _ _
    dsimp [θ]; linarith
  have hx₂_div : x₂ / θ < (2 * m_F + τ_φ) / 2 := by
    rw [div_lt_div_iff₀ hθ_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : 2 * x₂ / (2 * m_F + τ_φ) ≤ max (2 * x₁) (2 * x₂ / (2 * m_F + τ_φ)) :=
      le_max_right _ _
    rw [div_le_iff₀ h2mτ] at hle
    have hθ_gt : max (2 * x₁) (2 * x₂ / (2 * m_F + τ_φ)) < θ := by dsimp [θ]; linarith
    nlinarith
  refine ⟨?_, ?_, fun u v w hw ↦ ?_⟩
  · dsimp [C₁]
    exact lt_min (lt_min (mul_pos (by linarith) (by positivity)) (by linarith))
      (lt_min (by linarith) (by positivity))
  · dsimp [C₂]
    exact lt_max_of_lt_left (lt_max_of_lt_left (by positivity))
  · have hG_int :
        m_F * ‖TauCeti.W1p.value w‖ ^ 2 ≤
          (∫ x in Ω_open, residualPotentialG F φ_bar (TauCeti.W1p.value w x)) ∧
        (∫ x in Ω_open, residualPotentialG F φ_bar (TauCeti.W1p.value w x)) ≤
          M_F * ‖TauCeti.W1p.value w‖ ^ 2 := by
      have hint_l : Integrable (fun x ↦ m_F * (TauCeti.W1p.value w x) ^ 2) μ :=
        ((Lp.memLp (TauCeti.W1p.value w)).integrable_sq).const_mul m_F
      have hint_r : Integrable (fun x ↦ M_F * (TauCeti.W1p.value w x) ^ 2) μ :=
        ((Lp.memLp (TauCeti.W1p.value w)).integrable_sq).const_mul M_F
      have hG_eq : ∀ x, residualPotentialG F φ_bar (TauCeti.W1p.value w x) =
          residualPotentialG doubleWellF φ_bar (TauCeti.W1p.value w x) := by
        intro x; dsimp [residualPotentialG]; rw [hF]
      have hint_mid : Integrable (fun x ↦
          residualPotentialG F φ_bar (TauCeti.W1p.value w x)) μ := by
        simp_rw [hG_eq]
        refine (hint_r.norm).mono' ?_ ?_
        · have hcont : Continuous (fun z ↦ residualPotentialG doubleWellF φ_bar z) := by
            have heq : (fun z ↦ residualPotentialG doubleWellF φ_bar z) =
                fun z ↦ (1 / 4 : ℝ) * (φ_bar + z) ^ 2 * (1 - (φ_bar + z)) ^ 2 -
                  doubleWellF φ_bar - deriv doubleWellF φ_bar * z := by
              ext z; dsimp [residualPotentialG]; rw [doubleWellF_def]
            rw [heq]; fun_prop
          exact hcont.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (TauCeti.W1p.value w))
        · filter_upwards [hw] with x hx
          have hb := hG (TauCeti.W1p.value w x) hx
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (le_trans (mul_nonneg hmF.le (sq_nonneg _)) hb.1),
            abs_of_nonneg (mul_nonneg hMF.le (sq_nonneg _))]
          exact hb.2.1
      rw [lp_two_norm_sq_eq_integral_sq, ← integral_const_mul, ← integral_const_mul]
      refine ⟨integral_mono_ae hint_l hint_mid ?_, integral_mono_ae hint_mid hint_r ?_⟩
      · filter_upwards [hw] with x hx
        rw [hG_eq]; exact (hG _ hx).1
      · filter_upwards [hw] with x hx
        rw [hG_eq]; exact (hG _ hx).2.1
    have hη_pos : 0 < θ * (ρ * c_p / 4) := by positivity
    have hcross1 :
        |α * L_c * ∫ x in Ω_open, TauCeti.W1p.value u x * TauCeti.W1p.value v x| ≤
          (θ * (ρ * c_p / 4)) * ‖TauCeti.W1p.value u‖ ^ 2 +
            (x₁ / θ) * ‖TauCeti.W1p.value v‖ ^ 2 := by
      have hfac : 0 ≤ α * L_c := mul_nonneg hα0 hLc
      rw [abs_mul, abs_of_nonneg hfac]
      have hcs := mul_le_mul_of_nonneg_left
        (abs_integral_lp_mul_le (TauCeti.W1p.value u) (TauCeti.W1p.value v)) hfac
      have hsq : 0 ≤ (Real.sqrt (θ * (ρ * c_p / 4)) * ‖TauCeti.W1p.value u‖ -
          (α * L_c / (2 * Real.sqrt (θ * (ρ * c_p / 4)))) * ‖TauCeti.W1p.value v‖) ^ 2 :=
        sq_nonneg _
      have hs : Real.sqrt (θ * (ρ * c_p / 4)) * Real.sqrt (θ * (ρ * c_p / 4)) =
          θ * (ρ * c_p / 4) := Real.mul_self_sqrt hη_pos.le
      have hs_ne : Real.sqrt (θ * (ρ * c_p / 4)) ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
      have hexp :
          (Real.sqrt (θ * (ρ * c_p / 4)) * ‖TauCeti.W1p.value u‖ -
            (α * L_c / (2 * Real.sqrt (θ * (ρ * c_p / 4)))) * ‖TauCeti.W1p.value v‖) ^ 2 =
          (Real.sqrt (θ * (ρ * c_p / 4)) * Real.sqrt (θ * (ρ * c_p / 4))) *
            ‖TauCeti.W1p.value u‖ ^ 2 -
            (α * L_c) * (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value v‖) +
            ((α * L_c) ^ 2 /
              (4 * (Real.sqrt (θ * (ρ * c_p / 4)) * Real.sqrt (θ * (ρ * c_p / 4))))) *
              ‖TauCeti.W1p.value v‖ ^ 2 := by
        field_simp [hs_ne]; ring
      have h48 : (α * L_c) ^ 2 / (4 * (θ * (ρ * c_p / 4))) = x₁ / θ := by
        dsimp [x₁]; field_simp [hρcp.ne', hθ_pos.ne']
      rw [hexp, hs, h48] at hsq
      linarith
    have hcross2 :
        |α * L_φ * ∫ x in Ω_open, TauCeti.W1p.value u x * TauCeti.W1p.value w x| ≤
          (θ * (ρ * c_p / 4)) * ‖TauCeti.W1p.value u‖ ^ 2 +
            (x₂ / θ) * ‖TauCeti.W1p.value w‖ ^ 2 := by
      have hfac : 0 ≤ α * L_φ := mul_nonneg hα0 hLφ
      rw [abs_mul, abs_of_nonneg hfac]
      have hcs := mul_le_mul_of_nonneg_left
        (abs_integral_lp_mul_le (TauCeti.W1p.value u) (TauCeti.W1p.value w)) hfac
      have hsq : 0 ≤ (Real.sqrt (θ * (ρ * c_p / 4)) * ‖TauCeti.W1p.value u‖ -
          (α * L_φ / (2 * Real.sqrt (θ * (ρ * c_p / 4)))) * ‖TauCeti.W1p.value w‖) ^ 2 :=
        sq_nonneg _
      have hs : Real.sqrt (θ * (ρ * c_p / 4)) * Real.sqrt (θ * (ρ * c_p / 4)) =
          θ * (ρ * c_p / 4) := Real.mul_self_sqrt hη_pos.le
      have hs_ne : Real.sqrt (θ * (ρ * c_p / 4)) ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
      have hexp :
          (Real.sqrt (θ * (ρ * c_p / 4)) * ‖TauCeti.W1p.value u‖ -
            (α * L_φ / (2 * Real.sqrt (θ * (ρ * c_p / 4)))) * ‖TauCeti.W1p.value w‖) ^ 2 =
          (Real.sqrt (θ * (ρ * c_p / 4)) * Real.sqrt (θ * (ρ * c_p / 4))) *
            ‖TauCeti.W1p.value u‖ ^ 2 -
            (α * L_φ) * (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖) +
            ((α * L_φ) ^ 2 /
              (4 * (Real.sqrt (θ * (ρ * c_p / 4)) * Real.sqrt (θ * (ρ * c_p / 4))))) *
              ‖TauCeti.W1p.value w‖ ^ 2 := by
        field_simp [hs_ne]; ring
      have h48 : (α * L_φ) ^ 2 / (4 * (θ * (ρ * c_p / 4))) = x₂ / θ := by
        dsimp [x₂]; field_simp [hρcp.ne', hθ_pos.ne']
      rw [hexp, hs, h48] at hsq
      linarith
    rw [abs_le] at hcross1 hcross2
    rcases hG_int with ⟨hG_lb, hG_ub⟩
    dsimp [relativeEnergy]
    constructor
    · have hmin1 : C₁ ≤ (1 - θ) * (ρ * c_p / 2) := le_trans (min_le_left _ _) (min_le_left _ _)
      have hmin2 : C₁ ≤ 1 / 2 - x₁ / θ := le_trans (min_le_left _ _) (min_le_right _ _)
      have hmin3 : C₁ ≤ τ_φ / 2 + m_F - x₂ / θ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hmin4 : C₁ ≤ ε ^ 2 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have b1 := mul_le_mul_of_nonneg_right hmin1 (sq_nonneg ‖TauCeti.W1p.value u‖)
      have b2 := mul_le_mul_of_nonneg_right hmin2 (sq_nonneg ‖TauCeti.W1p.value v‖)
      have b3 := mul_le_mul_of_nonneg_right hmin3 (sq_nonneg ‖TauCeti.W1p.value w‖)
      have b4 := mul_le_mul_of_nonneg_right hmin4 (sq_nonneg ‖TauCeti.W1p.gradient w‖)
      have hdist : C₁ * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.value v‖ ^ 2 +
          (‖TauCeti.W1p.value w‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2)) =
          C₁ * ‖TauCeti.W1p.value u‖ ^ 2 + C₁ * ‖TauCeti.W1p.value v‖ ^ 2 +
            C₁ * ‖TauCeti.W1p.value w‖ ^ 2 + C₁ * ‖TauCeti.W1p.gradient w‖ ^ 2 := by ring
      have hu_id : (1 - θ) * (ρ * c_p / 2) * ‖TauCeti.W1p.value u‖ ^ 2 =
          (ρ * c_p / 2 - θ * (ρ * c_p / 4) - θ * (ρ * c_p / 4)) *
            ‖TauCeti.W1p.value u‖ ^ 2 := by ring
      rw [hdist]
      linarith
    · have hmax1 : ρ * c_p / 2 + θ * (ρ * c_p / 2) ≤ C₂ :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hmax2 : 1 / 2 + x₁ / θ ≤ C₂ := le_trans (le_max_right _ _) (le_max_left _ _)
      have hmax3 : τ_φ / 2 + M_F + x₂ / θ ≤ C₂ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hmax4 : ε ^ 2 / 2 ≤ C₂ := le_trans (le_max_right _ _) (le_max_right _ _)
      have b1 := mul_le_mul_of_nonneg_right hmax1 (sq_nonneg ‖TauCeti.W1p.value u‖)
      have b2 := mul_le_mul_of_nonneg_right hmax2 (sq_nonneg ‖TauCeti.W1p.value v‖)
      have b3 := mul_le_mul_of_nonneg_right hmax3 (sq_nonneg ‖TauCeti.W1p.value w‖)
      have b4 := mul_le_mul_of_nonneg_right hmax4 (sq_nonneg ‖TauCeti.W1p.gradient w‖)
      have hdist : C₂ * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.value v‖ ^ 2 +
          (‖TauCeti.W1p.value w‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2)) =
          C₂ * ‖TauCeti.W1p.value u‖ ^ 2 + C₂ * ‖TauCeti.W1p.value v‖ ^ 2 +
            C₂ * ‖TauCeti.W1p.value w‖ ^ 2 + C₂ * ‖TauCeti.W1p.gradient w‖ ^ 2 := by ring
      have hu_id : (ρ * c_p / 2 + θ * (ρ * c_p / 2)) * ‖TauCeti.W1p.value u‖ ^ 2 =
          (ρ * c_p / 2 + θ * (ρ * c_p / 4) + θ * (ρ * c_p / 4)) *
            ‖TauCeti.W1p.value u‖ ^ 2 := by ring
      rw [hdist]
      linarith

/-- **Lemma 4.2 (`\label{lem:lipschitzR}`, Lipschitz control of $\mathcal{R}$)**: Under `(H2)` and
`(H4)`, for any temperature bounds $0 < \theta_{\min} \le \theta_{\max}$, there exists $L_R > 0$
such that for all $\theta_1, \bar\theta \in [\theta_{\min}, \theta_{\max}]$ and $c_1, \bar c \in
[0, 1]$,
$$|\mathcal{R}(\theta_1, c_1) - \mathcal{R}(\bar\theta, \bar c)| \le
L_R \bigl(|\theta_1 - \bar\theta| + |c_1 - \bar c|\bigr).$$ -/
theorem reaction_lipschitz_bound
    {β γ θ_min θ_max : ℝ} {K_d K_r : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hθ_min : 0 < θ_min)
    (hK : HasKineticRateBounds K_d K_r) :
    ∃ L_R : ℝ, 0 < L_R ∧
      ∀ θ₁ c₁ θ_bar c_bar : ℝ,
        θ_min ≤ θ₁ → θ₁ ≤ θ_max → θ_min ≤ θ_bar → θ_bar ≤ θ_max →
        0 ≤ c₁ → c₁ ≤ 1 → 0 ≤ c_bar → c_bar ≤ 1 →
        |reactionRate β γ K_d K_r θ₁ c₁ - reactionRate β γ K_d K_r θ_bar c_bar| ≤
          L_R * (|θ₁ - θ_bar| + |c₁ - c_bar|) := by
  rcases hK with ⟨hKd_c1, hKr_c1, hK_nn, hK_bdd⟩
  obtain ⟨M, _, hM_le⟩ := hK_bdd θ_min hθ_min
  have hsub_Ioi : Set.Icc θ_min θ_max ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le hθ_min hx.1
  have hKd_deriv_cont : ContinuousOn (deriv K_d) (Set.Icc θ_min θ_max) :=
    (hKd_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub_Ioi
  have hKr_deriv_cont : ContinuousOn (deriv K_r) (Set.Icc θ_min θ_max) :=
    (hKr_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub_Ioi
  obtain ⟨Bd, hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn hKd_deriv_cont
  obtain ⟨Br, hBr⟩ := isCompact_Icc.exists_bound_of_continuousOn hKr_deriv_cont
  let Bd' := max Bd 0
  let Br' := max Br 0
  have hKd_lip : ∀ x y : ℝ, x ∈ Set.Icc θ_min θ_max → y ∈ Set.Icc θ_min θ_max →
      |K_d x - K_d y| ≤ Bd' * |x - y| := by
    intro x y hx hy
    have hdiff : ∀ z ∈ Set.Icc θ_min θ_max,
        HasDerivWithinAt K_d (deriv K_d z) (Set.Icc θ_min θ_max) z :=
      fun z hz ↦ ((hKd_c1.differentiableOn one_ne_zero z (hsub_Ioi hz)).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub_Ioi hz))).hasDerivAt.hasDerivWithinAt
    have hbound : ∀ z ∈ Set.Icc θ_min θ_max, ‖deriv K_d z‖ ≤ Bd' := fun z hz ↦
      le_trans (hBd z hz) (le_max_left _ _)
    simpa [Real.norm_eq_abs] using
      (convex_Icc θ_min θ_max).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound hy hx
  have hKr_lip : ∀ x y : ℝ, x ∈ Set.Icc θ_min θ_max → y ∈ Set.Icc θ_min θ_max →
      |K_r x - K_r y| ≤ Br' * |x - y| := by
    intro x y hx hy
    have hdiff : ∀ z ∈ Set.Icc θ_min θ_max,
        HasDerivWithinAt K_r (deriv K_r z) (Set.Icc θ_min θ_max) z :=
      fun z hz ↦ ((hKr_c1.differentiableOn one_ne_zero z (hsub_Ioi hz)).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub_Ioi hz))).hasDerivAt.hasDerivWithinAt
    have hbound : ∀ z ∈ Set.Icc θ_min θ_max, ‖deriv K_r z‖ ≤ Br' := fun z hz ↦
      le_trans (hBr z hz) (le_max_left _ _)
    simpa [Real.norm_eq_abs] using
      (convex_Icc θ_min θ_max).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound hy hx
  refine ⟨β * M + γ * M + β * Bd' + γ * Br' + 1, by positivity,
    fun θ₁ c₁ θ_bar c_bar hθ1_l hθ1_u hθb_l hθb_u _ _ hcb_l hcb_u ↦ ?_⟩
  have hKd1 : |K_d θ₁| ≤ M := by
    rw [abs_le]
    have := hM_le θ₁ hθ1_l
    constructor <;> linarith [(hK_nn θ₁ (lt_of_lt_of_le hθ_min hθ1_l)).1]
  have hKr1 : |K_r θ₁| ≤ M := by
    rw [abs_le]
    have := hM_le θ₁ hθ1_l
    constructor <;> linarith [(hK_nn θ₁ (lt_of_lt_of_le hθ_min hθ1_l)).2]
  have hcb_abs : |c_bar| ≤ 1 := abs_le.mpr ⟨by linarith, hcb_u⟩
  have h1cb_abs : |1 - c_bar| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hid : reactionRate β γ K_d K_r θ₁ c₁ - reactionRate β γ K_d K_r θ_bar c_bar =
      (-β * K_d θ₁) * (c₁ - c_bar) + (-β * c_bar) * (K_d θ₁ - K_d θ_bar) +
      (-γ * K_r θ₁) * (c₁ - c_bar) + (γ * (1 - c_bar)) * (K_r θ₁ - K_r θ_bar) := by
    dsimp [reactionRate]; ring
  rw [hid]
  have t1 : |(-β * K_d θ₁) * (c₁ - c_bar)| ≤ β * M * |c₁ - c_bar| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKd1 hβ.le) (abs_nonneg _)
  have t2 : |(-β * c_bar) * (K_d θ₁ - K_d θ_bar)| ≤ β * Bd' * |θ₁ - θ_bar| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ]
    exact le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb_abs hβ.le) (abs_nonneg _))
      (by nlinarith [hKd_lip θ₁ θ_bar ⟨hθ1_l, hθ1_u⟩ ⟨hθb_l, hθb_u⟩])
  have t3 : |(-γ * K_r θ₁) * (c₁ - c_bar)| ≤ γ * M * |c₁ - c_bar| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKr1 hγ.le) (abs_nonneg _)
  have t4 : |(γ * (1 - c_bar)) * (K_r θ₁ - K_r θ_bar)| ≤ γ * Br' * |θ₁ - θ_bar| := by
    rw [abs_mul, abs_mul, abs_of_pos hγ]
    exact le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1cb_abs hγ.le) (abs_nonneg _))
      (by nlinarith [hKr_lip θ₁ θ_bar ⟨hθ1_l, hθ1_u⟩ ⟨hθb_l, hθb_u⟩])
  have habs := le_trans (abs_add_le _ _) (add_le_add
    (le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add t1 t2)) t3)) t4)
  have hrem1 : 0 ≤ (β * Bd' + γ * Br' + 1) * |c₁ - c_bar| := by positivity
  have hrem2 : 0 ≤ (β * M + γ * M + 1) * |θ₁ - θ_bar| := by positivity
  linarith

/-- **Remark 4.4**: For the double-well potential
$F(\phi) = \frac{1}{4}\phi^2(1 - \phi)^2$, $F''(\phi) = \frac{1}{2}(1 - 6\phi + 6\phi^2)$, so
$F''(\bar\phi) > 0$ holds if and only if $\bar\phi < \frac{3 - \sqrt{3}}{6}$ or
$\bar\phi > \frac{3 + \sqrt{3}}{6}$. -/
theorem doubleWellFSecondDeriv_pos_iff (φ_bar : ℝ) :
    0 < doubleWellFSecondDeriv φ_bar ↔
      φ_bar < (3 - Real.sqrt 3) / 6 ∨ (3 + Real.sqrt 3) / 6 < φ_bar := by
  have hfac : doubleWellFSecondDeriv φ_bar =
      3 * (φ_bar - (3 - Real.sqrt 3) / 6) * (φ_bar - (3 + Real.sqrt 3) / 6) := by
    rw [doubleWellFSecondDeriv_def]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hfac]
  have hord : (3 - Real.sqrt 3) / 6 < (3 + Real.sqrt 3) / 6 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    nlinarith [hnot.1, hnot.2]
  · rintro (hlt | hgt) <;> nlinarith

end CoercivityAndLipschitz

end Papers.arxiv_2604_21756

end
