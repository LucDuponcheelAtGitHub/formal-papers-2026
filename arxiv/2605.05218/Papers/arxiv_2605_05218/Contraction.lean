module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauri Kale, Rahul Vishwakarma, Holly
   Diamond, Ava Hedayatipour, Amin Rezaei, "Horizon-Constrained Rashomon Sets for Chaotic
   Forecasting", arXiv:2605.05218 (v1), https://arxiv.org/abs/2605.05218, DOI:
   https://doi.org/10.1063/5.0325059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2605_05218.Defs
public import TauCeti.Dynamics.CatMap

/-!
# Exponential Contraction of Horizon-Constrained Rashomon Sets

Formalization under standard Lean axioms of exponential contraction of horizon-constrained
Rashomon sets under chaotic divergence, together with non-vacuous dynamical system instantiations
for a 2D doubling map and Arnold's cat map.

## Main declarations

- `Papers.arxiv_2605_05218.contractionRate`,
  `Papers.arxiv_2605_05218.contractionRate_pos`,
  `Papers.arxiv_2605_05218.contractionRate_two`: normalized exponential contraction rate
  $\frac{\kappa}{2}(2 - \alpha / \lambda_{\max})$, positivity under sub-critical tolerance growth
  $\alpha < 2\lambda_{\max}$, and specialization at $\kappa = 2$.
- `Papers.arxiv_2605_05218.rashomonSet_subset_initial_sep_ball`,
  `Papers.arxiv_2605_05218.rashomonSet_subset_initial_sep_ball_of_orthogonal`: pre-saturation
  localization of $\mathcal{R}_{\epsilon_k}^{(k)}$ into shrinking initial-separation balls.
- `Papers.arxiv_2605_05218.exit_rashomonSet_of_initial_sep_pos`,
  `Papers.arxiv_2605_05218.exists_horizon_exit_rashomonSet`: discrete and asymptotic exit of
  positively separated hypotheses from horizon-constrained Rashomon sets.
- `Papers.arxiv_2605_05218.measureReal_rashomonSet_contraction`,
  `Papers.arxiv_2605_05218.measureReal_rashomonSet_contraction_pos`,
  `Papers.arxiv_2605_05218.measureReal_rashomonSet_contraction_kappa_two`: measure-theoretic
  exponential contraction bounds for finite-measure initial Rashomon sets.
- `Papers.arxiv_2605_05218.doubling_contraction`: 2D expanding doubling-map benchmark on
  `EuclideanSpace ℝ (Fin 2)` with `volume`, verifying all hypotheses simultaneously (`κ = 2`,
  `β = 1`, positive initial measure).
- `Papers.arxiv_2605_05218.catMapR_pow_mulVec_unstable`,
  `Papers.arxiv_2605_05218.cat_contraction`: Arnold's cat map (`TauCeti.catMap`) unstable
  eigendirection growth and 1D unstable perturbation contraction benchmark (`κ = 1`).

## Source correspondence

From Section 4, Theorem 1, equations `(5)`–`(6)` and Section 7.1, equations `(18)`–`(25)` of
`main.tex` (`arXiv:2605.05218v1`):

- Contraction exponent $\beta = 2 - \alpha / \lambda_{\max}$: `contractionRate`,
  `contractionRate_pos`, `contractionRate_two`.
- Pre-saturation separation localization `(23)`: `rashomonSet_subset_initial_sep_ball`,
  `exit_rashomonSet_of_initial_sep_pos`.
- Exponential volume contraction `(5)`, `(24)`–`(25)`: `measureReal_rashomonSet_contraction`,
  `measureReal_rashomonSet_contraction_kappa_two`.
-/

public section

namespace Papers.arxiv_2605_05218

open MeasureTheory
open scoped InnerProductSpace Matrix

/-! ### Contraction Rate and Pre-Saturation Localization -/

/-- Normalized exponential contraction rate `(kappa / 2) * (2 - alpha / lam_max)` governing the
volume decay of horizon-constrained Rashomon sets. -/
@[nolint defsWithUnderscore]
noncomputable def contractionRate (kappa alpha lam_max : ℝ) : ℝ :=
  (kappa / 2) * (2 - alpha / lam_max)

theorem contractionRate_def (kappa alpha lam_max : ℝ) :
    contractionRate kappa alpha lam_max = (kappa / 2) * (2 - alpha / lam_max) := by
  rfl

/-- Positivity of the contraction rate when `kappa > 0`, `lam_max > 0`, and tolerance growth
satisfies `alpha < 2 * lam_max`. -/
theorem contractionRate_pos {kappa alpha lam_max : ℝ} (hkappa : 0 < kappa) (hlam : 0 < lam_max)
    (halpha : alpha < 2 * lam_max) :
    0 < contractionRate kappa alpha lam_max := by
  rw [contractionRate_def]
  have hdiv : alpha / lam_max < 2 := (div_lt_iff₀ hlam).mpr (by linarith)
  exact mul_pos (half_pos hkappa) (sub_pos.mpr hdiv)

@[simp]
theorem contractionRate_two (alpha lam_max : ℝ) :
    contractionRate 2 alpha lam_max = 2 - alpha / lam_max := by
  rw [contractionRate_def]
  ring

/-- Pre-saturation localization: if excess MSE over an optimal baseline `h_star ∈ S` controls
prediction divergence, prediction divergence grows at least exponentially with exponent `lam_max`,
and tolerance satisfies `eps k ≤ C_eps * exp (alpha * k)`, then every hypothesis in the horizon-`k`
Rashomon set satisfies an exponentially decaying bound on its initial separation `δ₀ h`. -/
theorem rashomonSet_subset_initial_sep_ball {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ℕ → Ω → E} {Xhat : H → ℕ → Ω → E}
    {S : Set H} {eps : ℕ → ℝ} {k : ℕ} {h_star : H} {δ₀ : H → ℝ}
    {c c₀ C_eps lam_max alpha : ℝ}
    (hh_star : h_star ∈ S)
    (hmin : IsMinOn (horizonMseLoss μ X Xhat k) S h_star)
    (hδ₀ : ∀ h ∈ S, 0 ≤ δ₀ h)
    (hc : 0 < c) (hc₀ : 0 < c₀) (hC_eps : 0 ≤ C_eps)
    (h_excess : ∀ h ∈ S,
      c * ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ ≤
        horizonMseLoss μ X Xhat k h - horizonMseLoss μ X Xhat k h_star)
    (h_div : ∀ h ∈ S,
      c₀ * (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k) ≤
        ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ)
    (h_eps : eps k ≤ C_eps * Real.exp (alpha * k)) :
    ∀ h ∈ rashomonSet (horizonMseLoss μ X Xhat k) S (eps k),
      δ₀ h ≤ Real.sqrt (C_eps / (c * c₀)) * Real.exp (-(lam_max - alpha / 2) * k) := by
  intro h hh
  rw [mem_rashomonSet] at hh
  rcases hh with ⟨hhS, hloss⟩
  have hopt : optimalLoss (horizonMseLoss μ X Xhat k) S = horizonMseLoss μ X Xhat k h_star :=
    optimalLoss_eq_of_isMinOn hh_star hmin
  have h1 : horizonMseLoss μ X Xhat k h - horizonMseLoss μ X Xhat k h_star ≤ eps k := by
    linarith [hloss, hopt]
  have h2 : c * (c₀ * (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k)) ≤
      c * ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_left (h_div h hhS) hc.le
  have h3 : (c * c₀) * (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k) ≤
      C_eps * Real.exp (alpha * k) := by
    linarith [h1, h_excess h hhS, h2, h_eps]
  have hpos_cc₀ : 0 < c * c₀ := mul_pos hc hc₀
  have hpos_exp : 0 < Real.exp (2 * lam_max * k) := Real.exp_pos _
  have hsq_le : (δ₀ h) ^ 2 ≤
      (C_eps / (c * c₀)) * (Real.exp (-(lam_max - alpha / 2) * k)) ^ 2 := by
    have hdiv_cc₀ : (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k) ≤
        (C_eps / (c * c₀)) * Real.exp (alpha * k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos_cc₀]
      linarith
    have hdiv_exp : (δ₀ h) ^ 2 ≤
        (C_eps / (c * c₀)) * (Real.exp (alpha * k) / Real.exp (2 * lam_max * k)) := by
      rw [mul_div_assoc', le_div_iff₀ hpos_exp]
      exact hdiv_cc₀
    have hexp_eq : Real.exp (alpha * k) / Real.exp (2 * lam_max * k) =
        (Real.exp (-(lam_max - alpha / 2) * k)) ^ 2 := by
      rw [← Real.exp_sub, sq, ← Real.exp_add]
      congr 1
      ring
    rwa [hexp_eq] at hdiv_exp
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (hδ₀ h hhS), Real.sqrt_mul (div_nonneg hC_eps hpos_cc₀.le),
    Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
  exact hsqrt

/-- Orthogonal specialization of `rashomonSet_subset_initial_sep_ball` with `c = 1`, obtaining the
excess-loss identity from `mseLoss_sub_eq_of_orthogonal`. -/
theorem rashomonSet_subset_initial_sep_ball_of_orthogonal {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} {X : ℕ → Ω → E}
    {Xhat : H → ℕ → Ω → E} {S : Set H} {eps : ℕ → ℝ} {k : ℕ} {h_star : H} {δ₀ : H → ℝ}
    {c₀ C_eps lam_max alpha : ℝ}
    (hh_star : h_star ∈ S)
    (hmin : IsMinOn (horizonMseLoss μ X Xhat k) S h_star)
    (hδ₀ : ∀ h ∈ S, 0 ≤ δ₀ h)
    (hc₀ : 0 < c₀) (hC_eps : 0 ≤ C_eps)
    (h1 : Integrable (fun ω ↦ ‖X k ω - Xhat h_star k ω‖ ^ 2) μ)
    (h2 : ∀ h ∈ S, Integrable (fun ω ↦ ‖Xhat h_star k ω - Xhat h k ω‖ ^ 2) μ)
    (h3 : ∀ h ∈ S, Integrable (fun ω ↦ ‖X k ω - Xhat h k ω‖ ^ 2) μ)
    (h4 : ∀ h ∈ S, Integrable (fun ω ↦ ⟪X k ω - Xhat h_star k ω, Xhat h_star k ω - Xhat h k ω⟫_ℝ) μ)
    (horth : ∀ h ∈ S,
      ∫ ω, ⟪X k ω - Xhat h_star k ω, Xhat h_star k ω - Xhat h k ω⟫_ℝ ∂μ = 0)
    (h_div : ∀ h ∈ S,
      c₀ * (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k) ≤
        ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ)
    (h_eps : eps k ≤ C_eps * Real.exp (alpha * k)) :
    ∀ h ∈ rashomonSet (horizonMseLoss μ X Xhat k) S (eps k),
      δ₀ h ≤ Real.sqrt (C_eps / c₀) * Real.exp (-(lam_max - alpha / 2) * k) := by
  have hexcess : ∀ h ∈ S,
      (1 : ℝ) * ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ ≤
        horizonMseLoss μ X Xhat k h - horizonMseLoss μ X Xhat k h_star := by
    intro h hh
    simp only [one_mul, horizonMseLoss_def]
    rw [mseLoss_sub_eq_of_orthogonal h1 (h2 h hh) (h3 h hh) (h4 h hh) (horth h hh)]
  simpa only [one_mul] using
    rashomonSet_subset_initial_sep_ball hh_star hmin hδ₀ one_pos hc₀ hC_eps hexcess h_div h_eps

/-- Discrete pre-saturation exit theorem: any hypothesis whose initial separation `δ₀ h` exceeds
the decaying radius threshold cannot belong to the horizon-`k` Rashomon set. -/
theorem exit_rashomonSet_of_initial_sep_pos {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ℕ → Ω → E} {Xhat : H → ℕ → Ω → E}
    {S : Set H} {eps : ℕ → ℝ} {k : ℕ} {h h_star : H} {δ₀ : H → ℝ}
    {c c₀ C_eps lam_max alpha : ℝ}
    (hh_star : h_star ∈ S)
    (hmin : IsMinOn (horizonMseLoss μ X Xhat k) S h_star)
    (hδ₀ : ∀ h' ∈ S, 0 ≤ δ₀ h')
    (hc : 0 < c) (hc₀ : 0 < c₀) (hC_eps : 0 ≤ C_eps)
    (h_excess : ∀ h' ∈ S,
      c * ∫ ω, ‖Xhat h' k ω - Xhat h_star k ω‖ ^ 2 ∂μ ≤
        horizonMseLoss μ X Xhat k h' - horizonMseLoss μ X Xhat k h_star)
    (h_div : ∀ h' ∈ S,
      c₀ * (δ₀ h') ^ 2 * Real.exp (2 * lam_max * k) ≤
        ∫ ω, ‖Xhat h' k ω - Xhat h_star k ω‖ ^ 2 ∂μ)
    (h_eps : eps k ≤ C_eps * Real.exp (alpha * k))
    (h_exit : Real.sqrt (C_eps / (c * c₀)) * Real.exp (-(lam_max - alpha / 2) * k) < δ₀ h) :
    h ∉ rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) := by
  intro hh
  have hle := rashomonSet_subset_initial_sep_ball hh_star hmin hδ₀ hc hc₀ hC_eps h_excess h_div
    h_eps h hh
  linarith

/-- Asymptotic exit horizon: for any positively separated hypothesis `h` (`0 < δ₀ h`), whenever
`alpha < 2 * lam_max`, there exists a threshold horizon `K` beyond which the pre-saturation
radius drops strictly below `δ₀ h` and forces `h` out of the Rashomon set. -/
theorem exists_horizon_exit_rashomonSet {H Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ℕ → Ω → E} {Xhat : H → ℕ → Ω → E}
    {S : Set H} {eps : ℕ → ℝ} {h : H} {δ₀ : H → ℝ} {c c₀ C_eps lam_max alpha : ℝ}
    (hδ₀_pos : 0 < δ₀ h) (hδ₀ : ∀ h' ∈ S, 0 ≤ δ₀ h')
    (hc : 0 < c) (hc₀ : 0 < c₀) (hC_eps : 0 ≤ C_eps)
    (halpha : alpha < 2 * lam_max) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ h_star ∈ S,
      IsMinOn (horizonMseLoss μ X Xhat k) S h_star →
      (∀ h' ∈ S, c * ∫ ω, ‖Xhat h' k ω - Xhat h_star k ω‖ ^ 2 ∂μ ≤
        horizonMseLoss μ X Xhat k h' - horizonMseLoss μ X Xhat k h_star) →
      (∀ h' ∈ S, c₀ * (δ₀ h') ^ 2 * Real.exp (2 * lam_max * k) ≤
        ∫ ω, ‖Xhat h' k ω - Xhat h_star k ω‖ ^ 2 ∂μ) →
      eps k ≤ C_eps * Real.exp (alpha * k) →
      h ∉ rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) := by
  have hr : 0 < lam_max - alpha / 2 := by linarith
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (C_eps / (c * c₀))) with hM | hM
  · refine ⟨0, fun k _ h_star hh_star hmin hex hdiv heps ↦ ?_⟩
    refine exit_rashomonSet_of_initial_sep_pos hh_star hmin hδ₀ hc hc₀ hC_eps hex hdiv heps ?_
    simpa [← hM] using hδ₀_pos
  · obtain ⟨K, hK⟩ :=
      exists_nat_gt (Real.log (Real.sqrt (C_eps / (c * c₀)) / δ₀ h) / (lam_max - alpha / 2))
    refine ⟨K, fun k hk h_star hh_star hmin hex hdiv heps ↦ ?_⟩
    refine exit_rashomonSet_of_initial_sep_pos hh_star hmin hδ₀ hc hc₀ hC_eps hex hdiv heps ?_
    have hk_real : Real.log (Real.sqrt (C_eps / (c * c₀)) / δ₀ h) / (lam_max - alpha / 2) < k :=
      lt_of_lt_of_le hK (Nat.cast_le.mpr hk)
    have hmul : Real.log (Real.sqrt (C_eps / (c * c₀)) / δ₀ h) < (lam_max - alpha / 2) * k :=
      (div_lt_iff₀' hr).mp hk_real
    have hneg : -(lam_max - alpha / 2) * k < Real.log (δ₀ h / Real.sqrt (C_eps / (c * c₀))) := by
      rw [Real.log_div hM.ne' hδ₀_pos.ne'] at hmul
      rw [Real.log_div hδ₀_pos.ne' hM.ne']
      linarith
    have hexp : Real.exp (-(lam_max - alpha / 2) * k) < δ₀ h / Real.sqrt (C_eps / (c * c₀)) := by
      calc
        Real.exp (-(lam_max - alpha / 2) * k) <
            Real.exp (Real.log (δ₀ h / Real.sqrt (C_eps / (c * c₀)))) :=
          Real.exp_lt_exp.mpr hneg
        _ = δ₀ h / Real.sqrt (C_eps / (c * c₀)) :=
          Real.exp_log (div_pos hδ₀_pos hM)
    rwa [lt_div_iff₀' hM] at hexp

/-! ### Measure-Theoretic Exponential Contraction -/

/-- Measure-theoretic pre-saturation exponential contraction bound for the intersection of the
horizon-`k` Rashomon set with the initial finite-measure Rashomon set `R₁`. -/
theorem measureReal_rashomonSet_contraction {H Ω E : Type*} [MeasurableSpace H]
    [MeasurableSpace Ω] [NormedAddCommGroup E] {ν : Measure H} {μ : Measure Ω}
    {X : ℕ → Ω → E} {Xhat : H → ℕ → Ω → E} {S : Set H} {eps : ℕ → ℝ} {k : ℕ}
    {h_star : H} {δ₀ : H → ℝ} {c c₀ C_eps C_ν kappa lam_max alpha : ℝ}
    (hR₁ : ν (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) ≠ ⊤)
    (hh_star : h_star ∈ S)
    (hmin : IsMinOn (horizonMseLoss μ X Xhat k) S h_star)
    (hδ₀ : ∀ h ∈ S, 0 ≤ δ₀ h)
    (hc : 0 < c) (hc₀ : 0 < c₀) (hC_eps : 0 ≤ C_eps) (hlam : 0 < lam_max)
    (h_excess : ∀ h ∈ S,
      c * ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ ≤
        horizonMseLoss μ X Xhat k h - horizonMseLoss μ X Xhat k h_star)
    (h_div : ∀ h ∈ S,
      c₀ * (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k) ≤
        ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ)
    (h_eps : eps k ≤ C_eps * Real.exp (alpha * k))
    (hball : ∀ r ≥ 0,
      ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1) ∩ {h | δ₀ h ≤ r}) ≤
        C_ν * ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) * r ^ kappa) :
    ν.real (rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) ∩
        rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) ≤
      C_ν * (C_eps / (c * c₀)) ^ (kappa / 2) *
        ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) *
        Real.exp (-contractionRate kappa alpha lam_max * lam_max * k) := by
  let R₁ := rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)
  let r := Real.sqrt (C_eps / (c * c₀)) * Real.exp (-(lam_max - alpha / 2) * k)
  have hr_nonneg : 0 ≤ r := by positivity
  have hsub : rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) ∩ R₁ ⊆ R₁ ∩ {h | δ₀ h ≤ r} := by
    intro h ⟨hhk, hh1⟩
    exact ⟨hh1, rashomonSet_subset_initial_sep_ball hh_star hmin hδ₀ hc hc₀ hC_eps h_excess
      h_div h_eps h hhk⟩
  have hfin : ν (R₁ ∩ {h | δ₀ h ≤ r}) ≠ ⊤ :=
    ne_top_of_le_ne_top hR₁ (measure_mono Set.inter_subset_left)
  have hmono : ν.real (rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) ∩ R₁) ≤
      ν.real (R₁ ∩ {h | δ₀ h ≤ r}) :=
    measureReal_mono hsub hfin
  have hbound : ν.real (R₁ ∩ {h | δ₀ h ≤ r}) ≤ C_ν * ν.real R₁ * r ^ kappa :=
    hball r hr_nonneg
  have hr_pow : r ^ kappa =
      (C_eps / (c * c₀)) ^ (kappa / 2) *
        Real.exp (-contractionRate kappa alpha lam_max * lam_max * k) := by
    dsimp [r]
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (div_nonneg hC_eps (mul_pos hc hc₀).le), ← Real.exp_mul]
    congr 2
    · ring
    · rw [contractionRate_def]
      field_simp [hlam.ne']
  calc
    ν.real (rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) ∩ R₁) ≤
        C_ν * ν.real R₁ * r ^ kappa := hmono.trans hbound
    _ = C_ν * (C_eps / (c * c₀)) ^ (kappa / 2) * ν.real R₁ *
        Real.exp (-contractionRate kappa alpha lam_max * lam_max * k) := by
      rw [hr_pow]
      ring

/-- Positive-rate version of `measureReal_rashomonSet_contraction`, additionally proving
`0 < contractionRate kappa alpha lam_max` under `0 < kappa` and `alpha < 2 * lam_max`. -/
theorem measureReal_rashomonSet_contraction_pos {H Ω E : Type*} [MeasurableSpace H]
    [MeasurableSpace Ω] [NormedAddCommGroup E] {ν : Measure H} {μ : Measure Ω}
    {X : ℕ → Ω → E} {Xhat : H → ℕ → Ω → E} {S : Set H} {eps : ℕ → ℝ} {k : ℕ}
    {h_star : H} {δ₀ : H → ℝ} {c c₀ C_eps C_ν kappa lam_max alpha : ℝ}
    (hR₁ : ν (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) ≠ ⊤)
    (hh_star : h_star ∈ S)
    (hmin : IsMinOn (horizonMseLoss μ X Xhat k) S h_star)
    (hδ₀ : ∀ h ∈ S, 0 ≤ δ₀ h)
    (hc : 0 < c) (hc₀ : 0 < c₀) (hC_eps : 0 ≤ C_eps) (hkappa : 0 < kappa) (hlam : 0 < lam_max)
    (halpha : alpha < 2 * lam_max)
    (h_excess : ∀ h ∈ S,
      c * ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ ≤
        horizonMseLoss μ X Xhat k h - horizonMseLoss μ X Xhat k h_star)
    (h_div : ∀ h ∈ S,
      c₀ * (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k) ≤
        ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ)
    (h_eps : eps k ≤ C_eps * Real.exp (alpha * k))
    (hball : ∀ r ≥ 0,
      ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1) ∩ {h | δ₀ h ≤ r}) ≤
        C_ν * ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) * r ^ kappa) :
    0 < contractionRate kappa alpha lam_max ∧
      ν.real (rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) ∩
          rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) ≤
        C_ν * (C_eps / (c * c₀)) ^ (kappa / 2) *
          ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) *
          Real.exp (-contractionRate kappa alpha lam_max * lam_max * k) :=
  ⟨contractionRate_pos hkappa hlam halpha,
    measureReal_rashomonSet_contraction hR₁ hh_star hmin hδ₀ hc hc₀ hC_eps hlam h_excess h_div
      h_eps hball⟩

/-- Specialization of `measureReal_rashomonSet_contraction` at `kappa = 2`, yielding the exact
exponential decay exponent `-(2 - alpha / lam_max) * lam_max * k`. -/
theorem measureReal_rashomonSet_contraction_kappa_two {H Ω E : Type*} [MeasurableSpace H]
    [MeasurableSpace Ω] [NormedAddCommGroup E] {ν : Measure H} {μ : Measure Ω}
    {X : ℕ → Ω → E} {Xhat : H → ℕ → Ω → E} {S : Set H} {eps : ℕ → ℝ} {k : ℕ}
    {h_star : H} {δ₀ : H → ℝ} {c c₀ C_eps C_ν lam_max alpha : ℝ}
    (hR₁ : ν (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) ≠ ⊤)
    (hh_star : h_star ∈ S)
    (hmin : IsMinOn (horizonMseLoss μ X Xhat k) S h_star)
    (hδ₀ : ∀ h ∈ S, 0 ≤ δ₀ h)
    (hc : 0 < c) (hc₀ : 0 < c₀) (hC_eps : 0 ≤ C_eps) (hlam : 0 < lam_max)
    (h_excess : ∀ h ∈ S,
      c * ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ ≤
        horizonMseLoss μ X Xhat k h - horizonMseLoss μ X Xhat k h_star)
    (h_div : ∀ h ∈ S,
      c₀ * (δ₀ h) ^ 2 * Real.exp (2 * lam_max * k) ≤
        ∫ ω, ‖Xhat h k ω - Xhat h_star k ω‖ ^ 2 ∂μ)
    (h_eps : eps k ≤ C_eps * Real.exp (alpha * k))
    (hball : ∀ r ≥ 0,
      ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1) ∩ {h | δ₀ h ≤ r}) ≤
        C_ν * ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) * r ^ (2 : ℝ)) :
    ν.real (rashomonSet (horizonMseLoss μ X Xhat k) S (eps k) ∩
        rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) ≤
      C_ν * (C_eps / (c * c₀)) *
        ν.real (rashomonSet (horizonMseLoss μ X Xhat 1) S (eps 1)) *
        Real.exp (-(2 - alpha / lam_max) * lam_max * k) := by
  have hmain := measureReal_rashomonSet_contraction hR₁ hh_star hmin hδ₀ hc hc₀ hC_eps hlam
    h_excess h_div h_eps hball
  rw [contractionRate_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hmain
  exact hmain

/-! ### 2D Doubling-Map Contraction Benchmark -/

/-- Closed unit disk hypothesis space in `ℝ²` for the 2D doubling-map benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def doublingBall : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

theorem doublingBall_def : doublingBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rfl

/-- Zero target trajectory in the 2D doubling-map benchmark. -/
@[nolint defsWithUnderscore]
def doublingTarget : ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ 0

theorem doublingTarget_def :
    doublingTarget = fun (_ : ℕ) (_ : Unit) ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
  rfl

/-- Expanding 2D doubling-map forecasts `h ↦ 2^k • h`. -/
@[nolint defsWithUnderscore]
def doublingForecast : EuclideanSpace ℝ (Fin 2) → ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
  fun h k _ ↦ ((2 : ℝ) ^ k) • h

theorem doublingForecast_def :
    doublingForecast = fun (h : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (_ : Unit) ↦
      ((2 : ℝ) ^ k) • h := by
  rfl

/-- Initial step (`k = 1`) forecast separation `‖2 • h‖` in the 2D doubling-map benchmark. -/
@[nolint defsWithUnderscore]
noncomputable def doublingInitSep : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun h ↦ ‖(2 : ℝ) • h‖

theorem doublingInitSep_def :
    doublingInitSep = fun h : EuclideanSpace ℝ (Fin 2) ↦ ‖(2 : ℝ) • h‖ := by
  rfl

/-- Exponential tolerance schedule `ε_k = 2^k` in the 2D doubling-map benchmark. -/
@[nolint defsWithUnderscore]
def doublingEps : ℕ → ℝ :=
  fun k ↦ (2 : ℝ) ^ k

theorem doublingEps_def : doublingEps = fun k : ℕ ↦ (2 : ℝ) ^ k := by
  rfl

theorem doubling_horizonMseLoss (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) :
    horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast k h =
      ((2 : ℝ) ^ k) ^ 2 * ‖h‖ ^ 2 := by
  have hpow : 0 ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  simp only [horizonMseLoss_def, mseLoss_def, doublingTarget, doublingForecast, integral_dirac,
    zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hpow]
  ring

theorem doubling_rashomonSet_one_eq :
    rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
        doublingBall (doublingEps 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / Real.sqrt 2) := by
  have hmin : IsMinOn (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
      doublingBall 0 := by
    intro h _
    rw [doubling_horizonMseLoss, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact horizonMseLoss_nonneg _ _ _ _ _
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ doublingBall := by
    simp [doublingBall]
  have hopt :
      optimalLoss (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
        doublingBall = 0 := by
    rw [optimalLoss_eq_of_isMinOn hzero hmin, doubling_horizonMseLoss]
    simp
  ext h
  rw [mem_rashomonSet, hopt, zero_add]
  simp only [doubling_horizonMseLoss, doublingBall, doublingEps, pow_one,
    Metric.mem_closedBall, dist_zero_right]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv_le : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact hsqrt_gt.le
  constructor
  · rintro ⟨_, hloss⟩
    have hsq : ‖h‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  · intro hh
    refine ⟨hh.trans hinv_le, ?_⟩
    have hsq : ‖h‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg h) hh 2
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith

theorem doubling_volume_rashomonSet_one_eq :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
          doublingBall (doublingEps 1)) =
      Real.pi / 2 := by
  rw [doubling_rashomonSet_one_eq, Measure.real, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal Real.pi_nonneg, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem doubling_volume_rashomonSet_one_pos :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
          doublingBall (doublingEps 1)) := by
  rw [doubling_volume_rashomonSet_one_eq]
  exact half_pos Real.pi_pos

theorem doubling_volume_rashomonSet_one_ne_top :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
          doublingBall (doublingEps 1)) ≠ ⊤ := by
  rw [doubling_rashomonSet_one_eq, EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

theorem doubling_volume_closedBall_scaling {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.closedBall 0 r) =
      ENNReal.ofReal r ^ 2 *
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.closedBall 0 1) := by
  rw [Measure.addHaar_closedBall (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 hr,
    Measure.addHaar_closedBall (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 zero_le_one,
    finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_pow hr]

theorem doubling_smallBall_bound :
    ∀ r ≥ 0,
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
            doublingBall (doublingEps 1) ∩ {h | doublingInitSep h ≤ r}) ≤
        (1 / 2) *
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
            (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
              doublingBall (doublingEps 1)) *
          r ^ (2 : ℝ) := by
  intro r hr
  let R₁ := rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
    doublingBall (doublingEps 1)
  have hsub : R₁ ∩ {h | doublingInitSep h ≤ r} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 2) := by
    intro h ⟨_, hh⟩
    simp only [Set.mem_ofPred_eq, doublingInitSep, norm_smul, Real.norm_ofNat] at hh
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 2)) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hmono := measureReal_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hsub hfin
  have hball_vol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 2)) = (r / 2) ^ 2 * Real.pi := by
    rw [Measure.real, doubling_volume_closedBall_scaling (by linarith),
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal Real.pi_nonneg]
  calc
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (R₁ ∩ {h | doublingInitSep h ≤ r}) ≤
        (r / 2) ^ 2 * Real.pi := hball_vol ▸ hmono
    _ = (1 / 2) * (Real.pi / 2) * r ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      ring
    _ = (1 / 2) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real R₁ * r ^ (2 : ℝ) := by
      rw [doubling_volume_rashomonSet_one_eq]

/-- Complete 2D doubling-map verification of `measureReal_rashomonSet_contraction_kappa_two`:
verifies `lam_max = log 2 > 0`, `alpha = log 2 < 2 * lam_max`,
`contractionRate 2 alpha lam_max = 1`, `0 < volume.real R₁`, and exact exponential contraction at
rate `β = 1`. -/
theorem doubling_contraction (k : ℕ) :
    0 < Real.log 2 ∧
      Real.log 2 < 2 * Real.log 2 ∧
      contractionRate 2 (Real.log 2) (Real.log 2) = 1 ∧
      0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
          doublingBall (doublingEps 1)) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast k)
            doublingBall (doublingEps k) ∩
            rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
              doublingBall (doublingEps 1)) ≤
        2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
            (rashomonSet (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast 1)
              doublingBall (doublingEps 1)) *
          Real.exp (-1 * Real.log 2 * k) := by
  have hlam : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have halpha : Real.log 2 < 2 * Real.log 2 := by linarith
  have hrate : contractionRate 2 (Real.log 2) (Real.log 2) = 1 := by
    rw [contractionRate_two, div_self hlam.ne']
    norm_num
  have hR₁_pos := doubling_volume_rashomonSet_one_pos
  have hmin : IsMinOn (horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast k)
      doublingBall 0 := by
    intro h _
    rw [doubling_horizonMseLoss, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact horizonMseLoss_nonneg _ _ _ _ _
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ doublingBall := by
    simp [doublingBall]
  have hδ₀ : ∀ h ∈ doublingBall, 0 ≤ doublingInitSep h := fun _ _ ↦ norm_nonneg _
  have hexcess : ∀ h ∈ doublingBall,
      (1 : ℝ) * ∫ ω, ‖doublingForecast h k ω - doublingForecast 0 k ω‖ ^ 2 ∂Measure.dirac () ≤
        horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast k h -
          horizonMseLoss (Measure.dirac ()) doublingTarget doublingForecast k 0 := by
    intro h _
    simp [horizonMseLoss_def, mseLoss_def, doublingTarget, doublingForecast]
  have hdiv : ∀ h ∈ doublingBall,
      (1 / 4 : ℝ) * (doublingInitSep h) ^ 2 * Real.exp (2 * Real.log 2 * k) ≤
        ∫ ω, ‖doublingForecast h k ω - doublingForecast 0 k ω‖ ^ 2 ∂Measure.dirac () := by
    intro h _
    have hpow : 0 ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
    simp only [doublingForecast, smul_zero, sub_zero, integral_dirac, norm_smul,
      Real.norm_of_nonneg hpow, doublingInitSep, Real.norm_ofNat]
    have hexp : Real.exp (2 * Real.log 2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
      calc
        Real.exp (2 * Real.log 2 * k) = Real.exp ((2 * k : ℕ) * Real.log 2) := by
          push_cast
          ring_nf
        _ = Real.exp (Real.log 2) ^ (2 * k) := Real.exp_nat_mul _ _
        _ = (2 : ℝ) ^ (2 * k) := by rw [Real.exp_log (by norm_num)]
        _ = ((2 : ℝ) ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    rw [hexp]
    have halg : (1 / 4 : ℝ) * (2 * ‖h‖) ^ 2 * ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ k * ‖h‖) ^ 2 := by
      ring
    exact halg.le
  have heps : doublingEps k ≤ (1 : ℝ) * Real.exp (Real.log 2 * k) := by
    have heq : doublingEps k = (1 : ℝ) * Real.exp (Real.log 2 * k) := by
      simp only [doublingEps, one_mul]
      calc
        (2 : ℝ) ^ k = (Real.exp (Real.log 2)) ^ k := by rw [Real.exp_log (by norm_num)]
        _ = Real.exp ((k : ℕ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (Real.log 2 * k) := by ring_nf
    exact heq.le
  have hmain := measureReal_rashomonSet_contraction_kappa_two doubling_volume_rashomonSet_one_ne_top
    hzero hmin hδ₀ one_pos (by norm_num) zero_le_one hlam hexcess hdiv heps doubling_smallBall_bound
  have hcoeff : (1 / 2 : ℝ) * ((1 : ℝ) / ((1 : ℝ) * (1 / 4 : ℝ))) = 2 := by norm_num
  have hbeta : 2 - Real.log 2 / Real.log 2 = 1 := by
    rw [div_self hlam.ne']
    norm_num
  rw [hcoeff, hbeta] at hmain
  exact ⟨hlam, halpha, hrate, hR₁_pos, hmain⟩

/-! ### Arnold's Cat Map Unstable Direction Benchmark -/

/-- Real matrix representation of Arnold's cat map `TauCeti.catMap`. -/
@[nolint defsWithUnderscore]
noncomputable def catMapR : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.catMap.map (Int.castRingHom ℝ)

theorem catMapR_def :
    catMapR = TauCeti.catMap.map (Int.castRingHom ℝ) := by rfl

/-- Unstable golden-ratio eigenvector `[(1 + √5)/2, 1]` of Arnold's cat map. -/
@[nolint defsWithUnderscore]
noncomputable def catUnstableVec : Fin 2 → ℝ :=
  ![(1 + Real.sqrt 5) / 2, 1]

theorem catUnstableVec_def :
    catUnstableVec = ![(1 + Real.sqrt 5) / 2, 1] := by rfl

/-- Dominant eigenvalue `(3 + √5)/2 > 1` of Arnold's cat map. -/
@[nolint defsWithUnderscore]
noncomputable def catPos : ℝ :=
  (3 + Real.sqrt 5) / 2

theorem catPos_def :
    catPos = (3 + Real.sqrt 5) / 2 := by rfl

theorem one_lt_catPos : 1 < catPos := by
  have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [catPos]
  linarith

theorem catPos_pos : 0 < catPos :=
  zero_lt_one.trans one_lt_catPos

theorem log_catPos_pos : 0 < Real.log catPos :=
  Real.log_pos one_lt_catPos

theorem catMapR_mulVec_unstable :
    catMapR *ᵥ catUnstableVec = catPos • catUnstableVec := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [catMapR, TauCeti.catMap_def, catUnstableVec, catPos, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    linear_combination -1 / 4 * hsq
  · simp [catMapR, TauCeti.catMap_def, catUnstableVec, catPos, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring

theorem catMapR_pow_mulVec_unstable (k : ℕ) :
    (catMapR ^ k) *ᵥ catUnstableVec = Real.exp (k * Real.log catPos) • catUnstableVec := by
  have hpow : (catMapR ^ k) *ᵥ catUnstableVec = (catPos ^ k) • catUnstableVec := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, catMapR_mulVec_unstable,
        smul_smul, ← pow_succ]
  rw [hpow, ← Real.exp_log catPos_pos, ← Real.exp_nat_mul, Real.exp_log catPos_pos]

/-- Compact 1D interval hypothesis family `[-1, 1]` along the unstable eigenvector. -/
@[nolint defsWithUnderscore]
def catPool : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

theorem catPool_def :
    catPool = Set.Icc (-1 : ℝ) 1 := by rfl

/-- Zero reference trajectory in the 2D Euclidean state space for the cat-map benchmark. -/
@[nolint defsWithUnderscore]
def catTarget : ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ 0

theorem catTarget_def :
    catTarget = fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- 1D unstable perturbation family evolving under iterates of `catMapR`. -/
@[nolint defsWithUnderscore]
noncomputable def catForecast : ℝ → ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
  fun h k _ ↦ WithLp.toLp 2 ((catMapR ^ k) *ᵥ (h • catUnstableVec))

theorem catForecast_def :
    catForecast = fun h k _ ↦ WithLp.toLp 2 ((catMapR ^ k) *ᵥ (h • catUnstableVec)) := by rfl

/-- Initial step (`k = 1`) separation along the cat-map unstable direction. -/
@[nolint defsWithUnderscore]
noncomputable def catInitSep : ℝ → ℝ :=
  fun h ↦ ‖catForecast h 1 () - catForecast 0 1 ()‖

theorem catInitSep_def :
    catInitSep = fun h ↦ ‖catForecast h 1 () - catForecast 0 1 ()‖ := by rfl

/-- Exponential tolerance schedule `ε_k = catPos ^ k` (`alpha = log catPos`). -/
@[nolint defsWithUnderscore]
noncomputable def catEps : ℕ → ℝ :=
  fun k ↦ catPos ^ k

theorem catEps_def :
    catEps = fun k ↦ catPos ^ k := by rfl

theorem catForecast_eq (h : ℝ) (k : ℕ) (ω : Unit) :
    catForecast h k ω =
      (h * Real.exp (k * Real.log catPos)) • WithLp.toLp 2 catUnstableVec := by
  simp only [catForecast, Matrix.mulVec_smul, catMapR_pow_mulVec_unstable, smul_smul,
    WithLp.toLp_smul]

theorem cat_unstable_norm_sq_ge_one :
    1 ≤ ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, catUnstableVec, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
  have hsq : 0 ≤ ((1 + Real.sqrt 5) / 2) ^ 2 := sq_nonneg _
  linarith

theorem cat_unstable_norm_pos :
    0 < ‖WithLp.toLp 2 catUnstableVec‖ := by
  have h := cat_unstable_norm_sq_ge_one
  nlinarith [norm_nonneg (WithLp.toLp 2 catUnstableVec)]

theorem cat_horizonMseLoss (k : ℕ) (h : ℝ) :
    horizonMseLoss (Measure.dirac ()) catTarget catForecast k h =
      h ^ 2 * Real.exp (2 * Real.log catPos * k) * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 := by
  simp only [horizonMseLoss_def, mseLoss_def, catTarget, integral_dirac, zero_sub, norm_neg,
    catForecast_eq, norm_smul, Real.norm_eq_abs]
  have hexp : (Real.exp (↑k * Real.log catPos)) ^ 2 = Real.exp (2 * Real.log catPos * ↑k) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc
    (|h * Real.exp (↑k * Real.log catPos)| * ‖WithLp.toLp 2 catUnstableVec‖) ^ 2
        = (h * Real.exp (↑k * Real.log catPos)) ^ 2 * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    _ = h ^ 2 * (Real.exp (↑k * Real.log catPos)) ^ 2 * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 := by
      ring
    _ = h ^ 2 * Real.exp (2 * Real.log catPos * ↑k) * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 := by
      rw [hexp]

theorem catInitSep_eq (h : ℝ) :
    catInitSep h = |h| * (catPos * ‖WithLp.toLp 2 catUnstableVec‖) := by
  have hzero : catForecast 0 1 () = 0 := by
    simp [catForecast_eq]
  rw [catInitSep, hzero, sub_zero, catForecast_eq, norm_smul, Real.norm_eq_abs, Nat.cast_one,
    one_mul, Real.exp_log catPos_pos, abs_mul, abs_of_pos catPos_pos, mul_assoc]

theorem cat_rashomonSet_one_eq :
    rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1) catPool (catEps 1) =
      Set.Icc (-1 / Real.sqrt (catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2))
        (1 / Real.sqrt (catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2)) := by
  let v := WithLp.toLp 2 catUnstableVec
  let r₁ := 1 / Real.sqrt (catPos * ‖v‖ ^ 2)
  have hmin : IsMinOn (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1) catPool 0 := by
    intro h _
    rw [cat_horizonMseLoss, zero_pow two_ne_zero, zero_mul, zero_mul]
    exact horizonMseLoss_nonneg _ _ _ _ _
  have hzero : (0 : ℝ) ∈ catPool := by
    simp [catPool]
  have hopt :
      optimalLoss (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1) catPool = 0 := by
    rw [optimalLoss_eq_of_isMinOn hzero hmin, cat_horizonMseLoss]
    simp
  have hv_pos : 0 < ‖v‖ := cat_unstable_norm_pos
  have hden_gt : 1 < catPos * ‖v‖ ^ 2 := by
    have h1 := one_lt_catPos
    have h2 : 1 ≤ ‖v‖ ^ 2 := cat_unstable_norm_sq_ge_one
    nlinarith
  have hden_pos : 0 < catPos * ‖v‖ ^ 2 := zero_lt_one.trans hden_gt
  have hr₁_le : r₁ ≤ 1 := by
    dsimp [r₁]
    rw [div_le_one (Real.sqrt_pos.mpr hden_pos), Real.le_sqrt (by norm_num) hden_pos.le]
    linarith
  ext h
  rw [mem_rashomonSet, hopt, zero_add]
  simp only [cat_horizonMseLoss, catEps, pow_one, Nat.cast_one, mul_one, catPool, Set.mem_Icc]
  have hexp2 : Real.exp (2 * Real.log catPos) = catPos ^ 2 := by
    calc
      Real.exp (2 * Real.log catPos) = Real.exp ((2 : ℕ) * Real.log catPos) := by norm_num
      _ = Real.exp (Real.log catPos) ^ 2 := Real.exp_nat_mul _ _
      _ = catPos ^ 2 := by rw [Real.exp_log catPos_pos]
  rw [hexp2]
  have hiff : h ^ 2 * catPos ^ 2 * ‖v‖ ^ 2 ≤ catPos ↔ -r₁ ≤ h ∧ h ≤ r₁ := by
    have hr₁_sq : r₁ ^ 2 = 1 / (catPos * ‖v‖ ^ 2) := by
      dsimp [r₁]
      rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le]
    have hle_iff : h ^ 2 * catPos ^ 2 * ‖v‖ ^ 2 ≤ catPos ↔ h ^ 2 ≤ r₁ ^ 2 := by
      rw [hr₁_sq]
      constructor
      · intro hh
        rw [le_div_iff₀ hden_pos]
        nlinarith [catPos_pos]
      · intro hh
        rw [le_div_iff₀ hden_pos] at hh
        have hmul := mul_le_mul_of_nonneg_left hh catPos_pos.le
        nlinarith [catPos_pos]
    rw [hle_iff, sq_le_sq, abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)), abs_le]
  rw [show -1 / Real.sqrt (catPos * ‖v‖ ^ 2) = -r₁ by ring]
  change (-1 ≤ h ∧ h ≤ 1) ∧ h ^ 2 * catPos ^ 2 * ‖v‖ ^ 2 ≤ catPos ↔ -r₁ ≤ h ∧ h ≤ r₁
  rw [hiff]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩

theorem cat_volume_rashomonSet_one_eq :
    (volume : Measure ℝ).real
        (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
          catPool (catEps 1)) =
      2 / Real.sqrt (catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2) := by
  have hden_pos : 0 < catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 :=
    mul_pos catPos_pos (pow_pos cat_unstable_norm_pos 2)
  rw [cat_rashomonSet_one_eq, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by
      have hnonneg : 0 ≤ 1 / Real.sqrt (catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2) :=
        div_nonneg zero_le_one (Real.sqrt_nonneg _)
      have hneg : -1 / Real.sqrt (catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2) =
          -(1 / Real.sqrt (catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2)) := by ring
      linarith))]
  ring

theorem cat_volume_rashomonSet_one_pos :
    0 < (volume : Measure ℝ).real
        (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
          catPool (catEps 1)) := by
  rw [cat_volume_rashomonSet_one_eq]
  have hden_pos : 0 < catPos * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 :=
    mul_pos catPos_pos (pow_pos cat_unstable_norm_pos 2)
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr hden_pos)

theorem cat_volume_rashomonSet_one_ne_top :
    (volume : Measure ℝ)
        (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
          catPool (catEps 1)) ≠ ⊤ := by
  rw [cat_rashomonSet_one_eq, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem cat_smallBall_bound :
    ∀ r ≥ 0,
      (volume : Measure ℝ).real
          (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
            catPool (catEps 1) ∩ {h | catInitSep h ≤ r}) ≤
        (1 / Real.sqrt catPos) *
          (volume : Measure ℝ).real
            (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
              catPool (catEps 1)) *
          r ^ (1 : ℝ) := by
  intro r hr
  let v := WithLp.toLp 2 catUnstableVec
  let R₁ := rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
    catPool (catEps 1)
  have hM_pos : 0 < catPos * ‖v‖ := mul_pos catPos_pos cat_unstable_norm_pos
  have hsub : R₁ ∩ {h | catInitSep h ≤ r} ⊆
      Set.Icc (-(r / (catPos * ‖v‖))) (r / (catPos * ‖v‖)) := by
    intro h ⟨_, hh⟩
    rw [Set.mem_ofPred_eq, catInitSep_eq] at hh
    have habs : |h| ≤ r / (catPos * ‖v‖) := (le_div_iff₀ hM_pos).mpr hh
    exact Set.mem_Icc.mpr (abs_le.mp habs)
  have hfin : (volume : Measure ℝ) (Set.Icc (-(r / (catPos * ‖v‖))) (r / (catPos * ‖v‖))) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hmono := measureReal_mono (μ := (volume : Measure ℝ)) hsub hfin
  have hball_vol : (volume : Measure ℝ).real
      (Set.Icc (-(r / (catPos * ‖v‖))) (r / (catPos * ‖v‖))) = 2 * (r / (catPos * ‖v‖)) := by
    have hnonneg : 0 ≤ r / (catPos * ‖v‖) - -(r / (catPos * ‖v‖)) := by
      have : 0 ≤ r / (catPos * ‖v‖) := div_nonneg hr hM_pos.le
      linarith
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hnonneg]
    ring
  have hsqrt_eq : Real.sqrt catPos * Real.sqrt (catPos * ‖v‖ ^ 2) = catPos * ‖v‖ := by
    rw [← Real.sqrt_mul catPos_pos.le, ← mul_assoc, ← sq, ← mul_pow,
      Real.sqrt_sq hM_pos.le]
  calc
    (volume : Measure ℝ).real (R₁ ∩ {h | catInitSep h ≤ r}) ≤ 2 * (r / (catPos * ‖v‖)) :=
      hball_vol ▸ hmono
    _ = (1 / Real.sqrt catPos) * (2 / Real.sqrt (catPos * ‖v‖ ^ 2)) * r ^ (1 : ℝ) := by
      rw [Real.rpow_one, ← hsqrt_eq]
      ring
    _ = (1 / Real.sqrt catPos) * (volume : Measure ℝ).real R₁ * r ^ (1 : ℝ) := by
      rw [cat_volume_rashomonSet_one_eq]

/-- Contraction theorem instantiated on the 1D unstable perturbation family of Arnold's cat map
(`kappa = 1`, `lam_max = alpha = log catPos`, `contractionRate 1 alpha lam_max = 1 / 2 > 0`). -/
theorem cat_contraction (k : ℕ) :
    0 < contractionRate 1 (Real.log catPos) (Real.log catPos) ∧
      contractionRate 1 (Real.log catPos) (Real.log catPos) = 1 / 2 ∧
      0 < (volume : Measure ℝ).real
        (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
          catPool (catEps 1)) ∧
      (volume : Measure ℝ).real
          (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast k)
            catPool (catEps k) ∩
            rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
              catPool (catEps 1)) ≤
        Real.sqrt catPos *
          (volume : Measure ℝ).real
            (rashomonSet (horizonMseLoss (Measure.dirac ()) catTarget catForecast 1)
              catPool (catEps 1)) *
          Real.exp (-(1 / 2 : ℝ) * Real.log catPos * k) := by
  have hlam := log_catPos_pos
  have halpha : Real.log catPos < 2 * Real.log catPos := by linarith
  have hrate_pos : 0 < contractionRate 1 (Real.log catPos) (Real.log catPos) :=
    contractionRate_pos one_pos hlam halpha
  have hrate_eq : contractionRate 1 (Real.log catPos) (Real.log catPos) = 1 / 2 := by
    rw [contractionRate_def, div_self hlam.ne']
    ring
  have hmin : IsMinOn (horizonMseLoss (Measure.dirac ()) catTarget catForecast k) catPool 0 := by
    intro h _
    rw [cat_horizonMseLoss, zero_pow two_ne_zero, zero_mul, zero_mul]
    exact horizonMseLoss_nonneg _ _ _ _ _
  have hzero : (0 : ℝ) ∈ catPool := by simp [catPool]
  have hδ₀ : ∀ h ∈ catPool, 0 ≤ catInitSep h := fun _ _ ↦ norm_nonneg _
  have hexcess : ∀ h ∈ catPool,
      (1 : ℝ) * ∫ ω, ‖catForecast h k ω - catForecast 0 k ω‖ ^ 2 ∂Measure.dirac () ≤
        horizonMseLoss (Measure.dirac ()) catTarget catForecast k h -
          horizonMseLoss (Measure.dirac ()) catTarget catForecast k 0 := by
    intro h _
    have h0 : catForecast 0 k () = 0 := by simp [catForecast_eq]
    have hl0 : horizonMseLoss (Measure.dirac ()) catTarget catForecast k 0 = 0 := by
      simp [cat_horizonMseLoss]
    rw [hl0, sub_zero]
    simp only [one_mul, integral_dirac, h0, sub_zero, horizonMseLoss_def, mseLoss_def, catTarget,
      zero_sub, norm_neg]
    exact le_rfl
  have hdiv : ∀ h ∈ catPool,
      (1 / catPos ^ 2) * (catInitSep h) ^ 2 * Real.exp (2 * Real.log catPos * k) ≤
        ∫ ω, ‖catForecast h k ω - catForecast 0 k ω‖ ^ 2 ∂Measure.dirac () := by
    intro h _
    have h0 : catForecast 0 k () = 0 := by simp [catForecast_eq]
    simp only [integral_dirac, h0, sub_zero]
    have hnorm : ‖catForecast h k ()‖ ^ 2 =
        h ^ 2 * Real.exp (2 * Real.log catPos * k) * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 := by
      simpa [horizonMseLoss_def, mseLoss_def, catTarget] using cat_horizonMseLoss k h
    rw [hnorm, catInitSep_eq, mul_pow, mul_pow, sq_abs]
    have hc : (1 / catPos ^ 2) * (h ^ 2 * (catPos ^ 2 * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2)) *
        Real.exp (2 * Real.log catPos * k) =
        h ^ 2 * Real.exp (2 * Real.log catPos * k) * ‖WithLp.toLp 2 catUnstableVec‖ ^ 2 := by
      field_simp [catPos_pos.ne']
    exact hc.le
  have heps : catEps k ≤ (1 : ℝ) * Real.exp (Real.log catPos * k) := by
    have heq : catEps k = (1 : ℝ) * Real.exp (Real.log catPos * k) := by
      simp only [catEps, one_mul]
      calc
        catPos ^ k = (Real.exp (Real.log catPos)) ^ k := by rw [Real.exp_log catPos_pos]
        _ = Real.exp ((k : ℕ) * Real.log catPos) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (Real.log catPos * k) := by ring_nf
    exact heq.le
  have hmain := measureReal_rashomonSet_contraction cat_volume_rashomonSet_one_ne_top
    hzero hmin hδ₀ one_pos (div_pos one_pos (pow_pos catPos_pos 2)) zero_le_one hlam
    hexcess hdiv heps cat_smallBall_bound
  have hcoeff : (1 / Real.sqrt catPos) * ((1 : ℝ) / ((1 : ℝ) * (1 / catPos ^ 2))) ^ ((1 : ℝ) / 2) =
      Real.sqrt catPos := by
    have hsq_eq : (1 : ℝ) / ((1 : ℝ) * (1 / catPos ^ 2)) = catPos ^ 2 := by
      field_simp [catPos_pos.ne']
    rw [hsq_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq catPos_pos.le,
      div_mul_eq_mul_div, one_mul, div_eq_iff (Real.sqrt_pos.mpr catPos_pos).ne']
    exact (Real.mul_self_sqrt catPos_pos.le).symm
  rw [hrate_eq, hcoeff] at hmain
  exact ⟨hrate_pos, hrate_eq, cat_volume_rashomonSet_one_pos, hmain⟩

end Papers.arxiv_2605_05218
