module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Jalil Ahmad, Animikh Biswas,
   Kathleen Hoffman, "A Data-Assimilation-Augmented Optimization Framework for Parameter
   Estimation in Dynamical Systems", arXiv:2606.29291, https://arxiv.org/abs/2606.29291. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2606_29291.Defs
public import Papers.arxiv_2606_29291.DeterminingMap
public import Papers.arxiv_2606_29291.Synchronization

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Post-Transient Vanishing Cost and Multiplicative Observational Noise Bounds

Theorem 7(i)–(ii) for the `x`-nudged Lorenz-63 parameter-estimation framework
of Ahmad, Biswas, and Hoffman (`arXiv:2606.29291v1`, Section 4.3) under standard Lean axioms.
Theorem 7(iii), Remark 2, Algorithm 1, and chaotic recovery witnesses are proved in
`PostTransientStability.lean`.

## Main declarations

- `tendsto_lorenzDelayedCost_trueParam_zero`, `lorenzPostTransientCost_trueParam_eq_zero`,
  `lorenzPostTransientCost_trueParam_attractor_eq_zero`: Theorem 7(i) vanishing of the
  post-transient cost `C_{\mathrm{lim}}(θ*) = 0` for trajectories bounded on `[t₀, ∞)` and on
  `lorenzGlobalAttractor θ*`.
- `lorenzPostTransientCost_noisy_le`, `lorenzPostTransientCost_noisy_obs_le`,
  `decoupling_cond_of_nonneg_rho_one_le_beta`,
  `lorenzPostTransientCost_noisy_le_lorenzMismatchConst`,
  `lorenzPostTransientCost_noisy_le_lorenzMismatchConst_of_nonneg_rho_one_le_beta`:
  Theorem 7(ii) multiplicative observational noise `𝒪(t) = x(t)(1 + ε(t))` bounds, both in general
  `Theorem 1(iii)` form and with the sharp `lorenzMismatchConst K (θ* 2)` (`4 K² ≤ C_K`) constant.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex` Section 4.3 (`\label{thrm7}` (i)–(ii)).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2606_29291

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped NNReal
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Theorem 7(i): Vanishing Post-Transient Cost at `θ*` (`\label{thrm7}` (i)) -/

private lemma coord_abs_le_norm (u : ℝ³) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have h := PiLp.norm_apply_le u i; rwa [Real.norm_eq_abs] at h

private lemma isNudged_trueParam_of_isLorenz {θ : ℝ³} {μ : ℝ} {I : Set ℝ} {X : ℝ → ℝ³}
    (hX : IsLorenzTrajectory θ I X) :
    IsNudgedLorenzTrajectory θ μ (fun t ↦ X t 0) I X := fun t ht ↦ by
  have heq : nudgedLorenzField θ μ (fun s ↦ X s 0) t (X t) = lorenzField θ (X t) := by
    rw [nudgedLorenzField_eq_lorenzField_add]; exact ext_coords (by simp) (by simp) (by simp)
  rw [heq]; exact hX t ht

/-- Delayed cost converges to `0` as `τ → ∞` at the true parameter `θ*` when `‖X t‖ ≤ K` on
`[t₀, ∞)` and `lorenzMuThreshold K θ* < μ`. -/
theorem tendsto_lorenzDelayedCost_trueParam_zero {K μ t₀ T : ℝ} {θStar : ℝ³} {X XTilde : ℝ → ℝ³}
    (hβ : 0 < θStar 2) (hμ : lorenzMuThreshold K θStar < μ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun s ↦ X s 0) (Ici t₀) XTilde)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) :
    Tendsto (fun τ ↦ lorenzDelayedCost (fun t ↦ X t 0) (fun t ↦ XTilde t 0) τ T)
      atTop (𝓝 0) := by
  set γ := lorenzSyncRate K θStar μ
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  let C₀ : ℝ := ‖X t₀ - XTilde t₀‖ ^ 2 * Real.exp (2 * γ * t₀)
  refine squeeze_zero'
    (eventually_atTop.mpr ⟨t₀, fun τ _ ↦ lorenzDelayedCost_nonneg _ _ τ hT.le⟩)
    (eventually_atTop.mpr ⟨t₀, fun τ hτ ↦ ?_⟩)
    (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero (by positivity : 0 < 2 * γ)
      C₀)
  have hX_cont : ContinuousOn (fun t ↦ X t 0) (Icc τ (τ + T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn fun t ht ↦
      ((hX t (hτ.trans ht.1)).continuousWithinAt).mono (fun _ hr ↦ hτ.trans hr.1)
  have hXT_cont : ContinuousOn (fun t ↦ XTilde t 0) (Icc τ (τ + T)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn fun t ht ↦
      ((hXT t (hτ.trans ht.1)).continuousWithinAt).mono (fun _ hr ↦ hτ.trans hr.1)
  have hi : IntervalIntegrable (fun t ↦ (XTilde t 0 - X t 0) ^ 2) volume τ (τ + T) :=
    ((hXT_cont.sub hX_cont).pow 2).intervalIntegrable_of_Icc (by linarith)
  have hpt : ∀ t ∈ Icc τ (τ + T), (XTilde t 0 - X t 0) ^ 2 ≤ C₀ * Real.exp (-(2 * γ) * τ) :=
    fun t ht ↦ by
      have hcoord : (XTilde t 0 - X t 0) ^ 2 ≤ ‖X t - XTilde t‖ ^ 2 := by
        rw [sub_sq_comm, ← sq_abs]
        exact sq_le_sq'
          (by linarith [abs_nonneg (X t 0 - XTilde t 0), norm_nonneg (X t - XTilde t)])
          (coord_abs_le_norm (X t - XTilde t) 0)
      have hsync := norm_sq_sub_le_exp_add_mismatch hβ hμ hX hXT hX_bd (hτ.trans ht.1)
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hsync
      have hexp : Real.exp (-2 * γ * (t - t₀)) ≤ Real.exp (2 * γ * t₀) * Real.exp (-(2 * γ) * τ) :=
        by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
      calc (XTilde t 0 - X t 0) ^ 2 ≤ ‖X t - XTilde t‖ ^ 2 := hcoord
        _ ≤ ‖X t₀ - XTilde t₀‖ ^ 2 * Real.exp (-2 * γ * (t - t₀)) := hsync
        _ ≤ ‖X t₀ - XTilde t₀‖ ^ 2 * (Real.exp (2 * γ * t₀) * Real.exp (-(2 * γ) * τ)) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = C₀ * Real.exp (-(2 * γ) * τ) := by dsimp only [C₀]; ring
  have hint := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + T) hi
    (continuousOn_const.intervalIntegrable (μ := volume)) hpt
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint
  rw [lorenzDelayedCost_def]
  calc (1 / T) * ∫ t in τ..(τ + T), (XTilde t 0 - X t 0) ^ 2
      ≤ (1 / T) * (T * (C₀ * Real.exp (-(2 * γ) * τ))) :=
        mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT.le)
    _ = C₀ * Real.exp (-(2 * γ) * τ) := by field_simp [hT.ne']

/-- Theorem 7(i): `C_{\mathrm{lim}}(θ*) = 0` for any bounded reference Lorenz trajectory on
`[t₀, ∞)` and any `x`-nudged trajectory with parameter `θ*` and `lorenzMuThreshold K θ* < μ`. -/
theorem lorenzPostTransientCost_trueParam_eq_zero {K μ t₀ T : ℝ} {θStar : ℝ³}
    {X XTilde : ℝ → ℝ³} (hβ : 0 < θStar 2) (hμ : lorenzMuThreshold K θStar < μ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun s ↦ X s 0) (Ici t₀) XTilde)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) :
    lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTilde t 0) T = 0 :=
  (tendsto_lorenzDelayedCost_trueParam_zero hβ hμ hT hX hXT hX_bd).limsup_eq

/-- Attractor specialization of Theorem 7(i) using `nudgedLorenzGlobalSol` from arbitrary initial
condition `x̃₀` when `X` stays in `lorenzGlobalAttractor θ*`. -/
theorem lorenzPostTransientCost_trueParam_attractor_eq_zero {μ t₀ T : ℝ} {θStar : ℝ³}
    {X : ℝ → ℝ³} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold (lorenzAbsorbingRadius θStar) θStar < μ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hX_attr : ∀ t ∈ Ici t₀, X t ∈ lorenzGlobalAttractor θStar) (xTilde₀ : ℝ³) :
    lorenzPostTransientCost (fun t ↦ X t 0)
      (fun t ↦ nudgedLorenzGlobalSol (fun s ↦ X s 0) t₀ xTilde₀ θStar μ t 0) T = 0 := by
  have hObs : ContinuousOn (fun s ↦ X s 0) (Ici t₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
      fun t ht ↦ (hX t ht).continuousWithinAt
  exact lorenzPostTransientCost_trueParam_eq_zero hβ hμ hT hX
    (isNudgedLorenzTrajectory_nudgedLorenzGlobalSol hσ hβ hμ₀ hObs)
    fun t ht ↦ norm_le_lorenzAbsorbingRadius_of_mem_lorenzGlobalAttractor hσ hβ (hX_attr t ht)

/-! ### 2. Theorem 7(ii): Multiplicative Observational Noise Bounds (`\label{thrm7}` (ii)) -/

private lemma limsup_delayedCost_le_of_eventually_decay {M τ₀ T a r : ℝ} {obs xTilde : ℝ → ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (ha : 0 ≤ a) (hr : 0 < r)
    (hobs : ContinuousOn obs (Ici τ₀)) (hxT : ContinuousOn xTilde (Ici τ₀))
    (hdecay : ∀ t ∈ Ici τ₀, |xTilde t - obs t| ≤ a * Real.exp (-r * t) + M) :
    lorenzPostTransientCost obs xTilde T ≤ M ^ 2 := by
  let τ₁ := max τ₀ 0
  let U : ℝ → ℝ := fun τ ↦ (a * Real.exp (-r * τ) + M) ^ 2
  have hU_lim : Tendsto U atTop (𝓝 (M ^ 2)) := by
    have h0 := Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hr a
    simpa [U] using (h0.add tendsto_const_nhds).pow 2
  have hU_mem : ∀ᶠ τ in atTop, U τ ∈ Icc 0 ((a + M) ^ 2) :=
    eventually_atTop.mpr ⟨0, fun τ hτ ↦ ⟨sq_nonneg _, by
      have hexp : Real.exp (-r * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hn : 0 ≤ a * Real.exp (-r * τ) + M := by positivity
      exact sq_le_sq' (by linarith) (by nlinarith)⟩⟩
  have hcost_le_U : ∀ τ ≥ τ₁, lorenzDelayedCost obs xTilde τ T ≤ U τ := fun τ hτ ↦ by
    have hτ₀ : τ₀ ≤ τ := (le_max_left _ _).trans hτ
    have hi : IntervalIntegrable (fun t ↦ (xTilde t - obs t) ^ 2) volume τ (τ + T) :=
      (((hxT.sub hobs).mono (fun _ (h : _ ∈ Icc τ (τ + T)) ↦ hτ₀.trans h.1)).pow
        2).intervalIntegrable_of_Icc (by linarith)
    have hpt : ∀ t ∈ Icc τ (τ + T), (xTilde t - obs t) ^ 2 ≤ U τ := fun t ht ↦ by
      have hexp : Real.exp (-r * t) ≤ Real.exp (-r * τ) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1])
      have h1 : |xTilde t - obs t| ≤ a * Real.exp (-r * τ) + M :=
        (hdecay t (hτ₀.trans ht.1)).trans (by nlinarith)
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (xTilde t - obs t), Real.exp_pos (-r * τ)]) h1
    have hi2 := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + T) hi
      (continuousOn_const.intervalIntegrable (μ := volume)) hpt
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hi2
    rw [lorenzDelayedCost_def]
    calc (1 / T) * ∫ t in τ..(τ + T), (xTilde t - obs t) ^ 2
        ≤ (1 / T) * (T * U τ) := mul_le_mul_of_nonneg_left hi2 (one_div_nonneg.mpr hT.le)
      _ = U τ := by field_simp [hT.ne']
  have hcost_mem : ∀ᶠ τ in atTop, lorenzDelayedCost obs xTilde τ T ∈ Icc 0 ((a + M) ^ 2) :=
    eventually_atTop.mpr ⟨τ₁, fun τ hτ ↦ ⟨lorenzDelayedCost_nonneg _ _ τ hT.le,
      (hcost_le_U τ hτ).trans (by
        have hτ0 : 0 ≤ τ := (le_max_right _ _).trans hτ
        have hexp : Real.exp (-r * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h1 : 0 ≤ a * Real.exp (-r * τ) + M := by positivity
        have h2 : a * Real.exp (-r * τ) + M ≤ a + M := by nlinarith
        exact sq_le_sq' (by linarith) h2)⟩⟩
  rw [lorenzPostTransientCost_def]
  exact (Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hcost_mem hU_mem
    (eventually_atTop.mpr ⟨τ₁, hcost_le_U⟩)).trans_eq hU_lim.limsup_eq

private lemma obs_sub_bddAbove {K t₀ : ℝ} {X : ℝ → ℝ³} {ε : ℝ → ℝ}
    (hK : 0 ≤ K) (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K)
    (hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici t₀)) :
    let O : ℝ → ℝ := fun t ↦ X t 0 * (1 + ε t)
    BddAbove ((fun s ↦ |X s 0 - O s|) '' Ici t₀) ∧
      sSup ((fun s ↦ |X s 0 - O s|) '' Ici t₀) ≤
        K * sSup ((fun t ↦ |ε t|) '' Ici t₀) := by
  intro O
  set M_ε := sSup ((fun t ↦ |ε t|) '' Ici t₀)
  have hpt : ∀ s ∈ Ici t₀, |X s 0 - O s| ≤ K * M_ε := fun s hs ↦ by
    have hx : |X s 0| ≤ K := (coord_abs_le_norm (X s) 0).trans (hX_bd s hs)
    have he : |ε s| ≤ M_ε := le_csSup hε_bdd ⟨s, hs, rfl⟩
    rw [show X s 0 - O s = -(X s 0 * ε s) by dsimp [O]; ring, abs_neg, abs_mul]
    exact mul_le_mul hx he (abs_nonneg _) hK
  exact ⟨⟨K * M_ε, by rintro _ ⟨s, hs, rfl⟩; exact hpt s hs⟩,
    csSup_le ((nonempty_Ici).image _) (by rintro _ ⟨s, hs, rfl⟩; exact hpt s hs)⟩

private lemma norm_sub_noisy_nudged_le {K μ t₀ : ℝ} {θStar : ℝ³} {X XTildeO : ℝ → ℝ³}
    {ε : ℝ → ℝ} (hβ : 0 < θStar 2) (hμ : lorenzMuThreshold K θStar < μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X) (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K)
    (hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici t₀))
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici t₀) XTildeO)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    ‖X t - XTildeO t‖ ≤
      (Real.exp (lorenzSyncRate K θStar μ * t₀) * ‖X t₀ - XTildeO t₀‖) *
          Real.exp (-lorenzSyncRate K θStar μ * t) +
        (|μ| / Real.sqrt (lorenzSyncRate K θStar μ)) * K *
          sSup ((fun s ↦ |ε s|) '' Ici t₀) := by
  set γ := lorenzSyncRate K θStar μ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd t₀ le_rfl)
  obtain ⟨hObs_bdd, hsup_le⟩ := obs_sub_bddAbove hK hX_bd hε_bdd
  have h1 := norm_sub_nudged_le_exp_add_sup hβ hμ subset_rfl
    (isNudged_trueParam_of_isLorenz hX) hXT hX_bd hObs_bdd ht
  have hexp : Real.exp (-γ * (t - t₀)) = Real.exp (γ * t₀) * Real.exp (-γ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : |μ| / Real.sqrt γ *
        sSup ((fun s ↦ |X s 0 - X s 0 * (1 + ε s)|) '' Ici t₀) ≤
      (|μ| / Real.sqrt γ) * K * sSup ((fun s ↦ |ε s|) '' Ici t₀) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsup_le (by positivity)
  rw [hexp] at h1; linarith

private lemma continuousOn_coordZero_of_isLorenz {θ : ℝ³} {t₀ : ℝ} {X : ℝ → ℝ³}
    (hX : IsLorenzTrajectory θ (Ici t₀) X) : ContinuousOn (fun t ↦ X t 0) (Ici t₀) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
    fun t ht ↦ (hX t ht).continuousWithinAt

private lemma continuousOn_coordZero_of_isNudged {θ : ℝ³} {μ : ℝ} {obs : ℝ → ℝ} {t₀ : ℝ}
    {XT : ℝ → ℝ³} (hXT : IsNudgedLorenzTrajectory θ μ obs (Ici t₀) XT) :
    ContinuousOn (fun t ↦ XT t 0) (Ici t₀) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
    fun t ht ↦ (hXT t ht).continuousWithinAt

/-- Theorem 7(ii) (general `Theorem 1(iii)` bound): under multiplicative observational noise
`𝒪(t) = x(t) (1 + ε(t))`, the post-transient mismatch against the true signal `x(t)` satisfies
`C_{\mathrm{lim}}(θ*) ≤ (μ² / γ) K² ‖ε‖_∞²`. -/
theorem lorenzPostTransientCost_noisy_le {K μ t₀ T : ℝ} {θStar : ℝ³} {X XTildeO : ℝ → ℝ³}
    {ε : ℝ → ℝ} (hβ : 0 < θStar 2) (hμ : lorenzMuThreshold K θStar < μ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) (hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici t₀))
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici t₀) XTildeO) :
    lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤
      (μ ^ 2 / lorenzSyncRate K θStar μ) * K ^ 2 *
        (sSup ((fun t ↦ |ε t|) '' Ici t₀)) ^ 2 := by
  have hγ : 0 < lorenzSyncRate K θStar μ := lorenzSyncRate_pos hβ hμ
  have hdecay : ∀ t ∈ Ici t₀, |XTildeO t 0 - X t 0| ≤
      (Real.exp (lorenzSyncRate K θStar μ * t₀) * ‖X t₀ - XTildeO t₀‖) *
          Real.exp (-lorenzSyncRate K θStar μ * t) +
        (|μ| / Real.sqrt (lorenzSyncRate K θStar μ)) * K *
          sSup ((fun t ↦ |ε t|) '' Ici t₀) := fun t ht ↦ by
    have hc : |XTildeO t 0 - X t 0| ≤ ‖X t - XTildeO t‖ := by
      rw [abs_sub_comm]; exact coord_abs_le_norm (X t - XTildeO t) 0
    exact hc.trans (norm_sub_noisy_nudged_le hβ hμ hX hX_bd hε_bdd hXT ht)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd t₀ le_rfl)
  have hMε_nn : 0 ≤ sSup ((fun t ↦ |ε t|) '' Ici t₀) :=
    (abs_nonneg _).trans (le_csSup hε_bdd ⟨t₀, le_rfl, rfl⟩)
  have hbound := limsup_delayedCost_le_of_eventually_decay hT (by positivity) (by positivity) hγ
    (continuousOn_coordZero_of_isLorenz hX) (continuousOn_coordZero_of_isNudged hXT) hdecay
  refine hbound.trans_eq ?_
  rw [mul_pow, mul_pow, div_pow, sq_abs, Real.sq_sqrt hγ.le]

/-- Theorem 7(ii) for the contaminated-observation cost functional
`C_𝒪(θ*) = limsup (1 / T) ∫ |x̃_𝒪(t) - 𝒪(t)|² dt`. -/
theorem lorenzPostTransientCost_noisy_obs_le {K μ t₀ T : ℝ} {θStar : ℝ³} {X XTildeO : ℝ → ℝ³}
    {ε : ℝ → ℝ} (hβ : 0 < θStar 2) (hμ : lorenzMuThreshold K θStar < μ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X)
    (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K) (hε_cont : ContinuousOn ε (Ici t₀))
    (hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici t₀))
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici t₀) XTildeO) :
    lorenzPostTransientCost (fun t ↦ X t 0 * (1 + ε t)) (fun t ↦ XTildeO t 0) T ≤
      ((|μ| / Real.sqrt (lorenzSyncRate K θStar μ) + 1) * K) ^ 2 *
        (sSup ((fun t ↦ |ε t|) '' Ici t₀)) ^ 2 := by
  set γ := lorenzSyncRate K θStar μ
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  set M_ε := sSup ((fun t ↦ |ε t|) '' Ici t₀)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd t₀ le_rfl)
  have hMε_nn : 0 ≤ M_ε := (abs_nonneg _).trans (le_csSup hε_bdd ⟨t₀, le_rfl, rfl⟩)
  let O : ℝ → ℝ := fun t ↦ X t 0 * (1 + ε t)
  have hdecay : ∀ t ∈ Ici t₀, |XTildeO t 0 - O t| ≤
      (Real.exp (γ * t₀) * ‖X t₀ - XTildeO t₀‖) * Real.exp (-γ * t) +
        (|μ| / Real.sqrt γ + 1) * K * M_ε := fun t ht ↦ by
    have h1 := norm_sub_noisy_nudged_le hβ hμ hX hX_bd hε_bdd hXT ht
    have hdiff : |XTildeO t 0 - O t| ≤ |XTildeO t 0 - X t 0| + |X t 0 * ε t| := by
      have hid : XTildeO t 0 - O t = (XTildeO t 0 - X t 0) - X t 0 * ε t := by dsimp [O]; ring
      rw [hid]; exact abs_sub _ _
    have h2 : |XTildeO t 0 - X t 0| ≤ ‖X t - XTildeO t‖ := by
      rw [abs_sub_comm]; exact coord_abs_le_norm (X t - XTildeO t) 0
    have h3 : |X t 0 * ε t| ≤ K * M_ε := by
      rw [abs_mul]
      exact mul_le_mul ((coord_abs_le_norm (X t) 0).trans (hX_bd t ht))
        (le_csSup hε_bdd ⟨t, ht, rfl⟩) (abs_nonneg _) hK
    linarith
  have hO_cont : ContinuousOn O (Ici t₀) :=
    (continuousOn_coordZero_of_isLorenz hX).mul (continuousOn_const.add hε_cont)
  have hbound := limsup_delayedCost_le_of_eventually_decay hT (by positivity) (by positivity) hγ
    hO_cont (continuousOn_coordZero_of_isNudged hXT) hdecay
  refine hbound.trans_eq ?_; ring

/-- The `(ȳ, z̄)` decoupling threshold `2 σ* √(B / min(1, β*)) ≤ σ* + μ` holds automatically when
`0 < σ*`, `0 ≤ ρ*`, `1 ≤ β*`, `0 ≤ K`, and `lorenzMuThreshold K θ* < μ`. -/
theorem decoupling_cond_of_nonneg_rho_one_le_beta {K μ : ℝ} {θStar : ℝ³}
    (hσ : 0 < θStar 0) (hρ : 0 ≤ θStar 1) (hβ : 1 ≤ θStar 2) (hK : 0 ≤ K)
    (hμ : lorenzMuThreshold K θStar < μ) :
    0 ≤ μ ∧
      2 * θStar 0 * Real.sqrt (((|θStar 1| + K) ^ 2 + K ^ 2 / θStar 2) / min 1 (θStar 2)) ≤
        θStar 0 + μ := by
  have hβ_pos : 0 < θStar 2 := by linarith
  have hmin : min 1 (θStar 2) = 1 := min_eq_left hβ
  have habs01 : |θStar 0 + θStar 1| = θStar 0 + θStar 1 := abs_of_nonneg (by linarith)
  have habs1 : |θStar 1| = θStar 1 := abs_of_nonneg hρ
  rw [lorenzMuThreshold_def, habs01] at hμ
  have hsq : θStar 0 ^ 2 + (θStar 1 + K) ^ 2 ≤ (θStar 0 + θStar 1 + K) ^ 2 := by
    have : 0 ≤ 2 * θStar 0 * (θStar 1 + K) := by positivity
    linarith [show (θStar 0 + θStar 1 + K) ^ 2 =
      θStar 0 ^ 2 + 2 * θStar 0 * (θStar 1 + K) + (θStar 1 + K) ^ 2 by ring]
  set B := (|θStar 1| + K) ^ 2 + K ^ 2 / θStar 2
  have hB : 0 ≤ B := by positivity
  have hθμ : θStar 0 ^ 2 + B < θStar 0 + μ := by dsimp only [B]; rw [habs1]; linarith
  have hμ₀ : 0 ≤ μ := by
    have : θStar 0 ≤ (θStar 0 + θStar 1 + K) ^ 2 + K ^ 2 / θStar 2 + 1 / 4 := by
      nlinarith [sq_nonneg (θStar 0 + θStar 1 + K - 1 / 2), div_nonneg (sq_nonneg K) hβ_pos.le]
    linarith
  refine ⟨hμ₀, ?_⟩
  rw [hmin, div_one]
  have ham : 2 * θStar 0 * Real.sqrt B ≤ θStar 0 ^ 2 + B := by
    have hnn : 0 ≤ (θStar 0 - Real.sqrt B) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hB]
  exact ham.trans hθμ.le

private lemma noisy_limsup_x_sub_delta_le {K μ t₀ B_x δ : ℝ} {θStar : ℝ³}
    {X XTildeO : ℝ → ℝ³} {ε : ℝ → ℝ} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ₀ : 0 ≤ μ)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X) (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K)
    (hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici t₀))
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici t₀) XTildeO)
    (hBx_bd : ∀ t ∈ Ici t₀, |X t 0 - XTildeO t 0| ≤ B_x)
    (hdec : 2 * θStar 0 * Real.sqrt (((|θStar 1| + K) ^ 2 + K ^ 2 / θStar 2) / min 1 (θStar 2)) ≤
      θStar 0 + μ) (hδ : 0 < δ) :
    let L := Filter.limsup (fun t ↦ |X t 0 - XTildeO t 0|) atTop
    let rate := θStar 0 + μ
    (rate / 2) * L ≤ rate * K * sSup ((fun t ↦ |ε t|) '' Ici t₀) +
      (rate / 2 + θStar 0) * δ := by
  intro L rate
  have hrate : 0 < rate := by dsimp [rate]; linarith
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd t₀ le_rfl)
  set M_ε := sSup ((fun t ↦ |ε t|) '' Ici t₀)
  have hMε_nn : 0 ≤ M_ε := (abs_nonneg _).trans (le_csSup hε_bdd ⟨t₀, le_rfl, rfl⟩)
  have hx_mem : ∀ᶠ t in atTop, |X t 0 - XTildeO t 0| ∈ Icc 0 B_x :=
    eventually_atTop.mpr ⟨t₀, fun t ht ↦ ⟨abs_nonneg _, hBx_bd t ht⟩⟩
  have hL_nn : 0 ≤ L := Filter.le_limsup_of_frequently_le
    (Eventually.frequently (hx_mem.mono fun _ h ↦ h.1))
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hx_mem)
  have hBx_nn : 0 ≤ B_x := (abs_nonneg _).trans (hBx_bd t₀ le_rfl)
  set lam : ℝ := min 1 (θStar 2)
  have hlam : 0 < lam := lt_min zero_lt_one hβ
  set B : ℝ := (|θStar 1| + K) ^ 2 + K ^ 2 / θStar 2
  have hB : 0 ≤ B := by positivity
  let O : ℝ → ℝ := fun t ↦ X t 0 * (1 + ε t)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
    (show L < L + δ by linarith) (Filter.isBoundedUnder_le_of_eventually_mem_Icc hx_mem))
  let T₁' := max T₁ t₀
  have hX_cont_sub (r : ℝ) (hr₀ : t₀ ≤ r) (i : Fin 3) :
      ContinuousOn (fun s ↦ X s i) (Ici r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn fun s hs ↦
      ((hX s (hr₀.trans hs)).mono (Ici_subset_Ici.mpr hr₀)).continuousWithinAt
  have hXT_cont_sub (r : ℝ) (hr₀ : t₀ ≤ r) (i : Fin 3) :
      ContinuousOn (fun s ↦ XTildeO s i) (Ici r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn fun s hs ↦
      ((hXT s (hr₀.trans hs)).mono (Ici_subset_Ici.mpr hr₀)).continuousWithinAt
  let E : ℝ → ℝ := fun s ↦ (X s 1 - XTildeO s 1) ^ 2 + (X s 2 - XTildeO s 2) ^ 2
  let E' : ℝ → ℝ := fun s ↦ 2 * ((X s 1 - XTildeO s 1) *
      (lorenzField θStar (X s) 1 - nudgedLorenzField θStar μ O s (XTildeO s) 1) +
    (X s 2 - XTildeO s 2) *
      (lorenzField θStar (X s) 2 - nudgedLorenzField θStar μ O s (XTildeO s) 2))
  have hEc : ContinuousOn E (Ici T₁') :=
    (((hX_cont_sub T₁' (le_max_right _ _) 1).sub
      (hXT_cont_sub T₁' (le_max_right _ _) 1)).pow 2).add
    (((hX_cont_sub T₁' (le_max_right _ _) 2).sub
      (hXT_cont_sub T₁' (le_max_right _ _) 2)).pow 2)
  have hEd : ∀ s ∈ Ici T₁', HasDerivWithinAt E (E' s) (Ici s) s := fun s hs ↦ by
    have hs0 : t₀ ≤ s := (le_max_right _ _).trans hs
    obtain ⟨_, hdX1, hdX2⟩ := hasDerivWithinAt_iff_coords.mp
      ((hX s hs0).mono (Ici_subset_Ici.mpr hs0))
    obtain ⟨_, hdXT1, hdXT2⟩ := hasDerivWithinAt_iff_coords.mp
      ((hXT s hs0).mono (Ici_subset_Ici.mpr hs0))
    exact (((hdX1.sub hdXT1).pow 2).add ((hdX2.sub hdXT2).pow 2)).congr_deriv
      (by dsimp only [E']; simp only [Pi.sub_apply]; ring)
  have hEle : ∀ s ∈ Ici T₁', E' s ≤ -lam * E s + B * (L + δ) ^ 2 := fun s hs ↦ by
    have hs0 : t₀ ≤ s := (le_max_right _ _).trans hs
    have hs1 : T₁ ≤ s := (le_max_left _ _).trans hs
    set u := X s; set v := XTildeO s
    have hE'_eq : E' s = 2 * (-((u 1 - v 1) ^ 2) - θStar 2 * (u 2 - v 2) ^ 2 +
        (θStar 1 - u 2) * (u 0 - v 0) * (u 1 - v 1) + u 1 * (u 0 - v 0) * (u 2 - v 2)) := by
      have hcancel := lorenz_nonlinear_cancel (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
      dsimp only [E']; simp only [lorenzField_apply_one, lorenzField_apply_two,
        nudgedLorenzField_apply_one, nudgedLorenzField_apply_two, u, v]; linarith
    have hu2 : |θStar 1 - u 2| ≤ |θStar 1| + K :=
      (abs_sub _ _).trans (add_le_add le_rfl ((coord_abs_le_norm u 2).trans (hX_bd s hs0)))
    have hu1 : |u 1| ≤ K := (coord_abs_le_norm u 1).trans (hX_bd s hs0)
    have h1 : 2 * ((θStar 1 - u 2) * (u 0 - v 0) * (u 1 - v 1)) ≤
        (|θStar 1| + K) ^ 2 * (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
      have hsq : 0 ≤ ((|θStar 1| + K) * |u 0 - v 0| - |u 1 - v 1|) ^ 2 := sq_nonneg _
      have hmul : (θStar 1 - u 2) * (u 0 - v 0) * (u 1 - v 1) ≤
          (|θStar 1| + K) * |u 0 - v 0| * |u 1 - v 1| :=
        (le_abs_self _).trans <| by rw [abs_mul, abs_mul]; gcongr
      rw [← sq_abs (u 0 - v 0), ← sq_abs (u 1 - v 1)]; nlinarith
    have h2 : 2 * (u 1 * (u 0 - v 0) * (u 2 - v 2)) ≤
        (K ^ 2 / θStar 2) * (u 0 - v 0) ^ 2 + θStar 2 * (u 2 - v 2) ^ 2 := by
      have hsq : 0 ≤ (K * |u 0 - v 0| - θStar 2 * |u 2 - v 2|) ^ 2 / θStar 2 :=
        div_nonneg (sq_nonneg _) hβ.le
      have hmul : u 1 * (u 0 - v 0) * (u 2 - v 2) ≤ K * |u 0 - v 0| * |u 2 - v 2| :=
        (le_abs_self _).trans <| by rw [abs_mul, abs_mul]; gcongr
      have hid : (K * |u 0 - v 0| - θStar 2 * |u 2 - v 2|) ^ 2 / θStar 2 =
          (K ^ 2 / θStar 2) * |u 0 - v 0| ^ 2 + θStar 2 * |u 2 - v 2| ^ 2 -
            2 * (K * |u 0 - v 0| * |u 2 - v 2|) := by field_simp [hβ.ne']; ring
      rw [← sq_abs (u 0 - v 0), ← sq_abs (u 2 - v 2)]; linarith
    have hx0_sq : (u 0 - v 0) ^ 2 ≤ (L + δ) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 0 - v 0)]) (hT₁ s hs1).le
    have hl1 : lam * (u 1 - v 1) ^ 2 ≤ 1 * (u 1 - v 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hl2 : lam * (u 2 - v 2) ^ 2 ≤ θStar 2 * (u 2 - v 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hB_nn : B * (u 0 - v 0) ^ 2 ≤ B * (L + δ) ^ 2 := mul_le_mul_of_nonneg_left hx0_sq hB
    have hidB : 2 * B * (u 0 - v 0) ^ 2 = 2 * ((|θStar 1| + K) ^ 2 * (u 0 - v 0) ^ 2 +
        (K ^ 2 / θStar 2) * (u 0 - v 0) ^ 2) := by dsimp [B]; ring
    dsimp only [E]; rw [hE'_eq]; dsimp only [B] at hB_nn ⊢; linarith
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp ((tendsto_order.mp
    (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hlam
      (E T₁' * Real.exp (lam * T₁')))).2 (δ ^ 2) (sq_pos_of_pos hδ))
  let T₂ := max T₁' S₂
  let M_y : ℝ := Real.sqrt (B / lam) * (L + δ) + δ
  have hy_bd : ∀ s ≥ T₂, |X s 1 - XTildeO s 1| ≤ M_y := fun s hs ↦ by
    have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le hlam hEc hEd hEle
      ((le_max_left _ _).trans hs)
    have hexp : E T₁' * Real.exp (-lam * (s - T₁')) =
        (E T₁' * Real.exp (lam * T₁')) * Real.exp (-lam * s) := by
      rw [show -lam * (s - T₁') = lam * T₁' + -lam * s by ring, Real.exp_add]; ring
    have hlt := hS₂ s ((le_max_right _ _).trans hs)
    have hterm2 : (B * (L + δ) ^ 2 / lam) * (1 - Real.exp (-lam * (s - T₁'))) ≤
        (B / lam) * (L + δ) ^ 2 := by
      rw [show B * (L + δ) ^ 2 / lam = (B / lam) * (L + δ) ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith [Real.exp_pos (-lam * (s - T₁'))])
    have hEs : E s ≤ (B / lam) * (L + δ) ^ 2 + δ ^ 2 := by linarith
    have hy2 : (X s 1 - XTildeO s 1) ^ 2 ≤ M_y ^ 2 := by
      have h1 : (X s 1 - XTildeO s 1) ^ 2 ≤ E s := by
        dsimp only [E]; linarith [sq_nonneg (X s 2 - XTildeO s 2)]
      have h2 : (B / lam) * (L + δ) ^ 2 + δ ^ 2 ≤ M_y ^ 2 := by
        have hprod_nn : 0 ≤ Real.sqrt (B / lam) * (L + δ) :=
          mul_nonneg (Real.sqrt_nonneg _) (by linarith)
        calc (B / lam) * (L + δ) ^ 2 + δ ^ 2
            = (Real.sqrt (B / lam) * (L + δ)) ^ 2 + δ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (div_nonneg hB hlam.le)]
          _ ≤ M_y ^ 2 := by
              dsimp only [M_y]; nlinarith only [hprod_nn, hδ.le]
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hy2).trans_eq (Real.sqrt_sq (by positivity))
  let M_g : ℝ := θStar 0 * M_y + μ * K * M_ε
  have hMg_nn : 0 ≤ M_g := by positivity
  let W : ℝ → ℝ := fun s ↦ (X s 0 - XTildeO s 0) ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * (X s 0 - XTildeO s 0) *
    (lorenzField θStar (X s) 0 - nudgedLorenzField θStar μ O s (XTildeO s) 0)
  have hT₂0 : t₀ ≤ T₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hWc : ContinuousOn W (Ici T₂) :=
    ((hX_cont_sub T₂ hT₂0 0).sub (hXT_cont_sub T₂ hT₂0 0)).pow 2
  have hWd : ∀ s ∈ Ici T₂, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    have hs0 : t₀ ≤ s := hT₂0.trans hs
    obtain ⟨hdX0, _, _⟩ := hasDerivWithinAt_iff_coords.mp
      ((hX s hs0).mono (Ici_subset_Ici.mpr hs0))
    obtain ⟨hdXT0, _, _⟩ := hasDerivWithinAt_iff_coords.mp
      ((hXT s hs0).mono (Ici_subset_Ici.mpr hs0))
    exact ((hdX0.sub hdXT0).pow 2).congr_deriv
      (by dsimp only [W']; simp only [Pi.sub_apply]; ring)
  have hWle : ∀ s ∈ Ici T₂, W' s ≤ -rate * W s + M_g ^ 2 / rate := fun s hs ↦ by
    have hs0 : t₀ ≤ s := hT₂0.trans hs
    set dx := X s 0 - XTildeO s 0
    set g := θStar 0 * (X s 1 - XTildeO s 1) - μ * (X s 0 * ε s)
    have hW'_eq : W' s = -2 * rate * dx ^ 2 + 2 * dx * g := by
      dsimp only [W', rate, dx, g, O]
      simp only [lorenzField_apply_zero, nudgedLorenzField_apply_zero]; ring
    have hg_bd : |g| ≤ M_g := by
      have h1 : |θStar 0 * (X s 1 - XTildeO s 1)| ≤ θStar 0 * M_y := by
        rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul_of_nonneg_left (hy_bd s hs) hσ.le
      have h2 : |μ * (X s 0 * ε s)| ≤ μ * K * M_ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg hμ₀]
        have he : |ε s| ≤ M_ε := le_csSup hε_bdd ⟨s, hs0, rfl⟩
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul ((coord_abs_le_norm (X s) 0).trans (hX_bd s hs0)) he (abs_nonneg _) hK)
          hμ₀).trans_eq (by ring)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hyoung : 2 * dx * g ≤ rate * dx ^ 2 + M_g ^ 2 / rate := by
      have hsq : 0 ≤ (rate * |dx| - M_g) ^ 2 / rate := div_nonneg (sq_nonneg _) hrate.le
      have hmul : dx * g ≤ |dx| * M_g :=
        (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg_bd (abs_nonneg _)
      have hid : (rate * |dx| - M_g) ^ 2 / rate =
          rate * |dx| ^ 2 + M_g ^ 2 / rate - 2 * |dx| * M_g := by
        field_simp [hrate.ne']; ring
      rw [← sq_abs dx]; linarith
    dsimp only [W]; rw [hW'_eq]; linarith
  let R_w := (M_g / rate) ^ 2
  have hW_mem : ∀ᶠ t in atTop, W t ∈ Icc 0 (B_x ^ 2) :=
    eventually_atTop.mpr ⟨t₀, fun t ht ↦ ⟨sq_nonneg _, by
      have h1 : |X t 0 - XTildeO t 0| ≤ B_x := hBx_bd t ht
      calc (X t 0 - XTildeO t 0) ^ 2 = |X t 0 - XTildeO t 0| ^ 2 := (sq_abs _).symm
        _ ≤ B_x ^ 2 := sq_le_sq' (by linarith only [abs_nonneg (X t 0 - XTildeO t 0), hBx_nn]) h1⟩⟩
  let U_w : ℝ → ℝ := fun t ↦ (W T₂ * Real.exp (rate * T₂)) * Real.exp (-rate * t) + R_w
  have hUw_lim : Tendsto U_w atTop (𝓝 R_w) := by
    simpa [U_w] using (Dynamics.Semigroup.tendsto_const_mul_exp_neg_mul_atTop_nhds_zero
      hrate (W T₂ * Real.exp (rate * T₂))).add tendsto_const_nhds
  have hW_le_Uw : ∀ᶠ t in atTop, W t ≤ U_w t := eventually_atTop.mpr ⟨T₂, fun t ht ↦ by
    have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le hrate hWc hWd hWle ht
    have hexp : W T₂ * Real.exp (-rate * (t - T₂)) =
        (W T₂ * Real.exp (rate * T₂)) * Real.exp (-rate * t) := by
      rw [show -rate * (t - T₂) = rate * T₂ + -rate * t by ring, Real.exp_add]; ring
    have hdiv : M_g ^ 2 / rate / rate = R_w := by dsimp [R_w]; ring
    have hprod : M_g ^ 2 / rate / rate * (1 - Real.exp (-rate * (t - T₂))) ≤ R_w := by
      rw [hdiv]
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [Real.exp_pos (-rate * (t - T₂))])
    dsimp only [U_w]; linarith⟩
  have hUw_mem : ∀ᶠ t in atTop, U_w t ∈ Icc R_w (W T₂ + R_w) :=
    eventually_atTop.mpr ⟨T₂, fun t ht ↦ ⟨le_add_of_nonneg_left (by positivity), by
      dsimp only [U_w]
      have hprod : (W T₂ * Real.exp (rate * T₂)) * Real.exp (-rate * t) =
          W T₂ * Real.exp (-rate * (t - T₂)) := by
        rw [show -rate * (t - T₂) = rate * T₂ + -rate * t by ring, Real.exp_add]; ring
      have hexp : Real.exp (-rate * (t - T₂)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [sq_nonneg (X T₂ 0 - XTildeO T₂ 0)]⟩⟩
  have hL_sq_eq : Filter.limsup W atTop = L ^ 2 := by
    let sq_mon : ℝ → ℝ := fun x ↦ (max x 0) ^ 2
    have hmon : Monotone sq_mon := fun a b hab ↦
      sq_le_sq' (by linarith [le_max_right a 0, le_max_right b 0]) (max_le_max_right 0 hab)
    have hcont : ContinuousAt sq_mon L :=
      ((continuous_id.max continuous_const).pow 2).continuousAt
    have hcomp : sq_mon ∘ (fun t ↦ |X t 0 - XTildeO t 0|) = W := by
      ext t; dsimp [W, sq_mon]; rw [max_eq_left (abs_nonneg _), sq_abs]
    have h1 := hmon.map_limsup_of_continuousAt (F := atTop) (fun t ↦ |X t 0 - XTildeO t 0|) hcont
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hx_mem)
      (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hx_mem)
    rw [hcomp] at h1; dsimp [sq_mon] at h1; rw [max_eq_left hL_nn] at h1; exact h1.symm
  have hL2_le : L ^ 2 ≤ (M_g / rate) ^ 2 := by
    rw [← hL_sq_eq]
    exact (Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hW_mem hUw_mem
      hW_le_Uw).trans_eq hUw_lim.limsup_eq
  have hL_Mg : L ≤ M_g / rate := le_of_sq_le_sq hL2_le (by positivity)
  have hrate_L : rate * L ≤ M_g := by
    have h := (le_div_iff₀ hrate).mp hL_Mg
    linarith only [h]
  have hhalf : θStar 0 * Real.sqrt (B / lam) ≤ rate / 2 := by
    dsimp only [B, lam, rate] at hdec ⊢; linarith only [hdec]
  have hrate_prod : θStar 0 * Real.sqrt (B / lam) * (L + δ) ≤ (rate / 2) * (L + δ) :=
    mul_le_mul_of_nonneg_right hhalf (by linarith only [hL_nn, hδ])
  have hμ_rate : μ * K * M_ε ≤ rate * K * M_ε := by
    calc μ * K * M_ε = μ * (K * M_ε) := by ring
      _ ≤ rate * (K * M_ε) := mul_le_mul_of_nonneg_right
          (by dsimp only [rate]; linarith only [hσ]) (mul_nonneg hK hMε_nn)
      _ = rate * K * M_ε := by ring
  have hMg_eq : M_g = θStar 0 * Real.sqrt (B / lam) * (L + δ) + θStar 0 * δ + μ * K * M_ε := by
    dsimp only [M_g, M_y]; ring
  have h1 : rate * L ≤ θStar 0 * Real.sqrt (B / lam) * (L + δ) + θStar 0 * δ + μ * K * M_ε :=
    hrate_L.trans_eq hMg_eq
  have h2 : θStar 0 * Real.sqrt (B / lam) * (L + δ) ≤ (rate / 2) * L + (rate / 2) * δ :=
    hrate_prod.trans_eq (by ring)
  linarith only [h1, h2, hμ_rate]

/-- Sharp `lorenzMismatchConst` (`C_K = K² max{4, 1, 1 / β*}`) bound for Theorem 7(ii) when the
`(ȳ, z̄)` decoupling threshold `2 σ* √(B / min(1, β*)) ≤ σ* + μ` holds. -/
theorem lorenzPostTransientCost_noisy_le_lorenzMismatchConst {K μ t₀ T : ℝ} {θStar : ℝ³}
    {X XTildeO : ℝ → ℝ³} {ε : ℝ → ℝ} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) (hμ₀ : 0 ≤ μ)
    (hμ : lorenzMuThreshold K θStar < μ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X) (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K)
    (hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici t₀))
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici t₀) XTildeO)
    (hdec : 2 * θStar 0 * Real.sqrt (((|θStar 1| + K) ^ 2 + K ^ 2 / θStar 2) / min 1 (θStar 2)) ≤
      θStar 0 + μ) :
    lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤
      lorenzMismatchConst K (θStar 2) * (sSup ((fun t ↦ |ε t|) '' Ici t₀)) ^ 2 := by
  set γ := lorenzSyncRate K θStar μ
  have hγ : 0 < γ := lorenzSyncRate_pos hβ hμ
  set M_ε := sSup ((fun t ↦ |ε t|) '' Ici t₀)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd t₀ le_rfl)
  have hMε_nn : 0 ≤ M_ε := (abs_nonneg _).trans (le_csSup hε_bdd ⟨t₀, le_rfl, rfl⟩)
  let B_x : ℝ := ‖X t₀ - XTildeO t₀‖ + (|μ| / Real.sqrt γ) * K * M_ε
  have hBx_bd : ∀ t ∈ Ici t₀, |X t 0 - XTildeO t 0| ≤ B_x := fun t ht ↦ by
    have h1 := norm_sub_noisy_nudged_le hβ hμ hX hX_bd hε_bdd hXT ht
    have hexp_eq : (Real.exp (γ * t₀) * ‖X t₀ - XTildeO t₀‖) * Real.exp (-γ * t) =
        Real.exp (-γ * (t - t₀)) * ‖X t₀ - XTildeO t₀‖ := by
      rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    have hexp : Real.exp (-γ * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht])
    rw [hexp_eq] at h1
    exact (coord_abs_le_norm (X t - XTildeO t) 0).trans
      (h1.trans (by nlinarith [norm_nonneg (X t₀ - XTildeO t₀)]))
  have hx_mem : ∀ᶠ t in atTop, |X t 0 - XTildeO t 0| ∈ Icc 0 B_x :=
    eventually_atTop.mpr ⟨t₀, fun t ht ↦ ⟨abs_nonneg _, hBx_bd t ht⟩⟩
  set L : ℝ := Filter.limsup (fun t ↦ |X t 0 - XTildeO t 0|) atTop
  have hL_nn : 0 ≤ L := Filter.le_limsup_of_frequently_le
    (Eventually.frequently (hx_mem.mono fun _ h ↦ h.1))
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hx_mem)
  set rate : ℝ := θStar 0 + μ
  have hrate : 0 < rate := by dsimp [rate]; linarith
  have hrateL : (rate / 2) * L ≤ rate * K * M_ε := by
    refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
    let c := rate / 2 + θStar 0
    have hc : 0 < c := by dsimp [c]; linarith
    have hstep := noisy_limsup_x_sub_delta_le hσ hβ hμ₀ hX hX_bd hε_bdd hXT hBx_bd hdec
      (div_pos hε₁ hc)
    have hmul : c * (ε₁ / c) = ε₁ := mul_div_cancel₀ _ hc.ne'
    dsimp only [c] at hmul
    exact hstep.trans_eq (by rw [hmul])
  have hL_le : L ≤ 2 * K * M_ε := by
    have h := mul_le_mul_of_nonneg_left hrateL (by positivity : 0 ≤ 2 / rate)
    have h1 : (2 / rate) * ((rate / 2) * L) = L := by field_simp [hrate.ne']
    have h2 : (2 / rate) * (rate * K * M_ε) = 2 * K * M_ε := by field_simp [hrate.ne']
    linarith
  have hcost_le_sq : ∀ η : ℝ, 0 < η →
      lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤ (L + η) ^ 2 :=
    fun η hη ↦ by
      obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
        (show L < L + η by linarith) (Filter.isBoundedUnder_le_of_eventually_mem_Icc hx_mem))
      let τ₀ := max T₃ t₀
      have hdel : ∀ τ ≥ τ₀,
          lorenzDelayedCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) τ T ≤ (L + η) ^ 2 :=
        fun τ hτ ↦ by
          have hτ₀ : t₀ ≤ τ := (le_max_right _ _).trans hτ
          have hi : IntervalIntegrable (fun t ↦ (XTildeO t 0 - X t 0) ^ 2) volume τ (τ + T) :=
            ((((continuousOn_coordZero_of_isNudged hXT).sub
              (continuousOn_coordZero_of_isLorenz hX)).mono
                fun _ (h : _ ∈ Icc τ (τ + T)) ↦ hτ₀.trans h.1).pow
              2).intervalIntegrable_of_Icc (by linarith)
          have hpt : ∀ t ∈ Icc τ (τ + T), (XTildeO t 0 - X t 0) ^ 2 ≤ (L + η) ^ 2 :=
            fun t ht ↦ by
              have ht1 : |X t 0 - XTildeO t 0| ≤ L + η :=
                (hT₃ t ((le_max_left _ _).trans (hτ.trans ht.1))).le
              rw [sub_sq_comm, ← sq_abs (X t 0 - XTildeO t 0)]
              exact sq_le_sq' (by linarith [abs_nonneg (X t 0 - XTildeO t 0)]) ht1
          have hi2 := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + T) hi
            (continuousOn_const.intervalIntegrable (μ := volume)) hpt
          rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hi2
          rw [lorenzDelayedCost_def]
          calc (1 / T) * ∫ t in τ..(τ + T), (XTildeO t 0 - X t 0) ^ 2
              ≤ (1 / T) * (T * (L + η) ^ 2) :=
                mul_le_mul_of_nonneg_left hi2 (one_div_nonneg.mpr hT.le)
            _ = (L + η) ^ 2 := by field_simp [hT.ne']
      have hf_mem : ∀ᶠ τ in atTop,
          lorenzDelayedCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) τ T ∈ Icc 0 ((L + η) ^ 2) :=
        eventually_atTop.mpr ⟨τ₀, fun τ hτ ↦ ⟨lorenzDelayedCost_nonneg _ _ τ hT.le, hdel τ hτ⟩⟩
      have hg_mem : ∀ᶠ _ : ℝ in atTop, (L + η) ^ 2 ∈ Icc 0 ((L + η) ^ 2) :=
        Eventually.of_forall fun _ ↦ ⟨sq_nonneg _, le_rfl⟩
      rw [lorenzPostTransientCost_def]
      exact (Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc hf_mem hg_mem
        (eventually_atTop.mpr ⟨τ₀, hdel⟩)).trans_eq tendsto_const_nhds.limsup_eq
  have hcost_le_L2 :
      lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤ L ^ 2 := by
    refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
    let η := min 1 (ε₁ / (2 * L + 1))
    have hη : 0 < η := lt_min zero_lt_one (div_pos hε₁ (by linarith))
    have h1 := hcost_le_sq η hη
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η * (2 * L + 1) ≤ ε₁ :=
      (le_div_iff₀ (by linarith : 0 < 2 * L + 1)).mp (min_le_right _ _)
    have hsq : (L + η) ^ 2 ≤ L ^ 2 + ε₁ := by
      have : (L + η) ^ 2 = L ^ 2 + η * (2 * L + η) := by ring
      nlinarith
    exact h1.trans hsq
  have hL2_le : L ^ 2 ≤ (2 * K * M_ε) ^ 2 := sq_le_sq' (by linarith) hL_le
  have h4_le : (4 : ℝ) ≤ max 4 (max 1 (1 / θStar 2)) := le_max_left _ _
  calc lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T
      ≤ L ^ 2 := hcost_le_L2
    _ ≤ (2 * K * M_ε) ^ 2 := hL2_le
    _ = K ^ 2 * 4 * M_ε ^ 2 := by ring
    _ ≤ K ^ 2 * max 4 (max 1 (1 / θStar 2)) * M_ε ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4_le (sq_nonneg K)) (sq_nonneg M_ε)
    _ = lorenzMismatchConst K (θStar 2) * M_ε ^ 2 := by rw [lorenzMismatchConst_def]

/-- Automatic `lorenzMismatchConst` (`C_K`) noise bound for Theorem 7(ii) when `0 < σ*`, `0 ≤ ρ*`,
and `1 ≤ β*` (covering both `lorenzChaoticParam` and `lorenzNonChaoticParam`). -/
theorem lorenzPostTransientCost_noisy_le_lorenzMismatchConst_of_nonneg_rho_one_le_beta
    {K μ t₀ T : ℝ} {θStar : ℝ³} {X XTildeO : ℝ → ℝ³} {ε : ℝ → ℝ}
    (hσ : 0 < θStar 0) (hρ : 0 ≤ θStar 1) (hβ : 1 ≤ θStar 2)
    (hμ : lorenzMuThreshold K θStar < μ) (hT : 0 < T)
    (hX : IsLorenzTrajectory θStar (Ici t₀) X) (hX_bd : ∀ t ∈ Ici t₀, ‖X t‖ ≤ K)
    (hε_bdd : BddAbove ((fun t ↦ |ε t|) '' Ici t₀))
    (hXT : IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici t₀) XTildeO) :
    lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤
      lorenzMismatchConst K (θStar 2) * (sSup ((fun t ↦ |ε t|) '' Ici t₀)) ^ 2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hX_bd t₀ le_rfl)
  obtain ⟨hμ₀, hdec⟩ := decoupling_cond_of_nonneg_rho_one_le_beta hσ hρ hβ hK hμ
  exact lorenzPostTransientCost_noisy_le_lorenzMismatchConst hσ (by linarith) hμ₀ hμ hT hX hX_bd
    hε_bdd hXT hdec

/-- General large-`μ` Theorem 7(ii) estimate: for any `θ*` with `0 < σ*` and `0 < β*` and any
uniform bound `K`, there exists `μ₀ ≥ 0` such that for all `μ > μ₀`, multiplicative
observational noise satisfies `C_{\mathrm{lim}}(θ*) ≤ C_K ‖ε‖_∞²`. -/
theorem exists_mu_lorenzPostTransientCost_noisy_le_lorenzMismatchConst (K : ℝ)
    {θStar : ℝ³} (hσ : 0 < θStar 0) (hβ : 0 < θStar 2) :
    ∃ μ₀ ≥ (0 : ℝ), ∀ (μ t₀ T : ℝ) (X XTildeO : ℝ → ℝ³) (ε : ℝ → ℝ),
      μ₀ < μ → 0 < T → IsLorenzTrajectory θStar (Ici t₀) X →
      (∀ t ∈ Ici t₀, ‖X t‖ ≤ K) → BddAbove ((fun t ↦ |ε t|) '' Ici t₀) →
      IsNudgedLorenzTrajectory θStar μ (fun t ↦ X t 0 * (1 + ε t)) (Ici t₀) XTildeO →
      lorenzPostTransientCost (fun t ↦ X t 0) (fun t ↦ XTildeO t 0) T ≤
        lorenzMismatchConst K (θStar 2) * (sSup ((fun t ↦ |ε t|) '' Ici t₀)) ^ 2 := by
  let B := (|θStar 1| + K) ^ 2 + K ^ 2 / θStar 2
  let μ₀ := max 0 (max (lorenzMuThreshold K θStar)
    (2 * θStar 0 * Real.sqrt (B / min 1 (θStar 2)) - θStar 0))
  refine ⟨μ₀, le_max_left _ _, fun μ t₀ T X XTildeO ε hμ hT hX hX_bd hε_bdd hXT ↦ ?_⟩
  have hμ₀ : 0 ≤ μ := (le_max_left _ _).trans hμ.le
  have hμ_th : lorenzMuThreshold K θStar < μ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hμ
  have hdec : 2 * θStar 0 * Real.sqrt (B / min 1 (θStar 2)) ≤ θStar 0 + μ := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hμ.le
    linarith
  exact lorenzPostTransientCost_noisy_le_lorenzMismatchConst hσ hβ hμ₀ hμ_th hT hX hX_bd hε_bdd
    hXT hdec

end Papers.arxiv_2606_29291
