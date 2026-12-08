module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Papers.arxiv_2606_01358.LocalWellPosedness
public import Papers.arxiv_2606_01358.PointwiseDecayBounds
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.HydrodynamicIdentities
import Papers.arxiv_2606_01358.NonlinearBootstrap
import Papers.arxiv_2606_01358.NonlinearDuhamel

/-!
# Global Nonlinear Stability Around Rayleigh–Jeans Equilibria

Formalizes **Theorem 11** (`\label{thmnonlinstab}`, lines 3212–3230) and **Overview Theorem 8**
(lines 2521–2530) of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic
theory of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms:

* `fput_nonlinear_stability`: global existence and polynomial decay
  $\|\omega^{1/6} g(t)\|_{L^\infty} \le C \varepsilon \langle t \rangle^{-2/5 + 1/1000}$ and
  $\|\omega^{1/2} g(t)\|_{L^\infty} \le C \varepsilon \langle t \rangle^{-3/5 + 1/1000}$
  around non-singular Rayleigh–Jeans equilibria $\mathfrak{f}_{\beta,\gamma}$ for
  $\beta \ge 0$, $\gamma > 0$.
* `overview_thm8_nonlinear_stability`: $\langle t \rangle^{-1/2}$ decay statement of Overview
  Theorem 8.
* `exists_nontrivial_nonlinearStability_data`: concrete non-equilibrium odd perturbation witness
  $\eta \omega^{1/2} \sin(\xi)$ satisfying all hypotheses of Theorem 11.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosNonlinStab : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma hpos_ns {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∀ ξ : T, 0 < β * fputDispersion ξ + γ :=
  fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ (fputDispersion_nonneg ξ)) hγ

private lemma continuous_timeBracket_ns : Continuous timeBracket := by
  rw [timeBracket_def]; fun_prop

private lemma memWeightedLinfty_one_ns : MemWeightedLinfty 0 (1 : T → ℝ) :=
  show MemWeightedLinfty 0 (fun _ : T ↦ (1 : ℝ)) from by
    simpa only [Real.rpow_zero] using (memWeightedLinfty_fputDispersion_rpow 0).1

private lemma memWeightedLinfty_rayleighJeans_mul_bound_ns {α β γ C : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hC : 0 ≤ C)
    (hhi : ∀ ξ, rayleighJeans fputDispersion β γ ξ ≤ C) {g : T → ℝ} (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ∧
      weightedLinftyNorm α (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ≤
        C * weightedLinftyNorm α g := by
  refine weightedLinftyNorm_le_of_ae_bound
    ((rayleighJeans_fput_continuous hpos).measurable.aestronglyMeasurable.mul
      ((memWeightedLinfty_iff _ _).mp hg).1)
    (mul_nonneg hC (weightedLinftyNorm_nonneg α g)) ?_
  filter_upwards [ae_abs_le_weightedLinftyNorm_mul_rpow hg] with ξ hξ
  rw [abs_mul, abs_of_pos (rayleighJeans_fput_pos hpos ξ)]
  exact (mul_le_mul (hhi ξ) hξ (abs_nonneg _) hC).trans_eq (by ring)

private lemma isHomogeneousFputSolutionOn_congr_on {α : ℝ} {Ω : T → ℝ} {f₁ f₂ : ℝ → T → ℝ}
    {T₀ : ℝ} (hT : 0 ≤ T₀) (hs : IsHomogeneousFputSolutionOn α Ω f₁ T₀)
    (heq : ∀ t ∈ Icc 0 T₀, f₂ t = f₁ t) : IsHomogeneousFputSolutionOn α Ω f₂ T₀ := by
  rw [isHomogeneousFputSolutionOn_iff] at hs ⊢
  rcases hs with ⟨hm, hc, h0, hmild, hd⟩
  refine ⟨fun t ht ↦ heq t ht ▸ hm t ht, hc.congr fun t ht ↦ by rw [heq t ht],
    (heq 0 ⟨le_rfl, hT⟩) ▸ h0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [heq t ht, hmild t ht]; congr 1
    exact intervalIntegral.integral_congr fun s hs_u ↦ by
      rw [heq s (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs_u)]
  · rw [heq t ht]
    exact (hd t ht).congr (fun s hs_u ↦ by rw [heq s hs_u]) (by rw [heq t ht])

private lemma isHomogeneousFputSolutionOn_congr_initial {α : ℝ} {Ω₁ Ω₂ : T → ℝ}
    {f : ℝ → T → ℝ} {T₀ : ℝ} (hΩ : Ω₁ =ᵐ[μB] Ω₂) (hs : IsHomogeneousFputSolutionOn α Ω₁ f T₀) :
    IsHomogeneousFputSolutionOn α Ω₂ f T₀ := by
  rw [isHomogeneousFputSolutionOn_iff] at hs ⊢
  rcases hs with ⟨hm, hc, h0, hmild, hd⟩
  have ht0 : 0 ≤ T₀ → weightedLpLift α Ω₁ = weightedLpLift α Ω₂ := fun hT ↦
    weightedLpLift_congr_ae ((hm 0 ⟨le_rfl, hT⟩).congr_ae h0) hΩ
  refine ⟨hm, hc, h0.trans hΩ, fun t ht ↦ ?_, hd⟩
  rw [hmild t ht, ht0 (ht.1.trans ht.2)]

private lemma bootstrapNorm_le_two_mul_of_ivt {β γ δ C₀ ε T₀ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (hC₀ : 0 < C₀) (hT : 0 ≤ T₀) {g₀ : T → ℝ}
    (hg₀ : MemWeightedLinfty (1 / 2 : ℝ) g₀)
    (hε_eq : ε = weightedLinftyNorm (1 / 2 : ℝ) g₀) (hε_pos : 0 < ε)
    (hboot_all : ∀ {T₁ : ℝ}, 0 ≤ T₁ → ∀ {f : ℝ → T → ℝ},
      IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ))
        (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T₁ →
      let g : ℝ → T → ℝ := fun t ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1
      bootstrapNorm δ 0 g ≤ C₀ * weightedLinftyNorm (1 / 2 : ℝ) g₀ ∧
        bootstrapNorm δ T₁ g ≤ C₀ * (weightedLinftyNorm (1 / 2 : ℝ) g₀ +
          bootstrapNorm δ T₁ g ^ 2 + bootstrapNorm δ T₁ g ^ 3))
    (hboot_lt : C₀ * (ε + (2 * C₀ * ε) ^ 2 + (2 * C₀ * ε) ^ 3) < 2 * C₀ * ε)
    {f : ℝ → T → ℝ}
    (hsol : IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ))
      (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T₀) :
    bootstrapNorm δ T₀ (fun t ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1) ≤
      2 * C₀ * ε := by
  let hpos := hpos_ns hβ hγ
  set g : ℝ → T → ℝ := fun t ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1
  by_contra hgt; push Not at hgt
  have hg₀_0 : MemWeightedLinfty 0 g₀ := hg₀.mono (by norm_num)
  obtain ⟨hg_mem, hg_cont, _, _, _, _⟩ :=
    isHomogeneousFputSolutionOn_perturbation_duhamel (by norm_num) (by norm_num) hpos hT
      hg₀_0 hsol
  have hcont_B : ContinuousOn (fun T ↦ bootstrapNorm δ T g) (Icc 0 T₀) :=
    bootstrapNorm_continuousOn hT hg_mem hg_cont
  have h0_le : bootstrapNorm δ 0 g ≤ C₀ * ε := by
    rw [hε_eq]; exact (hboot_all hT hsol).1
  have h0_lt : bootstrapNorm δ 0 g < 2 * C₀ * ε :=
    h0_le.trans_lt (by nlinarith)
  have hivt := intermediate_value_Icc hT hcont_B ⟨h0_lt.le, hgt.le⟩
  obtain ⟨T_s, hTs, hTs_eq⟩ := hivt
  have hboot_s := (hboot_all hTs.1 (hsol.mono hTs.2)).2
  dsimp only at hTs_eq
  change bootstrapNorm δ T_s g ≤ _ at hboot_s
  rw [← hε_eq, hTs_eq] at hboot_s
  linarith

/-- **Theorem 11** (`\label{thmnonlinstab}`, `arXiv:2606.01358v1`, Section 8.5,
lines 3212–3230): for any $\beta \ge 0$, $\gamma > 0$ (in particular $\beta, \gamma > 0$),
there exist $\varepsilon_0 > 0$ and $C > 0$ such that for any
$g_0 \in \omega^{1/2} L^\infty(\mathbb{T})$ with
$\int \mathfrak{f}_{\beta,\gamma} g_0 = \int \omega \mathfrak{f}_{\beta,\gamma} g_0 = 0$ and
$\varepsilon := \|\omega^{-1/2} g_0\|_{L^\infty} < \varepsilon_0$, there exists a global solution
$f(t) = \mathfrak{f}_{\beta,\gamma}(1 + g(t))$ to the homogeneous kinetic FPUT equation in
$\mathcal{C}([0, T], \omega^{-1/6} L^\infty(\mathbb{T}))$ for all $T \ge 0$, satisfying
$\|\omega^{1/6} g(t)\|_{L^\infty} \le C \varepsilon \langle t \rangle^{-2/5 + 1/1000}$ and
$\|\omega^{1/2} g(t)\|_{L^\infty} \le C \varepsilon \langle t \rangle^{-3/5 + 1/1000}$ for all
$t \ge 0$. -/
theorem fput_nonlinear_stability {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (g₀ : AddCircle (2 * Real.pi) → ℝ),
      MemWeightedLinfty (1 / 2 : ℝ) g₀ →
      (∫ ξ, rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂brillouinMeasure = 0) →
      (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * g₀ ξ
        ∂brillouinMeasure = 0) →
      weightedLinftyNorm (1 / 2 : ℝ) g₀ < ε₀ →
      ∃ f : ℝ → AddCircle (2 * Real.pi) → ℝ,
        (∀ T : ℝ, 0 ≤ T → IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ))
          (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T) ∧
        ∀ t : ℝ, 0 ≤ t →
          let g : AddCircle (2 * Real.pi) → ℝ :=
            fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1
          (∀ ξ, f t ξ = rayleighJeans fputDispersion β γ ξ * (1 + g ξ)) ∧
          MemWeightedLinfty 0 g ∧ MemWeightedLinfty (-(1 / 2 : ℝ)) g ∧
          weightedLinftyNorm (-(1 / 6 : ℝ)) g ≤
            C * weightedLinftyNorm (1 / 2 : ℝ) g₀ * timeBracket t ^ (-(2 / 5 : ℝ) + 1 / 1000) ∧
          weightedLinftyNorm (-(1 / 2 : ℝ)) g ≤
            C * weightedLinftyNorm (1 / 2 : ℝ) g₀ *
              timeBracket t ^ (-(3 / 5 : ℝ) + 1 / 1000) := by
  let hpos := hpos_ns hβ hγ
  let δ : ℝ := 1 / 1000
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 / 10 := by norm_num
  obtain ⟨c_RJ, C_RJ, hc_RJ, hle_RJ, hbd_RJ⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCRJ_pos : 0 < C_RJ := hc_RJ.trans_le hle_RJ
  obtain ⟨C₀, hC₀, hboot_all⟩ := bootstrap_inequality hβ hγ hδ0 hδ1
  obtain ⟨c_loc, hc_loc, hloc⟩ :=
    exists_homogeneousFputSolutionOn_of_norm_le (α := -(1 / 6 : ℝ)) (by norm_num)
  obtain ⟨c_ext, hc_ext, hext⟩ :=
    extend_homogeneousFputSolutionOn (α := -(1 / 6 : ℝ)) (by norm_num)
  let ε₀ : ℝ := min 1 (min (1 / (4 * C₀)) (1 / (8 * C₀ ^ 2 + 8 * C₀ ^ 3 + 1)))
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨ε₀, 2 * C₀, hε₀_pos, by positivity, fun g₀ hg₀ hmass henergy hε_lt ↦ ?_⟩
  set fRJ := rayleighJeans fputDispersion β γ
  set Ω : T → ℝ := fun ξ ↦ fRJ ξ * (1 + g₀ ξ)
  set ε : ℝ := weightedLinftyNorm (1 / 2 : ℝ) g₀
  have hε_nn : 0 ≤ ε := weightedLinftyNorm_nonneg _ _
  have hf_eq_g : ∀ (z : T → ℝ) (ξ : T),
      z ξ = fRJ ξ * (1 + ((fRJ ξ)⁻¹ * z ξ - 1)) := fun z ξ ↦ by
    rw [add_sub_cancel, mul_inv_cancel_left₀ (rayleighJeans_fput_pos hpos ξ).ne']
  rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
  · have hg₀_ae0 : g₀ =ᵐ[μB] 0 :=
      (weightedLinftyNorm_eq_zero_iff hg₀).1 hε0.symm
    have hΩ_ae : fRJ =ᵐ[μB] Ω := hg₀_ae0.mono fun ξ hξ ↦ by
      dsimp only [Ω]; rw [Pi.zero_apply] at hξ; rw [hξ, add_zero, mul_one]
    refine ⟨fun _ ↦ fRJ, fun T _ ↦
      isHomogeneousFputSolutionOn_congr_initial hΩ_ae
        (isHomogeneousFputSolutionOn_rayleighJeans hpos (by norm_num) T), fun t _ ↦ ?_⟩
    have hg_zero : (fun ξ ↦ (fRJ ξ)⁻¹ * fRJ ξ - 1) = 0 := funext fun ξ ↦ by
      rw [inv_mul_cancel₀ (rayleighJeans_fput_pos hpos ξ).ne', sub_self]; rfl
    refine ⟨fun ξ ↦ hf_eq_g fRJ ξ, ?_, ?_, ?_, ?_⟩
    · rw [hg_zero]; exact memWeightedLinfty_zero 0
    · rw [hg_zero]; exact memWeightedLinfty_zero _
    · rw [hg_zero, weightedLinftyNorm_zero, ← hε0, mul_zero, zero_mul]
    · rw [hg_zero, weightedLinftyNorm_zero, ← hε0, mul_zero, zero_mul]
  · have hε_le1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
    have h2C0ε_le1 : 2 * C₀ * ε ≤ 1 := by
      have h1 : ε < 1 / (4 * C₀) := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 4 * C₀)
      rw [mul_one_div_cancel (by positivity)] at h2; linarith
    have hboot_lt : C₀ * (ε + (2 * C₀ * ε) ^ 2 + (2 * C₀ * ε) ^ 3) < 2 * C₀ * ε := by
      have h1 : ε < 1 / (8 * C₀ ^ 2 + 8 * C₀ ^ 3 + 1) :=
        hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : (8 * C₀ ^ 2 + 8 * C₀ ^ 3 + 1) * ε < 1 := by
        have := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 8 * C₀ ^ 2 + 8 * C₀ ^ 3 + 1)
        rwa [mul_one_div_cancel (by positivity)] at this
      have hcub : (2 * C₀ * ε) ^ 3 ≤ 8 * C₀ ^ 3 * ε ^ 2 := by
        have : (2 * C₀ * ε) ^ 3 = (8 * C₀ ^ 3 * ε ^ 2) * ε := by ring
        rw [this]; exact mul_le_of_le_one_right (by positivity) hε_le1
      have hsum_lt : (2 * C₀ * ε) ^ 2 + (2 * C₀ * ε) ^ 3 < ε := by
        have : (2 * C₀ * ε) ^ 2 + (2 * C₀ * ε) ^ 3 ≤ (4 * C₀ ^ 2 + 8 * C₀ ^ 3) * (ε * ε) := by
          linarith [show (2 * C₀ * ε) ^ 2 = 4 * C₀ ^ 2 * (ε * ε) by ring,
            show 8 * C₀ ^ 3 * ε ^ 2 = 8 * C₀ ^ 3 * (ε * ε) by ring]
        have hlt1 : (4 * C₀ ^ 2 + 8 * C₀ ^ 3) * ε < 1 := by
          nlinarith [sq_nonneg C₀, pow_nonneg hC₀.le 3]
        nlinarith [mul_lt_mul_of_pos_right hlt1 hε_pos]
      calc C₀ * (ε + (2 * C₀ * ε) ^ 2 + (2 * C₀ * ε) ^ 3)
          < C₀ * (ε + ε) :=
            mul_lt_mul_of_pos_left (by linarith [hsum_lt]) hC₀
        _ = 2 * C₀ * ε := by ring
    have h1_norm16 : weightedLinftyNorm (-(1 / 6 : ℝ)) (1 : T → ℝ) ≤ 1 := by
      refine (weightedLinftyNorm_mono_exponent (by norm_num : -(1 / 6 : ℝ) ≤ 0)
        memWeightedLinfty_one_ns).trans ?_
      change weightedLinftyNorm 0 (fun _ : T ↦ (1 : ℝ)) ≤ 1
      simpa only [Real.rpow_zero] using (memWeightedLinfty_fputDispersion_rpow 0).2.le
    have hnorm_RJ_one_plus : ∀ z : T → ℝ, MemWeightedLinfty (-(1 / 6 : ℝ)) z →
        weightedLinftyNorm (-(1 / 6 : ℝ)) z ≤ 1 →
        MemWeightedLinfty (-(1 / 6 : ℝ)) (fun ξ ↦ fRJ ξ * (1 + z ξ)) ∧
          weightedLinftyNorm (-(1 / 6 : ℝ)) (fun ξ ↦ fRJ ξ * (1 + z ξ)) ≤ 2 * C_RJ :=
      fun z hz hz_le ↦ by
        have h1_m : MemWeightedLinfty (-(1 / 6 : ℝ)) (1 : T → ℝ) :=
          memWeightedLinfty_one_ns.mono (by norm_num)
        have h1z : MemWeightedLinfty (-(1 / 6 : ℝ)) (1 + z) := h1_m.add hz
        have h1z_bd : weightedLinftyNorm (-(1 / 6 : ℝ)) (1 + z) ≤ 2 :=
          (weightedLinftyNorm_add_le h1_m hz).trans (by linarith)
        have hmul := memWeightedLinfty_rayleighJeans_mul_bound_ns (α := -(1 / 6 : ℝ)) hpos
          hCRJ_pos.le (fun ξ ↦ (hbd_RJ ξ).2) h1z
        exact ⟨hmul.1, hmul.2.trans (by nlinarith)⟩
    have hΩ_bd := hnorm_RJ_one_plus g₀ (hg₀.mono (by norm_num))
      ((weightedLinftyNorm_mono_exponent (by norm_num : -(1 / 6 : ℝ) ≤ 1 / 2) hg₀).trans hε_le1)
    set R_fix : ℝ := 2 * C_RJ
    set δ_step : ℝ := min c_loc c_ext * R_fix ^ (-2 : ℝ)
    have hR_pos : 0 < R_fix := by positivity
    have hδ_step_pos : 0 < δ_step := by positivity
    let Step (n : ℕ) := { f : ℝ → T → ℝ //
      IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ)) Ω f (((n + 1 : ℕ) : ℝ) * δ_step) ∧
      bootstrapNorm δ (((n + 1 : ℕ) : ℝ) * δ_step)
        (fun t ξ ↦ (fRJ ξ)⁻¹ * f t ξ - 1) ≤ 2 * C₀ * ε }
    have hstep0_T : δ_step ≤ c_loc * R_fix ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hR_pos.le _)
    have hboot_wrap : ∀ {T₁ : ℝ}, 0 ≤ T₁ → ∀ {f : ℝ → T → ℝ},
        IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ))
          (fun ξ ↦ fRJ ξ * (1 + g₀ ξ)) f T₁ →
        let g : ℝ → T → ℝ := fun t ξ ↦ (fRJ ξ)⁻¹ * f t ξ - 1
        bootstrapNorm δ 0 g ≤ C₀ * weightedLinftyNorm (1 / 2 : ℝ) g₀ ∧
          bootstrapNorm δ T₁ g ≤ C₀ * (weightedLinftyNorm (1 / 2 : ℝ) g₀ +
            bootstrapNorm δ T₁ g ^ 2 + bootstrapNorm δ T₁ g ^ 3) :=
      fun {T₁} hT₁ {f} hsf ↦ hboot_all hT₁ hg₀ hmass henergy hsf
    have hstep0 : Step 0 := by
      have hEx := hloc Ω R_fix δ_step hΩ_bd.1 hR_pos hΩ_bd.2 hδ_step_pos.le hstep0_T
      let f₀ := Classical.choose hEx
      have hsol₀ :
          IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ)) Ω f₀ (((0 + 1 : ℕ) : ℝ) * δ_step) := by
        simpa only [zero_add, Nat.cast_one, one_mul] using (Classical.choose_spec hEx).2.1
      exact ⟨f₀, hsol₀, bootstrapNorm_le_two_mul_of_ivt hβ hγ hC₀ (by positivity)
        hg₀ rfl hε_pos hboot_wrap hboot_lt hsol₀⟩
    have hstep_succ_fn : ∀ (n : ℕ) (s : Step n),
        { sn : Step (n + 1) // ∀ t ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * δ_step), sn.1 t = s.1 t } :=
      fun n s ↦ by
        set T_n : ℝ := ((n + 1 : ℕ) : ℝ) * δ_step
        have hTn_nn : 0 ≤ T_n := by positivity
        have hTn_mem : T_n ∈ Icc 0 T_n := ⟨hTn_nn, le_rfl⟩
        have hg₀_0 : MemWeightedLinfty 0 g₀ := hg₀.mono (by norm_num)
        obtain ⟨hg_mem, hg_cont, _, _, _, _⟩ :=
          isHomogeneousFputSolutionOn_perturbation_duhamel (by norm_num) (by norm_num) hpos hTn_nn
            hg₀_0 s.2.1
        have hgn_le1 : weightedLinftyNorm (-(1 / 6 : ℝ)) (fun ξ ↦ (fRJ ξ)⁻¹ * s.1 T_n ξ - 1) ≤
            1 := by
          have hb :=
            weightedLinftyNorm_neg_one_sixth_le_bootstrapNorm hg_mem hg_cont hTn_mem (δ := δ)
          have htb1 : timeBracket T_n ^ (-(2 / 5 - δ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [ten_le_timeBracket T_n]) (by linarith)
          exact hb.trans ((mul_le_mul_of_nonneg_right s.2.2
            (Real.rpow_nonneg (timeBracket_nonneg T_n) _)).trans
            ((mul_le_of_le_one_right (by positivity) htb1).trans h2C0ε_le1))
        have hfn_eq : s.1 T_n = fun ξ ↦ fRJ ξ * (1 + ((fRJ ξ)⁻¹ * s.1 T_n ξ - 1)) :=
          funext (hf_eq_g (s.1 T_n))
        have hfn_bd : weightedLinftyNorm (-(1 / 6 : ℝ)) (s.1 T_n) ≤ R_fix := by
          rw [hfn_eq]
          exact (hnorm_RJ_one_plus _ ((hg_mem T_n hTn_mem).mono (by norm_num)) hgn_le1).2
        have hEx := hext Ω s.1 T_n R_fix hTn_nn hR_pos s.2.1 hfn_bd
        let f_ext := Classical.choose hEx.2
        obtain ⟨hsol_ext, hext_eq, _⟩ := Classical.choose_spec hEx.2
        have hstep_le : ((n + 1 + 1 : ℕ) : ℝ) * δ_step ≤ T_n + c_ext * R_fix ^ (-2 : ℝ) := by
          have h1 : δ_step ≤ c_ext * R_fix ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hR_pos.le _)
          have hcast : ((n + 1 + 1 : ℕ) : ℝ) * δ_step = T_n + δ_step := by
            push_cast [T_n]; ring
          linarith
        have hsol_next := hsol_ext.mono hstep_le
        refine ⟨⟨f_ext, hsol_next, bootstrapNorm_le_two_mul_of_ivt hβ hγ hC₀
          (by positivity) hg₀ rfl hε_pos hboot_wrap hboot_lt hsol_next⟩,
          hext_eq⟩
    let seq : ∀ n : ℕ, Step n := Nat.rec hstep0 (fun n s ↦ (hstep_succ_fn n s).1)
    have hseq_agree : ∀ m n : ℕ, n ≤ m →
        ∀ t ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * δ_step), (seq m).1 t = (seq n).1 t := by
      intro m n hnm
      induction hnm with
      | refl => intro _ _; rfl
      | @step k _ ih =>
        intro t ht
        have hnk : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ ‹n ≤ k›
        have hkt : t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * δ_step) :=
          ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right hnk hδ_step_pos.le)⟩
        exact ((hstep_succ_fn k (seq k)).2 t hkt).trans (ih t ht)
    let idx : ℝ → ℕ := fun t ↦ Nat.ceil (max t 0 / δ_step)
    let f_glob : ℝ → T → ℝ := fun t ↦ (seq (idx t)).1 t
    have hglob_eq : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Icc 0 T,
        f_glob t = (seq (idx T)).1 t := fun T hT t ht ↦ by
      have hidx_le : idx t ≤ idx T := Nat.ceil_mono (div_le_div_of_nonneg_right
        (max_le (ht.2.trans (le_max_left T 0)) (le_max_right T 0)) hδ_step_pos.le)
      have ht_bd : t ≤ ((idx t + 1 : ℕ) : ℝ) * δ_step := by
        have h1 : t / δ_step ≤ (idx t : ℝ) := by
          simpa [idx, max_eq_left ht.1] using Nat.le_ceil (max t 0 / δ_step)
        have h2 := mul_le_mul_of_nonneg_right h1 hδ_step_pos.le
        rw [div_mul_cancel₀ _ hδ_step_pos.ne'] at h2
        push_cast; linarith
      exact (hseq_agree (idx T) (idx t) hidx_le t ⟨ht.1, ht_bd⟩).symm
    have hglob_sol : ∀ T : ℝ, 0 ≤ T → IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ)) Ω f_glob T :=
      fun T hT ↦ by
        have hT_bd : T ≤ ((idx T + 1 : ℕ) : ℝ) * δ_step := by
          have h1 : T / δ_step ≤ (idx T : ℝ) := by
            simpa [idx, max_eq_left hT] using Nat.le_ceil (max T 0 / δ_step)
          have h2 := mul_le_mul_of_nonneg_right h1 hδ_step_pos.le
          rw [div_mul_cancel₀ _ hδ_step_pos.ne'] at h2
          push_cast; linarith
        exact isHomogeneousFputSolutionOn_congr_on hT ((seq (idx T)).2.1.mono hT_bd)
          (hglob_eq T hT)
    refine ⟨f_glob, hglob_sol, fun t ht ↦ ?_⟩
    have hg₀_0 : MemWeightedLinfty 0 g₀ := hg₀.mono (by norm_num)
    obtain ⟨hg_mem, hg_cont, _, _, _, _⟩ :=
      isHomogeneousFputSolutionOn_perturbation_duhamel (by norm_num) (by norm_num) hpos ht hg₀_0
        (hglob_sol t ht)
    have hboot_t : bootstrapNorm δ t (fun s ξ ↦ (fRJ ξ)⁻¹ * f_glob s ξ - 1) ≤ 2 * C₀ * ε := by
      have ht_bd : t ≤ ((idx t + 1 : ℕ) : ℝ) * δ_step := by
        have h1 : t / δ_step ≤ (idx t : ℝ) := by
          simpa [idx, max_eq_left ht] using Nat.le_ceil (max t 0 / δ_step)
        have h2 := mul_le_mul_of_nonneg_right h1 hδ_step_pos.le
        rw [div_mul_cancel₀ _ hδ_step_pos.ne'] at h2
        push_cast; linarith
      have hsub_eq : ∀ s ∈ Icc 0 t,
          (fun ξ ↦ (fRJ ξ)⁻¹ * f_glob s ξ - 1) =
            fun ξ ↦ (fRJ ξ)⁻¹ * (seq (idx t)).1 s ξ - 1 := fun s hs ↦ by
        ext ξ; rw [hglob_eq t ht s hs]
      rw [bootstrapNorm_congr_on hsub_eq]
      have hmono_boot : bootstrapNorm δ t (fun s ξ ↦ (fRJ ξ)⁻¹ * (seq (idx t)).1 s ξ - 1) ≤
          bootstrapNorm δ (((idx t + 1 : ℕ) : ℝ) * δ_step)
            (fun s ξ ↦ (fRJ ξ)⁻¹ * (seq (idx t)).1 s ξ - 1) := by
        obtain ⟨hm_s, hc_s, _, _, _, _⟩ :=
          isHomogeneousFputSolutionOn_perturbation_duhamel (by norm_num) (by norm_num) hpos
            (by positivity) hg₀_0 (seq (idx t)).2.1
        have hc1 : ContinuousOn (fun s ↦ timeBracket s ^ (2 / 5 - δ) *
            weightedLinftyNorm (-(1 / 6 : ℝ)) ((fun r ξ ↦ (fRJ ξ)⁻¹ * (seq (idx t)).1 r ξ - 1) s))
            (Icc 0 (((idx t + 1 : ℕ) : ℝ) * δ_step)) :=
          ((continuous_timeBracket_ns.rpow continuous_const
            fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
            (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hm_s hc_s)
        have hc2 : ContinuousOn (fun s ↦ timeBracket s ^ (3 / 5 - δ) *
            weightedLinftyNorm (-(1 / 2 : ℝ)) ((fun r ξ ↦ (fRJ ξ)⁻¹ * (seq (idx t)).1 r ξ - 1) s))
            (Icc 0 (((idx t + 1 : ℕ) : ℝ) * δ_step)) :=
          ((continuous_timeBracket_ns.rpow continuous_const
            fun s ↦ Or.inl (timeBracket_pos s).ne').continuousOn).mul
            (continuousOn_weightedLinftyNorm_of_cont_zero (by norm_num) hm_s hc_s)
        rw [bootstrapNorm_def, bootstrapNorm_def]
        refine add_le_add
          (csSup_le_csSup (isCompact_Icc.bddAbove_image hc1) ⟨_, mem_image_of_mem _ ⟨le_rfl, ht⟩⟩
            (Set.image_mono (Icc_subset_Icc_right ht_bd)))
          (csSup_le_csSup (isCompact_Icc.bddAbove_image hc2) ⟨_, mem_image_of_mem _ ⟨le_rfl, ht⟩⟩
            (Set.image_mono (Icc_subset_Icc_right ht_bd)))
      exact hmono_boot.trans (seq (idx t)).2.2
    have hb16 := weightedLinftyNorm_neg_one_sixth_le_bootstrapNorm hg_mem hg_cont
      ⟨ht, le_rfl⟩ (δ := δ)
    have hb12 := weightedLinftyNorm_neg_one_half_le_bootstrapNorm hg_mem hg_cont
      ⟨ht, le_rfl⟩ (δ := δ)
    refine ⟨fun ξ ↦ hf_eq_g (f_glob t) ξ, hg_mem t ⟨ht, le_rfl⟩,
      (hg_mem t ⟨ht, le_rfl⟩).mono (by norm_num), ?_, ?_⟩
    · have hexp : -(2 / 5 - δ) = -(2 / 5 : ℝ) + 1 / 1000 := by dsimp only [δ]; norm_num
      refine hb16.trans ((mul_le_mul_of_nonneg_right hboot_t
        (Real.rpow_nonneg (timeBracket_nonneg t) _)).trans_eq ?_)
      rw [hexp]
    · have hexp : -(3 / 5 - δ) = -(3 / 5 : ℝ) + 1 / 1000 := by dsimp only [δ]; norm_num
      refine hb12.trans ((mul_le_mul_of_nonneg_right hboot_t
        (Real.rpow_nonneg (timeBracket_nonneg t) _)).trans_eq ?_)
      rw [hexp]

/-- **Overview Theorem 8** (`arXiv:2606.01358v1`, Section 8.1, lines 2521–2530):
global existence and $\langle t \rangle^{-1/2}$ decay around non-singular Rayleigh–Jeans
equilibria $\mathfrak{f}_{\beta,\gamma}$ for $\beta \ge 0$, $\gamma > 0$. -/
theorem overview_thm8_nonlinear_stability {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (g₀ : AddCircle (2 * Real.pi) → ℝ),
      MemWeightedLinfty (1 / 2 : ℝ) g₀ →
      (∫ ξ, rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂brillouinMeasure = 0) →
      (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * g₀ ξ
        ∂brillouinMeasure = 0) →
      weightedLinftyNorm (1 / 2 : ℝ) g₀ < ε₀ →
      ∃ f : ℝ → AddCircle (2 * Real.pi) → ℝ,
        (∀ T : ℝ, 0 ≤ T → IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ))
          (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T) ∧
        ∀ t : ℝ, 0 ≤ t →
          let g : AddCircle (2 * Real.pi) → ℝ :=
            fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1
          (∀ ξ, f t ξ = rayleighJeans fputDispersion β γ ξ * (1 + g ξ)) ∧
          MemWeightedLinfty 0 g ∧ MemWeightedLinfty (-(1 / 2 : ℝ)) g ∧
          weightedLinftyNorm (-(1 / 2 : ℝ)) g ≤
            C * weightedLinftyNorm (1 / 2 : ℝ) g₀ * timeBracket t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨ε₀, C, hε₀, hC, hstab⟩ := fput_nonlinear_stability hβ hγ
  refine ⟨ε₀, C, hε₀, hC, fun g₀ hg₀ hmass henergy hlt ↦ ?_⟩
  obtain ⟨f, hsol, hbd⟩ := hstab g₀ hg₀ hmass henergy hlt
  refine ⟨f, hsol, fun t ht ↦ ?_⟩
  obtain ⟨hf_eq, hm0, hm12, _, h12⟩ := hbd t ht
  have htb_le : timeBracket t ^ (-(3 / 5 : ℝ) + 1 / 1000) ≤ timeBracket t ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [ten_le_timeBracket t]) (by norm_num)
  exact ⟨hf_eq, hm0, hm12, h12.trans (mul_le_mul_of_nonneg_left htb_le
    (mul_nonneg hC.le (weightedLinftyNorm_nonneg _ _)))⟩

/-- Non-vacuity witness for **Theorem 11**: for every $\beta \ge 0$ and $\gamma > 0$, there
exists a nontrivial odd initial perturbation $g_0 \in \omega^{1/2} L^\infty(\mathbb{T})$
satisfying both orthogonality conditions and
$0 < \|\omega^{-1/2} g_0\|_{L^\infty} < \varepsilon_0$,
yielding a genuinely non-equilibrium global decaying solution. -/
theorem exists_nontrivial_nonlinearStability_data {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∃ g₀ : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty (1 / 2 : ℝ) g₀ ∧
      0 < weightedLinftyNorm (1 / 2 : ℝ) g₀ ∧
      weightedLinftyNorm (1 / 2 : ℝ) g₀ < ε₀ ∧
      (∫ ξ, rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂brillouinMeasure = 0) ∧
      (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * g₀ ξ
        ∂brillouinMeasure = 0) ∧
      ∃ f : ℝ → AddCircle (2 * Real.pi) → ℝ,
        (∀ T : ℝ, 0 ≤ T → IsHomogeneousFputSolutionOn (-(1 / 6 : ℝ))
          (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ)) f T) ∧
        ¬(f 0 =ᵐ[brillouinMeasure] rayleighJeans fputDispersion β γ) ∧
        ∀ t : ℝ, 0 ≤ t →
          weightedLinftyNorm (-(1 / 2 : ℝ))
            (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * f t ξ - 1) ≤
            C * weightedLinftyNorm (1 / 2 : ℝ) g₀ *
              timeBracket t ^ (-(3 / 5 : ℝ) + 1 / 1000) := by
  let hpos := hpos_ns hβ hγ
  obtain ⟨ε₀, C, hε₀, hC, hstab⟩ := fput_nonlinear_stability hβ hγ
  set φ₀ : T → ℝ := fun ξ ↦ fputDispersion ξ ^ (1 / 2 : ℝ) * Real.sin (toIcoTwoPi ξ)
  have hφ₀_meas : Measurable φ₀ :=
    (measurable_fputDispersion.pow_const _).mul (Real.continuous_sin.measurable.comp
      measurable_toIcoTwoPi)
  have hφ₀_bd : MemWeightedLinfty (1 / 2 : ℝ) φ₀ ∧ weightedLinftyNorm (1 / 2 : ℝ) φ₀ ≤ 1 :=
    weightedLinftyNorm_le_of_ae_bound hφ₀_meas.aestronglyMeasurable zero_le_one
      (Eventually.of_forall fun ξ ↦ by
        dsimp only [φ₀]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) _), mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _)
          (Real.rpow_nonneg (fputDispersion_nonneg ξ) _))
  have hφ₀_pos : 0 < weightedLinftyNorm (1 / 2 : ℝ) φ₀ := by
    rw [weightedLinftyNorm_pos_iff hφ₀_bd.1]
    intro hae
    have hcont : ContinuousOn (fun x : ℝ ↦ φ₀ (x : T)) (Ioo 0 (2 * Real.pi)) := by
      have hc : ContinuousOn (fun x : ℝ ↦ fputDispersion (x : T) ^ (1 / 2 : ℝ) * Real.sin x)
          (Ioo 0 (2 * Real.pi)) :=
        (((continuous_fputDispersion.comp (AddCircle.continuous_mk' _)).rpow_const
          fun _ ↦ Or.inr (by norm_num)).mul Real.continuous_sin).continuousOn
      exact hc.congr fun x hx ↦ by
        dsimp only [φ₀]; rw [toIcoTwoPi_coe_of_mem ⟨hx.1.le, hx.2⟩]
    have heq0 := Measure.eqOn_open_of_ae_eq
      (measurePreserving_coe_Ioo.quasiMeasurePreserving.ae_eq_comp hae)
      isOpen_Ioo hcont continuousOn_const
    have hpi2 := heq0 (show Real.pi / 2 ∈ Ioo 0 (2 * Real.pi) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    change φ₀ ((Real.pi / 2 : ℝ) : T) = 0 at hpi2
    dsimp only [φ₀] at hpi2
    rw [toIcoTwoPi_coe_of_mem ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      Real.sin_pi_div_two, mul_one] at hpi2
    have hne : ((Real.pi / 2 : ℝ) : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff,
        toIcoTwoPi_coe_of_mem ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
      linarith [Real.pi_pos]
    exact (Real.rpow_pos_of_pos ((fputDispersion_pos_iff _).2 hne) _).ne' hpi2
  set η : ℝ := ε₀ / 2
  have hη_pos : 0 < η := half_pos hε₀
  set g₀ : T → ℝ := fun ξ ↦ η * φ₀ ξ
  have hg₀_mem : MemWeightedLinfty (1 / 2 : ℝ) g₀ := hφ₀_bd.1.const_smul η
  have hg₀_norm_eq :
      weightedLinftyNorm (1 / 2 : ℝ) g₀ = η * weightedLinftyNorm (1 / 2 : ℝ) φ₀ := by
    rw [← norm_weightedLpLift hg₀_mem, ← norm_weightedLpLift hφ₀_bd.1]
    have hsm : weightedLpLift (1 / 2 : ℝ) g₀ = η • weightedLpLift (1 / 2 : ℝ) φ₀ := by
      ext1
      filter_upwards [coeFn_weightedLpLift hg₀_mem, coeFn_weightedLpLift hφ₀_bd.1,
        Lp.coeFn_smul η (weightedLpLift (1 / 2 : ℝ) φ₀)] with ξ h1 h2 h3
      simp only [Pi.smul_apply, smul_eq_mul, g₀] at h1 h3 ⊢; rw [h1, h3, h2]; ring
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
  have hg₀_pos : 0 < weightedLinftyNorm (1 / 2 : ℝ) g₀ := by
    rw [hg₀_norm_eq]; exact mul_pos hη_pos hφ₀_pos
  have hg₀_lt : weightedLinftyNorm (1 / 2 : ℝ) g₀ < ε₀ := by
    rw [hg₀_norm_eq]
    exact (mul_le_of_le_one_right hη_pos.le hφ₀_bd.2).trans_lt (half_lt_self hε₀)
  have hφ₀_odd : ∀ᵐ ξ ∂μB, φ₀ (-ξ) = -φ₀ ξ := ae_ne_zero_brillouinMeasure.mono fun ξ hξ ↦ by
    dsimp only [φ₀]
    rw [fputDispersion_neg, toIcoTwoPi_neg_of_ne_zero hξ, Real.sin_two_pi_sub]; ring
  have hmass : ∫ ξ, rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂μB = 0 :=
    integral_eq_zero_of_ae_odd_brillouin <| hφ₀_odd.mono fun ξ hξ ↦ by
      dsimp only [g₀]; rw [rayleighJeans_fput_neg, hξ]; ring
  have henergy : ∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * g₀ ξ ∂μB = 0 :=
    integral_eq_zero_of_ae_odd_brillouin <| hφ₀_odd.mono fun ξ hξ ↦ by
      dsimp only [g₀]; rw [fputDispersion_neg, rayleighJeans_fput_neg, hξ]; ring
  obtain ⟨f, hsol, hbd⟩ := hstab g₀ hg₀_mem hmass henergy hg₀_lt
  have hneq : ¬(f 0 =ᵐ[μB] rayleighJeans fputDispersion β γ) := by
    intro h0_eq
    have hae0 : g₀ =ᵐ[μB] 0 := by
      filter_upwards
        [((isHomogeneousFputSolutionOn_iff _ _ _ _).mp (hsol 0 le_rfl)).2.2.1, h0_eq]
        with ξ h1 h2
      have h3 := h1.symm.trans h2
      have hfpos := (rayleighJeans_fput_pos hpos ξ).ne'
      have hmul : rayleighJeans fputDispersion β γ ξ * (1 + g₀ ξ) =
          rayleighJeans fputDispersion β γ ξ * 1 := by simpa only [mul_one] using h3
      simp only [Pi.zero_apply]
      linarith [mul_left_cancel₀ hfpos hmul]
    exact hg₀_pos.ne' ((weightedLinftyNorm_eq_zero_iff hg₀_mem).2 hae0)
  exact ⟨ε₀, C, hε₀, hC, g₀, hg₀_mem, hg₀_pos, hg₀_lt, hmass, henergy, f, hsol, hneq,
    fun t ht ↦ (hbd t ht).2.2.2.2⟩

end Papers.arxiv_2606_01358

end
end
