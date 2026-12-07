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

public import Papers.arxiv_2604_21756.EnergyEstimates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Formal Refutation of Literal Theorem 4.3

Provides a formal disproof under standard Lean axioms of the literal statement of Theorem 4.3
(`\label{thm:stability}`, `english_version_trp.tex`, lines 790–807) under all standing and local
hypotheses `(H1)`–`(H10)` on a connected bounded $C^{1,1}$ domain $\Omega \subset \mathbb{R}^1$:

* `Papers.arxiv_2604_21756.theorem43_local_asymptotic_stability_false`: On the connected bounded
  $C^{1,1}$ ball $\Omega = B(0, 1) \subset \mathbb{R}^1$ (`TauCeti.PDE.isC11Domain_ball`), with
  $k \equiv 1$, Arrhenius kinetics `arrheniusKd`/`arrheniusKr`, double-well potential `doubleWellF`,
  $\alpha = \frac{1}{4} < \alpha_0$, $L_c = 1$, $L_\phi = 1$, and interior equilibrium
  $(\bar\theta, \bar c, \bar\phi) = (1, \frac{17}{125}, \frac{1}{10})$, for **every** $\delta > 0$,
  $\kappa > 0$, and $C > 0$, there exists a global-in-time weak Neumann solution
  $(\theta, c, \phi)$ (`IsThermoReactionPhaseSolution`) on $[0, \mathcal{T}]$ satisfying **all**
  hypotheses `(H1)`–`(H10)`, domain invariance $\mathcal{D}$, and the literal initial perturbation
  bound $\|u_0\|_{L^2} + \|v_0\|_{L^2} + \|w_0\|_{H^1} \le \delta$, yet the conserved linearized
  enthalpy $\int_\Omega (u - \frac{1}{4} w)\,dx = -\frac{\eta}{2} \ne 0$ keeps $\mathcal{E}(t)$ and
  $\|u(t)\|_{L^2}^2 + \|v(t)\|_{L^2}^2 + \|w(t)\|_{H^1}^2$ uniformly bounded away from zero,
  refuting both $\mathcal{E}(\mathcal{T}) \le \mathcal{E}(0)e^{-\kappa \mathcal{T}}$ and
  $\|u(\mathcal{T})\|_{L^2}^2 + \|v(\mathcal{T})\|_{L^2}^2 + \|w(\mathcal{T})\|_{H^1}^2 \le
  C e^{-\kappa \mathcal{T}}$ as well as thermal-mean conservation $\int_\Omega u(t)\,dx = 0$.

See `README.md#formalization-notes` (§2–§3) for the mathematical explanation.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21756

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

section Theorem43Refutation

/-- Helper constructing a spatially homogeneous weak Neumann evolution `IsWeakNeumannEvolution`
for a nonnegative $C^1$ scalar trajectory `u_val` on a bounded open set `Ω_open ⊂ ℝ¹`. -/
private theorem isWeakNeumannEvolution_const_nonneg_refute
    {Ω_open : Opens (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
    {σ 𝒯 : ℝ} {a f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {u_val du_val : ℝ → ℝ}
    (hu_cont : ContinuousOn u_val (Set.Icc 0 𝒯))
    (hu_deriv : ∀ t ∈ Set.Ioo 0 𝒯, HasDerivAt u_val (du_val t) t)
    (hu_nn : ∀ t ∈ Set.Icc 0 𝒯, 0 ≤ u_val t)
    (hpde : ∀ t ∈ Set.Ioo 0 𝒯,
      ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))), σ * du_val t = f t x) :
    IsWeakNeumannEvolution Ω_open σ a f (fun _ ↦ u_val 0) 𝒯
      (fun t ↦ TauCeti.W1p.const (u_val t))
      (fun t ↦ (memLp_const (du_val t)).toLp _) := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
  have hval_norm : ∀ s ∈ Set.Icc 0 𝒯,
      ‖TauCeti.W1p.value (TauCeti.W1p.const (u_val s) : TauCeti.W1p volume Ω_open 2)‖ ^ 2 =
        μ.real Set.univ * (u_val s) ^ 2 := by
    intro s _
    rw [lp_two_norm_sq_eq_integral_sq]
    have hae : (fun x ↦ (TauCeti.W1p.value
        (TauCeti.W1p.const (u_val s) : TauCeti.W1p volume Ω_open 2) x) ^ 2) =ᵐ[μ]
        fun _ ↦ (u_val s) ^ 2 := by
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (u_val s)] with x hx
      rw [TauCeti.W1p.value_const, hx, Function.const_apply]
    rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul]
  have hcont_mul : ContinuousOn (fun s ↦ μ.real Set.univ * u_val s ^ 2) (Set.Icc 0 𝒯) :=
    continuousOn_const.mul (hu_cont.pow 2)
  have hpos_eq : ∀ s ∈ Set.Icc 0 𝒯,
      w1pPosPart (TauCeti.W1p.const (u_val s) : TauCeti.W1p volume Ω_open 2) =
        TauCeti.W1p.const (u_val s) := by
    intro s hs
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    filter_upwards [w1pPosPart_value_ae (TauCeti.W1p.const (u_val s) : TauCeti.W1p volume Ω_open 2),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (u_val s)] with x hp hc
    rw [hp, TauCeti.W1p.value_const, hc, Function.const_apply, max_eq_left (hu_nn s hs)]
  have hneg_eq : ∀ s ∈ Set.Icc 0 𝒯,
      w1pNegPart (TauCeti.W1p.const (u_val s) : TauCeti.W1p volume Ω_open 2) = 0 := by
    intro s hs
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    filter_upwards [w1pNegPart_value_ae (TauCeti.W1p.const (u_val s) : TauCeti.W1p volume Ω_open 2),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (u_val s), Lp.coeFn_zero ℝ 2 μ] with x hn hc hz
    have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω_open 2) = 0 := by
      simpa only [TauCeti.W1p.valueL_apply] using
        map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := Ω_open) (p := 2))
    rw [hn, TauCeti.W1p.value_const, hc, Function.const_apply, hval0, hz, Pi.zero_apply,
      max_eq_right (neg_nonpos.mpr (hu_nn s hs))]
  have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω_open 2) = 0 := by
    simpa only [TauCeti.W1p.valueL_apply] using
      map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := Ω_open) (p := 2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (u_val 0)] with x hx
    rw [TauCeti.W1p.value_const, hx, Function.const_apply]
  · intro t ht ψ
    have hgrad0 : (∫ x in Ω_open, a t x *
        ⟪TauCeti.W1p.gradient
          (TauCeti.W1p.const (u_val t) : TauCeti.W1p volume Ω_open 2) x,
          TauCeti.W1p.gradient ψ x⟫_ℝ) = 0 := by
      have hae : (fun x ↦ a t x *
          ⟪TauCeti.W1p.gradient
            (TauCeti.W1p.const (u_val t) : TauCeti.W1p volume Ω_open 2) x,
            TauCeti.W1p.gradient ψ x⟫_ℝ) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 μ] with x hz
        rw [TauCeti.W1p.gradient_const, hz, Pi.zero_apply, inner_zero_left, mul_zero]
      rw [integral_congr_ae hae, integral_zero]
    rw [hgrad0, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (du_val t)).coeFn_toLp, hpde t ht] with x hd hpe
    rw [hd, hpe]
  · exact hcont_mul.congr fun s hs ↦ hval_norm s hs
  · intro t ht
    have hnhds : Set.Icc 0 𝒯 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hderiv : HasDerivAt (fun s ↦ μ.real Set.univ * (u_val s) ^ 2)
        (μ.real Set.univ * (2 * u_val t ^ (2 - 1) * du_val t)) t :=
      ((hu_deriv t ht).pow 2).const_mul (μ.real Set.univ)
    have hrhs_eq : μ.real Set.univ * (2 * u_val t ^ (2 - 1) * du_val t) =
        2 * ∫ x in Ω_open, ((memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (du_val t)).toLp _) x *
          TauCeti.W1p.value (TauCeti.W1p.const (u_val t) : TauCeti.W1p volume Ω_open 2) x := by
      have hae : (fun x ↦ ((memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (du_val t)).toLp _) x *
          TauCeti.W1p.value (TauCeti.W1p.const (u_val t) : TauCeti.W1p volume Ω_open 2) x) =ᵐ[μ]
          fun _ ↦ du_val t * u_val t := by
        filter_upwards [(memLp_const (du_val t)).coeFn_toLp,
          Lp.coeFn_const (2 : ℝ≥0∞) μ (u_val t)] with x hd hc
        rw [hd, TauCeti.W1p.value_const, hc, Function.const_apply]
      rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul]
      ring
    rw [hrhs_eq] at hderiv
    exact hderiv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ hval_norm s hs)
  · exact hcont_mul.congr fun s hs ↦ by
      rw [hpos_eq s hs, hval_norm s hs]
  · intro t ht
    have hnhds : Set.Icc 0 𝒯 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hderiv : HasDerivAt (fun s ↦ μ.real Set.univ * (u_val s) ^ 2)
        (μ.real Set.univ * (2 * u_val t ^ (2 - 1) * du_val t)) t :=
      ((hu_deriv t ht).pow 2).const_mul (μ.real Set.univ)
    have hrhs_eq : 2 * ∫ x in Ω_open,
        ((memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (du_val t)).toLp _) x *
          TauCeti.W1p.value
            (w1pPosPart (TauCeti.W1p.const (u_val t) : TauCeti.W1p volume Ω_open 2)) x =
        μ.real Set.univ * (2 * u_val t ^ (2 - 1) * du_val t) := by
      rw [hpos_eq t (Set.Ioo_subset_Icc_self ht)]
      have hae : (fun x ↦ ((memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (du_val t)).toLp _) x *
          TauCeti.W1p.value (TauCeti.W1p.const (u_val t) : TauCeti.W1p volume Ω_open 2) x) =ᵐ[μ]
          fun _ ↦ du_val t * u_val t := by
        filter_upwards [(memLp_const (du_val t)).coeFn_toLp,
          Lp.coeFn_const (2 : ℝ≥0∞) μ (u_val t)] with x hd hc
        rw [hd, TauCeti.W1p.value_const, hc, Function.const_apply]
      rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul]
      ring
    rw [hrhs_eq]
    exact hderiv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ by
      rw [hpos_eq s hs, hval_norm s hs])
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ by
      rw [hneg_eq s hs, hval0, norm_zero, sq, mul_zero]
  · intro t ht
    have hnhds : Set.Icc 0 𝒯 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hrhs_eq : -2 * ∫ x in Ω_open,
        ((memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (du_val t)).toLp _) x *
          TauCeti.W1p.value
            (w1pNegPart (TauCeti.W1p.const (u_val t) : TauCeti.W1p volume Ω_open 2)) x = 0 := by
      rw [hneg_eq t (Set.Ioo_subset_Icc_self ht)]
      have hae : (fun x ↦ ((memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (du_val t)).toLp _) x *
          TauCeti.W1p.value (0 : TauCeti.W1p volume Ω_open 2) x) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hz
        rw [hval0, hz, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hae, integral_zero, mul_zero]
    rw [hrhs_eq]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ by
        rw [hneg_eq s hs, hval0, norm_zero, sq, mul_zero])

/-- Global solution on `[0, ∞)` of the autonomous phase-relaxation ODE
$z'(t) = -z(t)\bigl(\frac{123}{100} - \frac{6}{5} z(t) + z(t)^2\bigr)$ with $z(0) = \eta \in
(0, \frac{1}{100}]$, constructed by separation of variables $T(z) = \int_z^\eta h(s)^{-1}\,ds$. -/
private theorem exists_global_phase_perturbation_ode {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / 100) :
    ∃ z : ℝ → ℝ,
      z 0 = η ∧
      ContinuousOn z (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < z t ∧ z t ≤ η) ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt z (-(z t * (123 / 100 - 6 / 5 * z t + (z t) ^ 2))) t) := by
  let h : ℝ → ℝ := fun s ↦ s * (123 / 100 - 6 / 5 * s + s ^ 2)
  have hh_bounds : ∀ s : ℝ, 0 < s → s ≤ 1 / 100 → s ≤ h s ∧ h s ≤ 2 * s := by
    intro s hs_pos hs_le
    dsimp [h]
    have hpoly_lb : 1 ≤ 123 / 100 - 6 / 5 * s + s ^ 2 := by nlinarith [sq_nonneg s]
    have hpoly_ub : 123 / 100 - 6 / 5 * s + s ^ 2 ≤ 2 := by nlinarith [sq_nonneg s]
    exact ⟨by nlinarith, by nlinarith⟩
  have hh_pos : ∀ s : ℝ, 0 < s → s ≤ 1 / 100 → 0 < h s := fun s h1 h2 ↦
    lt_of_lt_of_le h1 (hh_bounds s h1 h2).1
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hinv_contOn : ContinuousOn (fun s ↦ (h s)⁻¹) (Set.Ioc 0 (1 / 100)) :=
    hh_cont.continuousOn.inv₀ fun s hs ↦ (hh_pos s hs.1 hs.2).ne'
  have hinv_int : ∀ a b : ℝ, 0 < a → a ≤ 1 / 100 → 0 < b → b ≤ 1 / 100 →
      IntervalIntegrable (fun s ↦ (h s)⁻¹) volume a b := by
    intro a b ha1 ha2 hb1 hb2
    refine ContinuousOn.intervalIntegrable (hinv_contOn.mono ?_)
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le ha1 h1, le_trans h2 hb2⟩
    · exact ⟨lt_of_lt_of_le hb1 h1, le_trans h2 ha2⟩
  let T : ℝ → ℝ := fun x ↦ ∫ s in x..η, (h s)⁻¹
  have hT_eta : T η = 0 := intervalIntegral.integral_same
  have hT_strictAnti : StrictAntiOn T (Set.Ioc 0 η) := by
    intro a ha b hb hab
    have hsplit : ∫ s in a..η, (h s)⁻¹ =
        (∫ s in a..b, (h s)⁻¹) + ∫ s in b..η, (h s)⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hinv_int a b ha.1 (ha.2.trans hη_le) hb.1 (hb.2.trans hη_le))
        (hinv_int b η hb.1 (hb.2.trans hη_le) hη_pos hη_le)).symm
    have hpos_int : 0 < ∫ s in a..b, (h s)⁻¹ := by
      refine intervalIntegral.integral_pos hab (hinv_contOn.mono ?_)
        (fun s hs ↦ inv_nonneg.mpr (hh_pos s (lt_trans ha.1 hs.1)
          (hs.2.trans (hb.2.trans hη_le))).le)
        ⟨b, Set.right_mem_Icc.mpr hab.le, inv_pos.mpr (hh_pos b hb.1 (hb.2.trans hη_le))⟩
      intro s hs
      exact ⟨lt_of_lt_of_le ha.1 hs.1, hs.2.trans (hb.2.trans hη_le)⟩
    dsimp [T]
    linarith
  have hT_deriv : ∀ x ∈ Set.Ioc 0 η, HasDerivAt T (-(h x)⁻¹) x := by
    intro x hx
    have hx_mem : x ∈ Set.Ioo (x / 2) (1 / 50) :=
      ⟨half_lt_self hx.1, lt_of_le_of_lt (hx.2.trans hη_le) (by norm_num)⟩
    have hpos_near : ∀ s ∈ Set.Ioo (x / 2) (1 / 50), 0 < h s := by
      intro s hs
      dsimp [h]
      have hs_pos : 0 < s := lt_trans (half_pos hx.1) hs.1
      have hpoly : 0 < 123 / 100 - 6 / 5 * s + s ^ 2 := by nlinarith [hs.2, sq_nonneg s]
      exact mul_pos hs_pos hpoly
    have hmeas : StronglyMeasurableAtFilter (fun s ↦ (h s)⁻¹) (𝓝 x) volume :=
      (hh_cont.continuousOn.inv₀ fun s hs ↦ (hpos_near s hs).ne').stronglyMeasurableAtFilter
        isOpen_Ioo x hx_mem
    have hcontAt : ContinuousAt (fun s ↦ (h s)⁻¹) x :=
      hh_cont.continuousAt.inv₀ (hh_pos x hx.1 (hx.2.trans hη_le)).ne'
    exact intervalIntegral.integral_hasDerivAt_left
      (hinv_int x η hx.1 (hx.2.trans hη_le) hη_pos hη_le) hmeas hcontAt
  have hT_contOn : ContinuousOn T (Set.Ioc 0 η) :=
    fun x hx ↦ (hT_deriv x hx).continuousAt.continuousWithinAt
  have hT_surj : ∀ t : ℝ, 0 ≤ t → ∃ x ∈ Set.Ioc 0 η, T x = t := by
    intro t ht
    let x_lo : ℝ := η * Real.exp (-(2 * t + 1))
    have hxlo_pos : 0 < x_lo := mul_pos hη_pos (Real.exp_pos _)
    have hexp_lt : Real.exp (-(2 * t + 1)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    have hxlo_lt : x_lo < η := by
      dsimp [x_lo]; nlinarith
    have hT_ge : t + 1 / 2 ≤ T x_lo := by
      have hinv2_int : IntervalIntegrable (fun s : ℝ ↦ (2 : ℝ)⁻¹ * s⁻¹) volume x_lo η := by
        refine (ContinuousOn.const_mul (continuousOn_inv₀.mono ?_) _).intervalIntegrable
        intro s hs
        rw [Set.uIcc_of_le hxlo_lt.le] at hs
        exact (lt_of_lt_of_le hxlo_pos hs.1).ne'
      have hle_int : (∫ s in x_lo..η, (2 : ℝ)⁻¹ * s⁻¹) ≤ ∫ s in x_lo..η, (h s)⁻¹ := by
        refine intervalIntegral.integral_mono_on hxlo_lt.le hinv2_int
          (hinv_int x_lo η hxlo_pos (hxlo_lt.le.trans hη_le) hη_pos hη_le) fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_lt_of_le hxlo_pos hs.1
        have hs_le : s ≤ 1 / 100 := hs.2.trans hη_le
        have hhs := (hh_bounds s hs_pos hs_le).2
        have h1 : (2 * s)⁻¹ ≤ (h s)⁻¹ := inv_anti₀ (hh_pos s hs_pos hs_le) hhs
        simpa [mul_inv, mul_comm] using h1
      have hlog_eq : (∫ s in x_lo..η, (2 : ℝ)⁻¹ * s⁻¹) = t + 1 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hxlo_pos hη_pos]
        have hdiv : η / x_lo = Real.exp (2 * t + 1) := by
          dsimp [x_lo]
          rw [div_mul_eq_div_div, div_self hη_pos.ne', one_div, ← Real.exp_neg, neg_neg]
        rw [hdiv, Real.log_exp]
        ring
      dsimp [T]
      linarith
    have hmem : t ∈ Set.Icc (T η) (T x_lo) := ⟨by rw [hT_eta]; exact ht, by linarith⟩
    have hcont_sub : ContinuousOn T (Set.Icc x_lo η) :=
      hT_contOn.mono fun s hs ↦ ⟨lt_of_lt_of_le hxlo_pos hs.1, hs.2⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hxlo_lt.le hcont_sub hmem
    exact ⟨x, ⟨lt_of_lt_of_le hxlo_pos hx_mem.1, hx_mem.2⟩, hx_eq⟩
  let z : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then Classical.choose (hT_surj t ht) else η
  have hz_mem : ∀ t : ℝ, 0 ≤ t → z t ∈ Set.Ioc 0 η := by
    intro t ht
    simp only [z, ht, ↓reduceDIte]
    exact (Classical.choose_spec (hT_surj t ht)).1
  have hTz : ∀ t : ℝ, 0 ≤ t → T (z t) = t := by
    intro t ht
    simp only [z, ht, ↓reduceDIte]
    exact (Classical.choose_spec (hT_surj t ht)).2
  have hz_zero : z 0 = η := by
    have h1 : T (z 0) = T η := by rw [hTz 0 le_rfl, hT_eta]
    exact hT_strictAnti.injOn (hz_mem 0 le_rfl) ⟨hη_pos, le_rfl⟩ h1
  have hz_strictAnti : StrictAntiOn z (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have h1 := hTz t₁ ht₁
      rw [heq, hTz t₂ ht₂] at h1
      linarith
    · have h1 := hT_strictAnti (hz_mem t₁ ht₁) (hz_mem t₂ ht₂) hgt
      rw [hTz t₁ ht₁, hTz t₂ ht₂] at h1
      linarith
  have hz_contOn : ContinuousOn z (Set.Ici 0) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · let z_lo := max (η - ε / 2) (η / 2)
      have hzlo_pos : 0 < z_lo := lt_of_lt_of_le (half_pos hη_pos) (le_max_right _ _)
      have hzlo_lt : z_lo < η := max_lt (by linarith) (half_lt_self hη_pos)
      have hT_pos : 0 < T z_lo := by
        rw [← hT_eta]
        exact hT_strictAnti ⟨hzlo_pos, hzlo_lt.le⟩ ⟨hη_pos, le_rfl⟩ hzlo_lt
      refine ⟨T z_lo, hT_pos, fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at hdist
      have hzt_gt : z_lo < z t := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have h1 := hTz t ht; rw [heq] at h1; linarith
        · have h1 := hT_strictAnti (hz_mem t ht) ⟨hzlo_pos, hzlo_lt.le⟩ hlt
          rw [hTz t ht] at h1; linarith
      have hzt_le : z t ≤ η := (hz_mem t ht).2
      have hzlo_ge : η - ε / 2 ≤ z_lo := le_max_left _ _
      rw [hz_zero, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · have hzt₀_lt : z t₀ < η := by
        rw [← hz_zero]; exact hz_strictAnti le_rfl ht₀_pos.le ht₀_pos
      have hzt₀_pos : 0 < z t₀ := (hz_mem t₀ ht₀_pos.le).1
      let z_hi := min (z t₀ + ε / 2) η
      let z_lo := max (z t₀ - ε / 2) (z t₀ / 2)
      have hzhi_gt : z t₀ < z_hi := lt_min (by linarith) hzt₀_lt
      have hzhi_le : z_hi ≤ η := min_le_right _ _
      have hzlo_pos : 0 < z_lo := lt_of_lt_of_le (half_pos hzt₀_pos) (le_max_right _ _)
      have hzlo_lt : z_lo < z t₀ := max_lt (by linarith) (half_lt_self hzt₀_pos)
      have hT_hi_lt : T z_hi < t₀ := by
        rw [← hTz t₀ ht₀_pos.le]
        exact hT_strictAnti (hz_mem t₀ ht₀_pos.le) ⟨lt_trans hzt₀_pos hzhi_gt, hzhi_le⟩ hzhi_gt
      have hT_lo_gt : t₀ < T z_lo := by
        rw [← hTz t₀ ht₀_pos.le]
        exact hT_strictAnti ⟨hzlo_pos, hzlo_lt.le.trans (hz_mem t₀ ht₀_pos.le).2⟩
          (hz_mem t₀ ht₀_pos.le) hzlo_lt
      let δ := min (t₀ - T z_hi) (T z_lo - t₀)
      refine ⟨δ, lt_min (by linarith) (by linarith), fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have ht_gt : T z_hi < t := by linarith [min_le_left (t₀ - T z_hi) (T z_lo - t₀)]
      have ht_lt : t < T z_lo := by linarith [min_le_right (t₀ - T z_hi) (T z_lo - t₀)]
      have hzt_lt : z t < z_hi := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have h1 := hTz t ht; rw [← heq] at h1; linarith
        · have h1 := hT_strictAnti ⟨lt_trans hzt₀_pos hzhi_gt, hzhi_le⟩ (hz_mem t ht) hgt
          rw [hTz t ht] at h1; linarith
      have hzt_gt : z_lo < z t := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have h1 := hTz t ht; rw [heq] at h1; linarith
        · have h1 := hT_strictAnti (hz_mem t ht)
            ⟨hzlo_pos, hzlo_lt.le.trans (hz_mem t₀ ht₀_pos.le).2⟩ hlt
          rw [hTz t ht] at h1; linarith
      have hzhi_ub : z_hi ≤ z t₀ + ε / 2 := min_le_left _ _
      have hzlo_lb : z t₀ - ε / 2 ≤ z_lo := le_max_left _ _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  refine ⟨z, hz_zero, hz_contOn, hz_mem, fun t ht ↦ ?_⟩
  have hcontAt : ContinuousAt z t :=
    (hz_contOn t ht.le).continuousAt (Ici_mem_nhds ht)
  have hleft_inv : ∀ᶠ s in 𝓝 t, T (z s) = s :=
    Filter.eventually_of_mem (Ici_mem_nhds ht) fun s hs ↦ hTz s hs
  have hTd := hT_deriv (z t) (hz_mem t ht.le)
  have hne : -(h (z t))⁻¹ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (hh_pos (z t) (hz_mem t ht.le).1
      ((hz_mem t ht.le).2.trans hη_le)).ne')
  have hinv_deriv := HasDerivAt.of_local_left_inverse hcontAt hTd hne hleft_inv
  have hsimp : (-(h (z t))⁻¹)⁻¹ = -(z t * (123 / 100 - 6 / 5 * z t + (z t) ^ 2)) := by
    rw [inv_neg, inv_inv]
  rwa [hsimp] at hinv_deriv

/-- The open unit ball $B(0, 1) \subset \mathbb{R}^1$ has Lebesgue measure $2$. -/
private theorem unitBall1_volume_real :
    (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).real Set.univ = 2 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hemp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : e ⁻¹' Set.Ioo (-1 : ℝ) 1 = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext x
    have hex : e x = x 0 := rfl
    have hdist : dist x (0 : EuclideanSpace ℝ (Fin 1)) = |x 0| := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    simp only [Set.mem_preimage, Set.mem_Ioo, Metric.mem_ball, hex, hdist, abs_lt]
  rw [Measure.real, Measure.restrict_apply_univ, ← hpre,
    hemp.measure_preimage_emb e.measurableEmbedding, Real.volume_Ioo]
  norm_num

/-- Squared $L^2$ norm of a constant function in $H^1(\Omega)$ when $|\Omega| = 2$. -/
private theorem norm_sq_value_const_of_vol_two
    {Ω_open : Opens (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
    (hvol : (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))).real Set.univ = 2)
    (a : ℝ) :
    ‖TauCeti.W1p.value (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2)‖ ^ 2 = 2 * a ^ 2 := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
  rw [lp_two_norm_sq_eq_integral_sq]
  have hae : (fun x ↦ (TauCeti.W1p.value
      (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) x) ^ 2) =ᵐ[μ] fun _ ↦ a ^ 2 := by
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ a] with x hx
    rw [TauCeti.W1p.value_const, hx, Function.const_apply]
  rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, hvol]

/-- Difference of two constant functions in $H^1(\Omega)$. -/
private theorem sub_const_w1p
    {Ω_open : Opens (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
    (a b : ℝ) :
    (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) - TauCeti.W1p.const b =
      TauCeti.W1p.const (a - b) := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  filter_upwards [TauCeti.W1p.value_sub_ae
      (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) (TauCeti.W1p.const b),
    Lp.coeFn_const (2 : ℝ≥0∞) μ a, Lp.coeFn_const (2 : ℝ≥0∞) μ b,
    Lp.coeFn_const (2 : ℝ≥0∞) μ (a - b)] with x hs ha hb hab
  rw [hs, Pi.sub_apply, TauCeti.W1p.value_const, TauCeti.W1p.value_const,
    TauCeti.W1p.value_const, ha, hb, hab, Function.const_apply, Function.const_apply,
    Function.const_apply]

/-- Closed-form evaluation of the relative energy $\mathcal{E}$ on spatially constant perturbations
$(a, 0, b)$ when $|\Omega| = 2$ and $\alpha = \frac{1}{4}$, $L_c = 1$, $L_\phi = 1$. -/
private theorem relativeEnergy_const_of_vol_two
    {Ω_open : Opens (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
    (hvol : (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))).real Set.univ = 2)
    (F : ℝ → ℝ) (φ_bar a b : ℝ) :
    relativeEnergy Ω_open 1 1 1 1 (1 / 4) 1 1 F φ_bar
      (TauCeti.W1p.const a) (TauCeti.W1p.const 0) (TauCeti.W1p.const b) =
      a ^ 2 + b ^ 2 + 2 * residualPotentialG F φ_bar b - (1 / 2) * (a * b) := by
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
  rw [relativeEnergy_def, norm_sq_value_const_of_vol_two hvol a,
    norm_sq_value_const_of_vol_two hvol 0, norm_sq_value_const_of_vol_two hvol b,
    TauCeti.W1p.gradient_const, norm_zero]
  have hG_int : (∫ x in Ω_open, residualPotentialG F φ_bar
      (TauCeti.W1p.value (TauCeti.W1p.const b : TauCeti.W1p volume Ω_open 2) x)) =
      2 * residualPotentialG F φ_bar b := by
    have hae : (fun x ↦ residualPotentialG F φ_bar
        (TauCeti.W1p.value (TauCeti.W1p.const b : TauCeti.W1p volume Ω_open 2) x)) =ᵐ[μ]
        fun _ ↦ residualPotentialG F φ_bar b := by
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ b] with x hx
      rw [TauCeti.W1p.value_const, hx, Function.const_apply]
    rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, hvol]
  have hcross : (∫ x in Ω_open,
      TauCeti.W1p.value (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) x *
      TauCeti.W1p.value (TauCeti.W1p.const b : TauCeti.W1p volume Ω_open 2) x) = 2 * (a * b) := by
    have hae : (fun x ↦
        TauCeti.W1p.value (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) x *
        TauCeti.W1p.value (TauCeti.W1p.const b : TauCeti.W1p volume Ω_open 2) x) =ᵐ[μ]
        fun _ ↦ a * b := by
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ a,
        Lp.coeFn_const (2 : ℝ≥0∞) μ b] with x hx1 hx2
      rw [TauCeti.W1p.value_const, TauCeti.W1p.value_const, hx1, hx2,
        Function.const_apply, Function.const_apply]
    rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, hvol]
  have hcross0 : (∫ x in Ω_open,
      TauCeti.W1p.value (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) x *
      TauCeti.W1p.value (TauCeti.W1p.const 0 : TauCeti.W1p volume Ω_open 2) x) = 0 := by
    have hae : (fun x ↦
        TauCeti.W1p.value (TauCeti.W1p.const a : TauCeti.W1p volume Ω_open 2) x *
        TauCeti.W1p.value (TauCeti.W1p.const 0 : TauCeti.W1p volume Ω_open 2) x) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (0 : ℝ)] with x hx
      rw [TauCeti.W1p.value_const, TauCeti.W1p.value_const, hx, Function.const_apply, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  rw [hG_int, hcross, hcross0]
  ring

/-- Spatially homogeneous weak Neumann solution witness on any finite-measure open domain
$\Omega \subset \mathbb{R}^1$, built from the global phase-perturbation ODE trajectory `z`. -/
private theorem refutation_solution_witness
    {Ω_open : Opens (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
    {η 𝒯 : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 100)
    {z : ℝ → ℝ} (hz0 : z 0 = η)
    (hz_cont : ContinuousOn z (Set.Ici 0))
    (hz_mem : ∀ t : ℝ, 0 ≤ t → 0 < z t ∧ z t ≤ η)
    (hz_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt z (-(z t * (123 / 100 - 6 / 5 * z t + (z t) ^ 2))) t) :
    let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
    let K_d : ℝ → ℝ := arrheniusKd (108 / 125) 1 1
    let K_r : ℝ → ℝ := arrheniusKr (17 / 125) 1 1
    let φ_val : ℝ → ℝ := fun s ↦ 1 / 10 + z s
    let θ_val : ℝ → ℝ := fun s ↦ 1 + (1 / 4) * (z s - η)
    let g_val : ℝ → ℝ := fun s ↦ -(z s * (123 / 100 - 6 / 5 * z s + (z s) ^ 2))
    let θ : ℝ → TauCeti.W1p volume Ω_open 2 := fun s ↦ TauCeti.W1p.const (θ_val s)
    let c : ℝ → TauCeti.W1p volume Ω_open 2 := fun _ ↦ TauCeti.W1p.const (17 / 125)
    let φ : ℝ → TauCeti.W1p volume Ω_open 2 := fun s ↦ TauCeti.W1p.const (φ_val s)
    let dt_θ : ℝ → Lp ℝ 2 μ := fun s ↦ (memLp_const ((1 / 4) * g_val s)).toLp _
    let dt_c : ℝ → Lp ℝ 2 μ := fun _ ↦ (memLp_const (0 : ℝ)).toLp _
    let dt_φ : ℝ → Lp ℝ 2 μ := fun s ↦ (memLp_const (g_val s)).toLp _
    HasThermalSourceBounds (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) 𝒯
      (fun t x ↦ (0 : ℝ) + (1 / 4) * 1 * dt_c t x + (1 / 4) * 1 * dt_φ t x) ∧
    HasAdmissibleInitialData Ω_open (fun _ ↦ θ_val 0) (c 0) (φ 0) ∧
    HasStabilityHypotheses Ω_open 1 1 1 1 1 1 1 1 (1 / 4) 1 1 1 1
      (doubleWellFSecondDeriv (1 / 10) / 4) K_d K_r doubleWellF (fun _ _ ↦ 0)
      (fun _ ↦ θ_val 0) 1 (17 / 125) (1 / 10) ∧
    IsThermoReactionPhaseSolution Ω_open 1 1 1 1 1 1 1 1 (1 / 4) 1 1
      (fun _ ↦ 1) K_d K_r doubleWellF (fun _ _ ↦ 0) (fun _ ↦ θ_val 0) (c 0) (φ 0) 𝒯
      θ c φ dt_θ dt_c dt_φ ∧
    (∀ t ∈ Set.Icc 0 𝒯,
      ∀ᵐ x ∂μ,
        InAdmissibleDomain (TauCeti.W1p.value (θ t) x)
          (TauCeti.W1p.value (c t) x) (TauCeti.W1p.value (φ t) x)) := by
  intro μ K_d K_r φ_val θ_val g_val θ c φ dt_θ dt_c dt_φ
  have hF_deriv_eq : deriv doubleWellF = doubleWellFDeriv := by
    ext y; exact (hasDerivAt_doubleWellF y).deriv
  have hF2_val : deriv (deriv doubleWellF) (1 / 10 : ℝ) = 23 / 100 := by
    rw [hF_deriv_eq, (hasDerivAt_doubleWellFDeriv (1 / 10 : ℝ)).deriv, doubleWellFSecondDeriv_def]
    norm_num
  have hz_cont_Icc : ContinuousOn z (Set.Icc 0 𝒯) := hz_cont.mono fun _ hs ↦ hs.1
  have hφ_cont : ContinuousOn φ_val (Set.Icc 0 𝒯) := continuousOn_const.add hz_cont_Icc
  have hθ_cont : ContinuousOn θ_val (Set.Icc 0 𝒯) :=
    continuousOn_const.add (continuousOn_const.mul (hz_cont_Icc.sub continuousOn_const))
  have hsol_θ : IsWeakNeumannEvolution Ω_open (1 * 1)
      (fun _ _ ↦ (1 : ℝ))
      (fun t x ↦ (0 : ℝ) + (1 / 4) * 1 * dt_c t x + (1 / 4) * 1 * dt_φ t x)
      (fun _ ↦ θ_val 0) 𝒯 θ dt_θ := by
    refine isWeakNeumannEvolution_const_nonneg_refute hθ_cont ?_ ?_ ?_
    · intro t ht
      dsimp [θ_val, g_val]
      exact ((hz_deriv t ht.1).sub_const η).const_mul (1 / 4) |>.const_add 1
    · intro t ht
      have hz_t := hz_mem t ht.1
      dsimp [θ_val]; linarith only [hz_t.1, hη_le]
    · intro t _
      filter_upwards [(memLp_const (g_val t)).coeFn_toLp,
        (memLp_const (0 : ℝ)).coeFn_toLp] with x hx hxc
      rw [hx, hxc]; ring
  have hsol_c : IsWeakNeumannEvolution Ω_open 1 (fun _ _ ↦ 1)
      (fun t x ↦
        -1 * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
          1 * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x))
      (TauCeti.W1p.value (c 0)) 𝒯 c dt_c := by
    have haux : IsWeakNeumannEvolution Ω_open 1 (fun _ _ ↦ 1)
        (fun t x ↦
          -1 * K_d (TauCeti.W1p.value (θ t) x) * TauCeti.W1p.value (c t) x +
            1 * K_r (TauCeti.W1p.value (θ t) x) * (1 - TauCeti.W1p.value (c t) x))
        (fun _ ↦ (17 / 125 : ℝ)) 𝒯 c dt_c := by
      refine isWeakNeumannEvolution_const_nonneg_refute continuousOn_const
        (fun t _ ↦ hasDerivAt_const t (17 / 125 : ℝ)) (fun _ _ ↦ by norm_num) ?_
      intro t _
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (17 / 125 : ℝ),
        Lp.coeFn_const (2 : ℝ≥0∞) μ (θ_val t)] with x hx hθx
      dsimp [c, θ]; rw [TauCeti.W1p.value_const, TauCeti.W1p.value_const, hx, hθx,
        Function.const_apply, Function.const_apply]
      dsimp [K_d, K_r]; rw [arrheniusKd_def, arrheniusKr_def]; ring
    exact ⟨EventuallyEq.rfl, haux.2⟩
  have hsol_φ : IsWeakNeumannEvolution Ω_open 1 (fun _ _ ↦ 1 ^ 2)
      (fun t x ↦
        1 * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
          deriv doubleWellF (TauCeti.W1p.value (φ t) x))
      (TauCeti.W1p.value (φ 0)) 𝒯 φ dt_φ := by
    have haux : IsWeakNeumannEvolution Ω_open 1 (fun _ _ ↦ 1 ^ 2)
        (fun t x ↦
          1 * (TauCeti.W1p.value (c t) x - TauCeti.W1p.value (φ t) x) -
            deriv doubleWellF (TauCeti.W1p.value (φ t) x))
        (fun _ ↦ φ_val 0) 𝒯 φ dt_φ := by
      refine isWeakNeumannEvolution_const_nonneg_refute hφ_cont ?_ ?_ ?_
      · intro t ht
        dsimp [φ_val, g_val]
        exact (hz_deriv t ht.1).const_add (1 / 10 : ℝ)
      · intro t ht
        dsimp [φ_val]; linarith only [(hz_mem t ht.1).1]
      · intro t _
        filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (17 / 125 : ℝ),
          Lp.coeFn_const (2 : ℝ≥0∞) μ (φ_val t)] with x hc_x hφ_x
        dsimp [c, φ, φ_val, g_val]
        rw [TauCeti.W1p.value_const, TauCeti.W1p.value_const, hc_x, hφ_x,
          Function.const_apply, Function.const_apply, hF_deriv_eq, doubleWellFDeriv_def]
        ring
    exact ⟨EventuallyEq.rfl, haux.2⟩
  refine ⟨?_, ?_, ?_, ⟨hsol_θ, hsol_c, hsol_φ⟩, ?_⟩
  · refine ⟨1, 1, zero_le_one, zero_le_one, fun t ht ↦ ?_⟩
    filter_upwards [(memLp_const (g_val t)).coeFn_toLp,
      (memLp_const (0 : ℝ)).coeFn_toLp] with x hx hxc
    have hzt := hz_mem t ht.1.le
    have hg_neg : -(2 * η) ≤ g_val t ∧ g_val t ≤ 0 := by
      dsimp [g_val]
      have hpoly_lb : 1 ≤ 123 / 100 - 6 / 5 * z t + (z t) ^ 2 := by nlinarith [sq_nonneg (z t)]
      have hpoly_ub : 123 / 100 - 6 / 5 * z t + (z t) ^ 2 ≤ 2 := by
        nlinarith [sq_nonneg (z t), hzt.2, hη_le]
      exact ⟨by nlinarith [hzt.1, hzt.2], by nlinarith [hzt.1]⟩
    have hval : (0 : ℝ) + (1 / 4) * 1 * dt_c t x + (1 / 4) * 1 * dt_φ t x =
        (1 / 4) * g_val t := by
      have hdt : dt_φ t x = g_val t := hx
      have hdtc : dt_c t x = 0 := hxc
      rw [hdt, hdtc]; ring
    rw [hval, abs_le]
    exact ⟨by linarith only [hg_neg.1, hη_le], by linarith only [hg_neg.1, hη_le],
      by linarith only [hg_neg.2]⟩
  · refine ⟨memLp_const (θ_val 0), ⟨1, 1, zero_lt_one, Eventually.of_forall fun _ ↦ ?_⟩, ?_, ?_⟩
    · simp only [θ_val, hz0, sub_self, mul_zero, add_zero]; norm_num
    · filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (17 / 125 : ℝ)] with x hx
      dsimp [c]; rw [TauCeti.W1p.value_const, hx, Function.const_apply]; norm_num
    · filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (φ_val 0)] with x hx
      dsimp [φ]; rw [TauCeti.W1p.value_const, hx, Function.const_apply]
      dsimp [φ_val]; rw [hz0]
      exact ⟨by linarith only [hη_pos], by linarith only [hη_le]⟩
  · refine ⟨fun _ _ ↦ rfl, ?_, hF2_val.symm ▸ by norm_num, ?_, ?_⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
      · dsimp [K_d, K_r]; rw [reactionRate_def, arrheniusKd_def, arrheniusKr_def]; ring
      · rw [hF_deriv_eq, doubleWellFDeriv_def]; norm_num
    · have h0 : θ_val 0 - 1 = 0 := by simp [θ_val, hz0]
      simp [h0]
    · rw [isBelowCouplingThreshold_iff, doubleWellFSecondDeriv_def]; norm_num
  · intro t ht
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (θ_val t),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (17 / 125 : ℝ),
      Lp.coeFn_const (2 : ℝ≥0∞) μ (φ_val t)] with x hθx hcx hφx
    dsimp [θ, c, φ]
    rw [TauCeti.W1p.value_const, TauCeti.W1p.value_const, TauCeti.W1p.value_const,
      hθx, hcx, hφx, Function.const_apply, Function.const_apply, Function.const_apply,
      inAdmissibleDomain_iff]
    have hzt := hz_mem t ht.1
    dsimp [θ_val, φ_val]
    exact ⟨by linarith only [hzt.1, hη_le], by norm_num, by norm_num,
      by linarith only [hzt.1], by linarith only [hzt.2, hη_le]⟩

/-- Quantitative refutation inequalities for the spatially homogeneous perturbation trajectory on
any finite-measure open domain $\Omega \subset \mathbb{R}^1$ with $|\Omega| = 2$: initial
smallness $\le \delta$, failure of exponential decay of $\mathcal{E}$, failure of
$C e^{-\kappa \mathcal{T}}$ norm decay, and non-vanishing thermal mean on $(0, \mathcal{T}]$. -/
private theorem refutation_energy_estimates
    {Ω_open : Opens (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
    (hvol_eq : (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))).real Set.univ = 2)
    {δ κ C η 𝒯 : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 100) (hη_le_δ : η ≤ δ / 2)
    (h𝒯_eq : 𝒯 = Real.log (max 64 (17 * C / η ^ 2 + 1)) / κ)
    {z : ℝ → ℝ} (hz0 : z 0 = η)
    (hz_cont : ContinuousOn z (Set.Ici 0))
    (hz_mem : ∀ t : ℝ, 0 ≤ t → 0 < z t ∧ z t ≤ η)
    (hz_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt z (-(z t * (123 / 100 - 6 / 5 * z t + (z t) ^ 2))) t) :
    let φ_val : ℝ → ℝ := fun s ↦ 1 / 10 + z s
    let θ_val : ℝ → ℝ := fun s ↦ 1 + (1 / 4) * (z s - η)
    let θ : ℝ → TauCeti.W1p volume Ω_open 2 := fun s ↦ TauCeti.W1p.const (θ_val s)
    let c : ℝ → TauCeti.W1p volume Ω_open 2 := fun _ ↦ TauCeti.W1p.const (17 / 125)
    let φ : ℝ → TauCeti.W1p volume Ω_open 2 := fun s ↦ TauCeti.W1p.const (φ_val s)
    let u₀ := θ 0 - (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2)
    let v₀ := c 0 - (TauCeti.W1p.const (17 / 125 : ℝ) : TauCeti.W1p volume Ω_open 2)
    let w₀ := φ 0 - (TauCeti.W1p.const (1 / 10 : ℝ) : TauCeti.W1p volume Ω_open 2)
    let u𝒯 := θ 𝒯 - (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω_open 2)
    let v𝒯 := c 𝒯 - (TauCeti.W1p.const (17 / 125 : ℝ) : TauCeti.W1p volume Ω_open 2)
    let w𝒯 := φ 𝒯 - (TauCeti.W1p.const (1 / 10 : ℝ) : TauCeti.W1p volume Ω_open 2)
    ‖TauCeti.W1p.value u₀‖ + ‖TauCeti.W1p.value v₀‖ +
      Real.sqrt (‖TauCeti.W1p.value w₀‖ ^ 2 + ‖TauCeti.W1p.gradient w₀‖ ^ 2) ≤ δ ∧
    relativeEnergy Ω_open 1 1 1 1 (1 / 4) 1 1 doubleWellF (1 / 10) u₀ v₀ w₀ *
        Real.exp (-κ * 𝒯) <
      relativeEnergy Ω_open 1 1 1 1 (1 / 4) 1 1 doubleWellF (1 / 10) u𝒯 v𝒯 w𝒯 ∧
    C * Real.exp (-κ * 𝒯) <
      ‖TauCeti.W1p.value u𝒯‖ ^ 2 + ‖TauCeti.W1p.value v𝒯‖ ^ 2 +
        (‖TauCeti.W1p.value w𝒯‖ ^ 2 + ‖TauCeti.W1p.gradient w𝒯‖ ^ 2) ∧
    (∀ t ∈ Set.Ioc 0 𝒯,
      (∫ x in Ω_open, (TauCeti.W1p.value (θ t) x - 1)) ≠ 0) := by
  intro φ_val θ_val θ c φ u₀ v₀ w₀ u𝒯 v𝒯 w𝒯
  let μ := volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))
  have hF_deriv_eq : deriv doubleWellF = doubleWellFDeriv := by
    ext y; exact (hasDerivAt_doubleWellF y).deriv
  let M_ratio : ℝ := max 64 (17 * C / η ^ 2 + 1)
  have hM_gt1 : 1 < M_ratio := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 64) (le_max_left _ _)
  have h𝒯_pos : 0 < 𝒯 := h𝒯_eq ▸ div_pos (Real.log_pos hM_gt1) hκ
  have hexp_val : Real.exp (-κ * 𝒯) = M_ratio⁻¹ := by
    have harg : -κ * 𝒯 = -Real.log M_ratio := by
      rw [h𝒯_eq, neg_mul, mul_div_cancel₀ _ hκ.ne']
    rw [harg, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hM_gt1)]
  have hu0_eq : u₀ = TauCeti.W1p.const (0 : ℝ) := by
    dsimp [u₀, θ]; rw [sub_const_w1p]; simp [θ_val, hz0]
  have hv0_eq : v₀ = TauCeti.W1p.const (0 : ℝ) := by
    dsimp [v₀, c]; rw [sub_const_w1p, sub_self]
  have hw0_eq : w₀ = TauCeti.W1p.const η := by
    dsimp [w₀, φ]; rw [sub_const_w1p]; simp [φ_val, hz0]
  have hu𝒯_eq : u𝒯 = TauCeti.W1p.const ((1 / 4) * (z 𝒯 - η)) := by
    dsimp [u𝒯, θ]; rw [sub_const_w1p]; simp [θ_val]
  have hv𝒯_eq : v𝒯 = TauCeti.W1p.const (0 : ℝ) := by
    dsimp [v𝒯, c]; rw [sub_const_w1p, sub_self]
  have hw𝒯_eq : w𝒯 = TauCeti.W1p.const (z 𝒯) := by
    dsimp [w𝒯, φ]; rw [sub_const_w1p]; simp [φ_val]
  have hnorm0_val : ‖TauCeti.W1p.value
      (TauCeti.W1p.const (0 : ℝ) : TauCeti.W1p volume Ω_open 2)‖ = 0 := by
    have hsq := norm_sq_value_const_of_vol_two hvol_eq 0
    simp only [zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at hsq
    exact hsq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu0_eq, hv0_eq, hw0_eq, hnorm0_val, TauCeti.W1p.gradient_const, norm_zero,
      norm_sq_value_const_of_vol_two hvol_eq η]
    have hsqrt_le : Real.sqrt (2 * η ^ 2 + 0 ^ 2) ≤ 2 * η := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq : 0 ≤ η ^ 2 := sq_nonneg η
      linarith only [hsq]
    linarith only [hsqrt_le, hη_le_δ]
  · rw [hu0_eq, hv0_eq, hw0_eq, hu𝒯_eq, hv𝒯_eq, hw𝒯_eq, hexp_val,
      relativeEnergy_const_of_vol_two hvol_eq doubleWellF (1 / 10) 0 η,
      relativeEnergy_const_of_vol_two hvol_eq doubleWellF (1 / 10) ((1 / 4) * (z 𝒯 - η)) (z 𝒯)]
    have hG0_ub : residualPotentialG doubleWellF (1 / 10) η ≤ (1 / 2) * η ^ 2 := by
      rw [residualPotentialG_def, hF_deriv_eq, doubleWellF_def, doubleWellF_def,
        doubleWellFDeriv_def]
      have h1 : (1 / 4 : ℝ) * (1 / 10 + η) ^ 2 * (1 - (1 / 10 + η)) ^ 2 -
          1 / 4 * (1 / 10) ^ 2 * (1 - 1 / 10) ^ 2 -
          1 / 2 * (1 / 10) * (1 - 1 / 10) * (1 - 2 * (1 / 10)) * η =
          η ^ 2 * (23 / 200 - 2 / 5 * η + 1 / 4 * η ^ 2) := by ring
      rw [h1]
      have hpoly : 23 / 200 - 2 / 5 * η + 1 / 4 * η ^ 2 ≤ 1 / 2 := by
        have hsq : η ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
          nlinarith only [hη_pos, hη_le]
        linarith only [hη_pos, hsq]
      exact mul_le_mul_of_nonneg_left hpoly (sq_nonneg η) |>.trans_eq (mul_comm _ _)
    have hG𝒯_nn : 0 ≤ residualPotentialG doubleWellF (1 / 10) (z 𝒯) := by
      rw [residualPotentialG_def, hF_deriv_eq, doubleWellF_def, doubleWellF_def,
        doubleWellFDeriv_def]
      have h1 : (1 / 4 : ℝ) * (1 / 10 + z 𝒯) ^ 2 * (1 - (1 / 10 + z 𝒯)) ^ 2 -
          1 / 4 * (1 / 10) ^ 2 * (1 - 1 / 10) ^ 2 -
          1 / 2 * (1 / 10) * (1 - 1 / 10) * (1 - 2 * (1 / 10)) * z 𝒯 =
          (z 𝒯) ^ 2 * (23 / 200 - 2 / 5 * z 𝒯 + 1 / 4 * (z 𝒯) ^ 2) := by ring
      rw [h1]
      have hz𝒯 := hz_mem 𝒯 h𝒯_pos.le
      have hsq : 0 ≤ (z 𝒯) ^ 2 := sq_nonneg (z 𝒯)
      have hpoly : 0 ≤ 23 / 200 - 2 / 5 * z 𝒯 + 1 / 4 * (z 𝒯) ^ 2 := by
        linarith only [hsq, hz𝒯.2, hη_le]
      exact mul_nonneg hsq hpoly
    have hE0_ub : (0 : ℝ) ^ 2 + η ^ 2 + 2 * residualPotentialG doubleWellF (1 / 10) η -
        1 / 2 * (0 * η) ≤ 2 * η ^ 2 := by linarith only [hG0_ub]
    have hE𝒯_id : ((1 / 4) * (z 𝒯 - η)) ^ 2 + (z 𝒯) ^ 2 -
        1 / 2 * ((1 / 4) * (z 𝒯 - η) * z 𝒯) = η ^ 2 / 16 + (15 / 16) * (z 𝒯) ^ 2 := by ring
    have hE𝒯_lb : η ^ 2 / 16 ≤ ((1 / 4) * (z 𝒯 - η)) ^ 2 + (z 𝒯) ^ 2 +
        2 * residualPotentialG doubleWellF (1 / 10) (z 𝒯) -
        1 / 2 * ((1 / 4) * (z 𝒯 - η) * z 𝒯) := by
      have hsq : 0 ≤ (15 / 16 : ℝ) * (z 𝒯) ^ 2 := by positivity
      linarith only [hE𝒯_id, hG𝒯_nn, hsq]
    have hinv_le : M_ratio⁻¹ ≤ 1 / 64 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (le_max_left _ _)
    have hM_pos : 0 < M_ratio⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hM_gt1)
    have hprod : ((0 : ℝ) ^ 2 + η ^ 2 + 2 * residualPotentialG doubleWellF (1 / 10) η -
        1 / 2 * (0 * η)) * M_ratio⁻¹ ≤ (2 * η ^ 2) * (1 / 64) :=
      (mul_le_mul_of_nonneg_right hE0_ub hM_pos.le).trans
        (mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 2 * η ^ 2))
    have hηsq_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
    linarith only [hprod, hE𝒯_lb, hηsq_pos]
  · rw [hu𝒯_eq, hv𝒯_eq, hw𝒯_eq, norm_sq_value_const_of_vol_two hvol_eq ((1 / 4) * (z 𝒯 - η)),
      norm_sq_value_const_of_vol_two hvol_eq 0, norm_sq_value_const_of_vol_two hvol_eq (z 𝒯),
      TauCeti.W1p.gradient_const, norm_zero, hexp_val]
    have hlb_id : 2 * ((1 / 4) * (z 𝒯 - η)) ^ 2 + 2 * 0 ^ 2 + (2 * (z 𝒯) ^ 2 + 0 ^ 2) -
        (2 / 17 : ℝ) * η ^ 2 = (1 / 136 : ℝ) * (17 * z 𝒯 - η) ^ 2 := by ring
    have hlb_norm : (2 / 17 : ℝ) * η ^ 2 ≤
        2 * ((1 / 4) * (z 𝒯 - η)) ^ 2 + 2 * 0 ^ 2 + (2 * (z 𝒯) ^ 2 + 0 ^ 2) := by
      have hsq : 0 ≤ (1 / 136 : ℝ) * (17 * z 𝒯 - η) ^ 2 := by positivity
      linarith only [hlb_id, hsq]
    have hM_geC : 17 * C / η ^ 2 + 1 ≤ M_ratio := le_max_right _ _
    have hηsq_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
    have hC_lt : C * M_ratio⁻¹ < (2 / 17 : ℝ) * η ^ 2 := by
      rw [mul_inv_lt_iff₀ (lt_trans zero_lt_one hM_gt1)]
      have hmul : (2 / 17 : ℝ) * η ^ 2 * (17 * C / η ^ 2 + 1) ≤
          (2 / 17 : ℝ) * η ^ 2 * M_ratio :=
        mul_le_mul_of_nonneg_left hM_geC (by positivity)
      have hsimp : (2 / 17 : ℝ) * η ^ 2 * (17 * C / η ^ 2 + 1) =
          2 * C + (2 / 17) * η ^ 2 := by
        field_simp [hηsq_pos.ne']
      linarith only [hmul, hsimp, hC, hηsq_pos]
    linarith only [hC_lt, hlb_norm]
  · intro t ht
    have hz_lt : z t < η := by
      have hcont_sub : ContinuousOn z (Set.Icc 0 t) :=
        hz_cont.mono fun _ (hs : _ ∈ Set.Icc 0 t) ↦ hs.1
      let g_val : ℝ → ℝ := fun s ↦ -(z s * (123 / 100 - 6 / 5 * z s + (z s) ^ 2))
      have hderiv_sub : ∀ s ∈ Set.Ioo 0 t, HasDerivAt z (g_val s) s :=
        fun s hs ↦ hz_deriv s hs.1
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
        exists_hasDerivAt_eq_slope z g_val ht.1 hcont_sub hderiv_sub
      have hξ_z := hz_mem ξ hξ_mem.1.le
      have hg_neg : g_val ξ < 0 := by
        dsimp [g_val]
        have hpoly : 1 ≤ 123 / 100 - 6 / 5 * z ξ + (z ξ) ^ 2 := by
          have hsq : 0 ≤ (z ξ) ^ 2 := sq_nonneg (z ξ)
          linarith only [hsq, hξ_z.2, hη_le]
        nlinarith only [hξ_z.1, hpoly]
      rw [eq_div_iff (sub_ne_zero.mpr ht.1.ne'), hz0] at hξ_eq
      nlinarith only [ht.1, hξ_eq, hg_neg]
    have hae : (fun x ↦ TauCeti.W1p.value (θ t) x - 1) =ᵐ[μ]
        fun _ ↦ (1 / 4) * (z t - η) := by
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μ (θ_val t)] with x hx
      dsimp [θ, θ_val]
      rw [TauCeti.W1p.value_const, hx, Function.const_apply]
      ring
    rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, hvol_eq]
    linarith only [hz_lt]

/-- **Formal Refutation of Theorem 4.3 (`\label{thm:stability}`, `english_version_trp.tex`,
lines 790–807)**: Under **all** standing and local hypotheses `(H1)`–`(H10)` on the connected
bounded $C^{1,1}$ ball $\Omega = B(0, 1) \subset \mathbb{R}^1$ (`TauCeti.PDE.isC11Domain_ball`)
with $k \equiv 1$, Arrhenius kinetics `arrheniusKd`/`arrheniusKr`, double-well potential
`doubleWellF`, $\alpha = \frac{1}{4} < \alpha_0$ (with literal `alphaThreshold` and strictly
positive $L_c = 1$, $L_\phi = 1$), and interior equilibrium
$(\bar\theta, \bar c, \bar\phi) = (1, \frac{17}{125}, \frac{1}{10})$, for **every**
$\delta > 0$, $\kappa > 0$, and $C > 0$, there exists a horizon $\mathcal{T} > 0$, admissible
initial data $(\theta_0, c_0, \phi_0)$, and a genuine weak Neumann solution $(\theta, c, \phi)$
(`IsThermoReactionPhaseSolution`) satisfying `(H5)`–`(H10)`, domain invariance $\mathcal{D}$, and
the literal initial perturbation smallness
$$\|u_0\|_{L^2(\Omega)} + \|v_0\|_{L^2(\Omega)} + \|w_0\|_{H^1(\Omega)} \le \delta,$$
such that at $t = \mathcal{T}$:
1. $\mathcal{E}(\mathcal{T}) > \mathcal{E}(0)\,e^{-\kappa \mathcal{T}}$ (refuting
   `\eqref{eq:energy}` decay at line 799),
2. $\|u(\mathcal{T})\|_{L^2}^2 + \|v(\mathcal{T})\|_{L^2}^2 + \|w(\mathcal{T})\|_{H^1}^2 >
   C\,e^{-\kappa \mathcal{T}}$ (refuting exponential convergence to $(\bar\theta, \bar c, \bar\phi)$
   at lines 803–806), and
3. $\int_\Omega u(t)\,dx \ne 0$ for all $t \in (0, \mathcal{T}]$ (refuting Step 6 thermal-mean
   conservation at line 1029). -/
theorem theorem43_local_asymptotic_stability_false :
    ∃ (Ω_open : Opens (EuclideanSpace ℝ (Fin 1)))
      (k K_d K_r F : ℝ → ℝ)
      (θ_bar c_bar φ_bar m_F : ℝ),
      TauCeti.PDE.IsC11Domain zero_lt_one (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsPreconnected (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      HasConductivityBounds k ∧
      (∀ s : ℝ, 1 ≤ k s ∧ k s ≤ 1) ∧
      HasKineticRateBounds K_d K_r ∧
      IsDoubleWellPotential F ∧
      HasPositiveParameters 1 1 1 1 1 1 1 1 (1 / 4) 1 1 ∧
      0 < m_F ∧
      (1 / 4 : ℝ) < alphaThreshold 1 1 1 1 1 1 1 m_F 1 1 ∧
      (∃ δ_F > 0, ∀ z : ℝ, |z| ≤ δ_F →
        m_F * z ^ 2 ≤ residualPotentialG F φ_bar z ∧
          2 * m_F * z ^ 2 ≤ (deriv F (φ_bar + z) - deriv F φ_bar) * z) ∧
      InAdmissibleDomain θ_bar c_bar φ_bar ∧
      ∀ [IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))]
        (δ κ C : ℝ), 0 < δ → 0 < κ → 0 < C →
        ∃ (𝒯 : ℝ)
          (θ₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
          (c₀ φ₀ : TauCeti.W1p volume Ω_open 2)
          (θ c φ : ℝ → TauCeti.W1p volume Ω_open 2)
          (dt_θ dt_c dt_φ :
            ℝ → Lp ℝ 2 (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))))),
          0 < 𝒯 ∧
          HasThermalSourceBounds (Ω_open : Set (EuclideanSpace ℝ (Fin 1))) 𝒯
            (fun t x ↦ (0 : ℝ) + (1 / 4) * 1 * dt_c t x + (1 / 4) * 1 * dt_φ t x) ∧
          HasAdmissibleInitialData Ω_open θ₀ c₀ φ₀ ∧
          HasStabilityHypotheses Ω_open 1 1 1 1 1 1 1 1 (1 / 4) 1 1 1 1 m_F
            K_d K_r F (fun _ _ ↦ 0) θ₀ θ_bar c_bar φ_bar ∧
          IsThermoReactionPhaseSolution Ω_open 1 1 1 1 1 1 1 1 (1 / 4) 1 1
            k K_d K_r F (fun _ _ ↦ 0) θ₀ c₀ φ₀ 𝒯 θ c φ dt_θ dt_c dt_φ ∧
          (∀ t ∈ Set.Icc 0 𝒯,
            ∀ᵐ x ∂volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1))),
              InAdmissibleDomain (TauCeti.W1p.value (θ t) x)
                (TauCeti.W1p.value (c t) x) (TauCeti.W1p.value (φ t) x)) ∧
          (let u₀ := θ 0 - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
           let v₀ := c 0 - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
           let w₀ := φ 0 - (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2)
           let u𝒯 := θ 𝒯 - (TauCeti.W1p.const θ_bar : TauCeti.W1p volume Ω_open 2)
           let v𝒯 := c 𝒯 - (TauCeti.W1p.const c_bar : TauCeti.W1p volume Ω_open 2)
           let w𝒯 := φ 𝒯 - (TauCeti.W1p.const φ_bar : TauCeti.W1p volume Ω_open 2)
           ‖TauCeti.W1p.value u₀‖ + ‖TauCeti.W1p.value v₀‖ +
             Real.sqrt (‖TauCeti.W1p.value w₀‖ ^ 2 + ‖TauCeti.W1p.gradient w₀‖ ^ 2) ≤ δ ∧
           relativeEnergy Ω_open 1 1 1 1 (1 / 4) 1 1 F φ_bar u₀ v₀ w₀ * Real.exp (-κ * 𝒯) <
             relativeEnergy Ω_open 1 1 1 1 (1 / 4) 1 1 F φ_bar u𝒯 v𝒯 w𝒯 ∧
           C * Real.exp (-κ * 𝒯) <
             ‖TauCeti.W1p.value u𝒯‖ ^ 2 + ‖TauCeti.W1p.value v𝒯‖ ^ 2 +
               (‖TauCeti.W1p.value w𝒯‖ ^ 2 + ‖TauCeti.W1p.gradient w𝒯‖ ^ 2) ∧
           (∀ t ∈ Set.Ioc 0 𝒯,
             (∫ x in Ω_open, (TauCeti.W1p.value (θ t) x - θ_bar)) ≠ 0)) := by
  let Ω_open : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hF_deriv_eq : deriv doubleWellF = doubleWellFDeriv := by
    ext y; exact (hasDerivAt_doubleWellF y).deriv
  have hK : HasKineticRateBounds (arrheniusKd (108 / 125) 1 1) (arrheniusKr (17 / 125) 1 1) :=
    arrhenius_hasKineticRateBounds (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
  have hmF_pos : 0 < doubleWellFSecondDeriv (1 / 10) / 4 := by
    rw [doubleWellFSecondDeriv_def]; norm_num
  have hα_lt : (1 / 4 : ℝ) <
      alphaThreshold 1 1 1 1 1 1 1 (doubleWellFSecondDeriv (1 / 10) / 4) 1 1 := by
    have hmF_val : doubleWellFSecondDeriv (1 / 10) / 4 = 23 / 400 := by
      rw [doubleWellFSecondDeriv_def]; norm_num
    rw [hmF_val, alphaThreshold_def]
    have hsqrt2_lt : Real.sqrt 2 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h1 : (1 / 4 : ℝ) < Real.sqrt (1 * 1) / (Real.sqrt 2 * 1) := by
      rw [mul_one, Real.sqrt_one, mul_one, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    have h2 : (1 / 4 : ℝ) <
        Real.sqrt (1 * 1 * (2 * (23 / 400) + 1)) / (Real.sqrt 2 * 1) := by
      rw [mul_one, mul_one, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsqrt_ge : 1 ≤ Real.sqrt (2 * (23 / 400) + 1) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith
    have h3 : (1 / 4 : ℝ) < 1 * 1 * Real.sqrt (1 * 1) / (2 * 1 * 1) := by norm_num
    have h4 : (1 / 4 : ℝ) < 1 * 1 * 1 * Real.sqrt 1 / (2 * 1 * 1) := by norm_num
    exact lt_min (lt_min h1 h2) (lt_min h3 h4)
  have hfin_Ω : IsFiniteMeasure (volume.restrict (Ω_open : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨by simp [Ω_open, measure_ball_lt_top]⟩
  refine ⟨Ω_open, (fun _ ↦ 1), arrheniusKd (108 / 125) 1 1, arrheniusKr (17 / 125) 1 1,
    doubleWellF, 1, 17 / 125, 1 / 10, doubleWellFSecondDeriv (1 / 10) / 4,
    TauCeti.PDE.isC11Domain_ball zero_lt_one (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one,
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected,
    hfin_Ω,
    ⟨contDiff_const, 1, 1, zero_lt_one, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, hK, rfl,
    by rw [hasPositiveParameters_iff]; norm_num, hmF_pos, hα_lt, ?_,
    by rw [inAdmissibleDomain_iff]; norm_num, ?_⟩
  · refine ⟨1 / 10, by norm_num, fun z hz ↦ ?_⟩
    rw [abs_le] at hz
    have hG_eq : residualPotentialG doubleWellF (1 / 10) z =
        z ^ 2 * (23 / 200 - 2 / 5 * z + 1 / 4 * z ^ 2) := by
      rw [residualPotentialG_def, hF_deriv_eq, doubleWellF_def, doubleWellF_def,
        doubleWellFDeriv_def]; ring
    have hD_eq : (deriv doubleWellF (1 / 10 + z) - deriv doubleWellF (1 / 10)) * z =
        z ^ 2 * (23 / 100 - 6 / 5 * z + z ^ 2) := by
      rw [hF_deriv_eq, doubleWellFDeriv_def, doubleWellFDeriv_def]; ring
    have hmF_val : doubleWellFSecondDeriv (1 / 10) / 4 = 23 / 400 := by
      rw [doubleWellFSecondDeriv_def]; norm_num
    rw [hG_eq, hD_eq, hmF_val]
    have h1 : (23 / 400 : ℝ) ≤ 23 / 200 - 2 / 5 * z + 1 / 4 * z ^ 2 := by
      nlinarith [hz.1, hz.2, sq_nonneg z]
    have h2 : (2 * (23 / 400) : ℝ) ≤ 23 / 100 - 6 / 5 * z + z ^ 2 := by
      nlinarith [hz.1, hz.2, sq_nonneg (z - 3 / 5)]
    exact ⟨by nlinarith [sq_nonneg z, h1], by nlinarith [sq_nonneg z, h2]⟩
  · intro _ δ κ C hδ hκ hC
    let η : ℝ := min (δ / 2) (1 / 100)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
    have hη_le : η ≤ 1 / 100 := min_le_right _ _
    have hη_le_δ : η ≤ δ / 2 := min_le_left _ _
    obtain ⟨z, hz0, hz_cont, hz_mem, hz_deriv⟩ :=
      exists_global_phase_perturbation_ode hη_pos hη_le
    let 𝒯 : ℝ := Real.log (max 64 (17 * C / η ^ 2 + 1)) / κ
    have hM_gt1 : 1 < max 64 (17 * C / η ^ 2 + 1) :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 64) (le_max_left _ _)
    have h𝒯_pos : 0 < 𝒯 := div_pos (Real.log_pos hM_gt1) hκ
    have hsol := refutation_solution_witness (Ω_open := Ω_open) (𝒯 := 𝒯)
      hη_pos hη_le hz0 hz_cont hz_mem hz_deriv
    have hest := refutation_energy_estimates (Ω_open := Ω_open) unitBall1_volume_real
      hκ hC hη_pos hη_le hη_le_δ rfl hz0 hz_cont hz_mem hz_deriv
    exact ⟨𝒯, _, _, _, _, _, _, _, _, _, h𝒯_pos, hsol.1, hsol.2.1, hsol.2.2.1,
      hsol.2.2.2.1, hsol.2.2.2.2, hest⟩

end Theorem43Refutation

end Papers.arxiv_2604_21756

end
