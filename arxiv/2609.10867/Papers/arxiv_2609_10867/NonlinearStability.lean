module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adarsh Ganeshram, Valentin Duruisseaux, and
Anima Anandkumar, "Self-Similar Singularity of the Euler Equations on R^3",
arXiv:2609.10867 (v2), https://arxiv.org/abs/2609.10867v2. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_10867.DynamicRescaling
public import Papers.arxiv_2609_10867.Linearization

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Nonlinear Stability Theorems and Physical Blowup Reconstruction

Bootstrap ODE stability theorems, radius-optimization gap equivalence, parametric differentiation
of weighted energies under scale-consistent PDE evolution, single-radius and two-radii nonlinear
stability for the dynamically rescaled 3D axisymmetric Euler perturbation system, finite-time
physical blowup reconstruction from a signed amplitude modulation rate, and intended-domain
non-vacuity witnesses for `arXiv:2609.10867v2`.

## Main declarations

* `stabilityMargin`, `linear_combination_damping_le`, `closing_radius_opt_eq`,
  `closing_radius_opt_lt`, `exists_closing_radius_iff`
* `bootstrap_energy_lt_of_half_deriv_sq_le`, `euler_stability_ode`,
  `bootstrap_energy_lt_of_half_deriv_sq_le_Ico`, `bootstrap_energy_lt_of_half_deriv_sq_le_Ici`
* `highOrderInner`, `fullEnergyInner`, `hasDerivAt_bivDeriv_comm`, `hasDerivAt_weightedNormSq`,
  `hasDerivAt_fullEnergySq`, `single_radius_stability`, `single_radius_stability_closed`,
  `two_radii_stability`, `single_radius_stability_of_pde_evol`
* `reconstructedVelocity3D`, `physicalBlowupTime`, `cu_le_neg_of_modulation_cert`,
  `eLpNorm_top_ge_of_continuousAt`, `physical_blowup_of_signed_rate`
* `exists_intended_single_and_two_radii_stability_witness`,
  `exists_intended_physical_blowup_witness`

## Source correspondence

* `arXiv:2609.10867v2`: `main_short_version.tex` lines 867–1002; `main_supplemental.tex`
  Sections 3.4–3.9 (lines 2301–3482), Section 13 (lines 7360–7608), Section 14 (lines 7609–7736).
* `\eqref{eq:ns-mu-choice}`, `\eqref{eq:ns-close-linear-add_appx}`–`\eqref{eq:ns-smallness}`,
  Section 3.9 — Section 1; `Euler Stability` and Section 13 contact-time proof — Section 2.
* `\label{thm:main-stability}`,
  `\label{thm:two-radii-stability}` — Section 3; `\label{thm:physical-reconstruction-signed-rate}`,
  `\label{thm:physical-reconstruction-signed-rate-appx}` — Section 4.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_10867

open Filter IncompressibleNavierStokes MeasureTheory Set TauCeti.PDE
open scoped ContDiff ENNReal Real Topology

/-! ### 1. Stability margin, linear combination bound, and radius-optimization equivalence -/

/-- Stability damping margin $\Lambda_{\mathrm{stab}}(\mu_k) =
\min\{\Lambda_{\mathcal{L}}^{\mathrm{low}} - \mu_k \Lambda_{D^\alpha \mathcal{L}}^{\mathrm{low}},
\Lambda_{D^\alpha \mathcal{L}}^{\mathrm{high}} -
\Lambda_{\mathcal{L}}^{\mathrm{high}} / \mu_k\}$. -/
def stabilityMargin (Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k : ℝ) : ℝ :=
  min (Λ_L_low - μ_k * Λ_DL_low) (Λ_DL_high - Λ_L_high / μ_k)
theorem stabilityMargin_def (Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k : ℝ) :
    stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k =
      min (Λ_L_low - μ_k * Λ_DL_low) (Λ_DL_high - Λ_L_high / μ_k) := rfl
@[simp, grind =] theorem stabilityMargin_apply (Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k : ℝ) :
    stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k =
      min (Λ_L_low - μ_k * Λ_DL_low) (Λ_DL_high - Λ_L_high / μ_k) := rfl
/-- **Combined linear damping bound**: adding the low-order linear estimate and $\mu_k$ times the
high-order linear estimate yields $-\Lambda_{\mathrm{stab}}(\mu_k)\,\mathfrak{E}_k(v)^2$. -/
theorem linear_combination_damping_le {Φ v : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ}
    {Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k : ℝ} (hμ : 0 < μ_k)
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) :
    -Λ_L_low * lowOrderEnergy Φ v ^ 2 + Λ_L_high * highOrderEnergy Φ k v ^ 2 +
        μ_k * (Λ_DL_low * lowOrderEnergy Φ v ^ 2 - Λ_DL_high * highOrderEnergy Φ k v ^ 2) ≤
      -stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k * fullEnergy Φ k μ_k v ^ 2 := by
  let Λ_stab := stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k
  have hlow : Λ_stab ≤ Λ_L_low - μ_k * Λ_DL_low := min_le_left _ _
  have hhigh : μ_k * Λ_stab ≤ μ_k * Λ_DL_high - Λ_L_high := by
    have hmul : μ_k * Λ_stab ≤ μ_k * (Λ_DL_high - Λ_L_high / μ_k) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hμ.le
    have hsimp : μ_k * (Λ_DL_high - Λ_L_high / μ_k) = μ_k * Λ_DL_high - Λ_L_high := by
      field_simp [hμ.ne']
    linarith
  rw [fullEnergy_sq_eq_add hμ.le hΦ v]
  nlinarith [sq_nonneg (lowOrderEnergy Φ v), sq_nonneg (highOrderEnergy Φ k v)]
/-- Optimal bootstrap radius $\delta_{\mathrm{opt}} = \sqrt{\Lambda_{\mathcal{R}} / \Lambda_3}$
attains $2\sqrt{\Lambda_3 \Lambda_{\mathcal{R}}}$ when $\Lambda_3, \Lambda_{\mathcal{R}} > 0$. -/
theorem closing_radius_opt_eq {Λ₃ Λ_R : ℝ} (hΛ₃ : 0 < Λ₃) (hΛ_R : 0 < Λ_R) :
    Λ₃ * Real.sqrt (Λ_R / Λ₃) + Λ_R / Real.sqrt (Λ_R / Λ₃) = 2 * Real.sqrt (Λ₃ * Λ_R) := by
  have hs_pos : 0 < Real.sqrt (Λ_R / Λ₃) := Real.sqrt_pos.mpr (div_pos hΛ_R hΛ₃)
  have h1 : Λ₃ * Real.sqrt (Λ_R / Λ₃) = Real.sqrt (Λ₃ * Λ_R) := by
    calc Λ₃ * Real.sqrt (Λ_R / Λ₃)
        = Real.sqrt (Λ₃ ^ 2) * Real.sqrt (Λ_R / Λ₃) := by rw [Real.sqrt_sq hΛ₃.le]
      _ = Real.sqrt (Λ₃ ^ 2 * (Λ_R / Λ₃)) := by rw [Real.sqrt_mul (sq_nonneg Λ₃)]
      _ = Real.sqrt (Λ₃ * Λ_R) := by congr 1; field_simp [hΛ₃.ne']
  have h2 : Λ_R / Real.sqrt (Λ_R / Λ₃) = Real.sqrt (Λ₃ * Λ_R) := by
    have hsq : (Λ_R / Real.sqrt (Λ_R / Λ₃)) ^ 2 = Λ₃ * Λ_R := by
      rw [div_pow, Real.sq_sqrt (div_pos hΛ_R hΛ₃).le]; field_simp [hΛ₃.ne', hΛ_R.ne']
    rw [← hsq, Real.sqrt_sq (div_pos hΛ_R hs_pos).le]
  linarith
/-- Strict closing inequality at $\delta_{\mathrm{opt}} = \sqrt{\Lambda_{\mathcal{R}} / \Lambda_3}$
under $2\sqrt{\Lambda_3 \Lambda_{\mathcal{R}}} < \Lambda_{\mathrm{stab}}$. -/
theorem closing_radius_opt_lt {Λ₃ Λ_R Λ_stab : ℝ} (hΛ₃ : 0 < Λ₃) (hΛ_R : 0 < Λ_R)
    (hsqrt : 2 * Real.sqrt (Λ₃ * Λ_R) < Λ_stab) :
    Λ₃ * Real.sqrt (Λ_R / Λ₃) + Λ_R / Real.sqrt (Λ_R / Λ₃) < Λ_stab :=
  (closing_radius_opt_eq hΛ₃ hΛ_R).trans_lt hsqrt
/-- **Radius-optimization closing-gap equivalence**: for
$\Lambda_3, \Lambda_{\mathcal{R}} \ge 0$ and $\Lambda_{\mathrm{stab}} > 0$, $(\exists \delta > 0,\;
\Lambda_3 \delta + \Lambda_{\mathcal{R}} / \delta < \Lambda_{\mathrm{stab}}) \iff
2\sqrt{\Lambda_3 \Lambda_{\mathcal{R}}} < \Lambda_{\mathrm{stab}}$. -/
theorem exists_closing_radius_iff {Λ₃ Λ_R Λ_stab : ℝ} (hΛ₃ : 0 ≤ Λ₃) (hΛ_R : 0 ≤ Λ_R)
    (hstab : 0 < Λ_stab) :
    (∃ δ > 0, Λ₃ * δ + Λ_R / δ < Λ_stab) ↔ 2 * Real.sqrt (Λ₃ * Λ_R) < Λ_stab := by
  refine ⟨fun ⟨δ, hδ_pos, hδ⟩ ↦ ?_, fun hsqrt ↦ ?_⟩
  · have hsq : (2 * Real.sqrt (Λ₃ * Λ_R)) ^ 2 ≤ (Λ₃ * δ + Λ_R / δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hΛ₃ hΛ_R)]
      have hmul : 4 * (Λ₃ * Λ_R) = 4 * ((Λ₃ * δ) * (Λ_R / δ)) := by field_simp [hδ_pos.ne']
      nlinarith [sq_nonneg (Λ₃ * δ - Λ_R / δ)]
    have hlhs : 0 ≤ 2 * Real.sqrt (Λ₃ * Λ_R) := by positivity
    have hrhs : 0 ≤ Λ₃ * δ + Λ_R / δ := by positivity
    exact (by nlinarith [sq_nonneg (2 * Real.sqrt (Λ₃ * Λ_R) + (Λ₃ * δ + Λ_R / δ))] :
      2 * Real.sqrt (Λ₃ * Λ_R) ≤ Λ₃ * δ + Λ_R / δ).trans_lt hδ
  · rcases eq_or_lt_of_le hΛ₃ with rfl | hΛ₃_pos
    · refine ⟨(Λ_R + 1) / Λ_stab, by positivity, ?_⟩
      rw [zero_mul, zero_add, div_div_eq_mul_div, div_lt_iff₀ (by positivity : 0 < Λ_R + 1)]
      nlinarith
    · rcases eq_or_lt_of_le hΛ_R with rfl | hΛ_R_pos
      · refine ⟨Λ_stab / (2 * Λ₃), by positivity, ?_⟩
        rw [zero_div, add_zero]
        have heq : Λ₃ * (Λ_stab / (2 * Λ₃)) = Λ_stab / 2 := by field_simp [hΛ₃_pos.ne']
        linarith
      · exact ⟨Real.sqrt (Λ_R / Λ₃), Real.sqrt_pos.mpr (div_pos hΛ_R_pos hΛ₃_pos),
          closing_radius_opt_lt hΛ₃_pos hΛ_R_pos hsqrt⟩

/-! ### 2. First-boundary-contact bootstrap ODE theorem -/

private lemma hasDerivWithinAt_Iic_nonneg_of_lt_on_Ico {F F' : ℝ → ℝ} {t_star C : ℝ}
    (ht_pos : 0 < t_star) (hF_eq : F t_star = C) (hF_lt : ∀ s ∈ Ico 0 t_star, F s < C)
    (hF_deriv : HasDerivWithinAt F (F' t_star) (Iic t_star) t_star) : 0 ≤ F' t_star := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (by simp : t_star ∉ Iio t_star)).mp hF_deriv.Iio_of_Iic) ?_
  filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
  rw [slope_def_field, show F s - F t_star = -(C - F s) by rw [hF_eq]; ring,
    show s - t_star = -(t_star - s) by ring, neg_div_neg_eq]
  exact div_nonneg (sub_pos.mpr (hF_lt s ⟨hs.1.le, hs.2⟩)).le (sub_pos.mpr hs.2).le
/-- **Bootstrap ODE stability theorem on $[0, T]$**: if $E(t) \ge 0$, $t \mapsto E(t)^2$ is
continuous on $[0, T]$, $E(0) < \delta_*$ ($\delta_* > 0$),
$\Lambda_3 \delta_* + \Lambda_{\mathcal{R}} / \delta_* < \Lambda_{\mathrm{stab}}$, and for
$t \in (0, T]$ with $E(t) \le \delta_*$ the left derivative $F'(t)$ of $E^2$ satisfies
$\frac{1}{2} F'(t) \le -\Lambda_{\mathrm{stab}} E(t)^2 + \Lambda_3 E(t)^3 + \Lambda_{\mathcal{R}}
E(t)$, then $E(t) < \delta_*$ for all $t \in [0, T]$. -/
theorem bootstrap_energy_lt_of_half_deriv_sq_le {E F' : ℝ → ℝ} {T δ_star Λ_stab Λ₃ Λ_R : ℝ}
    (hδ_pos : 0 < δ_star) (hclose : Λ₃ * δ_star + Λ_R / δ_star < Λ_stab)
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hE_cont : ContinuousOn (fun t ↦ E t ^ 2) (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioc 0 T, E t ≤ δ_star → HasDerivWithinAt (fun s ↦ E s ^ 2) (F' t) (Iic t) t)
    (hE_odi : ∀ t ∈ Ioc 0 T, E t ≤ δ_star →
      (1 / 2 : ℝ) * F' t ≤ -Λ_stab * E t ^ 2 + Λ₃ * E t ^ 3 + Λ_R * E t)
    (hE0 : E 0 < δ_star) : ∀ t ∈ Icc 0 T, E t < δ_star := by
  by_contra hbad; push Not at hbad; rcases hbad with ⟨t₁, ht₁, ht₁_ge⟩
  let S : Set ℝ := Icc 0 t₁ ∩ {t : ℝ | δ_star ^ 2 ≤ E t ^ 2}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨⟨ht₁.1, le_rfl⟩, pow_le_pow_left₀ hδ_pos.le ht₁_ge 2⟩⟩
  have hS_closed : IsClosed S :=
    (hE_cont.mono (Icc_subset_Icc le_rfl ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t_star := sInf S
  have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_star_Icc : t_star ∈ Icc 0 T := ⟨ht_star_mem.1.1, ht_star_mem.1.2.trans ht₁.2⟩
  have ht_star_pos : 0 < t_star := by
    refine lt_of_le_of_ne ht_star_mem.1.1 fun h0 ↦ ?_
    exact (pow_lt_pow_left₀ hE0 (hE_nonneg 0 ⟨le_rfl, ht₁.1.trans ht₁.2⟩) two_ne_zero).not_ge
      (h0 ▸ ht_star_mem : (0 : ℝ) ∈ S).2
  have hlt_before : ∀ s ∈ Ico 0 t_star, E s ^ 2 < δ_star ^ 2 := fun s hs ↦ by
    by_contra hge; push Not at hge
    linarith [csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht_star_mem.1.2⟩, hge⟩, hs.2]
  have hF_eq : E t_star ^ 2 = δ_star ^ 2 := by
    refine le_antisymm ?_ ht_star_mem.2
    have hcont_left : ContinuousWithinAt (fun s ↦ E s ^ 2) (Iio t_star) t_star :=
      ((hE_cont t_star ht_star_Icc).mono
        (Icc_subset_Icc le_rfl ht_star_Icc.2)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT ht_star_pos)
    refine le_of_tendsto hcont_left.tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT ht_star_pos] with s hs using (hlt_before s ⟨hs.1.le, hs.2⟩).le
  have hE_eq : E t_star = δ_star := by
    nlinarith [hE_nonneg t_star ht_star_Icc, sq_nonneg (E t_star + δ_star)]
  have ht_star_Ioc : t_star ∈ Ioc 0 T := ⟨ht_star_pos, ht_star_Icc.2⟩
  have hF'_nonneg : 0 ≤ F' t_star :=
    hasDerivWithinAt_Iic_nonneg_of_lt_on_Ico ht_star_pos hF_eq hlt_before
      (hE_deriv t_star ht_star_Ioc hE_eq.le)
  have hodi := hE_odi t_star ht_star_Ioc hE_eq.le; rw [hE_eq] at hodi
  have hmul : 0 < δ_star ^ 2 * (Λ_stab - (Λ₃ * δ_star + Λ_R / δ_star)) :=
    mul_pos (sq_pos_of_pos hδ_pos) (sub_pos.mpr hclose)
  have hid : δ_star ^ 2 * (Λ_stab - (Λ₃ * δ_star + Λ_R / δ_star)) =
      -(-Λ_stab * δ_star ^ 2 + Λ₃ * δ_star ^ 3 + Λ_R * δ_star) := by
    field_simp [hδ_pos.ne']; ring
  linarith
/-- **Euler Stability ODE**: forward invariance of $\{E < \delta_*\}$ under
$\frac{d}{dt}(E(t)^2) \le -\Lambda_{\mathrm{stab}} E(t)^2 + \Lambda_3 E(t)^3 +
\Lambda_{\mathcal{R}} E(t)$. -/
theorem euler_stability_ode {E F' : ℝ → ℝ} {T δ_star Λ_stab Λ₃ Λ_R : ℝ}
    (hδ_pos : 0 < δ_star) (hclose : Λ₃ * δ_star + Λ_R / δ_star < Λ_stab)
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hE_cont : ContinuousOn (fun t ↦ E t ^ 2) (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioc 0 T, E t ≤ δ_star → HasDerivWithinAt (fun s ↦ E s ^ 2) (F' t) (Iic t) t)
    (hE_odi : ∀ t ∈ Ioc 0 T, E t ≤ δ_star →
      F' t ≤ -Λ_stab * E t ^ 2 + Λ₃ * E t ^ 3 + Λ_R * E t)
    (hE0 : E 0 < δ_star) : ∀ t ∈ Icc 0 T, E t < δ_star :=
  bootstrap_energy_lt_of_half_deriv_sq_le
    (Λ_stab := Λ_stab / 2) (Λ₃ := Λ₃ / 2) (Λ_R := Λ_R / 2)
    hδ_pos (by ring_nf at hclose ⊢; linarith) hE_nonneg hE_cont hE_deriv
    (fun t ht hle ↦ by linarith [hE_odi t ht hle]) hE0
private lemma hasDerivWithinAt_Iic_of_mono_interval {F : ℝ → ℝ} {F' : ℝ} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (h0 : 0 ∈ I) (ht_pos : 0 < t) (hI_conv : Convex ℝ I)
    (hderiv : HasDerivWithinAt F F' I t) : HasDerivWithinAt F F' (Iic t) t :=
  hderiv.mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsLE ht_pos) (hI_conv.ordConnected.out h0 ht))
/-- **Bootstrap ODE stability on $[0, T_{\max})$** ("for as long as the solution exists and the
certified estimates apply"). -/
theorem bootstrap_energy_lt_of_half_deriv_sq_le_Ico
    {E F' : ℝ → ℝ} {T_max δ_star Λ_stab Λ₃ Λ_R : ℝ}
    (hδ_pos : 0 < δ_star) (hclose : Λ₃ * δ_star + Λ_R / δ_star < Λ_stab)
    (hE_nonneg : ∀ t ∈ Ico 0 T_max, 0 ≤ E t)
    (hE_cont : ContinuousOn (fun t ↦ E t ^ 2) (Ico 0 T_max))
    (hE_deriv : ∀ t ∈ Ioo 0 T_max, E t ≤ δ_star →
      HasDerivWithinAt (fun s ↦ E s ^ 2) (F' t) (Ico 0 T_max) t)
    (hE_odi : ∀ t ∈ Ioo 0 T_max, E t ≤ δ_star →
      (1 / 2 : ℝ) * F' t ≤ -Λ_stab * E t ^ 2 + Λ₃ * E t ^ 3 + Λ_R * E t)
    (hE0 : E 0 < δ_star) : ∀ t ∈ Ico 0 T_max, E t < δ_star := fun t ht ↦ by
  have hsub : Icc 0 t ⊆ Ico 0 T_max := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact bootstrap_energy_lt_of_half_deriv_sq_le hδ_pos hclose
    (fun s hs ↦ hE_nonneg s (hsub hs)) (hE_cont.mono hsub)
    (fun s hs hle ↦ hasDerivWithinAt_Iic_of_mono_interval (hsub (Ioc_subset_Icc_self hs))
      ⟨le_rfl, ht.1.trans_lt ht.2⟩ hs.1 (convex_Ico 0 T_max)
      (hE_deriv s ⟨hs.1, hs.2.trans_lt ht.2⟩ hle))
    (fun s hs hle ↦ hE_odi s ⟨hs.1, hs.2.trans_lt ht.2⟩ hle) hE0 t ⟨ht.1, le_rfl⟩
/-- **Bootstrap ODE stability on $[0, \infty)$**. -/
theorem bootstrap_energy_lt_of_half_deriv_sq_le_Ici {E F' : ℝ → ℝ} {δ_star Λ_stab Λ₃ Λ_R : ℝ}
    (hδ_pos : 0 < δ_star) (hclose : Λ₃ * δ_star + Λ_R / δ_star < Λ_stab)
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) (hE_cont : ContinuousOn (fun t ↦ E t ^ 2) (Ici 0))
    (hE_deriv : ∀ t > 0, E t ≤ δ_star → HasDerivWithinAt (fun s ↦ E s ^ 2) (F' t) (Ici 0) t)
    (hE_odi : ∀ t > 0, E t ≤ δ_star →
      (1 / 2 : ℝ) * F' t ≤ -Λ_stab * E t ^ 2 + Λ₃ * E t ^ 3 + Λ_R * E t)
    (hE0 : E 0 < δ_star) : ∀ t ≥ 0, E t < δ_star := fun t ht ↦
  bootstrap_energy_lt_of_half_deriv_sq_le hδ_pos hclose
    (fun s hs ↦ hE_nonneg s hs.1) (hE_cont.mono Icc_subset_Ici_self)
    (fun s hs hle ↦ hasDerivWithinAt_Iic_of_mono_interval hs.1.le le_rfl hs.1 (convex_Ici 0)
      (hE_deriv s hs.1 hle))
    (fun s hs hle ↦ hE_odi s hs.1 hle) hE0 t ⟨ht, le_rfl⟩

/-! ### 3. Differentiation under the integral and full PDE nonlinear stability theorems -/

/-- Top-order compensated weighted inner product $\sum_{i,|\alpha|=k} \langle D^\alpha w_i,
D^\alpha v_i \rangle_{\Phi_{i,k}}$. -/
def highOrderInner (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (w v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
    weightedInner (compensatedWeight Φ k i) (bivDeriv q (k - q) (w i)) (bivDeriv q (k - q) (v i))
theorem highOrderInner_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (w v : Fin 3 → (ℝ × ℝ → ℝ)) :
    highOrderInner Φ k w v = ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
      weightedInner (compensatedWeight Φ k i)
        (bivDeriv q (k - q) (w i)) (bivDeriv q (k - q) (v i)) := rfl
theorem highOrderInner_self_eq_highOrderEnergySq (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) : highOrderInner Φ k v v = highOrderEnergySq Φ k v := by
  simp only [highOrderInner_def, highOrderEnergySq_def, weightedInner_self_eq_weightedNormSq]
/-- Full compensated weighted inner product $\langle w, v \rangle_\Phi +
\mu_k \langle w, v \rangle_{\mathfrak{H}_k}$. -/
def fullEnergyInner (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (w v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := vecWeightedInner Φ w v + μ_k * highOrderInner Φ k w v
theorem fullEnergyInner_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (w v : Fin 3 → (ℝ × ℝ → ℝ)) :
    fullEnergyInner Φ k μ_k w v = vecWeightedInner Φ w v + μ_k * highOrderInner Φ k w v := rfl
theorem fullEnergyInner_self_eq_fullEnergySq (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) : fullEnergyInner Φ k μ_k v v = fullEnergySq Φ k μ_k v := by
  rw [fullEnergyInner_def, fullEnergySq_def, lowOrderEnergySq_def,
    vecWeightedInner_self_eq_vecWeightedNormSq, highOrderInner_self_eq_highOrderEnergySq]
private lemma bivDeriv_zero (qr qz : ℕ) : bivDeriv qr qz (0 : ℝ × ℝ → ℝ) = 0 := by
  induction qr with
  | zero =>
    induction qz with
    | zero => rfl
    | succ qz ih => ext q; simp [bivDeriv_zero_succ, ih, partialZ_def]
  | succ qr ih => ext q; simp [bivDeriv_succ_left, ih, partialRho_def]
@[simp, grind =] theorem highOrderInner_zero_left (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) : highOrderInner Φ k 0 v = 0 := by
  simp [highOrderInner_def, bivDeriv_zero]
@[simp, grind =] theorem fullEnergyInner_zero_left (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) : fullEnergyInner Φ k μ_k 0 v = 0 := by
  simp [fullEnergyInner_def, vecWeightedInner_def]
private lemma contDiffAt_uncurry_partial_dir {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} {m : ℕ}
    {df : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {e : ℝ × ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry f) (t, q))
    (hdf : ∀ {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ},
      HasFDerivAt g L p → df g p = L e) :
    ContDiffAt ℝ (m : ℕ) (Function.uncurry fun s p ↦ df (f s) p) (t, q) := by
  have hle : ((m : ℕ) : ℕ∞ω) + 1 ≤ ((m + 1 : ℕ) : ℕ∞ω) := by norm_cast
  refine ((hf.fderiv_right hle).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), e)))).congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le (Nat.cast_le.mpr (Nat.le_add_left 1 m))).eventually
    (by norm_num)] with w hw
  exact hdf ((hw.differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)).hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2))
private lemma contDiffAt_uncurry_bivDeriv (qr qz : ℕ) :
    ∀ {m : ℕ} {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ},
      ContDiffAt ℝ (m + qr + qz : ℕ) (Function.uncurry f) (t, q) →
      ContDiffAt ℝ (m : ℕ) (Function.uncurry fun s p ↦ bivDeriv qr qz (f s) p) (t, q) := by
  induction qr with
  | zero =>
    induction qz with
    | zero => intro m f t q hf; simpa [bivDeriv_zero_zero] using hf
    | succ qz ih =>
      intro m f t q hf
      simpa [Function.uncurry, bivDeriv_zero_succ] using
        contDiffAt_uncurry_partial_dir (e := (0, 1))
          (ih (m := m + 1) (hf.of_le (Nat.cast_le.mpr (by omega))))
          fun h ↦ partialZ_of_hasFDerivAt h
  | succ qr ih =>
    intro m f t q hf
    simpa [Function.uncurry, bivDeriv_succ_left] using contDiffAt_uncurry_partial_dir (e := (1, 0))
      (ih (m := m + 1) (hf.of_le (Nat.cast_le.mpr (by omega)))) fun h ↦ partialRho_of_hasFDerivAt h
private lemma contDiffAt_uncurry_eventually {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : ℕ) (Function.uncurry f) (t, p)) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ (n : ℕ) (Function.uncurry f) (t, x) :=
  (continuousAt_const.prodMk continuousAt_id).eventually
    (hf.eventually fun h ↦ ENat.natCast_ne_top n (WithTop.coe_inj.mp h))
private lemma bivDeriv_congr_nhds {g₁ g₂ : ℝ × ℝ → ℝ} (qr qz : ℕ) :
    ∀ {q : ℝ × ℝ}, (∀ᶠ p in 𝓝 q, g₁ p = g₂ p) → bivDeriv qr qz g₁ q = bivDeriv qr qz g₂ q := by
  induction qr with
  | zero =>
    induction qz with
    | zero => intro q h; simpa [bivDeriv_zero_zero] using Filter.EventuallyEq.eq_of_nhds h
    | succ qz ih =>
      intro q h
      have hslice : (fun z ↦ bivDeriv 0 qz g₁ (q.1, z)) =ᶠ[𝓝 q.2]
          fun z ↦ bivDeriv 0 qz g₂ (q.1, z) :=
        (continuous_const.prodMk continuous_id').continuousAt.eventually
          ((eventually_eventually_nhds.mpr h).mono fun _ hx ↦ ih hx)
      rw [bivDeriv_zero_succ, bivDeriv_zero_succ, partialZ_def, partialZ_def, hslice.deriv_eq]
  | succ qr ih =>
    intro q h
    have hslice : (fun r ↦ bivDeriv qr qz g₁ (r, q.2)) =ᶠ[𝓝 q.1]
        fun r ↦ bivDeriv qr qz g₂ (r, q.2) :=
      (continuous_id'.prodMk continuous_const).continuousAt.eventually
        ((eventually_eventually_nhds.mpr h).mono fun _ hx ↦ ih hx)
    rw [bivDeriv_succ_left, bivDeriv_succ_left, partialRho_def, partialRho_def, hslice.deriv_eq]

/-- **Spacetime Schwarz commutation for iterated meridional derivatives**: if
$\mathrm{uncurry}\;f$ is $C^{q_r + q_z + 2}$ at $(t, q)$ and $\partial_t f = g$ near $q$, then
$s \mapsto \partial_r^{q_r}\partial_z^{q_z} f(s, q)$ has derivative
$\partial_r^{q_r}\partial_z^{q_z} g(q)$ at $t$. -/
theorem hasDerivAt_bivDeriv_comm {f : ℝ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ}
    (qr qz : ℕ) (hf : ContDiffAt ℝ (qr + qz + 2 : ℕ) (Function.uncurry f) (t, q))
    (hevol : ∀ᶠ p in 𝓝 q, deriv (fun s ↦ f s p) t = g p) :
    HasDerivAt (fun s ↦ bivDeriv qr qz (f s) q) (bivDeriv qr qz g q) t := by
  have hdiff : DifferentiableAt ℝ (fun s ↦ bivDeriv qr qz (f s) q) t :=
    ((contDiffAt_uncurry_bivDeriv qr qz (m := 1)
      (hf.of_le (Nat.cast_le.mpr (by omega)))).comp t
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt
          (by norm_num : (1 : ℕ∞ω) ≠ 0)
  refine hdiff.hasDerivAt.congr_deriv ?_
  have hcomm : ∀ (qr' qz' : ℕ) (p : ℝ × ℝ),
      ContDiffAt ℝ (qr' + qz' + 2 : ℕ) (Function.uncurry f) (t, p) →
      deriv (fun s ↦ bivDeriv qr' qz' (f s) p) t =
        bivDeriv qr' qz' (fun x ↦ deriv (fun s ↦ f s x) t) p := by
    intro qr'
    induction qr' with
    | zero =>
      intro qz'
      induction qz' with
      | zero => intro p _; simp [bivDeriv_zero_zero]
      | succ qz' ih =>
        intro p hp
        have hcd2 := contDiffAt_uncurry_bivDeriv 0 qz' (m := 2)
          (hp.of_le (Nat.cast_le.mpr (by omega)))
        have ih_nhds := (contDiffAt_uncurry_eventually
          (hp.of_le (Nat.cast_le.mpr (by omega) :
            ((0 + qz' + 2 : ℕ) : ℕ∞ω) ≤ ((0 + (qz' + 1) + 2 : ℕ) : ℕ∞ω)))).mono fun x ↦ ih x
        have hslice : (fun z ↦ deriv (fun s ↦ bivDeriv 0 qz' (f s) (p.1, z)) t) =ᶠ[𝓝 p.2]
            fun z ↦ bivDeriv 0 qz' (fun x ↦ deriv (fun s ↦ f s x) t) (p.1, z) :=
          (continuous_const.prodMk continuous_id').continuousAt.eventually ih_nhds
        have hstep : (fun s ↦ bivDeriv 0 (qz' + 1) (f s) p) =
            fun s ↦ partialZ (bivDeriv 0 qz' (f s)) p := funext fun _ ↦ by rw [bivDeriv_zero_succ]
        rw [hstep, deriv_partialZ_comm hcd2, partialZ_def, hslice.deriv_eq, ← partialZ_def,
          bivDeriv_zero_succ]
    | succ qr' ih =>
      intro qz' p hp
      have hcd2 := contDiffAt_uncurry_bivDeriv qr' qz' (m := 2)
        (hp.of_le (Nat.cast_le.mpr (by omega)))
      have ih_nhds := (contDiffAt_uncurry_eventually
        (hp.of_le (Nat.cast_le.mpr (by omega) :
          ((qr' + qz' + 2 : ℕ) : ℕ∞ω) ≤ ((qr' + 1 + qz' + 2 : ℕ) : ℕ∞ω)))).mono fun x ↦ ih qz' x
      have hslice : (fun r ↦ deriv (fun s ↦ bivDeriv qr' qz' (f s) (r, p.2)) t) =ᶠ[𝓝 p.1]
          fun r ↦ bivDeriv qr' qz' (fun x ↦ deriv (fun s ↦ f s x) t) (r, p.2) :=
        (continuous_id'.prodMk continuous_const).continuousAt.eventually ih_nhds
      have hstep : (fun s ↦ bivDeriv (qr' + 1) qz' (f s) p) =
          fun s ↦ partialRho (bivDeriv qr' qz' (f s)) p := funext fun _ ↦ by rw [bivDeriv_succ_left]
      rw [hstep, deriv_partialRho_comm hcd2, partialRho_def, hslice.deriv_eq, ← partialRho_def,
        bivDeriv_succ_left]
  rw [hcomm qr qz q hf]
  exact bivDeriv_congr_nhds qr qz hevol

/-- **Differentiation under the integral for scalar weighted $L^2$ norms** (`weightedNormSq`). -/
theorem hasDerivAt_weightedNormSq {φ : ℝ × ℝ → ℝ} {f f' : ℝ → ℝ × ℝ → ℝ} {bound : ℝ × ℝ → ℝ}
    {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hf_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun q ↦ f τ q ^ 2 * φ q) halfPlaneMeasure)
    (hf_int : Integrable (fun q ↦ f t q ^ 2 * φ q) halfPlaneMeasure)
    (hf'_meas : AEStronglyMeasurable (fun q ↦ 2 * f t q * f' t q * φ q) halfPlaneMeasure)
    (h_bound : ∀ᵐ q ∂halfPlaneMeasure, ∀ τ ∈ s, ‖2 * f τ q * f' τ q * φ q‖ ≤ bound q)
    (hbound_int : Integrable bound halfPlaneMeasure)
    (hdiff : ∀ᵐ q ∂halfPlaneMeasure, ∀ τ ∈ s, HasDerivAt (fun u ↦ f u q) (f' τ q) τ) :
    HasDerivAt (fun τ ↦ weightedNormSq φ (f τ)) (2 * weightedInner φ (f' t) (f t)) t := by
  have hF_diff : ∀ᵐ q ∂halfPlaneMeasure, ∀ τ ∈ s,
      HasDerivAt (fun u ↦ f u q ^ 2 * φ q) (2 * f τ q * f' τ q * φ q) τ := by
    filter_upwards [hdiff] with q hq τ hτ
    exact (((hq τ hτ).pow 2).mul_const (φ q)).congr_deriv (by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hf_meas hf_int
    hf'_meas h_bound hbound_int hF_diff).2.congr_deriv ?_
  rw [weightedInner_def, ← integral_const_mul]; congr 1 with q; ring

/-- **Differentiation under the integral for `fullEnergySq` under PDE evolution**:
under $\partial_t v_i = \mathcal{L}_i + \mathcal{N}_i + \mathcal{R}_i$ and top-order evolution
with locally integrable dominating bounds, `fullEnergySq` has derivative
$2(\langle \mathcal{L}, v \rangle_{\mathfrak{E}_k} +
\langle \mathcal{N}, v \rangle_{\mathfrak{E}_k} +
\langle \mathcal{R}, v \rangle_{\mathfrak{E}_k})$. -/
theorem hasDerivAt_fullEnergySq {Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k t : ℝ}
    {v L N : ℝ → Fin 3 → (ℝ × ℝ → ℝ)}
    {bound0 : Fin 3 → ℝ × ℝ → ℝ} {boundk : Fin 3 → ℕ → ℝ × ℝ → ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t)
    (h0_meas : ∀ i, ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun q ↦ v τ i q ^ 2 * Φ i q) halfPlaneMeasure)
    (h0_int : ∀ i, Integrable (fun q ↦ v t i q ^ 2 * Φ i q) halfPlaneMeasure)
    (h0'_meas : ∀ i, AEStronglyMeasurable
      (fun q ↦ 2 * v t i q * (L t i q + N t i q + R_vec i q) * Φ i q) halfPlaneMeasure)
    (h0_bound : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, ∀ τ ∈ s,
      ‖2 * v τ i q * (L τ i q + N τ i q + R_vec i q) * Φ i q‖ ≤ bound0 i q)
    (h0_bint : ∀ i, Integrable (bound0 i) halfPlaneMeasure)
    (h0_evol : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, ∀ τ ∈ s,
      HasDerivAt (fun u ↦ v u i q) (L τ i q + N τ i q + R_vec i q) τ)
    (hk_meas : ∀ i, ∀ m ∈ Finset.range (k + 1), ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable
      (fun x ↦ bivDeriv m (k - m) (v τ i) x ^ 2 * compensatedWeight Φ k i x) halfPlaneMeasure)
    (hk_int : ∀ i, ∀ m ∈ Finset.range (k + 1), Integrable
      (fun x ↦ bivDeriv m (k - m) (v t i) x ^ 2 * compensatedWeight Φ k i x) halfPlaneMeasure)
    (hk'_meas : ∀ i, ∀ m ∈ Finset.range (k + 1), AEStronglyMeasurable
      (fun x ↦ 2 * bivDeriv m (k - m) (v t i) x * (bivDeriv m (k - m) (L t i) x +
        bivDeriv m (k - m) (N t i) x + bivDeriv m (k - m) (R_vec i) x) *
        compensatedWeight Φ k i x) halfPlaneMeasure)
    (hk_bound : ∀ i, ∀ m ∈ Finset.range (k + 1), ∀ᵐ x ∂halfPlaneMeasure, ∀ τ ∈ s,
      ‖2 * bivDeriv m (k - m) (v τ i) x * (bivDeriv m (k - m) (L τ i) x +
        bivDeriv m (k - m) (N τ i) x + bivDeriv m (k - m) (R_vec i) x) *
        compensatedWeight Φ k i x‖ ≤ boundk i m x)
    (hk_bint : ∀ i, ∀ m ∈ Finset.range (k + 1), Integrable (boundk i m) halfPlaneMeasure)
    (hk_evol : ∀ i, ∀ m ∈ Finset.range (k + 1), ∀ᵐ x ∂halfPlaneMeasure, ∀ τ ∈ s,
      HasDerivAt (fun u ↦ bivDeriv m (k - m) (v u i) x) (bivDeriv m (k - m) (L τ i) x +
        bivDeriv m (k - m) (N τ i) x + bivDeriv m (k - m) (R_vec i) x) τ)
    (h0_pair : ∀ i, Integrable (fun q ↦ L t i q * v t i q * Φ i q) halfPlaneMeasure ∧
      Integrable (fun q ↦ N t i q * v t i q * Φ i q) halfPlaneMeasure ∧
      Integrable (fun q ↦ R_vec i q * v t i q * Φ i q) halfPlaneMeasure)
    (hk_pair : ∀ i, ∀ m ∈ Finset.range (k + 1),
      Integrable (fun x ↦ bivDeriv m (k - m) (L t i) x * bivDeriv m (k - m) (v t i) x *
        compensatedWeight Φ k i x) halfPlaneMeasure ∧
      Integrable (fun x ↦ bivDeriv m (k - m) (N t i) x * bivDeriv m (k - m) (v t i) x *
        compensatedWeight Φ k i x) halfPlaneMeasure ∧
      Integrable (fun x ↦ bivDeriv m (k - m) (R_vec i) x * bivDeriv m (k - m) (v t i) x *
        compensatedWeight Φ k i x) halfPlaneMeasure) :
    HasDerivAt (fun τ ↦ fullEnergySq Φ k μ_k (v τ))
      (2 * (fullEnergyInner Φ k μ_k (L t) (v t) +
        fullEnergyInner Φ k μ_k (N t) (v t) + fullEnergyInner Φ k μ_k R_vec (v t))) t := by
  have hlow : HasDerivAt (fun τ ↦ lowOrderEnergySq Φ (v τ))
      (2 * vecWeightedInner Φ (L t + N t + R_vec) (v t)) t :=
    (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦
      hasDerivAt_weightedNormSq hs (h0_meas i) (h0_int i) (h0'_meas i) (h0_bound i) (h0_bint i)
        (h0_evol i)).congr_deriv (by rw [vecWeightedInner_def, Finset.mul_sum]; rfl)
  have hhigh : HasDerivAt (fun τ ↦ highOrderEnergySq Φ k (v τ))
      (2 * ∑ i : Fin 3, ∑ m ∈ Finset.range (k + 1), weightedInner (compensatedWeight Φ k i)
        (bivDeriv m (k - m) (L t i) + bivDeriv m (k - m) (N t i) + bivDeriv m (k - m) (R_vec i))
        (bivDeriv m (k - m) (v t i))) t := by
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦
      HasDerivAt.fun_sum fun m hm ↦ hasDerivAt_weightedNormSq hs (hk_meas i m hm) (hk_int i m hm)
        (hk'_meas i m hm) (hk_bound i m hm) (hk_bint i m hm)
        (hk_evol i m hm)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by rw [highOrderEnergySq_def]) |>.congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; rfl
  refine (hlow.fun_add (hhigh.const_mul μ_k)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by rw [fullEnergySq_def]) |>.congr_deriv ?_
  have hlow_split : vecWeightedInner Φ (L t + N t + R_vec) (v t) =
      vecWeightedInner Φ (L t) (v t) + vecWeightedInner Φ (N t) (v t) +
        vecWeightedInner Φ R_vec (v t) := by
    rw [vecWeightedInner_add_left (fun i ↦ ((h0_pair i).1.add (h0_pair i).2.1).congr
        (Eventually.of_forall fun q ↦ by simp only [Pi.add_apply]; ring)) (fun i ↦ (h0_pair i).2.2),
      vecWeightedInner_add_left (fun i ↦ (h0_pair i).1) (fun i ↦ (h0_pair i).2.1)]
  have hhigh_split : (∑ i : Fin 3, ∑ m ∈ Finset.range (k + 1),
      weightedInner (compensatedWeight Φ k i)
        (bivDeriv m (k - m) (L t i) + bivDeriv m (k - m) (N t i) + bivDeriv m (k - m) (R_vec i))
        (bivDeriv m (k - m) (v t i))) =
      highOrderInner Φ k (L t) (v t) + highOrderInner Φ k (N t) (v t) +
        highOrderInner Φ k R_vec (v t) := by
    simp only [highOrderInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rcases hk_pair i m hm with ⟨hL, hN, hR⟩
    rw [weightedInner_add_left
      ((hL.add hN).congr (Eventually.of_forall fun q ↦ by simp only [Pi.add_apply]; ring)) hR,
      weightedInner_add_left hL hN]
  rw [hlow_split, hhigh_split, fullEnergyInner_def, fullEnergyInner_def, fullEnergyInner_def]; ring

/-- **Single-radius nonlinear stability theorem**: given certified linear, cubic nonlinear, and
residual estimates on $\{\mathfrak{E}_k \le \delta_*\}$, $\mu_k > 0$, and closing condition
$(\Lambda_{\mathcal{N},3} + \Lambda_{D^\alpha\mathcal{N},3})\delta_* +
\Lambda_{\mathcal{R}}/\delta_* < \Lambda_{\mathrm{stab}}$, any solution with
$\mathfrak{E}_k(v(0)) < \delta_*$ satisfies $\mathfrak{E}_k(v(t)) < \delta_*$ on $[0, T]$. -/
theorem single_radius_stability {Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {T : ℝ}
    {v L N : ℝ → Fin 3 → (ℝ × ℝ → ℝ)}
    {Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high Λ_N3 Λ_DN3 Λ_R μ_k δ_star : ℝ}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (hμ_pos : 0 < μ_k) (hδ_pos : 0 < δ_star)
    (hclose : (Λ_N3 + Λ_DN3) * δ_star + Λ_R / δ_star <
      stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k)
    (hE_cont : ContinuousOn (fun t ↦ fullEnergy Φ k μ_k (v t) ^ 2) (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      HasDerivWithinAt (fun s ↦ fullEnergySq Φ k μ_k (v s))
        (2 * (fullEnergyInner Φ k μ_k (L t) (v t) +
          fullEnergyInner Φ k μ_k (N t) (v t) + fullEnergyInner Φ k μ_k R_vec (v t))) (Iic t) t)
    (hlow_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star → vecWeightedInner Φ (L t) (v t) ≤
      -Λ_L_low * lowOrderEnergy Φ (v t) ^ 2 + Λ_L_high * highOrderEnergy Φ k (v t) ^ 2)
    (hhigh_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      highOrderInner Φ k (L t) (v t) ≤
        Λ_DL_low * lowOrderEnergy Φ (v t) ^ 2 - Λ_DL_high * highOrderEnergy Φ k (v t) ^ 2)
    (hlow_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      |vecWeightedInner Φ (N t) (v t)| ≤ Λ_N3 * fullEnergy Φ k μ_k (v t) ^ 3)
    (hhigh_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      μ_k * |highOrderInner Φ k (N t) (v t)| ≤ Λ_DN3 * fullEnergy Φ k μ_k (v t) ^ 3)
    (hres : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      |fullEnergyInner Φ k μ_k R_vec (v t)| ≤ Λ_R * fullEnergy Φ k μ_k (v t))
    (hE0 : fullEnergy Φ k μ_k (v 0) < δ_star) :
    ∀ t ∈ Icc 0 T, fullEnergy Φ k μ_k (v t) < δ_star := by
  let E : ℝ → ℝ := fun t ↦ fullEnergy Φ k μ_k (v t)
  let Λ_stab := stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k
  refine bootstrap_energy_lt_of_half_deriv_sq_le (E := E)
    (F' := fun t ↦ 2 * (fullEnergyInner Φ k μ_k (L t) (v t) +
      fullEnergyInner Φ k μ_k (N t) (v t) + fullEnergyInner Φ k μ_k R_vec (v t))) hδ_pos hclose
    (fun t _ ↦ fullEnergy_nonneg Φ k μ_k (v t)) hE_cont
    (fun t ht hle ↦ (hE_deriv t ht hle).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ fullEnergy_sq (k := k) hμ_pos.le hΦ (v τ))
      (fullEnergy_sq (k := k) hμ_pos.le hΦ (v t))) (fun t ht hle ↦ ?_) hE0
  have hlin_comb : fullEnergyInner Φ k μ_k (L t) (v t) ≤ -Λ_stab * E t ^ 2 := by
    rw [fullEnergyInner_def]
    exact (add_le_add (hlow_lin t ht hle)
      (mul_le_mul_of_nonneg_left (hhigh_lin t ht hle) hμ_pos.le)).trans
      (linear_combination_damping_le hμ_pos hΦ)
  have hnl_comb : fullEnergyInner Φ k μ_k (N t) (v t) ≤ (Λ_N3 + Λ_DN3) * E t ^ 3 := by
    rw [fullEnergyInner_def]
    linarith [(le_abs_self _).trans (hlow_nl t ht hle),
      (mul_le_mul_of_nonneg_left (le_abs_self _) hμ_pos.le).trans (hhigh_nl t ht hle)]
  linarith [(le_abs_self _).trans (hres t ht hle)]

/-- **Closed Euler PDE single-radius stability** on `scaleConsistentVec (δω t) (δu t)`. -/
theorem single_radius_stability_closed {lam CBar cuBar cuRes : ℝ} {uBar ωBar ψBar : ℝ × ℝ → ℝ}
    {δu δω δψ : ℝ → ℝ × ℝ → ℝ} {δC δcu : ℝ → ℝ} {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {T : ℝ}
    {Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high Λ_N3 Λ_DN3 μ_k δ_star : ℝ}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (hμ_pos : 0 < μ_k) (hδ_pos : 0 < δ_star)
    (hclose : (Λ_N3 + Λ_DN3) * δ_star +
        residualTotalConst Φ k μ_k (residualVec lam CBar cuBar cuRes uBar ωBar ψBar) / δ_star <
      stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k)
    (hE_cont : ContinuousOn (fun t ↦
      fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ^ 2) (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ≤ δ_star →
      HasDerivWithinAt (fun s ↦ fullEnergySq Φ k μ_k (scaleConsistentVec (δω s) (δu s)))
        (2 * (fullEnergyInner Φ k μ_k
            (closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t))
            (scaleConsistentVec (δω t) (δu t)) +
          fullEnergyInner Φ k μ_k (nonlinearVec (δu t) (δω t) (δψ t) (δC t) (δcu t))
            (scaleConsistentVec (δω t) (δu t)) +
          fullEnergyInner Φ k μ_k (residualVec lam CBar cuBar cuRes uBar ωBar ψBar)
            (scaleConsistentVec (δω t) (δu t)))) (Iic t) t)
    (hR_meas : ∀ i, AEStronglyMeasurable
      (fun q ↦ residualVec lam CBar cuBar cuRes uBar ωBar ψBar i q * Real.sqrt (Φ i q))
      halfPlaneMeasure)
    (hv_meas : ∀ t ∈ Ioc 0 T, ∀ i, AEStronglyMeasurable
      (fun q ↦ scaleConsistentVec (δω t) (δu t) i q * Real.sqrt (Φ i q)) halfPlaneMeasure)
    (hR_int : ∀ i, Integrable
      (fun q ↦ residualVec lam CBar cuBar cuRes uBar ωBar ψBar i q ^ 2 * Φ i q) halfPlaneMeasure)
    (hv_int : ∀ t ∈ Ioc 0 T, ∀ i, Integrable
      (fun q ↦ scaleConsistentVec (δω t) (δu t) i q ^ 2 * Φ i q) halfPlaneMeasure)
    (hDR_meas : ∀ i, ∀ q ∈ Finset.range (k + 1), AEStronglyMeasurable
      (fun x ↦ bivDeriv q (k - q) (residualVec lam CBar cuBar cuRes uBar ωBar ψBar i) x *
        Real.sqrt (compensatedWeight Φ k i x)) halfPlaneMeasure)
    (hDv_meas : ∀ t ∈ Ioc 0 T, ∀ i, ∀ q ∈ Finset.range (k + 1), AEStronglyMeasurable
      (fun x ↦ bivDeriv q (k - q) (scaleConsistentVec (δω t) (δu t) i) x *
        Real.sqrt (compensatedWeight Φ k i x)) halfPlaneMeasure)
    (hDR_int : ∀ i, ∀ q ∈ Finset.range (k + 1), Integrable
      (fun x ↦ bivDeriv q (k - q) (residualVec lam CBar cuBar cuRes uBar ωBar ψBar i) x ^ 2 *
        compensatedWeight Φ k i x) halfPlaneMeasure)
    (hDv_int : ∀ t ∈ Ioc 0 T, ∀ i, ∀ q ∈ Finset.range (k + 1), Integrable
      (fun x ↦ bivDeriv q (k - q) (scaleConsistentVec (δω t) (δu t) i) x ^ 2 *
        compensatedWeight Φ k i x) halfPlaneMeasure)
    (hlow_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ≤ δ_star →
      vecWeightedInner Φ
          (closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t))
          (scaleConsistentVec (δω t) (δu t)) ≤
        -Λ_L_low * lowOrderEnergy Φ (scaleConsistentVec (δω t) (δu t)) ^ 2 +
          Λ_L_high * highOrderEnergy Φ k (scaleConsistentVec (δω t) (δu t)) ^ 2)
    (hhigh_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ≤ δ_star →
      highOrderInner Φ k
          (closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t))
          (scaleConsistentVec (δω t) (δu t)) ≤
        Λ_DL_low * lowOrderEnergy Φ (scaleConsistentVec (δω t) (δu t)) ^ 2 -
          Λ_DL_high * highOrderEnergy Φ k (scaleConsistentVec (δω t) (δu t)) ^ 2)
    (hlow_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ≤ δ_star →
      |vecWeightedInner Φ (nonlinearVec (δu t) (δω t) (δψ t) (δC t) (δcu t))
          (scaleConsistentVec (δω t) (δu t))| ≤
        Λ_N3 * fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ^ 3)
    (hhigh_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ≤ δ_star →
      μ_k * |highOrderInner Φ k (nonlinearVec (δu t) (δω t) (δψ t) (δC t) (δcu t))
          (scaleConsistentVec (δω t) (δu t))| ≤
        Λ_DN3 * fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) ^ 3)
    (hE0 : fullEnergy Φ k μ_k (scaleConsistentVec (δω 0) (δu 0)) < δ_star) :
    ∀ t ∈ Icc 0 T, fullEnergy Φ k μ_k (scaleConsistentVec (δω t) (δu t)) < δ_star :=
  single_radius_stability hΦ hμ_pos hδ_pos hclose hE_cont hE_deriv hlow_lin hhigh_lin hlow_nl
    hhigh_nl (fun t ht _ ↦ by
      rw [fullEnergyInner_def, highOrderInner_def]
      exact abs_residual_pairing_le_residualTotalConst_mul_fullEnergy hμ_pos.le hΦ hR_meas
        (hv_meas t ht) hR_int (hv_int t ht) hDR_meas (hDv_meas t ht) hDR_int (hDv_int t ht)) hE0

/-- **Two-radii nonlinear stability theorem**: for $\mu_k > 0$ and
$0 < \delta \le \min(\delta_0, \sqrt{\mu_k}\,\delta_k)$ satisfying the closing condition,
$\mathfrak{E}_0(0)^2 + \mu_k \mathfrak{H}_k(0)^2 < \delta^2$ implies
$\mathfrak{E}_0(t) < \delta_0$ and $\mathfrak{H}_k(t) < \delta_k$ on $[0, T]$. -/
theorem two_radii_stability {Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {T : ℝ}
    {v L N : ℝ → Fin 3 → (ℝ × ℝ → ℝ)}
    {Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high Λ_N3 Λ_DN3 Λ_R μ_k δ δ₀ δ_k : ℝ}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (hμ_pos : 0 < μ_k) (hδ_pos : 0 < δ)
    (hδ_inscribed : δ ≤ min δ₀ (Real.sqrt μ_k * δ_k))
    (hclose : (Λ_N3 + Λ_DN3) * δ + Λ_R / δ <
      stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k)
    (hE_cont : ContinuousOn (fun t ↦ fullEnergy Φ k μ_k (v t) ^ 2) (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ →
      HasDerivWithinAt (fun s ↦ fullEnergySq Φ k μ_k (v s))
        (2 * (fullEnergyInner Φ k μ_k (L t) (v t) +
          fullEnergyInner Φ k μ_k (N t) (v t) + fullEnergyInner Φ k μ_k R_vec (v t))) (Iic t) t)
    (hlow_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ → vecWeightedInner Φ (L t) (v t) ≤
      -Λ_L_low * lowOrderEnergy Φ (v t) ^ 2 + Λ_L_high * highOrderEnergy Φ k (v t) ^ 2)
    (hhigh_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ →
      highOrderInner Φ k (L t) (v t) ≤
        Λ_DL_low * lowOrderEnergy Φ (v t) ^ 2 - Λ_DL_high * highOrderEnergy Φ k (v t) ^ 2)
    (hlow_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ →
      |vecWeightedInner Φ (N t) (v t)| ≤ Λ_N3 * fullEnergy Φ k μ_k (v t) ^ 3)
    (hhigh_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ →
      μ_k * |highOrderInner Φ k (N t) (v t)| ≤ Λ_DN3 * fullEnergy Φ k μ_k (v t) ^ 3)
    (hres : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ →
      |fullEnergyInner Φ k μ_k R_vec (v t)| ≤ Λ_R * fullEnergy Φ k μ_k (v t))
    (hE0_sq : lowOrderEnergy Φ (v 0) ^ 2 + μ_k * highOrderEnergy Φ k (v 0) ^ 2 < δ ^ 2) :
    ∀ t ∈ Icc 0 T, lowOrderEnergy Φ (v t) < δ₀ ∧ highOrderEnergy Φ k (v t) < δ_k := by
  have hE0 : fullEnergy Φ k μ_k (v 0) < δ := by
    rw [← fullEnergy_sq_eq_add hμ_pos.le hΦ (v 0)] at hE0_sq
    nlinarith [fullEnergy_nonneg Φ k μ_k (v 0), sq_nonneg (fullEnergy Φ k μ_k (v 0) + δ)]
  have hball := single_radius_stability hΦ hμ_pos hδ_pos hclose hE_cont hE_deriv
    hlow_lin hhigh_lin hlow_nl hhigh_nl hres hE0
  exact fun t ht ↦ lowOrderEnergy_lt_and_highOrderEnergy_lt_of_fullEnergy_lt hμ_pos hδ_inscribed
    hΦ (hball t ht)

/-- **Pointwise PDE-evolution single-radius nonlinear stability**: derives energy continuity and
differentiability on $[0, T]$ directly from `hasDerivAt_fullEnergySq` under pointwise low-order
and top-order perturbation equations $\partial_t v_i = \mathcal{L}_i + \mathcal{N}_i +
\mathcal{R}_i$ with locally integrable dominating bounds, closing forward invariance of
$\{\mathfrak{E}_k < \delta_*\}$. -/
theorem single_radius_stability_of_pde_evol {Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {T : ℝ}
    {v L N : ℝ → Fin 3 → (ℝ × ℝ → ℝ)}
    {Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high Λ_N3 Λ_DN3 Λ_R μ_k δ_star : ℝ}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (hμ_pos : 0 < μ_k) (hδ_pos : 0 < δ_star)
    (hclose : (Λ_N3 + Λ_DN3) * δ_star + Λ_R / δ_star <
      stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k)
    (hpde : ∀ t ∈ Icc 0 T, ∃ (s : Set ℝ) (bound0 : Fin 3 → ℝ × ℝ → ℝ)
        (boundk : Fin 3 → ℕ → ℝ × ℝ → ℝ),
      s ∈ 𝓝 t ∧
      (∀ i, ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun q ↦ v τ i q ^ 2 * Φ i q) halfPlaneMeasure) ∧
      (∀ i, Integrable (fun q ↦ v t i q ^ 2 * Φ i q) halfPlaneMeasure) ∧
      (∀ i, AEStronglyMeasurable
        (fun q ↦ 2 * v t i q * (L t i q + N t i q + R_vec i q) * Φ i q) halfPlaneMeasure) ∧
      (∀ i, ∀ᵐ q ∂halfPlaneMeasure, ∀ τ ∈ s,
        ‖2 * v τ i q * (L τ i q + N τ i q + R_vec i q) * Φ i q‖ ≤ bound0 i q) ∧
      (∀ i, Integrable (bound0 i) halfPlaneMeasure) ∧
      (∀ i, ∀ᵐ q ∂halfPlaneMeasure, ∀ τ ∈ s,
        HasDerivAt (fun u ↦ v u i q) (L τ i q + N τ i q + R_vec i q) τ) ∧
      (∀ i, ∀ m ∈ Finset.range (k + 1), ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable
        (fun x ↦ bivDeriv m (k - m) (v τ i) x ^ 2 * compensatedWeight Φ k i x) halfPlaneMeasure) ∧
      (∀ i, ∀ m ∈ Finset.range (k + 1), Integrable
        (fun x ↦ bivDeriv m (k - m) (v t i) x ^ 2 * compensatedWeight Φ k i x) halfPlaneMeasure) ∧
      (∀ i, ∀ m ∈ Finset.range (k + 1), AEStronglyMeasurable
        (fun x ↦ 2 * bivDeriv m (k - m) (v t i) x * (bivDeriv m (k - m) (L t i) x +
          bivDeriv m (k - m) (N t i) x + bivDeriv m (k - m) (R_vec i) x) *
          compensatedWeight Φ k i x) halfPlaneMeasure) ∧
      (∀ i, ∀ m ∈ Finset.range (k + 1), ∀ᵐ x ∂halfPlaneMeasure, ∀ τ ∈ s,
        ‖2 * bivDeriv m (k - m) (v τ i) x * (bivDeriv m (k - m) (L τ i) x +
          bivDeriv m (k - m) (N τ i) x + bivDeriv m (k - m) (R_vec i) x) *
          compensatedWeight Φ k i x‖ ≤ boundk i m x) ∧
      (∀ i, ∀ m ∈ Finset.range (k + 1), Integrable (boundk i m) halfPlaneMeasure) ∧
      (∀ i, ∀ m ∈ Finset.range (k + 1), ∀ᵐ x ∂halfPlaneMeasure, ∀ τ ∈ s,
        HasDerivAt (fun u ↦ bivDeriv m (k - m) (v u i) x) (bivDeriv m (k - m) (L τ i) x +
          bivDeriv m (k - m) (N τ i) x + bivDeriv m (k - m) (R_vec i) x) τ) ∧
      (∀ i, Integrable (fun q ↦ L t i q * v t i q * Φ i q) halfPlaneMeasure ∧
        Integrable (fun q ↦ N t i q * v t i q * Φ i q) halfPlaneMeasure ∧
        Integrable (fun q ↦ R_vec i q * v t i q * Φ i q) halfPlaneMeasure) ∧
      (∀ i, ∀ m ∈ Finset.range (k + 1),
        Integrable (fun x ↦ bivDeriv m (k - m) (L t i) x * bivDeriv m (k - m) (v t i) x *
          compensatedWeight Φ k i x) halfPlaneMeasure ∧
        Integrable (fun x ↦ bivDeriv m (k - m) (N t i) x * bivDeriv m (k - m) (v t i) x *
          compensatedWeight Φ k i x) halfPlaneMeasure ∧
        Integrable (fun x ↦ bivDeriv m (k - m) (R_vec i) x * bivDeriv m (k - m) (v t i) x *
          compensatedWeight Φ k i x) halfPlaneMeasure))
    (hlow_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star → vecWeightedInner Φ (L t) (v t) ≤
      -Λ_L_low * lowOrderEnergy Φ (v t) ^ 2 + Λ_L_high * highOrderEnergy Φ k (v t) ^ 2)
    (hhigh_lin : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      highOrderInner Φ k (L t) (v t) ≤
        Λ_DL_low * lowOrderEnergy Φ (v t) ^ 2 - Λ_DL_high * highOrderEnergy Φ k (v t) ^ 2)
    (hlow_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      |vecWeightedInner Φ (N t) (v t)| ≤ Λ_N3 * fullEnergy Φ k μ_k (v t) ^ 3)
    (hhigh_nl : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      μ_k * |highOrderInner Φ k (N t) (v t)| ≤ Λ_DN3 * fullEnergy Φ k μ_k (v t) ^ 3)
    (hres : ∀ t ∈ Ioc 0 T, fullEnergy Φ k μ_k (v t) ≤ δ_star →
      |fullEnergyInner Φ k μ_k R_vec (v t)| ≤ Λ_R * fullEnergy Φ k μ_k (v t))
    (hE0 : fullEnergy Φ k μ_k (v 0) < δ_star) :
    ∀ t ∈ Icc 0 T, fullEnergy Φ k μ_k (v t) < δ_star := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun τ ↦ fullEnergySq Φ k μ_k (v τ))
      (2 * (fullEnergyInner Φ k μ_k (L t) (v t) +
        fullEnergyInner Φ k μ_k (N t) (v t) + fullEnergyInner Φ k μ_k R_vec (v t))) t := by
    intro t ht
    obtain ⟨s, b0, bk, hs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hpde t ht
    exact hasDerivAt_fullEnergySq hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hcont : ContinuousOn (fun t ↦ fullEnergy Φ k μ_k (v t) ^ 2) (Icc 0 T) := by
    rw [show (fun t ↦ fullEnergy Φ k μ_k (v t) ^ 2) = fun t ↦ fullEnergySq Φ k μ_k (v t) from
      funext fun t ↦ fullEnergy_sq hμ_pos.le hΦ (v t)]
    exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  exact single_radius_stability hΦ hμ_pos hδ_pos hclose hcont
    (fun t ht _ ↦ (hd t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    hlow_lin hhigh_lin hlow_nl hhigh_nl hres hE0

/-! ### 4. Finite-time physical blowup reconstruction from a signed amplitude rate -/

/-- Reconstructed physical 3D velocity $\tilde u(\mathring x, \mathring t)$ from dynamically
rescaled swirl and streamfunction fields. -/
def reconstructedVelocity3D (s_u s_r z_c t_resc : ℝ → ℝ) (u ψ : ℝ → ℝ × ℝ → ℝ) (s : ℝ) :
    Vec3 → Vec3 := houLuoVelocity3D (dynamicRescaledField s_u s_r z_c t_resc u s)
      (dynamicRescaledField (fun τ ↦ s_u τ * s_r τ) s_r z_c t_resc ψ s)
theorem reconstructedVelocity3D_def (s_u s_r z_c t_resc : ℝ → ℝ) (u ψ : ℝ → ℝ × ℝ → ℝ) (s : ℝ) :
    reconstructedVelocity3D s_u s_r z_c t_resc u ψ s =
      houLuoVelocity3D (dynamicRescaledField s_u s_r z_c t_resc u s)
        (dynamicRescaledField (fun τ ↦ s_u τ * s_r τ) s_r z_c t_resc ψ s) := rfl
@[simp, grind =] theorem reconstructedVelocity3D_apply (s_u s_r z_c t_resc : ℝ → ℝ)
    (u ψ : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (x : Vec3) :
    reconstructedVelocity3D s_u s_r z_c t_resc u ψ s x =
      houLuoVelocity3D (dynamicRescaledField s_u s_r z_c t_resc u s)
        (dynamicRescaledField (fun τ ↦ s_u τ * s_r τ) s_r z_c t_resc ψ s) x := rfl
/-- Physical blowup time $T = \mathring t(0) + \int_0^\infty \mathrm{s}_u(\tau)^{-1}\,d\tau$. -/
def physicalBlowupTime (t_phys s_u : ℝ → ℝ) : ℝ := t_phys 0 + ∫ τ in Ici 0, (s_u τ)⁻¹
theorem physicalBlowupTime_def (t_phys s_u : ℝ → ℝ) :
    physicalBlowupTime t_phys s_u = t_phys 0 + ∫ τ in Ici 0, (s_u τ)⁻¹ := rfl
@[simp, grind =] theorem physicalBlowupTime_apply (t_phys s_u : ℝ → ℝ) :
    physicalBlowupTime t_phys s_u = t_phys 0 + ∫ τ in Ici 0, (s_u τ)⁻¹ := rfl
/-- **Modulation sign certification**: $c_u = -1 + c_{u,\mathrm{res}} + \delta c_u$ with
$|\delta c_u| \le M_{c_u} \delta_*$ and $1 - c_{u,\mathrm{res}} - M_{c_u}\delta_* > 0$ yields a
uniform negative upper bound on $c_u$. -/
theorem cu_le_neg_of_modulation_cert {cuRes M_cu δ_star c_u δcu : ℝ}
    (hdecomp : c_u = -1 + cuRes + δcu) (hbound : |δcu| ≤ M_cu * δ_star)
    (hcert : 0 < 1 - cuRes - M_cu * δ_star) :
    c_u ≤ -(1 - cuRes - M_cu * δ_star) ∧ -(1 - cuRes - M_cu * δ_star) < 0 := by
  have hle : δcu ≤ M_cu * δ_star := (le_abs_self δcu).trans hbound
  exact ⟨by linarith, by linarith⟩
/-- **$L^\infty(\mathbb{R}^3)$ lower bound at any point of continuity**. -/
theorem eLpNorm_top_ge_of_continuousAt {W : Vec3 → Vec3} {x₀ : Vec3} (hW : ContinuousAt W x₀) :
    ENNReal.ofReal ‖W x₀‖ ≤ MeasureTheory.eLpNorm W ⊤ MeasureTheory.volume := by
  refine le_trans ?_ MeasureTheory.eLpNormEssSup_le_eLpNorm_top
  by_cases htop : MeasureTheory.eLpNormEssSup W MeasureTheory.volume = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    by_contra hlt; push Not at hlt
    let E_sup : ℝ := (MeasureTheory.eLpNormEssSup W MeasureTheory.volume).toReal
    let r : ℝ := (E_sup + ‖W x₀‖) / 2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hW.norm (‖W x₀‖ - r)
      (by dsimp [r]; linarith [show E_sup < ‖W x₀‖ from hlt])
    have hae_not : ∀ᵐ y ∂MeasureTheory.volume, y ∉ Metric.ball x₀ δ := by
      filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := W) (μ := MeasureTheory.volume)]
        with y hy hy_mem
      have hdist := hδ (Metric.mem_ball.mp hy_mem); rw [Real.dist_eq] at hdist
      have hle_real : ‖W y‖ ≤ E_sup := by
        rwa [← ENNReal.ofReal_le_iff_le_toReal htop, ofReal_norm]
      dsimp [r] at hdist; linarith [(abs_lt.mp hdist).1, show E_sup < ‖W x₀‖ from hlt]
    have hzero : MeasureTheory.volume (Metric.ball x₀ δ) = 0 := by
      simpa only [Metric.ball, not_not, Set.mem_ofPred_eq] using ae_iff.mp hae_not
    exact (Metric.measure_ball_pos MeasureTheory.volume x₀ hδ_pos).ne' hzero
private lemma continuousOn_of_hasDerivWithinAt_Ici {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivWithinAt f (f' t) (Ici a) t) : ContinuousOn f (Ici a) :=
  fun t ht ↦ (hf t ht).continuousWithinAt

private lemma eq_mul_exp_neg_integral_of_hasDerivWithinAt {y a : ℝ → ℝ}
    (ha : ContinuousOn a (Ici 0)) (hy : ∀ t ≥ 0, HasDerivWithinAt y (-a t * y t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : y t = y 0 * Real.exp (-∫ τ in (0 : ℝ)..t, a τ) := by
  let aExt : ℝ → ℝ := fun z ↦ a (max z 0)
  have haExt : Continuous aExt :=
    ha.comp_continuous (continuous_id.max continuous_const) fun z ↦ le_max_right z 0
  let G : ℝ → ℝ := fun τ ↦ y τ * Real.exp (∫ z in (0 : ℝ)..τ, aExt z)
  have hG_deriv : ∀ τ ≥ 0, HasDerivWithinAt G 0 (Ici 0) τ := fun τ hτ ↦ by
    have hI : HasDerivAt (fun w ↦ ∫ z in (0 : ℝ)..w, aExt z) (a τ) τ := by
      simpa [aExt, max_eq_left hτ] using
        intervalIntegral.integral_hasDerivAt_right (haExt.intervalIntegrable 0 τ)
          haExt.aestronglyMeasurable.stronglyMeasurableAtFilter haExt.continuousAt
    exact ((hy τ hτ).mul hI.exp.hasDerivWithinAt).congr_deriv (by ring)
  have hG_eq : G t = G 0 := constant_of_has_deriv_right_zero
    ((continuousOn_of_hasDerivWithinAt_Ici hG_deriv).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hG_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  have hint_eq : ∫ z in (0 : ℝ)..t, aExt z = ∫ z in (0 : ℝ)..t, a z :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le ht] at hz; simp [aExt, max_eq_left hz.1]
  dsimp [G] at hG_eq; rw [intervalIntegral.integral_same, Real.exp_zero, mul_one, hint_eq] at hG_eq
  calc y t = y t * Real.exp (∫ z in (0 : ℝ)..t, a z) * Real.exp (-∫ z in (0 : ℝ)..t, a z) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = y 0 * Real.exp (-∫ z in (0 : ℝ)..t, a z) := by rw [hG_eq]

/-- **Finite-time physical blowup from a signed amplitude rate**: any dynamically rescaled Euler
trajectory at $\lambda = 1/2$ defined for all $t \ge 0$ with $c_u(t) \le -\gamma_u < 0$ and
$|C(t)| \le C_*$ reconstructs to a finite blowup time $T < \infty$ with convergent center,
exponential axial vorticity growth, unbounded $L^\infty(\mathbb{R}^3)$ vorticity, and no $C^1$
spacetime continuation across the singular point. -/
theorem physical_blowup_of_signed_rate
    {s_u s_r t_phys z_c C c_u t_resc : ℝ → ℝ} {u ψ : ℝ → ℝ × ℝ → ℝ} {uBar0 γ_u C_star : ℝ}
    (hsu0 : 0 < s_u 0) (hsr0 : 0 < s_r 0) (hγ : 0 < γ_u) (huBar0 : uBar0 ≠ 0)
    (hsu_deriv : ∀ t ≥ 0, HasDerivWithinAt s_u (-c_u t * s_u t) (Ici 0) t)
    (htp_deriv : ∀ t ≥ 0, HasDerivWithinAt t_phys ((s_u t)⁻¹) (Ici 0) t)
    (hsr_deriv : ∀ t ≥ 0, HasDerivWithinAt s_r (-(1 / 2 : ℝ) * s_r t) (Ici 0) t)
    (hzc_deriv : ∀ t ≥ 0, HasDerivWithinAt z_c (-C t * s_r t) (Ici 0) t)
    (hcu_cont : ContinuousOn c_u (Ici 0)) (hC_cont : ContinuousOn C (Ici 0))
    (hcu_le : ∀ t ≥ 0, c_u t ≤ -γ_u) (hC_le : ∀ t ≥ 0, |C t| ≤ C_star)
    (hu_norm : ∀ t ≥ 0, u t (0, 0) = uBar0) (ht_inv : ∀ t ≥ 0, t_resc (t_phys t) = t)
    (hu_reg : ∀ t ≥ 0, ContinuousAt (u t) (0, 0))
    (hψ_reg : ∀ t ≥ 0, ContinuousAt (partialZ (ψ t)) (0, 0))
    (hcurl_cont : ∀ t ≥ 0,
      ContinuousAt (vecCurl (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t)))
        (WithLp.toLp 2 ![0, 0, z_c t])) :
    (∀ t ≥ 0, 0 < s_u t ∧ s_u 0 * Real.exp (γ_u * t) ≤ s_u t) ∧
    StrictMonoOn t_phys (Ici 0) ∧
    Tendsto t_phys atTop (𝓝 (physicalBlowupTime t_phys s_u)) ∧
    (∀ t ≥ 0, 0 < physicalBlowupTime t_phys s_u - t_phys t ∧
      physicalBlowupTime t_phys s_u - t_phys t ≤ Real.exp (-γ_u * t) / (γ_u * s_u 0)) ∧
    (∀ t ≥ 0, s_r t = s_r 0 * Real.exp (-(t / 2))) ∧
    (∀ t ≥ 0, |(vecCurl (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t))
        (WithLp.toLp 2 ![0, 0, z_c t])) 2| = 2 * |uBar0| * s_u t) ∧
    Tendsto (fun t ↦ |(vecCurl (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t))
        (WithLp.toLp 2 ![0, 0, z_c t])) 2|) atTop atTop ∧
    Tendsto (fun t ↦ MeasureTheory.eLpNorm
        (vecCurl (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t)))
        ⊤ MeasureTheory.volume) atTop (𝓝 ⊤) ∧
    (∃ z_star : ℝ, Tendsto z_c atTop (𝓝 z_star) ∧ ∀ w : Spacetime3 → Vec3,
      (∀ y : Vec3, ∀ s ∈ Ico (t_phys 0) (physicalBlowupTime t_phys s_u),
        w (y, s) = reconstructedVelocity3D s_u s_r z_c t_resc u ψ s y) →
      ¬ ContDiffAt ℝ 1 w (WithLp.toLp 2 ![0, 0, z_star], physicalBlowupTime t_phys s_u)) := by
  let u3D := reconstructedVelocity3D s_u s_r z_c t_resc u ψ
  let T := physicalBlowupTime t_phys s_u
  have hsu_growth : ∀ t ≥ 0, 0 < s_u t ∧ s_u 0 * Real.exp (γ_u * t) ≤ s_u t := fun t ht ↦ by
    rw [eq_mul_exp_neg_integral_of_hasDerivWithinAt hcu_cont hsu_deriv ht]
    refine ⟨mul_pos hsu0 (Real.exp_pos _),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hsu0.le⟩
    have hint1 : IntervalIntegrable c_u volume 0 t :=
      (hcu_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
    have hle_int := intervalIntegral.integral_mono_on ht hint1 intervalIntegrable_const
      fun τ hτ ↦ hcu_le τ hτ.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int; linarith
  have htp_cont : ContinuousOn t_phys (Ici 0) := continuousOn_of_hasDerivWithinAt_Ici htp_deriv
  have htp_mono : StrictMonoOn t_phys (Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun τ ↦ (s_u τ)⁻¹)
      (convex_Ici 0) htp_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht0 : 0 < t := by simpa [interior_Ici] using ht
      exact ((htp_deriv t ht0.le).hasDerivAt (Ici_mem_nhds ht0)).hasDerivWithinAt
    · have ht0 : 0 < t := by simpa [interior_Ici] using ht
      exact inv_pos.mpr (hsu_growth t ht0.le).1
  have hexp_inv_bound : ∀ τ ≥ 0, (s_u τ)⁻¹ ≤ (s_u 0)⁻¹ * Real.exp (-γ_u * τ) := fun τ hτ0 ↦ by
    rw [show (s_u 0)⁻¹ * Real.exp (-γ_u * τ) = (s_u 0 * Real.exp (γ_u * τ))⁻¹ by
      rw [mul_inv, ← Real.exp_neg, neg_mul]]
    exact inv_anti₀ (mul_pos hsu0 (Real.exp_pos _)) (hsu_growth τ hτ0).2
  have hsu_inv_meas : ∀ t ≥ 0, IntegrableOn (fun τ ↦ (s_u τ)⁻¹) (Ioi t) := fun t ht ↦ by
    have hcont : ContinuousOn (fun τ ↦ (s_u τ)⁻¹) (Ioi t) :=
      ((continuousOn_of_hasDerivWithinAt_Ici hsu_deriv).mono (Ioi_subset_Ici ht)).inv₀
        fun τ hτ ↦ (hsu_growth τ (ht.trans hτ.le)).1.ne'
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) t).const_mul (s_u 0)⁻¹).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hsu_growth τ (ht.trans hτ.le)).1.le)]
    exact hexp_inv_bound τ (ht.trans hτ.le)
  have htp_lim : Tendsto t_phys atTop (𝓝 (limUnder atTop t_phys)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (f' := fun τ ↦ (s_u τ)⁻¹)
      (fun t (ht : 0 < t) ↦ (htp_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))
      (hsu_inv_meas 0 le_rfl)
  have hT_eq : T = limUnder atTop t_phys := by
    dsimp [T]; rw [integral_Ici_eq_integral_Ioi]
    linarith [integral_Ioi_of_hasDerivAt_of_tendsto (f' := fun τ ↦ (s_u τ)⁻¹) (htp_cont 0 le_rfl)
      (fun t (ht : 0 < t) ↦ (htp_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))
      (hsu_inv_meas 0 le_rfl) htp_lim]
  have htp_tend : Tendsto t_phys atTop (𝓝 T) := hT_eq ▸ htp_lim
  have htail : ∀ t ≥ 0, 0 < T - t_phys t ∧ T - t_phys t ≤ Real.exp (-γ_u * t) / (γ_u * s_u 0) :=
    fun t ht ↦ by
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f' := fun τ ↦ (s_u τ)⁻¹)
        ((htp_cont t ht).mono (Ici_subset_Ici.mpr ht))
        (fun τ (htτ : t < τ) ↦
          (htp_deriv τ (ht.trans htτ.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt htτ)))
        (hsu_inv_meas t ht) htp_tend
      have ht1_nn : (0 : ℝ) ≤ t + 1 := add_nonneg ht zero_le_one
      have hle_lim : t_phys (t + 1) ≤ T := ge_of_tendsto htp_tend
        ((eventually_ge_atTop (t + 1)).mono fun s hs ↦
          htp_mono.monotoneOn ht1_nn (ht1_nn.trans hs) hs)
      have hdom := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) t).const_mul (s_u 0)⁻¹
      have hmono := integral_mono_ae (hsu_inv_meas t ht) hdom (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
        exact hexp_inv_bound τ (ht.trans hτ.le))
      rw [hftc, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hγ) t] at hmono
      exact ⟨by linarith [htp_mono ht ht1_nn (lt_add_one t)],
        hmono.trans_eq (by field_simp [hγ.ne', hsu0.ne'])⟩
  have hsr_eq : ∀ t ≥ 0, s_r t = s_r 0 * Real.exp (-(t / 2)) := fun t ht ↦ by
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      eq_mul_exp_neg_integral_of_hasDerivWithinAt (a := fun _ ↦ (1 / 2 : ℝ))
        continuousOn_const hsr_deriv ht
  have hsr_pos : ∀ t ≥ 0, 0 < s_r t := fun t ht ↦ by
    rw [hsr_eq t ht]; exact mul_pos hsr0 (Real.exp_pos _)
  have hzc_int : IntegrableOn (fun τ ↦ -C τ * s_r τ) (Ioi 0) := by
    have hcont : ContinuousOn (fun τ ↦ -C τ * s_r τ) (Ioi 0) :=
      (hC_cont.mono Ioi_subset_Ici_self).neg.mul
        ((continuousOn_of_hasDerivWithinAt_Ici hsr_deriv).mono Ioi_subset_Ici_self)
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul
      (C_star * s_r 0)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (hsr_pos τ hτ.le), hsr_eq τ hτ.le]
    exact (mul_le_mul_of_nonneg_right (hC_le τ hτ.le)
      (mul_pos hsr0 (Real.exp_pos (-(τ / 2)))).le).trans_eq
      (by rw [show -(τ / 2) = -(1 / 2 : ℝ) * τ by ring]; ring)
  let z_star : ℝ := limUnder atTop z_c
  have hzc_tend : Tendsto z_c atTop (𝓝 z_star) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (f' := fun τ ↦ -C τ * s_r τ)
      (fun τ (hτ : 0 < τ) ↦ (hzc_deriv τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)) hzc_int
  have hcurl_axis : ∀ t ≥ 0,
      |(vecCurl (u3D (t_phys t)) (WithLp.toLp 2 ![0, 0, z_c t])) 2| = 2 * |uBar0| * s_u t :=
    fun t ht ↦ by
      let u_b := dynamicRescaledField s_u s_r z_c t_resc u (t_phys t)
      let ψ_b := dynamicRescaledField (fun τ ↦ s_u τ * s_r τ) s_r z_c t_resc ψ (t_phys t)
      have hcoords : ContinuousAt (dynamicRescaledCoords s_r z_c t) (0, z_c t) := by
        change ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 / s_r t, (q.2 - z_c t) / s_r t)) (0, z_c t)
        fun_prop
      have hcoords_val : dynamicRescaledCoords s_r z_c t (0, z_c t) = (0, 0) := by
        simp [dynamicRescaledCoords_def]
      have hu_cont : ContinuousAt u_b (0, z_c t) := by
        rw [show u_b = fun q ↦ s_u t * u t (dynamicRescaledCoords s_r z_c t q) from
          funext fun _ ↦ by simp [u_b, dynamicRescaledField_apply, ht_inv t ht]]
        exact continuousAt_const.mul ((hcoords_val ▸ hu_reg t ht).comp hcoords)
      have hpz_eq : partialZ ψ_b =
          fun q ↦ s_u t * partialZ (ψ t) (dynamicRescaledCoords s_r z_c t q) := funext fun q ↦ by
        let g : ℝ → ℝ := fun w ↦ ψ t (q.1 / s_r t, (s_r t)⁻¹ * w)
        rw [show ψ_b = fun p ↦ (s_u t * s_r t) * ψ t (p.1 / s_r t, (p.2 - z_c t) / s_r t) from
            funext fun _ ↦ by
              simp [ψ_b, dynamicRescaledField_apply, ht_inv t ht, dynamicRescaledCoords_def],
          partialZ_def, show (fun z₀ ↦ (s_u t * s_r t) *
              ψ t (q.1 / s_r t, (z₀ - z_c t) / s_r t)) =
            fun z₀ ↦ (s_u t * s_r t) * g (z₀ - z_c t) from
              funext fun _ ↦ by simp [g, div_eq_inv_mul],
          deriv_const_mul_field, deriv_comp_sub_const,
          deriv_comp_mul_left (c := (s_r t)⁻¹) (f := fun z ↦ ψ t (q.1 / s_r t, z))
            (x := q.2 - z_c t),
          smul_eq_mul, ← div_eq_inv_mul (q.2 - z_c t) (s_r t), partialZ_def (ψ t),
          dynamicRescaledCoords_def]
        field_simp [(hsr_pos t ht).ne']
      have hψ_cont : ContinuousAt (partialZ ψ_b) (0, z_c t) := by
        rw [hpz_eq]; exact continuousAt_const.mul ((hcoords_val ▸ hψ_reg t ht).comp hcoords)
      have hax := vecCurl_houLuoVelocity3D_axis_two (u_b := u_b) (ψ_b := ψ_b) (z_c t)
        hu_cont hψ_cont
      have hu_b0 : u_b (0, z_c t) = s_u t * uBar0 := by
        simp [u_b, dynamicRescaledField_apply, ht_inv t ht, hcoords_val, hu_norm t ht]
      change |(vecCurl (houLuoVelocity3D u_b ψ_b) (WithLp.toLp 2 ![0, 0, z_c t])) 2| = _
      rw [hax, hu_b0, abs_mul, abs_mul, abs_two, abs_of_pos (hsu_growth t ht).1]; ring
  have haxis_tend : Tendsto (fun t ↦
      |(vecCurl (u3D (t_phys t)) (WithLp.toLp 2 ![0, 0, z_c t])) 2|) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp
      (((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hγ)).const_mul_atTop
        (mul_pos (mul_pos two_pos (abs_pos.mpr huBar0)) hsu0))) b
    refine ⟨max M 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right M 0).trans ht
    rw [hcurl_axis t ht0]
    exact (hM t ((le_max_left M 0).trans ht)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsu_growth t ht0).2 (by positivity))
  have hlinfty_tend : Tendsto (fun t ↦
      MeasureTheory.eLpNorm (vecCurl (u3D (t_phys t))) ⊤ MeasureTheory.volume) atTop (𝓝 ⊤) :=
    tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_nhds_top.mpr (tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (vecCurl (u3D (t_phys t)) (WithLp.toLp 2 ![0, 0, z_c t])) 2)
      haxis_tend)) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        eLpNorm_top_ge_of_continuousAt (hcurl_cont t ht))
  have hno_cont : ∀ w : Spacetime3 → Vec3,
      (∀ y : Vec3, ∀ s ∈ Ico (t_phys 0) T, w (y, s) = u3D s y) →
      ¬ ContDiffAt ℝ 1 w (WithLp.toLp 2 ![0, 0, z_star], T) := fun w hw_eq hcd ↦ by
    let p_star : Spacetime3 := (WithLp.toLp 2 ![0, 0, z_star], T)
    obtain ⟨r, hr_pos, hr_bdd⟩ :=
      Metric.continuousAt_iff.mp (hcd.continuousAt_fderiv (by norm_num : (1 : ℕ∞ω) ≠ 0)) 1 one_pos
    let B : ℝ := ‖fderiv ℝ w p_star‖ + 1
    have hnorm_fd : ∀ p ∈ Metric.ball p_star r, ‖fderiv ℝ w p‖ ≤ B := fun p hp ↦ by
      have htri := norm_sub_norm_le (fderiv ℝ w p) (fderiv ℝ w p_star)
      rw [← dist_eq_norm] at htri; linarith [hr_bdd (Metric.mem_ball.mp hp)]
    let pt : ℝ → Spacetime3 := fun t ↦ (WithLp.toLp 2 ![0, 0, z_c t], t_phys t)
    have hcont_mk : Continuous (fun z : ℝ ↦ (WithLp.toLp 2 ![0, 0, z] : Vec3)) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id])
    have hpt_tend : Tendsto pt atTop (𝓝 p_star) :=
      ((hcont_mk.tendsto z_star).comp hzc_tend).prodMk_nhds htp_tend
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp (hcd.eventually (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hpt_tend (Metric.ball_mem_nhds p_star (lt_min hr_pos hr₁_pos)))
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (haxis_tend (Ioi_mem_atTop (2 * B)))
    let t₀ : ℝ := max (max N N') 0
    have ht₀_0 : 0 ≤ t₀ := le_max_right _ _
    have hmem_ball' := hN t₀ ((le_max_left N N').trans (le_max_left _ _))
    have hw_diff : DifferentiableAt ℝ w (pt t₀) :=
      (hr₁ (Metric.ball_subset_ball (min_le_right _ _) hmem_ball')).differentiableAt
        (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hslice_eq : (fun y : Vec3 ↦ w (y, t_phys t₀)) = u3D (t_phys t₀) := funext fun y ↦
      hw_eq y (t_phys t₀) ⟨htp_mono.monotoneOn le_rfl ht₀_0 ht₀_0, sub_pos.mp (htail t₀ ht₀_0).1⟩
    let x₀ : Vec3 := WithLp.toLp 2 ![0, 0, z_c t₀]
    have hfd_bdd : ∀ j : Fin 3, ∀ e : Vec3, ‖e‖ = 1 →
        |fderiv ℝ (fun y ↦ w (y, t_phys t₀) j) x₀ e| ≤ B := fun j e he1 ↦ by
      let proj_j : Vec3 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
          (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
      have hfd_j : HasFDerivAt (fun y : Vec3 ↦ w (y, t_phys t₀) j)
          (proj_j.comp ((fderiv ℝ w (pt t₀)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ))) x₀ :=
        proj_j.hasFDerivAt.comp x₀ (hw_diff.hasFDerivAt.comp x₀
          ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (t_phys t₀) x₀)))
      rw [hfd_j.fderiv]; change |((fderiv ℝ w (pt t₀)) (e, 0)) j| ≤ B
      have h1 := PiLp.norm_apply_le ((fderiv ℝ w (pt t₀)) (e, 0)) j; rw [Real.norm_eq_abs] at h1
      have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ w (pt t₀)) (e, (0 : ℝ))
      simp only [Prod.norm_def, he1, norm_zero, max_eq_left zero_le_one, mul_one] at h2
      exact (h1.trans h2).trans
        (hnorm_fd (pt t₀) (Metric.ball_subset_ball (min_le_left _ _) hmem_ball'))
    have hcurl_le : |vecCurl (u3D (t_phys t₀)) x₀ 2| ≤ 2 * B := by
      rw [← hslice_eq, vecCurl_apply, curlIndexPair_two]
      have hle0 := hfd_bdd 1 (EuclideanSpace.single 0 1) (by simp [PiLp.norm_single])
      have hle1 := hfd_bdd 0 (EuclideanSpace.single 1 1) (by simp [PiLp.norm_single])
      exact (abs_sub _ _).trans (by linarith)
    exact (hN' t₀ ((le_max_right N N').trans (le_max_left _ _))).not_ge hcurl_le
  exact ⟨hsu_growth, htp_mono, htp_tend, htail, hsr_eq, hcurl_axis, haxis_tend, hlinfty_tend,
    ⟨z_star, hzc_tend, hno_cont⟩⟩

/-! ### 5. Intended-domain non-vacuity witnesses -/

private lemma integrable_halfPlane_gaussian_quad :
    Integrable (fun q : ℝ × ℝ ↦ (1 + meridionalRhoSq q) * Real.exp (-2 * meridionalRhoSq q))
      halfPlaneMeasure := by
  have h1d0 : Integrable (fun x : ℝ ↦ Real.exp (-(2 : ℝ) * x ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have h1d2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(2 : ℝ) * x ^ 2)) volume := by
    simpa [neg_mul] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 2)
  rw [halfPlaneMeasure_def]
  have hsum : Integrable _ (volume : Measure (ℝ × ℝ)) :=
    ((h1d0.mul_prod h1d0).add (h1d2.mul_prod h1d0)).add (h1d0.mul_prod h1d2)
  refine (hsum.mono_measure Measure.restrict_le_self).congr (Eventually.of_forall fun q ↦ ?_)
  simp only [Pi.add_apply, meridionalRhoSq_apply]
  rw [show -2 * (q.1 ^ 2 + q.2 ^ 2) = -2 * q.1 ^ 2 + (-2 * q.2 ^ 2) by ring, Real.exp_add]; ring

private lemma weightedNormSq_smoothQuad_gaussian_pos :
    0 < weightedNormSq (smoothQuadraticWeight 0)
      (fun q : ℝ × ℝ ↦ Real.exp (-meridionalRhoSq q)) := by
  have hcont : Continuous fun q : ℝ × ℝ ↦
      Real.exp (-meridionalRhoSq q) ^ 2 * smoothQuadraticWeight 0 q := by
    simp only [smoothQuadraticWeight_apply, meridionalRhoSq_apply]; fun_prop
  have hint : Integrable (fun q : ℝ × ℝ ↦
      Real.exp (-meridionalRhoSq q) ^ 2 * smoothQuadraticWeight 0 q) halfPlaneMeasure :=
    integrable_halfPlane_gaussian_quad.congr (Eventually.of_forall fun q ↦ by
      dsimp only
      rw [smoothQuadraticWeight_apply, sq, ← Real.exp_add,
        show -meridionalRhoSq q + -meridionalRhoSq q = -2 * meridionalRhoSq q by ring, mul_comm])
  have hsub : {q : ℝ × ℝ | 0 < q.1} ⊆ {q : ℝ × ℝ | 0 ≤ q.1} := fun _ (hq : 0 < _) ↦ hq.le
  have hnn : ∀ᵐ q ∂volume, 0 ≤ Real.exp (-meridionalRhoSq q) ^ 2 * smoothQuadraticWeight 0 q :=
    Eventually.of_forall fun q ↦ by
      simp only [smoothQuadraticWeight_apply, meridionalRhoSq_apply]; positivity
  have hle : ∫ q in {q : ℝ × ℝ | 0 < q.1},
      Real.exp (-meridionalRhoSq q) ^ 2 * smoothQuadraticWeight 0 q ≤
      weightedNormSq (smoothQuadraticWeight 0) (fun q ↦ Real.exp (-meridionalRhoSq q)) := by
    rw [weightedNormSq_def, halfPlaneMeasure_def]
    exact setIntegral_mono_set hint (ae_restrict_of_ae hnn) hsub.eventuallySubset
  have hint_open : IntegrableOn
      (fun q : ℝ × ℝ ↦ Real.exp (-meridionalRhoSq q) ^ 2 * smoothQuadraticWeight 0 q)
      {q : ℝ × ℝ | 0 < q.1} volume := by
    rw [halfPlaneMeasure_def] at hint; exact IntegrableOn.mono_set hint hsub
  have hpt_pos : 0 < Real.exp (-meridionalRhoSq (1, 0)) ^ 2 * smoothQuadraticWeight 0 (1, 0) := by
    rw [smoothQuadraticWeight_apply, meridionalRhoSq_apply]; positivity
  have hpos_open : 0 < ∫ q in {q : ℝ × ℝ | 0 < q.1},
      Real.exp (-meridionalRhoSq q) ^ 2 * smoothQuadraticWeight 0 q :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hnn) hint_open).mpr
      (((isOpen_ne.preimage hcont).inter (isOpen_lt continuous_const continuous_fst)).measure_pos
        volume ⟨(1, 0), ⟨hpt_pos.ne', by norm_num⟩⟩)
  exact hpos_open.trans_le hle

private lemma bivDeriv_smul_const (qr qz : ℕ) (c : ℝ) :
    ∀ f : ℝ × ℝ → ℝ, bivDeriv qr qz (c • f) = c • bivDeriv qr qz f := by
  induction qr with
  | zero => induction qz with
    | zero => intro _; simp only [bivDeriv_zero_zero]
    | succ qz ih =>
      intro f; ext q
      rw [bivDeriv_zero_succ, Pi.smul_apply, bivDeriv_zero_succ, ih, partialZ_def, partialZ_def]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact deriv_const_mul_field c
  | succ qr ih =>
    intro f; ext q
    rw [bivDeriv_succ_left, Pi.smul_apply, bivDeriv_succ_left, ih, partialRho_def, partialRho_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact deriv_const_mul_field c

/-- **Intended-domain non-vacuity witness for single-radius and two-radii nonlinear stability**
at top order $k = 4$ with $\mu_k = 1/2 \in (0, 1)$, nonzero residual, and strictly positive
linear, cubic nonlinear, and residual constants. -/
theorem exists_intended_single_and_two_radii_stability_witness :
    ∃ (Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (T : ℝ) (v L N : ℝ → Fin 3 → (ℝ × ℝ → ℝ))
      (Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high Λ_N3 Λ_DN3 Λ_R μ_k δ_star δ₀ δ_k : ℝ),
      (∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) ∧ 0 < k ∧ 0 < μ_k ∧ μ_k ≤ 1 ∧ 0 < δ_star ∧
      0 < Λ_N3 ∧ 0 < Λ_DN3 ∧ 0 < Λ_R ∧ R_vec ≠ 0 ∧
      δ_star ≤ min δ₀ (Real.sqrt μ_k * δ_k) ∧
      (Λ_N3 + Λ_DN3) * δ_star + Λ_R / δ_star <
        stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k ∧
      0 < fullEnergy Φ k μ_k (v 0) ∧ fullEnergy Φ k μ_k (v 0) < δ_star ∧
      (∀ t i q, HasDerivAt (fun s ↦ v s i q) (L t i q + N t i q + R_vec i q) t) ∧
      (∀ t ∈ Icc 0 T, fullEnergy Φ k μ_k (v t) < δ_star ∧
        lowOrderEnergy Φ (v t) < δ₀ ∧ highOrderEnergy Φ k (v t) < δ_k) := by
  let Φ := smoothQuadraticWeight; let v₀ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-meridionalRhoSq q)
  let base : Fin 3 → (ℝ × ℝ → ℝ) := ![v₀, 0, 0]
  let a : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.exp (-t) + 1 / 4
  let v : ℝ → Fin 3 → (ℝ × ℝ → ℝ) := fun t ↦ a t • base
  let L : ℝ → Fin 3 → (ℝ × ℝ → ℝ) := fun t ↦ (-a t) • base
  let N : ℝ → Fin 3 → (ℝ × ℝ → ℝ) := 0; let R_vec : Fin 3 → (ℝ × ℝ → ℝ) := (1 / 4 : ℝ) • base
  have hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q := admissible_smoothQuadraticWeight.1.ae_nonneg
  have ha_pos : ∀ t : ℝ, 0 < a t := fun t ↦ by dsimp [a]; positivity
  let c₀ : ℝ := vecWeightedNormSq Φ base; let c₄ : ℝ := highOrderEnergySq Φ 4 base
  let c_full : ℝ := c₀ + (1 / 2 : ℝ) * c₄; let E_b : ℝ := Real.sqrt c_full
  have hc₀_pos : 0 < c₀ := by
    simp only [c₀, base, vecWeightedNormSq_eq_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, weightedNormSq_zero, add_zero]
    exact weightedNormSq_smoothQuad_gaussian_pos
  have hc₄_nn : 0 ≤ c₄ := highOrderEnergySq_nonneg hΦ 4 base
  have hc_pos : 0 < c_full := by dsimp [c_full]; linarith
  have hEb_pos : 0 < E_b := Real.sqrt_pos.mpr hc_pos
  have hEb_sq : E_b ^ 2 = c_full := Real.sq_sqrt hc_pos.le
  have hR_ne : R_vec ≠ 0 := fun h0 ↦ by
    have hpt : R_vec 0 (1, 0) = 0 := by rw [h0]; rfl
    have hpos : 0 < R_vec 0 (1, 0) := by
      dsimp [R_vec, base, v₀]; positivity
    exact hpos.ne' hpt
  have hhigh_smul : ∀ r₁ r₂ : ℝ, highOrderInner Φ 4 (r₁ • base) (r₂ • base) = (r₁ * r₂) * c₄ :=
    fun r₁ r₂ ↦ by
      simp only [highOrderInner_def, c₄, highOrderEnergySq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change weightedInner _ (bivDeriv q (4 - q) (r₁ • base i))
        (bivDeriv q (4 - q) (r₂ • base i)) = _
      rw [bivDeriv_smul_const, bivDeriv_smul_const, weightedInner_def, weightedNormSq_def,
        ← integral_const_mul]
      congr 1 with x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hlow_smul : ∀ r₁ r₂ : ℝ, vecWeightedInner Φ (r₁ • base) (r₂ • base) = (r₁ * r₂) * c₀ :=
    fun r₁ r₂ ↦ by
      rw [vecWeightedInner_smul_left, vecWeightedInner_smul_right,
        vecWeightedInner_self_eq_vecWeightedNormSq, mul_assoc]
  have hlow_eq : ∀ t : ℝ, lowOrderEnergySq Φ (v t) = a t ^ 2 * c₀ := fun t ↦ by
    rw [lowOrderEnergySq_def, ← vecWeightedInner_self_eq_vecWeightedNormSq, hlow_smul, sq]
  have hhigh_eq : ∀ t : ℝ, highOrderEnergySq Φ 4 (v t) = a t ^ 2 * c₄ := fun t ↦ by
    rw [← highOrderInner_self_eq_highOrderEnergySq, hhigh_smul, sq]
  have hfull_sq_eq : ∀ t : ℝ, fullEnergySq Φ 4 (1 / 2) (v t) = a t ^ 2 * c_full := fun t ↦ by
    rw [fullEnergySq_def, hlow_eq, hhigh_eq]; dsimp [c_full]; ring
  have hfull_eq : ∀ t : ℝ, fullEnergy Φ 4 (1 / 2) (v t) = a t * E_b := fun t ↦ by
    rw [fullEnergy_def, hfull_sq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha_pos t).le]
  have ha0 : a 0 = 3 / 4 := by dsimp [a]; norm_num
  have hE₀_pos : 0 < fullEnergy Φ 4 (1 / 2) (v 0) := by rw [hfull_eq, ha0]; positivity
  have hE₀_lt : fullEnergy Φ 4 (1 / 2) (v 0) < E_b := by rw [hfull_eq, ha0]; linarith
  let Λ_N3 : ℝ := 1 / (8 * E_b); let Λ_R : ℝ := (1 / 4 : ℝ) * E_b
  let δ_k : ℝ := E_b / Real.sqrt (1 / 2)
  have hμ_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hinsc : E_b ≤ min E_b (Real.sqrt (1 / 2) * δ_k) := by
    rw [le_min_iff]; refine ⟨le_rfl, ?_⟩
    dsimp [δ_k]; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hμ_pos).ne']
  have hclose : (Λ_N3 + Λ_N3) * E_b + Λ_R / E_b < stabilityMargin 1 0 0 1 (1 / 2) := by
    dsimp [Λ_N3, Λ_R, stabilityMargin]
    have h1 : (1 / (8 * E_b) + 1 / (8 * E_b)) * E_b = 1 / 4 := by field_simp [hEb_pos.ne']; ring
    have h2 : (1 / 4 : ℝ) * E_b / E_b = 1 / 4 := by field_simp [hEb_pos.ne']
    rw [h1, h2]; norm_num
  have hE_cont : ContinuousOn (fun t ↦ fullEnergy Φ 4 (1 / 2) (v t) ^ 2) (Icc 0 1) := by
    rw [show (fun t ↦ fullEnergy Φ 4 (1 / 2) (v t) ^ 2) = fun t ↦ a t ^ 2 * c_full from
      funext fun t ↦ by rw [fullEnergy_sq hμ_pos.le hΦ (v t), hfull_sq_eq t]]
    dsimp [a]; fun_prop
  have hL_low : ∀ t : ℝ, vecWeightedInner Φ (L t) (v t) = -lowOrderEnergy Φ (v t) ^ 2 := fun t ↦ by
    rw [lowOrderEnergy_sq hΦ (v t), hlow_eq t, hlow_smul]; ring
  have hL_high : ∀ t : ℝ, highOrderInner Φ 4 (L t) (v t) = -highOrderEnergy Φ 4 (v t) ^ 2 :=
    fun t ↦ by rw [highOrderEnergy_sq hΦ 4 (v t), hhigh_eq t, hhigh_smul]; ring
  have hR_in : ∀ t : ℝ, fullEnergyInner Φ 4 (1 / 2) R_vec (v t) =
      Λ_R * fullEnergy Φ 4 (1 / 2) (v t) := fun t ↦ by
    rw [fullEnergyInner_def, hlow_smul, hhigh_smul, hfull_eq]
    dsimp [Λ_R]; linear_combination -((1 / 4 : ℝ) * a t) * hEb_sq
  have ha_deriv : ∀ t : ℝ, HasDerivAt a (-(1 / 2 : ℝ) * Real.exp (-t)) t := fun t ↦
    ((((show HasDerivAt (fun s ↦ -s) (-1) t from (hasDerivAt_id t).neg).exp).const_mul
      (1 / 2 : ℝ)).add_const (1 / 4 : ℝ)).congr_deriv (by ring)
  have hE_deriv : ∀ t ∈ Ioc (0 : ℝ) 1, fullEnergy Φ 4 (1 / 2) (v t) ≤ E_b →
      HasDerivWithinAt (fun s ↦ fullEnergySq Φ 4 (1 / 2) (v s))
        (2 * (fullEnergyInner Φ 4 (1 / 2) (L t) (v t) +
          fullEnergyInner Φ 4 (1 / 2) (N t) (v t) + fullEnergyInner Φ 4 (1 / 2) R_vec (v t)))
        (Iic t) t := fun t _ _ ↦ by
    have hd : HasDerivAt (fun s ↦ a s ^ 2 * c_full)
        ((2 * a t * (-(1 / 2 : ℝ) * Real.exp (-t))) * c_full) t :=
      (((ha_deriv t).pow 2).mul_const c_full).congr_deriv (by ring)
    rw [show (fun s ↦ fullEnergySq Φ 4 (1 / 2) (v s)) = fun s ↦ a s ^ 2 * c_full from
      funext hfull_sq_eq]
    refine hd.hasDerivWithinAt.congr_deriv ?_
    change _ = 2 * (fullEnergyInner Φ 4 (1 / 2) (L t) (v t) +
      fullEnergyInner Φ 4 (1 / 2) 0 (v t) + fullEnergyInner Φ 4 (1 / 2) R_vec (v t))
    rw [fullEnergyInner_zero_left, add_zero, fullEnergyInner_def, hL_low, hL_high, hR_in,
      lowOrderEnergy_sq hΦ, highOrderEnergy_sq hΦ, hlow_eq, hhigh_eq, hfull_eq]
    dsimp [Λ_R, a, c_full]
    linear_combination ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-t) + 1 / 4)) * hEb_sq.symm
  have hres_le : ∀ t ∈ Ioc (0 : ℝ) 1, fullEnergy Φ 4 (1 / 2) (v t) ≤ E_b →
      |fullEnergyInner Φ 4 (1 / 2) R_vec (v t)| ≤ Λ_R * fullEnergy Φ 4 (1 / 2) (v t) :=
    fun t _ _ ↦ by
      rw [hR_in t, abs_of_nonneg (mul_nonneg (by dsimp [Λ_R]; positivity)
        (fullEnergy_nonneg _ _ _ _))]
  have hnl_low : ∀ t ∈ Ioc (0 : ℝ) 1, fullEnergy Φ 4 (1 / 2) (v t) ≤ E_b →
      |vecWeightedInner Φ (N t) (v t)| ≤ Λ_N3 * fullEnergy Φ 4 (1 / 2) (v t) ^ 3 := fun t _ _ ↦ by
    simp only [N, Pi.zero_apply, vecWeightedInner_def, weightedInner_zero_left,
      Finset.sum_const_zero, abs_zero]
    have := fullEnergy_nonneg Φ 4 (1 / 2) (v t); dsimp [Λ_N3]; positivity
  have hnl_high : ∀ t ∈ Ioc (0 : ℝ) 1, fullEnergy Φ 4 (1 / 2) (v t) ≤ E_b →
      (1 / 2 : ℝ) * |highOrderInner Φ 4 (N t) (v t)| ≤ Λ_N3 * fullEnergy Φ 4 (1 / 2) (v t) ^ 3 :=
    fun t _ _ ↦ by
      simp only [N, Pi.zero_apply, highOrderInner_zero_left, abs_zero, mul_zero]
      have := fullEnergy_nonneg Φ 4 (1 / 2) (v t); dsimp [Λ_N3]; positivity
  have hsingle := single_radius_stability hΦ hμ_pos hEb_pos hclose hE_cont hE_deriv
    (fun t _ _ ↦ by rw [hL_low]; linarith) (fun t _ _ ↦ by rw [hL_high]; linarith)
    hnl_low hnl_high hres_le hE₀_lt
  have htwo := two_radii_stability (δ₀ := E_b) (δ_k := δ_k) hΦ hμ_pos hEb_pos hinsc
    hclose hE_cont hE_deriv (fun t _ _ ↦ by rw [hL_low]; linarith)
    (fun t _ _ ↦ by rw [hL_high]; linarith) hnl_low hnl_high hres_le (by
      rw [← fullEnergy_sq_eq_add hμ_pos.le hΦ (v 0)]
      exact pow_lt_pow_left₀ hE₀_lt (fullEnergy_nonneg _ _ _ _) two_ne_zero)
  have hevol : ∀ t i q, HasDerivAt (fun s ↦ v s i q) (L t i q + N t i q + R_vec i q) t :=
    fun t i q ↦ ((ha_deriv t).mul_const (base i q)).congr_deriv (by dsimp [L, N, R_vec, a]; ring)
  exact ⟨Φ, R_vec, 4, 1, v, L, N, 1, 0, 0, 1, Λ_N3, Λ_N3, Λ_R, 1 / 2, E_b, E_b, δ_k,
    hΦ, by decide, hμ_pos, by norm_num, hEb_pos, by dsimp [Λ_N3]; positivity,
    by dsimp [Λ_N3]; positivity, by dsimp [Λ_R]; positivity, hR_ne, hinsc, hclose, hE₀_pos,
    hE₀_lt, hevol, fun t ht ↦ ⟨hsingle t ht, (htwo t ht).1, (htwo t ht).2⟩⟩

/-- **Intended-domain non-vacuity witness for finite-time physical blowup**. -/
theorem exists_intended_physical_blowup_witness :
    ∃ (s_u s_r t_phys z_c C c_u t_resc : ℝ → ℝ) (u ψ : ℝ → ℝ × ℝ → ℝ) (uBar0 γ_u C_star : ℝ),
      0 < s_u 0 ∧ 0 < s_r 0 ∧ 0 < γ_u ∧ uBar0 ≠ 0 ∧ physicalBlowupTime t_phys s_u = 1 ∧
      (∀ t ≥ 0, c_u t ≤ -γ_u ∧ |C t| ≤ C_star) ∧
      Tendsto t_phys atTop (𝓝 (physicalBlowupTime t_phys s_u)) ∧
      (∀ t ≥ 0, 0 < physicalBlowupTime t_phys s_u - t_phys t ∧
        physicalBlowupTime t_phys s_u - t_phys t ≤ Real.exp (-γ_u * t) / (γ_u * s_u 0)) ∧
      (∀ t ≥ 0, |(vecCurl (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t))
          (WithLp.toLp 2 ![0, 0, z_c t])) 2| = 2 * |uBar0| * s_u t) ∧
      Tendsto (fun t ↦ MeasureTheory.eLpNorm
          (vecCurl (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t)))
          ⊤ MeasureTheory.volume) atTop (𝓝 ⊤) ∧
      (∃ z_star : ℝ, Tendsto z_c atTop (𝓝 z_star) ∧ ∀ w : Spacetime3 → Vec3,
        (∀ y : Vec3, ∀ s ∈ Ico (t_phys 0) (physicalBlowupTime t_phys s_u),
          w (y, s) = reconstructedVelocity3D s_u s_r z_c t_resc u ψ s y) →
        ¬ ContDiffAt ℝ 1 w (WithLp.toLp 2 ![0, 0, z_star], physicalBlowupTime t_phys s_u)) := by
  let s_u : ℝ → ℝ := Real.exp; let s_r : ℝ → ℝ := fun t ↦ Real.exp (-(t / 2))
  let t_phys : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t); let z_c : ℝ → ℝ := fun _ ↦ 0
  let C : ℝ → ℝ := fun _ ↦ 0; let c_u : ℝ → ℝ := fun _ ↦ -1
  let t_resc : ℝ → ℝ := fun s ↦ -Real.log (1 - s)
  let u : ℝ → ℝ × ℝ → ℝ := fun _ _ ↦ 1; let ψ : ℝ → ℝ × ℝ → ℝ := fun _ _ ↦ 0
  have hcont_curl : ∀ t ≥ 0, ContinuousAt
      (vecCurl (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t)))
      (WithLp.toLp 2 ![0, 0, z_c t]) := fun t _ ↦ by
    have hψ0 : dynamicRescaledField (fun τ ↦ s_u τ * s_r τ) s_r z_c t_resc ψ (t_phys t) = 0 := by
      ext q; simp [dynamicRescaledField_apply, ψ]
    have huf : reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t) = fun x : Vec3 ↦
        WithLp.toLp 2 ![-x 1 * (s_u (t_resc (t_phys t)) * 1),
          x 0 * (s_u (t_resc (t_phys t)) * 1), 0] := by
      ext x i; rw [reconstructedVelocity3D_apply, hψ0]; fin_cases i
      · simp [houLuoVelocity3D_apply_zero, dynamicRescaledField_apply, u, partialZ_def]
      · simp [houLuoVelocity3D_apply_one, dynamicRescaledField_apply, u, partialZ_def]
      · simp [houLuoVelocity3D_apply_two, meridianVelZ_apply, partialRho_def]
    have hcd : ContDiff ℝ 1 (reconstructedVelocity3D s_u s_r z_c t_resc u ψ (t_phys t)) := by
      rw [huf]; refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun j ↦ ?_)
      let coords := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).toContinuousLinearMap
      fin_cases j <;> dsimp
      · exact (((ContinuousLinearMap.proj (1 : Fin 3)).comp coords).contDiff.neg).mul contDiff_const
      · exact (((ContinuousLinearMap.proj (0 : Fin 3)).comp coords).contDiff).mul contDiff_const
      · exact contDiff_const
    exact (hcd.vecCurl (m := 0) (by norm_num)).continuous.continuousAt
  have hres := physical_blowup_of_signed_rate
    (s_u := s_u) (s_r := s_r) (t_phys := t_phys) (z_c := z_c) (C := C) (c_u := c_u)
    (t_resc := t_resc) (u := u) (ψ := ψ) (uBar0 := 1) (γ_u := 1) (C_star := 0)
    (by simp [s_u]) (by simp [s_r]) one_pos one_ne_zero
    (fun t _ ↦ ((hasDerivAt_id' t).exp).hasDerivWithinAt.congr_deriv (by dsimp [c_u, s_u]; ring))
    (fun t _ ↦ (HasDerivAt.const_sub (1 : ℝ)
      (((hasDerivAt_id' t).neg).exp)).hasDerivWithinAt.congr_deriv
        (by dsimp [s_u]; rw [Real.exp_neg]; ring))
    (fun t _ ↦ ((((hasDerivAt_id' t).div_const 2).neg.exp).congr_deriv
      (by dsimp [s_r]; ring)).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_deriv (by simp [C]))
    continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp [C])
    (fun _ _ ↦ rfl) (fun t _ ↦ by simp [t_resc, t_phys, Real.log_exp])
    (fun _ _ ↦ continuousAt_const) (fun t _ ↦ by
      rw [show partialZ (ψ t) = fun _ ↦ 0 from funext fun _ ↦ by simp [ψ, partialZ_def]]
      exact continuousAt_const) hcont_curl
  have hT1 : physicalBlowupTime t_phys s_u = 1 := by
    rw [physicalBlowupTime_def, show t_phys 0 = 0 by simp [t_phys], zero_add,
      integral_Ici_eq_integral_Ioi,
      show (fun τ ↦ (s_u τ)⁻¹) = fun τ ↦ Real.exp ((-1 : ℝ) * τ) from funext fun τ ↦ by
        dsimp [s_u]; rw [← Real.exp_neg, neg_one_mul],
      integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
    norm_num
  obtain ⟨_, _, htp, htail, _, haxis, _, hlinf, hzc_no⟩ := hres
  exact ⟨s_u, s_r, t_phys, z_c, C, c_u, t_resc, u, ψ, 1, 1, 0,
    by simp [s_u], by simp [s_r], one_pos, one_ne_zero, hT1,
    fun _ _ ↦ ⟨le_rfl, by simp [C]⟩, htp, htail, haxis, hlinf, hzc_no⟩

end Papers.arxiv_2609_10867
end
