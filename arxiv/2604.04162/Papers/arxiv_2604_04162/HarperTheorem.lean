module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.Defs
public import Papers.arxiv_2604_04162.HeatEquationCore

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Repaired Harper's Theorem on Vertical Strips (`thm:Harper`)

This module formalizes `thm_Harper` from Section 6 (`sec_ghosts`, L1114–1122) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): if $F$ is holomorphic on $\Omega_{-1, 1}$ and
uniformly $L^2$-bounded on every compact subinterval of $(-1, 0)$ and $(0, 1)$, then $F$ admits
an `IsAbsContLaplacePair` $(f_l, f_r)$ on $(-1, 0, 1)$ producing a nulltemperature function via
Gaussian–Fourier smoothing.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

/-! ### Harper's Theorem on Vertical Strips (`thm:Harper`) -/

private lemma coeFn_fourierInv_toLp {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
    hf.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

private lemma mem_verticalStrip_add_mul_I {c₀ c₁ x y : ℝ} :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ verticalStrip (c₀ : EReal) (c₁ : EReal) ↔ x ∈ Ioo c₀ c₁ := by
  rw [mem_verticalStrip_iff]; simp [EReal.coe_lt_coe_iff, mem_Ioo]

private lemma harper_strip_bounded {F : ℂ → ℂ} {c₀ c₁ a' b' : ℝ}
    (hF_diff : DifferentiableOn ℂ F (verticalStrip (c₀ : EReal) (c₁ : EReal)))
    (hc : c₀ < a' ∧ a' ≤ b' ∧ b' < c₁)
    (hF_L2 : ∀ a b : ℝ, c₀ < a → a ≤ b → b < c₁ → ∃ M : ℝ, ∀ x ∈ Icc a b,
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) volume ∧
        ∫ y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc a' b', ∀ y : ℝ,
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B := by
  rcases hc with ⟨hc₀a, hab', hbc₁⟩
  let a := (c₀ + a') / 2; let b := (b' + c₁) / 2
  have ha_lt : c₀ < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb_lt : b < c₁ := by dsimp [b]; linarith
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  obtain ⟨M, hM⟩ := hF_L2 a b ha_lt hab hb_lt
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hM a ⟨le_rfl, hab⟩).2
  let r := min (a' - a) (b - b') / 2
  have hr : 0 < r := half_pos (lt_min (by dsimp [a]; linarith) (by dsimp [b]; linarith))
  refine ⟨1 / 2 + (b - a) * M / (2 * Real.pi * r ^ 2), by positivity, fun x hx y ↦ ?_⟩
  by_cases hle : ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 / 2
  · exact hle.trans (le_add_of_nonneg_right (by positivity))
  have hlt : 1 / 2 < ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ := lt_of_not_ge hle
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I; let S : Set ℂ := Complex.re ⁻¹' Icc a b
  have hS : MeasurableSet S := measurableSet_Icc.preimage Complex.continuous_re.measurable
  have hS_sub : S ⊆ verticalStrip (c₀ : EReal) (c₁ : EReal) := fun w hw ↦
    (mem_verticalStrip_iff _ _ _).2 ⟨EReal.coe_lt_coe_iff.2 (ha_lt.trans_le hw.1),
      EReal.coe_lt_coe_iff.2 (hw.2.trans_lt hb_lt)⟩
  have hcb (w : ℂ) (hw : w ∈ Metric.closedBall z r) :
      w ∈ S ∧ w ∈ verticalStrip (c₀ : EReal) (c₁ : EReal) := by
    have hrx : -r ≤ w.re - x ∧ w.re - x ≤ r := abs_le.1 <| by
      simpa [z] using (Complex.abs_re_le_norm (w - z)).trans
        (dist_eq_norm w z ▸ Metric.mem_closedBall.1 hw)
    have hmr1 : r ≤ (a' - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hmr2 : r ≤ (b - b') / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have hwab : w ∈ S := ⟨by linarith [hx.1], by linarith [hx.2]⟩; exact ⟨hwab, hS_sub hwab⟩
  have hmem_ball {ρ u : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ r) :
      z + Complex.polarCoord.symm (ρ, u) ∈ Metric.closedBall z r := by
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
      abs_of_pos hρ0]
  let g : ℂ → ENNReal := S.indicator fun w ↦ ENNReal.ofReal (‖F w‖ ^ 2)
  have hg_meas : AEMeasurable g volume := (aemeasurable_indicator_iff hS).2
    ((ENNReal.continuous_ofReal.comp_continuousOn
      ((hF_diff.continuousOn.mono hS_sub).norm.pow 2)).aemeasurable hS)
  have hpol (ρ u : ℝ) : circleMap z ρ u = z + Complex.polarCoord.symm (ρ, u) := by
    rw [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hrho : ∀ ρ ∈ Ioo 0 r, ENNReal.ofReal (ρ * (4 * Real.pi * (‖F z‖ - 1 / 2))) ≤
      ∫⁻ u in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * g (z + Complex.polarCoord.symm (ρ, u)) := by
    intro ρ hρ
    have hcl : closure (Metric.ball z |ρ|) ⊆ verticalStrip (c₀ : EReal) (c₁ : EReal) := by
      rw [abs_of_pos hρ.1]; exact Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall hρ.2.le).trans fun w hw ↦ (hcb w hw).2)
    have hcirc : Continuous fun θ : ℝ ↦ F (circleMap z ρ θ) :=
      continuousOn_univ.1 (hF_diff.continuousOn.comp (continuous_circleMap z ρ).continuousOn
        fun θ _ ↦ (hcb _ (Metric.closedBall_subset_closedBall (by rw [abs_of_pos hρ.1]; exact
          hρ.2.le) (Metric.sphere_subset_closedBall (circleMap_mem_sphere' z ρ θ)))).2)
    have hmono : ‖F z‖ ≤ Real.circleAverage (fun w ↦ 1 / 2 + ‖F w‖ ^ 2 / 2) z ρ := by
      rw [← (⟨hF_diff.mono (subset_closure.trans hcl), hF_diff.continuousOn.mono hcl⟩ :
        DiffContOnCl ℂ F (Metric.ball z |ρ|)).circleAverage]
      exact Real.norm_circleAverage_le_circleAverage_norm.trans (Real.circleAverage_mono
        (hcirc.norm.intervalIntegrable 0 (2 * Real.pi)) ((continuous_const.add
          ((hcirc.norm.pow 2).div_const 2)).intervalIntegrable 0 (2 * Real.pi))
        fun w _ ↦ by nlinarith [sq_nonneg (‖F w‖ - 1)])
    have hcirc2 : Continuous fun u : ℝ ↦ ‖F (circleMap z ρ u)‖ ^ 2 / 2 :=
      (hcirc.norm.pow 2).div_const 2
    have hsplit : Real.circleAverage (fun w ↦ 1 / 2 + ‖F w‖ ^ 2 / 2) z ρ = 1 / 2 +
        (4 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
          ‖F (z + Complex.polarCoord.symm (ρ, u))‖ ^ 2 := by
      have hadd := intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 / 2 : ℝ))
        (g := fun θ : ℝ ↦ ‖F (circleMap z ρ (θ + -Real.pi))‖ ^ 2 / 2)
        (intervalIntegrable_const (μ := volume))
        ((hcirc2.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (2 * Real.pi))
      rw [Real.circleAverage_eq_integral_add (-Real.pi), smul_eq_mul, hadd,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_comp_add_right (fun u ↦ ‖F (circleMap z ρ u)‖ ^ 2 / 2)
          (-Real.pi), zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring]
      simp_rw [intervalIntegral.integral_div, hpol]; field_simp [Real.pi_ne_zero]; ring
    have hle_int : 4 * Real.pi * (‖F z‖ - 1 / 2) ≤
        ∫ u in (-Real.pi)..Real.pi, ‖F (z + Complex.polarCoord.symm (ρ, u))‖ ^ 2 := by
      rw [hsplit] at hmono
      have h1 : ‖F z‖ - 1 / 2 ≤ (4 * Real.pi)⁻¹ *
          ∫ u in (-Real.pi)..Real.pi, ‖F (z + Complex.polarCoord.symm (ρ, u))‖ ^ 2 := by
        linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.pi)).trans_eq
        (mul_inv_cancel_left₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) _)
    have hcont_pol : Continuous fun u : ℝ ↦
        ‖F (z + Complex.polarCoord.symm (ρ, u))‖ ^ 2 := by
      simp_rw [← hpol]; exact hcirc.norm.pow 2
    have heq_lint : ENNReal.ofReal (∫ u in (-Real.pi)..Real.pi,
        ‖F (z + Complex.polarCoord.symm (ρ, u))‖ ^ 2) =
        ∫⁻ u in Ioo (-Real.pi) Real.pi, g (z + Complex.polarCoord.symm (ρ, u)) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ofReal_integral_eq_lintegral_ofReal
          (hcont_pol.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ sq_nonneg _), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        dsimp only [g]; rw [Set.indicator_of_mem (hcb _ (hmem_ball hρ.1 hρ.2.le)).1]
    calc ENNReal.ofReal (ρ * (4 * Real.pi * (‖F z‖ - 1 / 2)))
        = ENNReal.ofReal ρ * ENNReal.ofReal (4 * Real.pi * (‖F z‖ - 1 / 2)) :=
            ENNReal.ofReal_mul hρ.1.le
      _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal
            (∫ u in (-Real.pi)..Real.pi, ‖F (z + Complex.polarCoord.symm (ρ, u))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle_int) zero_le
      _ = ENNReal.ofReal ρ * ∫⁻ u in Ioo (-Real.pi) Real.pi,
            g (z + Complex.polarCoord.symm (ρ, u)) := by rw [heq_lint]
      _ = _ := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have hLHS : ENNReal.ofReal (2 * Real.pi * r ^ 2 * (‖F z‖ - 1 / 2)) =
      ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (ρ * (4 * Real.pi * (‖F z‖ - 1 / 2))) := by
    have hcont_r : Continuous fun ρ : ℝ ↦ ρ * (4 * Real.pi * (‖F z‖ - 1 / 2)) :=
      continuous_id.mul continuous_const
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      (hcont_r.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ ↦
        mul_nonneg hρ.1.le (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
          (sub_nonneg.2 hlt.le))),
      ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_mul_const, integral_id]
    congr 1; ring
  have hp_meas : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (z + Complex.polarCoord.symm p))
      ((volume.prod volume).restrict (Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi)) := by
    refine (ENNReal.continuous_ofReal.comp continuous_fst).measurable.aemeasurable.mul ?_
    have hcont_p : Continuous (fun p : ℝ × ℝ ↦ z + Complex.polarCoord.symm p) := by
      simp_rw [Complex.polarCoord_symm_apply]; fun_prop
    have hcont_F := hF_diff.continuousOn.comp hcont_p.continuousOn
      fun p (hp : p ∈ Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi) ↦ (hcb _ (hmem_ball hp.1.1 hp.1.2.le)).2
    refine ((ENNReal.continuous_ofReal.comp_continuousOn
      ((continuous_pow 2).comp_continuousOn hcont_F.norm)).congr
      (fun p (hp : p ∈ Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi) ↦ ?_)).aemeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
    dsimp only [g]; rw [Set.indicator_of_mem (hcb _ (hmem_ball hp.1.1 hp.1.2.le)).1]; rfl
  have hRHS : (∫⁻ p in Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * g (z + Complex.polarCoord.symm p)) ≤ ENNReal.ofReal ((b - a) * M) := by
    have hp := Complex.lintegral_comp_polarCoord_symm (fun w ↦ g (z + w))
    rw [polarCoord_target] at hp; simp only [smul_eq_mul] at hp
    have h1 : (∫⁻ p in Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * g (z + Complex.polarCoord.symm p)) ≤ ∫⁻ w : ℂ, g w :=
      (lintegral_mono_set (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl)).trans_eq
        (by rw [hp, lintegral_add_left_eq_self g z])
    have h2 : (∫⁻ w : ℂ, g w) = ∫⁻ u : ℝ, ∫⁻ v : ℝ, g ((u : ℂ) + (v : ℂ) * Complex.I) := by
      rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding (f := g),
        Measure.volume_eq_prod, lintegral_prod (fun p ↦ g (Complex.measurableEquivRealProd.symm p))
          (hg_meas.comp_quasiMeasurePreserving
            Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving)]
      refine lintegral_congr fun u ↦ lintegral_congr fun v ↦ congrArg g (Complex.ext ?_ ?_) <;>
        simp [Complex.measurableEquivRealProd_symm_apply]
    have h3 : (∫⁻ u : ℝ, ∫⁻ v : ℝ, g ((u : ℂ) + (v : ℂ) * Complex.I)) =
        ∫⁻ u in Icc a b, ∫⁻ v : ℝ, ENNReal.ofReal (‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2) := by
      rw [← lintegral_indicator measurableSet_Icc]; refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Icc a b
      · rw [Set.indicator_of_mem hu]
        exact lintegral_congr fun v ↦ Set.indicator_of_mem (s := S) (by simpa [S] using hu) _
      · rw [Set.indicator_of_notMem hu]; dsimp only [g]
        rw [lintegral_congr fun v ↦
          Set.indicator_of_notMem (s := S) (fun hv ↦ hu (by simpa [S] using hv)) _, lintegral_zero]
    have h4 : (∫⁻ u in Icc a b,
          ∫⁻ v : ℝ, ENNReal.ofReal (‖F ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2)) ≤
        ENNReal.ofReal ((b - a) * M) :=
      (setLIntegral_mono_ae' measurableSet_Icc (g := fun _ ↦ ENNReal.ofReal M)
        (ae_of_all _ fun u hu ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hM u hu).1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hM u hu).2)).trans_eq (by
        rw [setLIntegral_const, Real.volume_Icc, mul_comm, ← ENNReal.ofReal_mul hba])
    exact h1.trans (h2 ▸ h3 ▸ h4)
  have hle_fin : ENNReal.ofReal (2 * Real.pi * r ^ 2 * (‖F z‖ - 1 / 2)) ≤
      ENNReal.ofReal ((b - a) * M) :=
    (hLHS ▸ setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hrho)).trans <|
      (setLIntegral_prod _ hp_meas).symm ▸ hRHS
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hba hM0)] at hle_fin
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

private lemma harper_strip_rep {F : ℂ → ℂ} {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hF_diff : DifferentiableOn ℂ F (verticalStrip (c₀ : EReal) (c₁ : EReal)))
    (hF_L2 : ∀ a b : ℝ, c₀ < a → a ≤ b → b < c₁ → ∃ M : ℝ, ∀ x ∈ Icc a b,
      Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) volume ∧
        ∫ y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ M) :
    ∃ f : ℝ → ℂ, LocallyIntegrable f volume ∧
      ∀ s ∈ verticalStrip (c₀ : EReal) (c₁ : EReal),
        Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * f t) volume ∧
          ∫ t : ℝ, Complex.exp (-s * t) * f t = F s := by
  let x₀ : ℝ := (c₀ + c₁) / 2
  have hx₀ : x₀ ∈ Ioo c₀ c₁ := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  let Φ : ℝ → ℝ → ℂ := fun x y ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)
  have hΦ_cont {x : ℝ} (hx : x ∈ Ioo c₀ c₁) : Continuous (Φ x) := continuousOn_univ.1
    (hF_diff.continuousOn.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ ↦
      mem_verticalStrip_add_mul_I.2 hx)
  have hΦ_L2 {x : ℝ} (hx : x ∈ Ioo c₀ c₁) : MemLp (Φ x) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hΦ_cont hx).aestronglyMeasurable).2
      ((hF_L2 x x hx.1 le_rfl hx.2).choose_spec x ⟨le_rfl, le_rfl⟩).1
  let u : ∀ x, x ∈ Ioo c₀ c₁ → Lp ℂ 2 (volume : Measure ℝ) :=
    fun x hx ↦ 𝓕⁻ ((hΦ_L2 hx).toLp (Φ x))
  let h₀ : ℝ → ℂ := ⇑(u x₀ hx₀)
  let f : ℝ → ℂ := fun t : ℝ ↦
    (2 * Real.pi : ℂ)⁻¹ * Complex.exp ((x₀ : ℂ) * t) * h₀ ((2 * Real.pi)⁻¹ * t)
  let Φε : ℝ → ℝ → ℝ → ℂ := fun x ε y ↦
    Complex.exp ((ε : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) * Φ x y
  have hΦε_norm_eq (x ε y : ℝ) :
      ‖Complex.exp ((ε : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)‖ =
        Real.exp (ε * x ^ 2) * Real.exp (-ε * y ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]; congr 1; simp [sq]; ring
  have hΦε_int {x ε : ℝ} (hx : x ∈ Ioo c₀ c₁) (hε : 0 < ε) : Integrable (Φε x ε) volume := by
    obtain ⟨B, _, hB⟩ := harper_strip_bounded hF_diff ⟨hx.1, le_rfl, hx.2⟩ hF_L2
    refine ((integrable_exp_neg_mul_sq hε).const_mul (Real.exp (ε * x ^ 2) * B)).mono'
      ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp ((ε : ℂ) *
        ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)).mul (hΦ_cont hx)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, hΦε_norm_eq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hB x ⟨le_rfl, le_rfl⟩ y) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hΦε_L2 {x ε : ℝ} (hx : x ∈ Ioo c₀ c₁) (hε : 0 < ε) : MemLp (Φε x ε) 2 volume :=
    ((hΦ_L2 hx).const_smul (Real.exp (ε * x ^ 2))).mono (hΦε_int hx hε).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [norm_mul, hΦε_norm_eq, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le
          ((Real.exp_le_one_iff (x := -ε * y ^ 2)).2 (by nlinarith [sq_nonneg y])))
          (norm_nonneg _))
  have hΦε_tendsto {x : ℝ} (hx : x ∈ Ioo c₀ c₁) :
      Tendsto (fun n : ℕ ↦ 𝓕⁻ ((hΦε_L2 hx (by positivity : 0 < ((n : ℝ) + 1)⁻¹)).toLp
        (Φε x ((n : ℝ) + 1)⁻¹))) atTop (𝓝 (u x hx)) := by
    refine ((ContinuousFourierInv.continuous_fourierInv (E := Lp ℂ 2 volume)
      (F := Lp ℂ 2 volume)).tendsto _).comp ?_
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hsq_lim : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, ‖Φε x ((n : ℝ) + 1)⁻¹ y - Φ x y‖ ^ 2)
        atTop (𝓝 0) := by
      rw [← integral_zero (ℝ) ℝ (μ := volume)]
      refine tendsto_integral_of_dominated_convergence _ (fun n ↦
        ((hΦε_int hx (by positivity : 0 < ((n : ℝ) + 1)⁻¹)).aestronglyMeasurable.sub
          (hΦ_cont hx).aestronglyMeasurable).norm.pow 2)
        (((memLp_two_iff_integrable_sq_norm (hΦ_cont hx).aestronglyMeasurable).1
          (hΦ_L2 hx)).const_mul ((Real.exp (x ^ 2) + 1) ^ 2)) (fun n ↦ ae_of_all _ fun y ↦ ?_)
        (ae_of_all _ fun y ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        dsimp only [Φε]; rw [norm_mul, hΦε_norm_eq, add_mul, one_mul, ← Real.exp_add]
        have hr1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hle1 : Real.exp (((n : ℝ) + 1)⁻¹ * x ^ 2 + -((n : ℝ) + 1)⁻¹ * y ^ 2) ≤
            Real.exp (x ^ 2) := Real.exp_le_exp.2 (by
          nlinarith [sq_nonneg x, sq_nonneg y, show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])
        linarith [mul_le_mul_of_nonneg_right hle1 (norm_nonneg (Φ x y))]
      · have hc : Continuous fun ε : ℝ ↦
            ‖Complex.exp ((ε : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) * Φ x y -
              Φ x y‖ ^ 2 := by fun_prop
        have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun n ↦ by dsimp only [Function.comp_def]; push_cast; rfl
        have h0 := (hc.tendsto 0).comp ht0
        rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, sub_self, norm_zero,
          zero_pow two_ne_zero] at h0; exact h0
    have hrpow := ((ENNReal.continuous_ofReal.comp
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2))).tendsto 0).comp hsq_lim
    dsimp only [Function.comp_def] at hrpow
    rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at hrpow
    refine hrpow.congr fun n ↦ ?_
    have he := ((hΦε_L2 hx (by positivity : 0 < ((n : ℝ) + 1)⁻¹)).sub
      (hΦ_L2 hx)).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    rw [ENNReal.toReal_ofNat] at he; simp only [one_div, Pi.sub_apply, Real.rpow_two] at he ⊢
    exact he.symm
  have hrect_eq {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo c₀ c₁) (hx₂ : x₂ ∈ Ioo c₀ c₁) (hx₁₂ : x₁ ≤ x₂)
      {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
      Complex.exp (2 * Real.pi * (x₁ : ℂ) * (w : ℂ)) * 𝓕⁻ (Φε x₁ ε) w =
        Complex.exp (2 * Real.pi * (x₂ : ℂ) * (w : ℂ)) * 𝓕⁻ (Φε x₂ ε) w := by
    obtain ⟨B, _, hB⟩ := harper_strip_bounded hF_diff ⟨hx₁.1, hx₁₂, hx₂.2⟩ hF_L2
    let G : ℂ → ℂ := fun z ↦ Complex.exp (2 * Real.pi * (w : ℂ) * z + (ε : ℂ) * z ^ 2) * F z
    have hG_diff : DifferentiableOn ℂ G (verticalStrip (c₀ : EReal) (c₁ : EReal)) :=
      ((Differentiable.cexp (((differentiable_const _).mul differentiable_id).add
        ((differentiable_const _).mul (differentiable_id.pow 2)))).differentiableOn).mul hF_diff
    have h_vert {u : ℝ} (hu : u ∈ Ioo c₀ c₁) :
        Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, G ((u : ℂ) + (y : ℂ) * Complex.I)) atTop
          (𝓝 (Complex.exp (2 * Real.pi * (u : ℂ) * (w : ℂ)) * 𝓕⁻ (Φε u ε) w)) := by
      have hG_line (y : ℝ) : G ((u : ℂ) + (y : ℂ) * Complex.I) = Complex.exp
          (2 * Real.pi * (u : ℂ) * (w : ℂ)) *
            (Complex.exp (↑(2 * Real.pi * y * w) * Complex.I) * Φε u ε y) := by
        dsimp only [G, Φε]; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; push_cast; ring
      have heq : (∫ y : ℝ, G ((u : ℂ) + (y : ℂ) * Complex.I)) =
          Complex.exp (2 * Real.pi * (u : ℂ) * (w : ℂ)) * 𝓕⁻ (Φε u ε) w := by
        rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
        simp_rw [hG_line, integral_const_mul, smul_eq_mul]; congr 2; ext y; push_cast; ring
      refine heq ▸ intervalIntegral_tendsto_integral ?_ tendsto_neg_atTop_atBot tendsto_id
      simp_rw [hG_line]
      exact ((hΦε_int hu hε).bdd_mul (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (↑(2 * Real.pi * y * w) * Complex.I)).aestronglyMeasurable
        (c := 1) (ae_of_all _ fun y ↦ by rw [Complex.norm_exp]; simp)).const_mul _
    have h_horiz (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
        Tendsto (fun R : ℝ ↦ ∫ u in x₁..x₂, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) atTop
          (𝓝 0) := by
      let Mₓ := max |x₁| |x₂|; let C₁ := Real.exp (2 * Real.pi * |w| * Mₓ + ε * Mₓ ^ 2) * B
      have hbd_hor : ∀ R > (0 : ℝ), ∀ u ∈ uIcc x₁ x₂,
          ‖G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤ C₁ * Real.exp (-(ε * R ^ 2)) := by
        intro R _ u hu; rw [uIcc_of_le hx₁₂] at hu
        have hu_abs : |u| ≤ Mₓ := abs_le.2
          ⟨by linarith [hu.1, neg_le_abs x₁, le_max_left |x₁| |x₂|],
           by linarith [hu.2, le_abs_self x₂, le_max_right |x₁| |x₂|]⟩
        have hre_e : (2 * Real.pi * (w : ℂ) * ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) +
            (ε : ℂ) * ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) ^ 2).re =
            2 * Real.pi * w * u + ε * u ^ 2 - ε * R ^ 2 := by
          rw [show (2 : ℂ) * Real.pi * (w : ℂ) = ((2 * Real.pi * w : ℝ) : ℂ) by push_cast; rfl]
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
          linear_combination -ε * R ^ 2 * hsgn
        have h1 : w * u ≤ |w| * Mₓ := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
        have h2 : u ^ 2 ≤ Mₓ ^ 2 :=
          sq_le_sq.2 (by rwa [abs_of_nonneg ((abs_nonneg _).trans hu_abs)])
        have hre_bd : Real.exp (2 * Real.pi * w * u + ε * u ^ 2 - ε * R ^ 2) ≤
            Real.exp (2 * Real.pi * |w| * Mₓ + ε * Mₓ ^ 2) * Real.exp (-(ε * R ^ 2)) := by
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [Real.pi_pos, hε.le]
        rw [norm_mul, Complex.norm_exp, hre_e]
        exact (mul_le_mul hre_bd (hB u hu (sgn * R)) (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp [C₁]; ring)
      have hlim : Tendsto (fun R : ℝ ↦ C₁ * |x₂ - x₁| * Real.exp (-(ε * R ^ 2))) atTop (𝓝 0) := by
        simpa using Filter.Tendsto.const_mul (C₁ * |x₂ - x₁|)
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop hε (tendsto_pow_atTop two_ne_zero))))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (fun u hu ↦ hbd_hor R hR u (uIoc_subset_uIcc hu))).trans_eq (by ring))
    have h_bot : Tendsto (fun R : ℝ ↦ ∫ u in x₁..x₂, G ((u : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := (h_horiz (-1) (by norm_num)).congr fun R ↦ by simp only [neg_mul, one_mul]
    have h_top : Tendsto (fun R : ℝ ↦ ∫ u in x₁..x₂, G ((u : ℂ) + (R : ℂ) * Complex.I))
        atTop (𝓝 0) := (h_horiz 1 (by norm_num)).congr fun R ↦ by simp only [one_mul]
    have hrect_zero (R : ℝ) (_ : 0 < R) :
        (((∫ u in x₁..x₂, G ((u : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          ∫ u in x₁..x₂, G ((u : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I • ∫ y in (-R)..R, G ((x₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • ∫ y in (-R)..R, G ((x₁ : ℂ) + (y : ℂ) * Complex.I) = 0 := by
      let z₁ : ℂ := (x₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
      let z₂ : ℂ := (x₂ : ℂ) + (R : ℂ) * Complex.I
      have hcz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z₁ z₂
        (hG_diff.mono fun z hz ↦ (mem_verticalStrip_iff _ _ _).2 (by
          have hzr : z.re ∈ Icc x₁ x₂ := by simpa [z₁, z₂, uIcc_of_le hx₁₂] using hz.1
          exact ⟨EReal.coe_lt_coe_iff.2 (hx₁.1.trans_le hzr.1),
            EReal.coe_lt_coe_iff.2 (hzr.2.trans_lt hx₂.2)⟩))
      simp only [z₁, z₂, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
        zero_add, mul_one, smul_eq_mul] at hcz ⊢
      linear_combination hcz
    have hlim0 := tendsto_nhds_unique (((h_bot.sub h_top).add
        ((h_vert hx₂).const_smul Complex.I)).sub ((h_vert hx₁).const_smul Complex.I))
      (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
        (hrect_zero R hR).symm))
    exact (mul_left_cancel₀ Complex.I_ne_zero (by
      simpa only [zero_sub, zero_add, neg_add_eq_sub, smul_eq_mul, sub_eq_zero, sub_self] using
        hlim0)).symm
  have hf_sm : StronglyMeasurable f :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp ((x₀ : ℂ) * t)).measurable.stronglyMeasurable).mul
      ((Lp.stronglyMeasurable _).comp_measurable (measurable_const.mul measurable_id))
  let g : ℝ → ℝ → ℂ := fun x w ↦
    (2 * Real.pi : ℂ) * Complex.exp (-2 * Real.pi * (x : ℂ) * (w : ℂ)) * f (2 * Real.pi * w)
  have hg_eq (x w : ℝ) : g x w =
      Complex.exp (2 * Real.pi * ((x₀ : ℂ) - (x : ℂ)) * (w : ℂ)) * h₀ w := by
    dsimp only [g, f]
    rw [show (2 * Real.pi)⁻¹ * (2 * Real.pi * w) = w by field_simp [Real.pi_ne_zero],
      show (2 * Real.pi : ℂ) * Complex.exp (-2 * Real.pi * (x : ℂ) * (w : ℂ)) *
          ((2 * Real.pi : ℂ)⁻¹ * Complex.exp ((x₀ : ℂ) * ↑(2 * Real.pi * w)) * h₀ w) =
        ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) * (Complex.exp (-2 * Real.pi * (x : ℂ) *
          (w : ℂ)) * Complex.exp ((x₀ : ℂ) * ↑(2 * Real.pi * w))) * h₀ w by ring,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)),
      one_mul, ← Complex.exp_add]
    congr 3; push_cast; ring
  have hg_ae {x : ℝ} (hx : x ∈ Ioo c₀ c₁) : g x =ᵐ[volume] ⇑(u x hx) := by
    obtain ⟨ns₁, hns₁_mono, hlim₁⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hΦε_tendsto hx)).exists_seq_tendsto_ae
    obtain ⟨ns₂, hns₂_mono, hlim₂⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((hΦε_tendsto hx₀).comp hns₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
    let m : ℕ → ℕ := fun j ↦ ns₁ (ns₂ j)
    let εj : ℕ → ℝ := fun j ↦ ((m j : ℝ) + 1)⁻¹
    have hεj (j : ℕ) : 0 < εj j := by positivity
    have hm_ae (j : ℕ) :
        ⇑(𝓕⁻ ((hΦε_L2 hx (hεj j)).toLp (Φε x (εj j))) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
          𝓕⁻ (Φε x (εj j)) ∧
        ⇑(𝓕⁻ ((hΦε_L2 hx₀ (hεj j)).toLp (Φε x₀ (εj j))) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
          𝓕⁻ (Φε x₀ (εj j)) :=
      ⟨coeFn_fourierInv_toLp (hΦε_int hx (hεj j)) (hΦε_L2 hx (hεj j)),
       coeFn_fourierInv_toLp (hΦε_int hx₀ (hεj j)) (hΦε_L2 hx₀ (hεj j))⟩
    filter_upwards [((ae_all_iff.2 fun j ↦ (hm_ae j).1).and
      (ae_all_iff.2 fun j ↦ (hm_ae j).2)).and
      ((hlim₁.mono fun w hw ↦ hw.comp hns₂_mono.tendsto_atTop).and hlim₂)] with
      w ⟨⟨hvw₁, hvw₂⟩, hlimx, hlimx₀⟩
    rw [hg_eq]
    refine (tendsto_nhds_unique hlimx ((hlimx₀.const_mul _).congr fun j ↦ ?_)).symm
    dsimp only [Function.comp_def]; rw [hvw₁ j, hvw₂ j]
    have hrect_xx₀ := (le_total x x₀).elim (fun h ↦ hrect_eq hx hx₀ h (hεj j) w)
      fun h ↦ (hrect_eq hx₀ hx h (hεj j) w).symm
    have heq' := congrArg (Complex.exp (-(2 * Real.pi * (x : ℂ) * (w : ℂ))) * ·) hrect_xx₀
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
      ← mul_assoc, ← Complex.exp_add,
      show -(2 * Real.pi * (x : ℂ) * (w : ℂ)) + 2 * Real.pi * (x₀ : ℂ) * (w : ℂ) =
        2 * Real.pi * ((x₀ : ℂ) - (x : ℂ)) * (w : ℂ) by ring] at heq'
    exact heq'.symm
  let k : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-(x : ℂ) * t) * f t
  have hg_mem {x : ℝ} (hx : x ∈ Ioo c₀ c₁) : MemLp (g x) 2 volume :=
    (Lp.memLp (u x hx)).ae_eq (hg_ae hx).symm
  have hgx_eq (x : ℝ) : g x = fun w : ℝ ↦ (2 * Real.pi : ℂ) * k x (2 * Real.pi * w) :=
    funext fun w ↦ by dsimp only [g, k]; rw [mul_assoc]; congr 2; push_cast; ring
  have hk_sq {x : ℝ} (hx : x ∈ Ioo c₀ c₁) : Integrable (fun t : ℝ ↦ ‖k x t‖ ^ 2) volume := by
    have hg_sq :=
      (memLp_two_iff_integrable_sq_norm (hg_mem hx).aestronglyMeasurable).1 (hg_mem hx)
    refine (MeasureTheory.integrable_comp_mul_left_iff (fun t : ℝ ↦ ‖k x t‖ ^ 2)
      (by positivity : 2 * Real.pi ≠ 0)).1 ((hg_sq.const_mul (((2 * Real.pi) ^ 2)⁻¹)).congr
        (ae_of_all _ fun w ↦ ?_))
    have hgw : ‖g x w‖ = (2 * Real.pi) * ‖k x (2 * Real.pi * w)‖ := by
      rw [hgx_eq x]; dsimp only
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    dsimp only; rw [hgw, mul_pow]; field_simp [Real.pi_ne_zero]
  have hf_loc : LocallyIntegrable f volume := by
    have hk_L20 : MemLp (k x₀) 2 volume := (memLp_two_iff_integrable_sq_norm
      (((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(x₀ : ℂ) * t)).aestronglyMeasurable
        ).mul hf_sm.aestronglyMeasurable)).2 (hk_sq hx₀)
    rw [show f = fun t : ℝ ↦ k x₀ t * Complex.exp ((x₀ : ℂ) * t) from funext fun t ↦ by
      dsimp only [k]; rw [mul_comm (Complex.exp (-(x₀ : ℂ) * t)), mul_assoc, ← Complex.exp_add]
      simp]
    exact (hk_L20.locallyIntegrable (by norm_num)).mul_continuous
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp ((x₀ : ℂ) * t))
  refine ⟨f, hf_loc, fun s hs ↦ ?_⟩
  have hxs : s.re ∈ Ioo c₀ c₁ := by
    rw [mem_verticalStrip_iff] at hs
    exact ⟨EReal.coe_lt_coe_iff.1 hs.1, EReal.coe_lt_coe_iff.1 hs.2⟩
  have hs_int_of {z : ℂ} (hz : z.re ∈ Ioo c₀ c₁) :
      Integrable (fun t : ℝ ↦ Complex.exp (-z * t) * f t) volume := by
    let x := z.re; let y := z.im; let δ : ℝ := min (x - c₀) (c₁ - x) / 2
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.2 hz.1) (sub_pos.2 hz.2))
    have hm_aem : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-z * t) * f t) volume :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * t)).aestronglyMeasurable).mul
        hf_sm.aestronglyMeasurable
    have hint_half (σ : ℝ) (S : Set ℝ) (hσ : x + σ ∈ Ioo c₀ c₁)
        (hS : IntegrableOn (fun t : ℝ ↦ Real.exp (2 * σ * t)) S volume) :
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * f t) S volume := by
      refine ((hS.add (hk_sq hσ).integrableOn).div_const 2).mono' hm_aem.restrict
        (ae_of_all _ fun t ↦ ?_)
      have h_sp : ‖Complex.exp (-z * t) * f t‖ = Real.exp (σ * t) * ‖k (x + σ) t‖ := by
        have heq : Complex.exp (-z * (t : ℂ)) * f t =
            Complex.exp (((σ : ℂ) - (y : ℂ) * Complex.I) * t) *
              (Complex.exp (-((x + σ : ℝ) : ℂ) * t) * f t) := by
          rw [← mul_assoc (Complex.exp (((σ : ℂ) - (y : ℂ) * Complex.I) * t))
              (Complex.exp (-((x + σ : ℝ) : ℂ) * t)) (f t), ← Complex.exp_add]; congr 2
          rw [show z = (x : ℂ) + (y : ℂ) * Complex.I from (Complex.re_add_im z).symm]
          push_cast; ring
        rw [heq, norm_mul, Complex.norm_exp]
        congr 1; simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
      dsimp only [Pi.add_apply]
      rw [h_sp, show Real.exp (2 * σ * t) = (Real.exp (σ * t)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      nlinarith [sq_nonneg (Real.exp (σ * t) - ‖k (x + σ) t‖)]
    have hδ1 : δ ≤ (x - c₀) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hδ2 : δ ≤ (c₁ - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hint_half δ (Iic 0) ⟨by linarith [hδ, hz.1], by linarith [hz.2]⟩
      (integrableOn_exp_mul_Iic (by linarith) 0)).union
      (hint_half (-δ) (Ioi 0) ⟨by linarith [hz.1], by linarith [hδ, hz.2]⟩
        (integrableOn_exp_mul_Ioi (by linarith) 0))
  refine ⟨hs_int_of hxs, ?_⟩
  let x := s.re; let y := s.im
  have hgx_int : Integrable (g x) volume := by
    have hkx_int : Integrable (k x) volume := by
      simpa [k] using hs_int_of (z := (x : ℂ)) (by simpa using hxs)
    rw [hgx_eq x]; exact ((MeasureTheory.integrable_comp_mul_left_iff (k x)
      (by positivity : 2 * Real.pi ≠ 0)).2 hkx_int).const_mul (2 * Real.pi : ℂ)
  have hF_lp : 𝓕 ((hg_mem hxs).toLp (g x)) = (hΦ_L2 hxs).toLp (Φ x) := by
    rw [show (hg_mem hxs).toLp (g x) = u x hxs from Lp.ext ((hg_mem hxs).coeFn_toLp.trans
      (hg_ae hxs))]
    exact FourierInvPair.fourier_fourierInv_eq _
  have hF_eq : 𝓕 (g x) y = Φ x y := congrFun ((hgx_int.continuous_fourier.ae_eq_iff_eq volume
    (hΦ_cont hxs)).1 ((hgx_int.coeFn_fourier_toLp (hg_mem hxs)).symm.trans
      (by rw [hF_lp]; exact (hΦ_L2 hxs).coeFn_toLp))) y
  have hF_calc : 𝓕 (g x) y = ∫ t : ℝ, Complex.exp (-s * t) * f t := by
    rw [Real.fourier_real_eq_integral_exp_smul, show
      (fun r : ℝ ↦ Complex.exp (↑(-2 * Real.pi * r * y) * Complex.I) • g x r) =
      fun r : ℝ ↦ (2 * Real.pi : ℂ) * (Complex.exp (-s * ↑(2 * Real.pi * r)) *
        f (2 * Real.pi * r)) from funext fun r ↦ by
      dsimp only [g]
      rw [smul_eq_mul, mul_left_comm, mul_assoc (2 * Real.pi : ℂ), ← mul_assoc (Complex.exp _),
        ← Complex.exp_add, show s = (x : ℂ) + (y : ℂ) * Complex.I from
          (Complex.re_add_im s).symm]
      congr 2; push_cast; ring,
      Measure.integral_comp_mul_left (fun t ↦ (2 * Real.pi : ℂ) * (Complex.exp (-s * t) * f t))
        (2 * Real.pi), integral_const_mul, abs_of_pos (inv_pos.2 (by positivity)),
      Complex.real_smul, Complex.ofReal_inv,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)), one_mul]
  rw [← hF_calc, hF_eq]; dsimp only [Φ]; rw [Complex.re_add_im s]

private lemma integrable_gaussian_mul_of_exp_mul {f : ℝ → ℂ} {σ : ℝ}
    (hf_int : Integrable (fun lam : ℝ ↦ Complex.exp (-(σ : ℂ) * lam) * f lam) volume)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun lam : ℝ ↦
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) * f lam)
      volume := by
  have heq (lam : ℝ) :
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) * f lam =
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ) + (σ : ℂ) * lam) *
        (Complex.exp (-(σ : ℂ) * lam) * f lam) := by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  refine (hf_int.norm.const_mul (Real.exp (σ ^ 2 / (4 * t)))).mono'
    (((by fun_prop : Continuous fun lam : ℝ ↦ Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 +
      Complex.I * (x : ℂ) * (lam : ℂ) + (σ : ℂ) * lam)).aestronglyMeasurable.mul
      hf_int.aestronglyMeasurable).congr (ae_of_all _ fun lam ↦ (heq lam).symm))
    (ae_of_all _ fun lam ↦ ?_)
  have hsq : -t * lam ^ 2 + σ * lam ≤ σ ^ 2 / (4 * t) := by
    rw [← sub_nonneg, show σ ^ 2 / (4 * t) - (-t * lam ^ 2 + σ * lam) =
      t * (lam - σ / (2 * t)) ^ 2 by field_simp [ht.ne']; ring]; positivity
  rw [heq lam, norm_mul, Complex.norm_exp,
    show (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ) + (σ : ℂ) * lam).re =
      -t * lam ^ 2 + σ * lam by simp [sq]]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsq) (norm_nonneg _)

private lemma heatKernel_gaussian_fubini {f : ℝ → ℂ} {g : ℝ → ℂ} {σ : ℝ}
    (hf_int : Integrable (fun lam : ℝ ↦ Complex.exp (-(σ : ℂ) * lam) * f lam) volume)
    (hg_eq : ∀ y : ℝ, g y =
      ∫ lam : ℝ, Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * lam) * f lam)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y : ℝ, g y * heatKernelK 0 ((σ : ℂ) + (y : ℂ) * Complex.I) x t) =
      ∫ lam : ℝ, Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        f lam := by
  let F_prod : ℝ × ℝ → ℂ := fun p ↦ (Complex.exp (-(σ : ℂ) * p.2) * f p.2) *
    (Complex.exp (-(p.1 : ℂ) * Complex.I * p.2) *
      heatKernelK 0 ((σ : ℂ) + (p.1 : ℂ) * Complex.I) x t)
  have hprod_int : Integrable F_prod (volume.prod volume) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 : ℂ) * Complex.I * p.2) *
        heatKernelK 0 ((σ : ℂ) + (p.1 : ℂ) * Complex.I) x t :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-(p.1 : ℂ) * Complex.I * p.2)).mul
        ((continuous_heatKernelK_s 0 x t).comp (continuous_const.add
          (Complex.continuous_ofReal.comp continuous_fst |>.mul continuous_const)))
    refine (((integrable_inv_four_t_sq x ht).const_mul ((Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.exp (σ ^ 2 / (4 * t)))).mul_prod hf_int.norm).mono'
      (hf_int.aestronglyMeasurable.comp_snd.mul hcont.aestronglyMeasurable)
      (ae_of_all _ fun ⟨y, lam⟩ ↦ ?_)
    dsimp only [F_prod]
    rw [norm_mul (Complex.exp _ * f _), norm_mul (Complex.exp (-(y : ℂ) * Complex.I * lam)),
      Complex.norm_exp, show (-(y : ℂ) * Complex.I * (lam : ℂ)).re = 0 by simp [Complex.mul_re],
      Real.exp_zero, one_mul, norm_heatKernelK_zero σ y x ht, mul_comm]
  have hrew_y (y : ℝ) : (∫ lam : ℝ, F_prod (y, lam)) =
      g y * heatKernelK 0 ((σ : ℂ) + (y : ℂ) * Complex.I) x t := by
    rw [hg_eq y, ← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
    dsimp only [F_prod]
    rw [mul_assoc (Complex.exp _), mul_comm (f lam), ← mul_assoc, ← mul_assoc (Complex.exp _),
      ← Complex.exp_add, show -(σ : ℂ) * lam + -(y : ℂ) * Complex.I * lam =
        -((σ : ℂ) + (y : ℂ) * Complex.I) * lam by ring]; ring
  have hrew_lam (lam : ℝ) : (∫ y : ℝ, F_prod (y, lam)) =
      Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) * f lam := by
    let c₀ := Complex.exp (-(σ : ℂ) * lam) * f lam * (Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹
    let z : ℂ := (σ : ℂ) + (x : ℂ) * Complex.I; let b : ℂ := -(4 * (t : ℂ))⁻¹
    let c : ℂ := Complex.I * z / (2 * (t : ℂ)) - Complex.I * (lam : ℂ)
    let d : ℂ := z ^ 2 / (4 * (t : ℂ))
    have hq := integral_cexp_quadratic (b := b) (c := c) (d := d) (by
      rw [show b = ((-((4 * t)⁻¹) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      exact neg_neg_of_pos (by positivity))
    have hsqrt_eq : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) = (Real.sqrt (4 * Real.pi * t) : ℂ) := by
      rw [show (Real.pi : ℂ) / -b = ((4 * Real.pi * t : ℝ) : ℂ) by
        dsimp only [b]; rw [neg_neg, div_inv_eq_mul]; push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hsqrt_ne : (Real.sqrt (4 * Real.pi * t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hexp_eq : d - c ^ 2 / (4 * b) =
        -(t : ℂ) * (lam : ℂ) ^ 2 + (σ : ℂ) * lam + Complex.I * (x : ℂ) * (lam : ℂ) := by
      dsimp only [b, c, d, z]; field_simp [ht_ne]; simp [sq]; ring
    have hinner (y : ℝ) : F_prod (y, lam) =
        c₀ * Complex.exp (b * (y : ℂ) ^ 2 + c * (y : ℂ) + d) := by
      dsimp only [F_prod, c₀, b, c, d, z]; rw [heatKernelK_zero, neg_sq_sub_I_mul_eq]
      rw [show (Complex.exp (-(σ : ℂ) * lam) * f lam) *
            (Complex.exp (-(y : ℂ) * Complex.I * lam) * ((Real.sqrt (4 * Real.pi * t) : ℂ)⁻¹ *
              Complex.exp ((σ + (y : ℂ) * Complex.I + x * Complex.I) ^ 2 / (4 * (t : ℂ))))) =
            c₀ * (Complex.exp (-(y : ℂ) * Complex.I * lam) * Complex.exp
              ((σ + (y : ℂ) * Complex.I + x * Complex.I) ^ 2 / (4 * (t : ℂ)))) by
          dsimp only [c₀]; ring, ← Complex.exp_add]
      congr 2; field_simp [ht_ne]; ring_nf; simp [Complex.I_sq]; ring
    simp_rw [hinner, integral_const_mul, hq, hsqrt_eq, hexp_eq]
    rw [← mul_assoc c₀,
      show c₀ * (Real.sqrt (4 * Real.pi * t) : ℂ) = Complex.exp (-(σ : ℂ) * lam) * f lam by
        dsimp only [c₀]; rw [mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one],
      mul_right_comm _ (f lam), ← Complex.exp_add]
    congr 2; ring
  calc ∫ y : ℝ, g y * heatKernelK 0 ((σ : ℂ) + (y : ℂ) * Complex.I) x t
      = ∫ y : ℝ, ∫ lam : ℝ, F_prod (y, lam) :=
        integral_congr_ae (ae_of_all _ fun y ↦ (hrew_y y).symm)
    _ = ∫ lam : ℝ, ∫ y : ℝ, F_prod (y, lam) := integral_integral_swap hprod_int
    _ = _ := integral_congr_ae (ae_of_all _ hrew_lam)

/-- **Repaired Harper's Theorem** (`thm:Harper`, L1114–1122): if $F$ is holomorphic on
$\Omega_{-1, 1}$ and uniformly square-integrable on every compact subinterval of $(-1, 0)$ and
$(0, 1)$, then $F$ admits an absolutely continuous Laplace pair $(f_l, f_r)$ on $(-1, 0, 1)$
whose difference produces a nulltemperature function
$H(x, t) = \mathbf{1}_{t > 0} \int_{\mathbb{R}} e^{-t\lambda^2 + i x \lambda}
  (f_r(\lambda) - f_l(\lambda))\,d\lambda$. -/
theorem thm_Harper {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (verticalStrip (-1 : EReal) 1))
    (hF_L2 : ∀ a b : ℝ, ((-1 < a ∧ a ≤ b ∧ b < 0) ∨ (0 < a ∧ a ≤ b ∧ b < 1)) →
      ∃ M : ℝ, ∀ x ∈ Set.Icc a b,
        Integrable (fun y : ℝ ↦ ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) volume ∧
          ∫ y : ℝ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ M) :
    ∃ f_l f_r : ℝ → ℂ,
      IsAbsContLaplacePair F f_l f_r (-1) 0 1 ∧
      IsNulltemperature (fun x t : ℝ ↦
        if t ≤ 0 then 0
        else ∫ lam : ℝ,
          Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
            (f_r lam - f_l lam)) := by
  have hsub_l : verticalStrip ((-1 : ℝ) : EReal) ((0 : ℝ) : EReal) ⊆
      verticalStrip (-1 : EReal) 1 := fun z hz ↦ by
    rw [mem_verticalStrip_iff] at hz ⊢; exact ⟨by simpa using hz.1, hz.2.trans (by norm_num)⟩
  have hsub_r : verticalStrip ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) ⊆
      verticalStrip (-1 : EReal) 1 := fun z hz ↦ by
    rw [mem_verticalStrip_iff] at hz ⊢
    exact ⟨(by norm_num : (-1 : EReal) < 0).trans hz.1, by simpa using hz.2⟩
  obtain ⟨f_l, hf_l_loc, hf_l_rep⟩ := harper_strip_rep (c₀ := -1) (c₁ := 0) (by norm_num)
    (hF_diff.mono hsub_l) (fun a b ha hab hb ↦ hF_L2 a b (Or.inl ⟨ha, hab, hb⟩))
  obtain ⟨f_r, hf_r_loc, hf_r_rep⟩ := harper_strip_rep (c₀ := 0) (c₁ := 1) (by norm_num)
    (hF_diff.mono hsub_r) (fun a b ha hab hb ↦ hF_L2 a b (Or.inr ⟨ha, hab, hb⟩))
  refine ⟨f_l, f_r, {
    hac := by norm_num, hcb := by norm_num
    meromorphicOn := (hF_diff.analyticOnNhd (isOpen_verticalStrip (-1 : EReal) 1)).meromorphicOn
    locInt_left := hf_l_loc, locInt_right := hf_r_loc
    rep_left := fun s hs ↦ let ⟨hint, heq⟩ := hf_l_rep s hs
      heq ▸ (hasBilateralLaplace_absContPrimitive_iff hf_l_loc s _).1
        (hasBilateralLaplace_absContPrimitive_of_integrable hf_l_loc hint)
    rep_right := fun s hs ↦ let ⟨hint, heq⟩ := hf_r_rep s hs
      heq ▸ (hasBilateralLaplace_absContPrimitive_iff hf_r_loc s _).1
        (hasBilateralLaplace_absContPrimitive_of_integrable hf_r_loc hint) }, ?_⟩
  have hmem_r (y : ℝ) : ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
      verticalStrip ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) :=
    mem_verticalStrip_add_mul_I.2 (by norm_num)
  have hmem_l (y : ℝ) : ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
      verticalStrip ((-1 : ℝ) : EReal) ((0 : ℝ) : EReal) :=
    mem_verticalStrip_add_mul_I.2 (by norm_num)
  obtain ⟨hr_int, _⟩ := hf_r_rep ((1 / 2 : ℝ) : ℂ) (by simpa using hmem_r 0)
  obtain ⟨hl_int, _⟩ := hf_l_rep ((-1 / 2 : ℝ) : ℂ) (by simpa using hmem_l 0)
  obtain ⟨Br, _, hBr⟩ := harper_strip_bounded (hF_diff.mono hsub_r) (a' := 1 / 2) (b' := 1 / 2)
    (by norm_num) (fun a b ha hab hb ↦ hF_L2 a b (Or.inr ⟨ha, hab, hb⟩))
  obtain ⟨Bl, _, hBl⟩ := harper_strip_bounded (hF_diff.mono hsub_l)
    (a' := -1 / 2) (b' := -1 / 2) (by norm_num)
    (fun a b ha hab hb ↦ hF_L2 a b (Or.inl ⟨ha, hab, hb⟩))
  have hFr_cont : Continuous fun y : ℝ ↦ F (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
    continuousOn_univ.1 (hF_diff.continuousOn.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ ↦ hsub_r (hmem_r y))
  have hFl_cont : Continuous fun y : ℝ ↦ F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
    continuousOn_univ.1 (hF_diff.continuousOn.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ ↦ hsub_l (hmem_l y))
  refine isNulltemperature_of_local_heat_family
    (fun _ _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h) fun x₀ ↦ ?_
  let Y₀ : ℝ := |x₀| + 2
  have hY₀ : 0 ≤ Y₀ := by dsimp [Y₀]; positivity
  have hre_bd {u y : ℝ} (hu : |u| ≤ 1 / 2) (hy : Y₀ ≤ |y|) {x : ℝ}
      (hx : x ∈ Ioo (x₀ - 1) (x₀ + 1)) :
      (((u : ℂ) + (y : ℂ) * Complex.I + (x : ℂ) * Complex.I) ^ 2).re ≤ -(3 / 4 : ℝ) := by
    rw [add_assoc, ← add_mul, ← Complex.ofReal_add, re_sq_add_mul_I]
    simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero]
    have hx_abs : |x| ≤ |x₀| + 1 :=
      abs_le.2 ⟨by linarith [hx.1, neg_abs_le x₀], by linarith [hx.2, le_abs_self x₀]⟩
    have hxy : 1 ≤ |x + y| := by
      have := abs_sub_abs_le_abs_sub y (-x); rw [abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    nlinarith [abs_le.1 hu, sq_abs (x + y)]
  have h_vert_fam (σ : ℝ) (hσ : |σ| = 1 / 2) (B : ℝ)
      (hFσ_cont : Continuous fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I))
      (hBσ : ∀ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B)
      (S : Set ℝ) (hS_meas : MeasurableSet S) (hS : ∀ y ∈ S, Y₀ ≤ |y|) :
      IsLocalHeatFamily x₀ (fun m x t ↦ if t ≤ 0 then 0 else
        ∫ y in S, F ((σ : ℂ) + (y : ℂ) * Complex.I) *
          heatKernelK m ((σ : ℂ) + (y : ℂ) * Complex.I) x t) :=
    isLocalHeatFamily_of_bound (μ := volume.restrict S) (x₀ := x₀) (α := 3 / 4) (U := 1 / 2)
      (B := B) (by norm_num) (by norm_num) hFσ_cont.aestronglyMeasurable
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
      (ae_of_all _ hBσ) ((ae_restrict_iff' hS_meas).2 (ae_of_all _ fun y hy ↦
        ⟨by simpa [Complex.add_re] using hσ.le, fun x hx ↦ hre_bd hσ.le (hS y hy) hx⟩))
      fun c hc ↦ ((integrable_exp_neg_mul_sq hc).congr (ae_of_all _ fun y ↦ by
        simp [Complex.add_im])).integrableOn
  have h_horiz_fam (sgn : ℝ) (hsgn : |sgn| = 1) :
      IsLocalHeatFamily x₀ (fun m x t ↦ if t ≤ 0 then 0 else
        ∫ u in Ioc (-1 / 2 : ℝ) (1 / 2),
          (Complex.I * F ((u : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * Complex.I)) *
            heatKernelK m ((u : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * Complex.I) x t) := by
    have hcont_u : ContinuousOn (fun u : ℝ ↦
        Complex.I * F ((u : ℂ) + ((sgn * Y₀ : ℝ) : ℂ) * Complex.I)) (Icc (-1 / 2) (1 / 2)) :=
      continuous_const.continuousOn.mul (hF_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn fun u hu ↦
        mem_verticalStrip_add_mul_I.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    refine isLocalHeatFamily_of_norm (μ := volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2)))
      (x₀ := x₀) (α := 3 / 4) (U := 1 / 2) (by norm_num) (by norm_num)
      (hcont_u.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (hcont_u.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    have hu_abs : |u| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
    have hy_abs : Y₀ ≤ |sgn * Y₀| := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg hY₀]
    exact ⟨by simpa using hu_abs, fun x hx ↦ hre_bd hu_abs hy_abs hx⟩
  have hS_lo : ∀ y ∈ Iic (-Y₀), Y₀ ≤ |y| :=
    fun y hy ↦ (le_neg.1 (mem_Iic.1 hy)).trans (neg_le_abs y)
  have hS_hi : ∀ y ∈ Ioi Y₀, Y₀ ≤ |y| := fun y hy ↦ (mem_Ioi.1 hy).le.trans (le_abs_self y)
  have vr := h_vert_fam (1 / 2) (by norm_num) Br hFr_cont (fun y ↦ hBr _ ⟨le_rfl, le_rfl⟩ y)
  have vl := h_vert_fam (-1 / 2) (by norm_num) Bl hFl_cont (fun y ↦ hBl _ ⟨le_rfl, le_rfl⟩ y)
  refine ⟨_, fun x _ t ↦ ?_,
    (((vr (Iic (-Y₀)) measurableSet_Iic hS_lo).add (vr (Ioi Y₀) measurableSet_Ioi hS_hi)).add
      ((vl (Iic (-Y₀)) measurableSet_Iic hS_lo).add
        (vl (Ioi Y₀) measurableSet_Ioi hS_hi)).neg).add
      ((h_horiz_fam (-1) (by norm_num)).add (h_horiz_fam 1 (by norm_num)).neg)⟩
  by_cases ht0 : t ≤ 0
  · simp [ht0]
  have ht : 0 < t := lt_of_not_ge ht0
  have hint_y (σ B : ℝ) (hFc : Continuous (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I)))
      (hBσ : ∀ y : ℝ, ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B) :
      Integrable (fun y : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * Complex.I) *
        heatKernelK 0 ((σ : ℂ) + (y : ℂ) * Complex.I) x t) volume :=
    ((integrable_inv_four_t_sq x ht).const_mul (B * (Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.exp (σ ^ 2 / (4 * t)))).mono'
      (hFc.mul ((continuous_heatKernelK_s 0 x t).comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [norm_mul, norm_heatKernelK_zero σ y x ht]
        exact (mul_le_mul_of_nonneg_right (hBσ y) (by positivity)).trans_eq (by ring))
  have hsplit3 {φ : ℝ → ℂ} (hφ : Integrable φ volume) : (∫ y : ℝ, φ y) =
      (∫ y in Iic (-Y₀), φ y) + (∫ y in Ioc (-Y₀) Y₀, φ y) + ∫ y in Ioi Y₀, φ y := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hφ.integrableOn hφ.integrableOn, Iic_union_Ioc_eq_Iic (by linarith [hY₀]),
      ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hφ.integrableOn hφ.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hrect_box :
      (∫ y in Ioc (-Y₀) Y₀, F (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          heatKernelK 0 (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) x t) -
        (∫ y in Ioc (-Y₀) Y₀, F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          heatKernelK 0 (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) x t) =
      (∫ u in Ioc (-1 / 2 : ℝ) (1 / 2),
          (Complex.I * F ((u : ℂ) + ((-1 * Y₀ : ℝ) : ℂ) * Complex.I)) *
            heatKernelK 0 ((u : ℂ) + ((-1 * Y₀ : ℝ) : ℂ) * Complex.I) x t) -
        (∫ u in Ioc (-1 / 2 : ℝ) (1 / 2),
          (Complex.I * F ((u : ℂ) + ((1 * Y₀ : ℝ) : ℂ) * Complex.I)) *
            heatKernelK 0 ((u : ℂ) + ((1 * Y₀ : ℝ) : ℂ) * Complex.I) x t) := by
    let Φb : ℂ → ℂ := fun z ↦ F z * heatKernelK 0 z x t
    have hK_diff : Differentiable ℂ (fun z : ℂ ↦ heatKernelK 0 z x t) :=
      differentiable_heatKernelK_zero x t
    let z₁ : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((-Y₀ : ℝ) : ℂ) * Complex.I
    let z₂ : ℂ := ((1 / 2 : ℝ) : ℂ) + (Y₀ : ℂ) * Complex.I
    have hcz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φb z₁ z₂
      ((hF_diff.mono fun z hz ↦ (mem_verticalStrip_iff _ _ _).2 (by
        have hzr : z.re ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
          rw [← uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
          simpa [z₁, z₂] using hz.1
        rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by norm_num,
          show (1 : EReal) = ((1 : ℝ) : EReal) by norm_num]
        exact ⟨EReal.coe_lt_coe_iff.2 (by linarith [hzr.1]),
          EReal.coe_lt_coe_iff.2 (by linarith [hzr.2])⟩)).mul hK_diff.differentiableOn)
    simp only [z₁, z₂, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      zero_add, mul_one, smul_eq_mul] at hcz
    have hcz' : Complex.I * ((∫ y in (-Y₀)..Y₀, Φb (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        ∫ y in (-Y₀)..Y₀, Φb (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ u in (-1 / 2 : ℝ)..(1 / 2), Φb ((u : ℂ) + (Y₀ : ℂ) * Complex.I)) -
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), Φb ((u : ℂ) + ((-Y₀ : ℝ) : ℂ) * Complex.I) := by
      push_cast at hcz ⊢; linear_combination hcz
    have hmulI := congrArg (-Complex.I * ·) hcz'
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
      intervalIntegral.integral_of_le (by linarith [hY₀] : -Y₀ ≤ Y₀),
      intervalIntegral.integral_of_le (by linarith [hY₀] : -Y₀ ≤ Y₀),
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      mul_sub, neg_mul, neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at hmulI
    rw [hmulI]; simp_rw [← integral_const_mul]
    congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_ <;>
      · dsimp only [Φb]; push_cast; ring
  have hH_split :
      (∫ lam : ℝ, Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        (f_r lam - f_l lam)) =
      (∫ lam : ℝ, Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        f_r lam) -
      ∫ lam : ℝ, Complex.exp (-(t : ℂ) * (lam : ℂ) ^ 2 + Complex.I * (x : ℂ) * (lam : ℂ)) *
        f_l lam := by
    simp_rw [mul_sub]
    exact integral_sub (integrable_gaussian_mul_of_exp_mul hr_int x ht)
      (integrable_gaussian_mul_of_exp_mul hl_int x ht)
  simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
  rw [hH_split, ← heatKernel_gaussian_fubini hr_int (fun y ↦ (hf_r_rep _ (hmem_r y)).2.symm) x ht,
    ← heatKernel_gaussian_fubini hl_int (fun y ↦ (hf_l_rep _ (hmem_l y)).2.symm) x ht,
    hsplit3 (hint_y (1 / 2) Br hFr_cont fun y ↦ hBr _ ⟨le_rfl, le_rfl⟩ y),
    hsplit3 (hint_y (-1 / 2) Bl hFl_cont fun y ↦ hBl _ ⟨le_rfl, le_rfl⟩ y)]
  linear_combination -hrect_box


end Papers.arxiv_2604_04162
