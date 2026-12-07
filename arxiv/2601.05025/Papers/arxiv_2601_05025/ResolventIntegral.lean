module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Groh, "Spectral Properties of $
   C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras", arXiv:2601.05025v2,
   https://arxiv.org/abs/2601.05025v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2601_05025.WStarPredual

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds

/-!
# Section 3 (Part 1): Improper Laplace Integral Representation of the Resolvent

This module formalizes the first half of Section 3 ("Positive Semigroups", `ams-sec3.tex:7-138`) of
`arXiv:2601.05025` by Ulrich Groh:

* Cauchy disk power-series expansion of `LinearPMap.resolvent` (`hasSum_resolvent_on_ball`) and
  weak monotone-convergence continuation of the Laplace integral from $\lambda_0 > \omega_0$ to any
  real $\mu > \mathrm{s}(A)$ (`IsJordanOrderedSpace.weak_resolvent_eq_improper_integral`,
  Eq. (4), `ams-sec3.tex:24-31`).
* Banach–Alaoglu compactness and Dini uniform convergence upgrade to norm convergence for positive
  vectors $0 \le x \in E$ (`IsJordanOrderedSpace.tendsto_integral_resolvent_ofReal_of_nonneg`,
  Eq. (5), `ams-sec3.tex:32-55`), together with positivity of $\mathcal{R}(\mu, A)$ for all real
  $\mu > \mathrm{s}(A)$.
* **Theorem 3.1** (`IsJordanOrderedSpace.tendsto_integral_resolvent`, `theorem_3_1_cstar`,
  `theorem_3_1_wstar_predual`, Eq. (3), `ams-sec3.tex:13-124`): on both $C^*$-algebras and
  preduals of $W^*$-algebras, for any positive $C_0$-semigroup $(T(t))_{t \ge 0}$ with generator
  $A$, $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > \mathrm{s}(A)$, and $x \in E$,
  $\mathcal{R}(\lambda, A) x =
  \lim_{t \to \infty} \int_0^t \mathrm{e}^{-\lambda s} T(s) x\,\mathrm{d}s$.
* **Corollary 3.2** (`IsJordanOrderedSpace.resolvent_inequality`, `corollary_3_2_cstar`,
  `corollary_3_2_wstar_predual`, Eq. (8), `ams-sec3.tex:128-137`): for all $0 \le x' \in E^*$,
  $0 \le x \in E$, and $\mathrm{Re}(\lambda) > \mathrm{s}(A)$,
  $|\langle \mathcal{R}(\lambda, A) x, x' \rangle| \le
  \langle \mathcal{R}(\mathrm{Re}(\lambda), A) x, x' \rangle$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2601_05025

open TauCeti.Semigroups

/-! ### Cauchy disk Taylor expansion of `LinearPMap.resolvent` -/

section ResolventCauchySeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On any closed disk $\overline{B}(c, R) \subseteq \rho(A)$ ($R > 0$), the Taylor series
$\sum_{n=0}^\infty (c - z)^n \mathcal{R}(c, A)^{n+1}$ converges in operator norm to
$\mathcal{R}(z, A)$ for every $z \in B(c, R)$. -/
theorem hasSum_resolvent_on_ball (A : E →ₗ.[ℂ] E) {c : ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hsub : Metric.closedBall c (R : ℝ) ⊆ A.resolventSet) {z : ℂ}
    (hz : z ∈ Metric.ball c (R : ℝ)) :
    HasSum (fun n : ℕ ↦ (c - z) ^ n • A.resolvent c ^ (n + 1)) (A.resolvent z) := by
  have hc_mem : c ∈ A.resolventSet :=
    hsub (Metric.mem_closedBall_self (NNReal.coe_nonneg R))
  have hd : DifferentiableOn ℂ A.resolvent (Metric.closedBall c (R : ℝ)) :=
    ((LinearPMap.analyticOnNhd_resolvent A).mono hsub).differentiableOn
  have hp_cauchy : HasFPowerSeriesOnBall A.resolvent (cauchyPowerSeries A.resolvent c R) c R :=
    hd.hasFPowerSeriesOnBall hR
  let p_res : FormalMultilinearSeries ℂ ℂ (E →L[ℂ] E) := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((-1 : ℂ) ^ n • A.resolvent c ^ (n + 1))
  have hp_res_apply (n : ℕ) (y : ℂ) :
      p_res n (fun _ ↦ y) = (-y) ^ n • A.resolvent c ^ (n + 1) := by
    simp only [p_res, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_smul, ← mul_pow, mul_neg_one]
  set r₀_real : ℝ := (‖A.resolvent c‖ + 1)⁻¹
  have hr₀_pos : 0 < r₀_real := by dsimp only [r₀_real]; positivity
  let r₀ : ℝ≥0 := ⟨r₀_real, hr₀_pos.le⟩
  have hr₀_nn_pos : (0 : ℝ≥0∞) < (r₀ : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr hr₀_pos)
  have hp_local : HasFPowerSeriesOnBall A.resolvent p_res c r₀ :=
    { r_le := by
        refine p_res.le_radius_of_bound (‖A.resolvent c‖ + 1) (r := r₀)
          fun n ↦ ?_
        have hnorm_p : ‖p_res n‖ = ‖A.resolvent c ^ (n + 1)‖ := by
          dsimp only [p_res]
          rw [ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_pow, norm_neg, norm_one,
            one_pow, one_mul]
        rw [hnorm_p]
        have h1 : ‖A.resolvent c ^ (n + 1)‖ ≤ (‖A.resolvent c‖ + 1) ^ (n + 1) :=
          (norm_pow_le' (A.resolvent c) n.succ_pos).trans
            (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) (n + 1))
        calc ‖A.resolvent c ^ (n + 1)‖ * (r₀ : ℝ) ^ n
            ≤ (‖A.resolvent c‖ + 1) ^ (n + 1) * r₀_real ^ n :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hr₀_pos.le n)
          _ = ‖A.resolvent c‖ + 1 := by
              dsimp only [r₀_real]
              rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow,
                mul_one]
      r_pos := hr₀_nn_pos
      hasSum := fun {y} hy ↦ by
        have hy_lt : ‖y‖ < r₀_real := by
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy
          exact hy
        have hprod_lt : ‖(c + y) - c‖ * ‖A.resolvent c‖ < 1 := by
          rw [add_sub_cancel_left]
          calc ‖y‖ * ‖A.resolvent c‖
              ≤ ‖y‖ * (‖A.resolvent c‖ + 1) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg y)
            _ < r₀_real * (‖A.resolvent c‖ + 1) :=
                mul_lt_mul_of_pos_right hy_lt (by positivity)
            _ = 1 := inv_mul_cancel₀ (by positivity)
        have hsum := LinearPMap.hasSum_resolvent hc_mem hprod_lt
        refine hsum.congr_fun fun n ↦ ?_
        rw [hp_res_apply, show c - (c + y) = -y by ring] }
  have hp_eq : cauchyPowerSeries A.resolvent c R = p_res :=
    hp_cauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_local.hasFPowerSeriesAt
  have hz_eball : z - c ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm]
    exact hz
  have hsum_z := hp_cauchy.hasSum hz_eball
  rw [hp_eq, add_sub_cancel] at hsum_z
  refine hsum_z.congr_fun fun n ↦ ?_
  rw [hp_res_apply, neg_sub]

end ResolventCauchySeries

/-! ### Improper Laplace Integral & Theorem 3.1 (`ams-sec3.tex:13-124`) -/

section Theorem31

private lemma hasSum_clm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → X →L[ℂ] X} {S : X →L[ℂ] X} (hf : HasSum f S) (x : X) :
    HasSum (fun n ↦ f n x) (S x) := by
  let ev : (X →L[ℂ] X) →L[ℂ] X :=
    LinearMap.mkContinuous
      { toFun T := T x
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      ‖x‖ fun T ↦ by simpa [mul_comm] using T.le_opNorm x
  exact ev.hasSum hf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [PartialOrder E]

/-- Convex-cone preservation under finite-interval Bochner integration (`0 ≤ a ≤ b`). -/
theorem IsJordanOrderedSpace.intervalIntegral_nonneg (hE : IsJordanOrderedSpace E)
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf_int : IntegrableOn f (Set.Ioc a b))
    (hf_nn : ∀ s ∈ Set.Ioc a b, 0 ≤ f s) :
    0 ≤ ∫ s in a..b, f s := by
  rw [intervalIntegral.integral_of_le hab]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hconv : Convex ℝ {y : E | 0 ≤ y} := by
      intro x hx y hy u v hu hv _
      exact hE.add_nonneg (hE.smul_nonneg hu hx) (hE.smul_nonneg hv hy)
    have hvol_ne0 : volume (Set.Ioc a b) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hlt)
    have hvol_fin : volume (Set.Ioc a b) ≠ ⊤ := by simp [Real.volume_Ioc]
    have havg : (⨍ s in Set.Ioc a b, f s) ∈ {y : E | 0 ≤ y} :=
      hconv.set_average_mem hE.isClosed_nonneg hvol_ne0 hvol_fin
        ((ae_restrict_mem measurableSet_Ioc).mono hf_nn) hf_int
    have hmul : ∫ s in Set.Ioc a b, f s =
        volume.real (Set.Ioc a b) • ⨍ s in Set.Ioc a b, f s :=
      (measure_smul_setAverage f hvol_fin).symm
    rw [hmul]
    exact hE.smul_nonneg ENNReal.toReal_nonneg havg

/-- Eq. (4) (`ams-sec3.tex:27-30`): for real $\mu > \mathrm{s}(A)$, $0 \le x \in E$, and
$0 \le \phi \in E^*$, $s \mapsto \mathrm{e}^{-\mu s} \mathrm{Re}\,\phi(T(s) x)$ is integrable on
$(0, \infty)$ with integral $\mathrm{Re}\,\phi(\mathcal{R}(\mu, A) x)$, and
$\phi(\int_0^t \mathrm{e}^{-\mu s} T(s) x\,\mathrm{d}s) \to \phi(\mathcal{R}(\mu, A) x)$ as
$t \to \infty$. -/
theorem IsJordanOrderedSpace.weak_resolvent_eq_improper_integral
    (_hE : IsJordanOrderedSpace E)
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {μ : ℝ} (hμ : complexSpectralBound (S.complexGenerator hS) < (μ : EReal))
    {x : E} (hx : 0 ≤ x) {φ : StrongDual ℂ E} (hφ : IsPositiveFunctional φ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(μ * s)) * (φ (S.realOperator s x)).re) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(μ * s)) * (φ (S.realOperator s x)).re =
        (φ (LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x)).re ∧
      Tendsto (fun t : ℝ ↦
          φ (∫ s in (0 : ℝ)..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x))
        atTop (𝓝 (φ (LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x))) := by
  set A := S.complexGenerator hS
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set lam₀ : ℝ := max ω μ + 1
  have hω_lt : ω < lam₀ := lt_of_le_of_lt (le_max_left ω μ) (lt_add_one _)
  have hμ_lt : μ < lam₀ := lt_of_le_of_lt (le_max_right ω μ) (lt_add_one _)
  have hσ₀_ex : ∃ σ₀ : ℝ, complexSpectralBound A < (σ₀ : EReal) ∧ σ₀ < μ := by
    rcases eq_or_ne (complexSpectralBound A) ⊥ with hbot | hne_bot
    · exact ⟨μ - 1, hbot ▸ EReal.bot_lt_coe _, sub_one_lt μ⟩
    · have hlt_top : complexSpectralBound A < ⊤ :=
        (S.complexSpectralBound_complexGenerator_le_growthBound hS).trans_lt S.growthBound_lt_top
      set s₀ : ℝ := (complexSpectralBound A).toReal
      have hs₀_eq : (s₀ : EReal) = complexSpectralBound A := EReal.coe_toReal hlt_top.ne hne_bot
      have hs₀_lt : s₀ < μ := EReal.coe_lt_coe_iff.mp (hs₀_eq.symm ▸ hμ)
      refine ⟨(s₀ + μ) / 2, ?_, by linarith⟩
      rw [← hs₀_eq, EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨σ₀, hσ₀_gt, hσ₀_lt⟩ := hσ₀_ex
  set R_real : ℝ := lam₀ - (σ₀ + μ) / 2
  have hR_pos : 0 < R_real := by dsimp only [R_real]; linarith
  let R : ℝ≥0 := ⟨R_real, hR_pos.le⟩
  have hR_nn_pos : 0 < R := Subtype.mk_lt_mk.mpr hR_pos
  have hball_sub : Metric.closedBall (lam₀ : ℂ) (R : ℝ) ⊆ A.resolventSet := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hw_re : σ₀ < w.re := by
      have hre : lam₀ - w.re ≤ ‖(lam₀ : ℂ) - w‖ := by
        simpa using Complex.re_le_norm ((lam₀ : ℂ) - w)
      rw [norm_sub_rev] at hre
      have hle : lam₀ - w.re ≤ R_real := hre.trans hw
      dsimp only [R_real] at hle
      linarith
    exact mem_resolventSet_of_complexSpectralBound_lt
      (hσ₀_gt.trans (EReal.coe_lt_coe_iff.mpr hw_re))
  have hμ_in_ball : (μ : ℂ) ∈ Metric.ball (lam₀ : ℂ) (R : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    change -(μ - lam₀) < R_real
    dsimp only [R_real]
    linarith
  have hsum_op := hasSum_resolvent_on_ball A hR_nn_pos hball_sub hμ_in_ball
  let φ_re : E →L[ℝ] ℝ := Complex.reCLM.comp (φ.restrictScalars ℝ)
  have hsum_re : HasSum
      (fun n : ℕ ↦ (lam₀ - μ) ^ n * (φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)).re)
      (φ (A.resolvent (μ : ℂ) x)).re := by
    have hs1 := φ_re.hasSum (hasSum_clm_apply hsum_op x)
    refine hs1.congr_fun fun n ↦ ?_
    symm
    change (φ ((((lam₀ : ℂ) - (μ : ℂ)) ^ n • A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)).re = _
    rw [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hres_lam₀ : (A.resolvent (lam₀ : ℂ)).restrictScalars ℝ = S.resolvent hb lam₀ hω_lt := by
    have h1 := S.restrictScalars_resolvent_complexGenerator hS hb (lambda := (lam₀ : ℂ))
      (by simpa using hω_lt)
    simpa [StronglyContinuousSemigroup.phaseShift_zero] using h1
  have hpow_lam₀ (n : ℕ) :
      (A.resolvent (lam₀ : ℂ) ^ (n + 1)) x = (S.resolvent hb lam₀ hω_lt ^ (n + 1)) x := by
    have hpow_r : (A.resolvent (lam₀ : ℂ) ^ (n + 1)).restrictScalars ℝ =
        (S.resolvent hb lam₀ hω_lt) ^ (n + 1) := by
      rw [← hres_lam₀]
      ext y
      simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_pow_eq_iterate]
    exact DFunLike.congr_fun hpow_r x
  let u : ℝ → ℝ := fun s ↦ (φ (S.realOperator s x)).re
  have hu_nn (s : ℝ) : 0 ≤ u s := hφ.re_nonneg (hpos.realOperator_nonneg s hx)
  have hu_cont : Continuous u :=
    Complex.continuous_re.comp (φ.continuous.comp (S.continuous_realOperator_apply x))
  let f_term : ℕ → ℝ → ℝ := fun n s ↦
    (((lam₀ - μ) * s) ^ n / (n.factorial : ℝ)) * Real.exp (-(lam₀ * s)) * u s
  have hf_int (n : ℕ) : IntegrableOn (f_term n) (Set.Ioi 0) := by
    have hint_E := S.integrableOn_pow_mul_resolvent_integrand hb n lam₀ hω_lt x
    have hint_re : IntegrableOn
        (fun s : ℝ ↦ φ_re ((s ^ n * Real.exp (-(lam₀ * s))) • S.realOperator s x)) (Set.Ioi 0) :=
      φ_re.integrable_comp hint_E
    have hscale := hint_re.const_mul ((lam₀ - μ) ^ n / (n.factorial : ℝ))
    refine hscale.congr ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ ?_)
    dsimp only [f_term, u, φ_re]
    change (lam₀ - μ) ^ n / (n.factorial : ℝ) *
      (φ ((s ^ n * Real.exp (-(lam₀ * s))) • S.realOperator s x)).re = _
    rw [φ.map_smul_of_tower, Complex.real_smul, Complex.re_ofReal_mul, mul_pow]
    ring
  have hf_integral_eq (n : ℕ) :
      ∫ s in Set.Ioi (0 : ℝ), f_term n s =
        (lam₀ - μ) ^ n * (φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)).re := by
    rw [hpow_lam₀ n, S.resolvent_pow_succ_apply hb n hω_lt x]
    change _ = (lam₀ - μ) ^ n *
      φ_re ((1 / (n.factorial : ℝ)) •
        ∫ s in Set.Ioi (0 : ℝ), (s ^ n * Real.exp (-(lam₀ * s))) • S.realOperator s x)
    rw [map_smul, smul_eq_mul,
      ← φ_re.integral_comp_comm (S.integrableOn_pow_mul_resolvent_integrand hb n lam₀ hω_lt x)]
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [f_term, u, φ_re]
    change (((lam₀ - μ) * s) ^ n / (n.factorial : ℝ)) * Real.exp (-(lam₀ * s)) *
        (φ (S.realOperator s x)).re =
      (lam₀ - μ) ^ n * ((1 / (n.factorial : ℝ)) *
        (φ ((s ^ n * Real.exp (-(lam₀ * s))) • S.realOperator s x)).re)
    rw [φ.map_smul_of_tower, Complex.real_smul, Complex.re_ofReal_mul, mul_pow]
    ring
  have hf_nn (n : ℕ) {s : ℝ} (hs : 0 < s) : 0 ≤ f_term n s := by
    dsimp only [f_term]
    have hd : 0 ≤ lam₀ - μ := by linarith
    positivity [hu_nn s]
  let g_lim : ℝ → ℝ := fun s ↦ Real.exp (-(μ * s)) * u s
  have hg_nn (s : ℝ) : 0 ≤ g_lim s := mul_nonneg (Real.exp_nonneg _) (hu_nn s)
  have hpointwise_sum {s : ℝ} (hs : 0 < s) :
      (∑' n : ℕ, ENNReal.ofReal (f_term n s)) = ENNReal.ofReal (g_lim s) := by
    have hhas : HasSum (fun n : ℕ ↦ f_term n s) (g_lim s) := by
      have hexp_has : HasSum (fun n : ℕ ↦ ((lam₀ - μ) * s) ^ n / (n.factorial : ℝ))
          (Real.exp ((lam₀ - μ) * s)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp ((lam₀ - μ) * s)
      have hmul := hexp_has.mul_right (Real.exp (-(lam₀ * s)) * u s)
      have hrhs : Real.exp ((lam₀ - μ) * s) * (Real.exp (-(lam₀ * s)) * u s) = g_lim s := by
        dsimp only [g_lim]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hrhs] at hmul
      exact hmul.congr_fun fun n ↦ by dsimp only [f_term]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n hs) hhas.summable, hhas.tsum_eq]
  have hlintegral_eq :
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_lim s) =
        ENNReal.ofReal (φ (A.resolvent (μ : ℂ) x)).re := by
    have hcongr : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_lim s) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ∑' n : ℕ, ENNReal.ofReal (f_term n s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (hpointwise_sum hs).symm
    rw [hcongr, lintegral_tsum fun n ↦ (hf_int n).aemeasurable.ennreal_ofReal]
    have hterm_lint (n : ℕ) :
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (f_term n s) =
          ENNReal.ofReal ((lam₀ - μ) ^ n * (φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)).re) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hf_nn n hs), hf_integral_eq n]
    simp_rw [hterm_lint]
    have hterm_nn (n : ℕ) :
        0 ≤ (lam₀ - μ) ^ n * (φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)).re := by
      rw [← hf_integral_eq n]
      exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf_nn n hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_re.summable, hsum_re.tsum_eq]
  have hg_int : IntegrableOn g_lim (Set.Ioi 0) := by
    refine ⟨(Continuous.mul (by fun_prop) hu_cont).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ s in Set.Ioi (0 : ℝ), ‖g_lim s‖ₑ =
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (g_lim s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ Real.eNorm_of_nonneg (hg_nn s)
    rw [hnorm, hlintegral_eq]
    exact ENNReal.ofReal_lt_top
  have hg_bochner : ∫ s in Set.Ioi (0 : ℝ), g_lim s = (φ (A.resolvent (μ : ℂ) x)).re := by
    have hnn_rhs : 0 ≤ (φ (A.resolvent (μ : ℂ) x)).re := by
      have hterm_nn (n : ℕ) :
          0 ≤ (lam₀ - μ) ^ n * (φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)).re := by
        rw [← hf_integral_eq n]
        exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf_nn n hs
      exact ge_of_tendsto hsum_re.tendsto_sum_nat
        (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun n _ ↦ hterm_nn n)
    have hofReal : ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), g_lim s) =
        ENNReal.ofReal (φ (A.resolvent (μ : ℂ) x)).re := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn), hlintegral_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nn) hnn_rhs).mp hofReal
  refine ⟨hg_int, hg_bochner, ?_⟩
  have htend_real : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g_lim s) atTop
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), g_lim s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id
  rw [hg_bochner] at htend_real
  have hres_im_zero : (φ (A.resolvent (μ : ℂ) x)).im = 0 := by
    have hsum_c : HasSum
        (fun n : ℕ ↦ (((lam₀ - μ) ^ n : ℝ) : ℂ) * φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x))
        (φ (A.resolvent (μ : ℂ) x)) := by
      refine (φ.hasSum (hasSum_clm_apply hsum_op x)).congr_fun fun n ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_pow]
    have him_sum := (Complex.imCLM.hasSum hsum_c)
    have hterm_im0 (n : ℕ) :
        Complex.imCLM ((((lam₀ - μ) ^ n : ℝ) : ℂ) *
          φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)) = 0 := by
      change ((((lam₀ - μ) ^ n : ℝ) : ℂ) * φ ((A.resolvent (lam₀ : ℂ) ^ (n + 1)) x)).im = 0
      rw [Complex.im_ofReal_mul, hpow_lam₀ n, S.resolvent_pow_succ_apply hb n hω_lt x,
        φ.map_smul_of_tower, Complex.real_smul, Complex.im_ofReal_mul]
      let φ_im : E →L[ℝ] ℝ := Complex.imCLM.comp (φ.restrictScalars ℝ)
      have hint_im := φ_im.integral_comp_comm
        (S.integrableOn_pow_mul_resolvent_integrand hb n lam₀ hω_lt x)
      have hzero_int : ∫ s in Set.Ioi (0 : ℝ),
          φ_im ((s ^ n * Real.exp (-(lam₀ * s))) • S.realOperator s x) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        change (φ ((s ^ n * Real.exp (-(lam₀ * s))) • S.realOperator s x)).im = 0
        rw [φ.map_smul_of_tower, Complex.real_smul, Complex.im_ofReal_mul,
          hφ.im_eq_zero (hpos.realOperator_nonneg s hx), mul_zero]
      change (lam₀ - μ) ^ n * ((1 / (n.factorial : ℝ)) *
        φ_im (∫ s in Set.Ioi (0 : ℝ), (s ^ n * Real.exp (-(lam₀ * s))) • S.realOperator s x)) = 0
      rw [← hint_im, hzero_int, mul_zero, mul_zero]
    simp_rw [hterm_im0] at him_sum
    exact (hasSum_zero.unique him_sum).symm
  have hofReal_target : (((φ (A.resolvent (μ : ℂ) x)).re : ℝ) : ℂ) =
      φ (A.resolvent (μ : ℂ) x) := by
    conv_rhs => rw [← Complex.re_add_im (φ (A.resolvent (μ : ℂ) x)), hres_im_zero]
    simp
  rw [← hofReal_target]
  have htend_c := (Complex.continuous_ofReal.tendsto _).comp htend_real
  refine htend_c.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _ht
  have hint_cont : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s))).smul
      (S.continuous_realOperator_apply x)
  rw [← φ.intervalIntegral_comp_comm (hint_cont.intervalIntegrable (μ := volume) 0 t)]
  change ((∫ s in (0 : ℝ)..t, g_lim s : ℝ) : ℂ) =
    ∫ s in (0 : ℝ)..t, φ (Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x)
  rw [intervalIntegral.integral_ofReal.symm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← hφ.ofReal_re_eq (hpos.realOperator_nonneg s hx), ← Complex.ofReal_mul]

/-- Eq. (5) (`ams-sec3.tex:50-55`): for real $\mu > \mathrm{s}(A)$ and $0 \le x \in E$,
$\int_0^t \mathrm{e}^{-\mu s} T(s) x\,\mathrm{d}s \to \mathcal{R}(\mu, A) x$ in the norm of $E$
as $t \to \infty$ (via Banach–Alaoglu compactness and Dini's theorem). -/
theorem IsJordanOrderedSpace.tendsto_integral_resolvent_ofReal_of_nonneg
    (hE : IsJordanOrderedSpace E)
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {μ : ℝ} (hμ : complexSpectralBound (S.complexGenerator hS) < (μ : EReal))
    {x : E} (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x)
      atTop (𝓝 (LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x)) := by
  set A := S.complexGenerator hS
  let I : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x
  let K : Set (WeakDual ℂ E) :=
    WeakDual.polar ℂ (Metric.closedBall (0 : E) 1) ∩
      {w : WeakDual ℂ E | ∀ y : E, 0 ≤ y → 0 ≤ w y}
  have hcone_closed : IsClosed {w : WeakDual ℂ E | ∀ y : E, 0 ≤ y → 0 ≤ w y} := by
    have heq : {w : WeakDual ℂ E | ∀ y : E, 0 ≤ y → 0 ≤ w y} =
        ⋂ (y : E) (_ : 0 ≤ y), {w : WeakDual ℂ E | 0 ≤ (w y).re ∧ 0 = (w y).im} := by
      ext w
      simp [Complex.nonneg_iff]
    rw [heq]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous fun w : WeakDual ℂ E ↦ w y := WeakDual.eval_continuous y
    exact (isClosed_Ici.preimage (Complex.continuous_re.comp hcont)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))
  have hK_cpt : IsCompact K :=
    (WeakDual.isCompact_polar ℂ (Metric.closedBall_mem_nhds (0 : E) zero_lt_one)).inter_right
      hcone_closed
  have hI_mono_re {w : WeakDual ℂ E} (hw_pos : IsPositiveFunctional w.toStrongDual)
      {t₁ t₂ : ℝ} (_ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
      (w (I t₁)).re ≤ (w (I t₂)).re := by
    have hint_cont : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x :=
      (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s))).smul
        (S.continuous_realOperator_apply x)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := t₁) (c := t₂) (hint_cont.intervalIntegrable (μ := volume) 0 t₁)
      (hint_cont.intervalIntegrable (μ := volume) t₁ t₂)
    change (w.toStrongDual (I t₁)).re ≤ (w.toStrongDual (I t₂)).re
    have hdiff : I t₂ = I t₁ + ∫ s in t₁..t₂, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x :=
      hsplit.symm
    rw [hdiff, map_add, Complex.add_re]
    suffices hnn : 0 ≤ (w.toStrongDual
        (∫ s in t₁..t₂, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x)).re by linarith
    have hint_sub : IntegrableOn
        (fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x) (Set.Ioc t₁ t₂) :=
      (hint_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hvec_nn : 0 ≤ ∫ s in t₁..t₂, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x := by
      refine hE.intervalIntegral_nonneg hle hint_sub fun s _ ↦ ?_
      have hexp_eq : Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x =
          Real.exp (-(μ * s)) • S.realOperator s x := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.coe_smul]
      rw [hexp_eq]
      exact hE.smul_nonneg (Real.exp_nonneg _) (hpos.realOperator_nonneg s hx)
    exact hw_pos.re_nonneg hvec_nn
  rw [Metric.tendsto_atTop]
  intro ε hε
  let U : ℕ → Set (WeakDual ℂ E) := fun m ↦
    {w : WeakDual ℂ E | (w (A.resolvent (μ : ℂ) x)).re - (w (I (m : ℝ))).re < ε / 8}
  have hU_open (m : ℕ) : IsOpen (U m) :=
    isOpen_lt
      ((Complex.continuous_re.comp (WeakDual.eval_continuous _)).sub
        (Complex.continuous_re.comp (WeakDual.eval_continuous _)))
      continuous_const
  have hcover : K ⊆ ⋃ m : ℕ, U m := by
    intro w hw
    have hw_pos : IsPositiveFunctional w.toStrongDual := hw.2
    obtain ⟨-, -, htend_w⟩ := hE.weak_resolvent_eq_improper_integral hS hpos hμ hx hw_pos
    have htend_re : Tendsto (fun m : ℕ ↦ (w (I (m : ℝ))).re) atTop
        (𝓝 (w (A.resolvent (μ : ℂ) x)).re) :=
      ((Complex.continuous_re.tendsto _).comp htend_w).comp tendsto_natCast_atTop_atTop
    have hev := (tendsto_order.mp htend_re).1 ((w (A.resolvent (μ : ℂ) x)).re - ε / 8) (by linarith)
    obtain ⟨m, hm⟩ := hev.exists
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    have hm' : (w (A.resolvent (μ : ℂ) x)).re - ε / 8 < (w (I (m : ℝ))).re := hm
    change (w (A.resolvent (μ : ℂ) x)).re - (w (I (m : ℝ))).re < ε / 8
    linarith
  obtain ⟨F, hF_cover⟩ := hK_cpt.elim_finite_subcover U hU_open hcover
  set N : ℕ := F.sup id
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle_half : ‖A.resolvent (μ : ℂ) x - I t‖ ≤ 4 * (ε / 8) := by
    refine hE.norm_le_four_mul_of_forall_dual_nonneg _ (by positivity) fun φ hφ hφ_norm ↦ ?_
    let w : WeakDual ℂ E := StrongDual.toWeakDual φ
    have hw_K : w ∈ K := by
      refine ⟨?_, hφ⟩
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact (φ.le_opNorm y).trans
        (mul_le_One_of_le_of_le hφ_norm hy (norm_nonneg φ) (norm_nonneg y))
    obtain ⟨m, hmF, hwm⟩ := Set.mem_iUnion₂.mp (hF_cover hw_K)
    have hm_le_N : m ≤ N := Finset.le_sup (f := id) hmF
    have hmono1 : (w (I (m : ℝ))).re ≤ (w (I (N : ℝ))).re :=
      hI_mono_re hφ (Nat.cast_nonneg m) (Nat.cast_le.mpr hm_le_N)
    have hmono2 : (w (I (N : ℝ))).re ≤ (w (I t)).re :=
      hI_mono_re hφ (Nat.cast_nonneg N) ht
    obtain ⟨hg_int, hg_eq, htend_φ⟩ := hE.weak_resolvent_eq_improper_integral hS hpos hμ hx hφ
    have hle_lim : (w (I t)).re ≤ (w (A.resolvent (μ : ℂ) x)).re := by
      have htend_ge : Tendsto (fun r : ℝ ↦ (w (I r)).re) atTop
          (𝓝 (w (A.resolvent (μ : ℂ) x)).re) :=
        (Complex.continuous_re.tendsto _).comp htend_φ
      refine ge_of_tendsto htend_ge ?_
      filter_upwards [eventually_ge_atTop t] with r hr
      exact hI_mono_re hφ ((Nat.cast_nonneg N).trans ht) hr
    have hIt_nn : 0 ≤ I t := by
      have hint_cont : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x :=
        (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s))).smul
          (S.continuous_realOperator_apply x)
      have hint_sub : IntegrableOn
          (fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x) (Set.Ioc 0 t) :=
        (hint_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      refine hE.intervalIntegral_nonneg ((Nat.cast_nonneg N).trans ht) hint_sub fun s _ ↦ ?_
      have hexp_eq : Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x =
          Real.exp (-(μ * s)) • S.realOperator s x := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.coe_smul]
      rw [hexp_eq]
      exact hE.smul_nonneg (Real.exp_nonneg _) (hpos.realOperator_nonneg s hx)
    have him0_It : (φ (I t)).im = 0 := hφ.im_eq_zero hIt_nn
    have him0_res : (φ (A.resolvent (μ : ℂ) x)).im = 0 :=
      tendsto_nhds_unique ?_ (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℝ)))
    swap
    · have him_tend := (Complex.continuous_im.tendsto _).comp htend_φ
      refine him_tend.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      have hint_cont : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x :=
        (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s))).smul
          (S.continuous_realOperator_apply x)
      have hint_sub : IntegrableOn
          (fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x) (Set.Ioc 0 r) :=
        (hint_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hIr_nn : 0 ≤ I r := by
        refine hE.intervalIntegral_nonneg hr hint_sub fun s _ ↦ ?_
        have hexp_eq : Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x =
            Real.exp (-(μ * s)) • S.realOperator s x := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.coe_smul]
        rw [hexp_eq]
        exact hE.smul_nonneg (Real.exp_nonneg _) (hpos.realOperator_nonneg s hx)
      exact hφ.im_eq_zero hIr_nn
    have hdiff_eq : φ (A.resolvent (μ : ℂ) x - I t) =
        (((φ (A.resolvent (μ : ℂ) x)).re - (φ (I t)).re : ℝ) : ℂ) := by
      rw [map_sub]
      apply Complex.ext
      · simp
      · simp [him0_res, him0_It]
    rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
    change |(w (A.resolvent (μ : ℂ) x)).re - (w (I t)).re| ≤ ε / 8
    rw [abs_of_nonneg (sub_nonneg.mpr hle_lim)]
    have hlt_m : (w (A.resolvent (μ : ℂ) x)).re - (w (I (m : ℝ))).re < ε / 8 := hwm
    linarith
  linarith
where
  mul_le_One_of_le_of_le {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (_ha0 : 0 ≤ a) (_hb0 : 0 ≤ b) :
      a * b ≤ 1 := by nlinarith

/-- For any real $\mu > \mathrm{s}(A)$, the resolvent $\mathcal{R}(\mu, A)$ of the generator of a
positive $C_0$-semigroup on `IsJordanOrderedSpace E` is a positive operator. -/
theorem IsJordanOrderedSpace.isPositiveOperator_resolvent_ofReal
    (hE : IsJordanOrderedSpace E)
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {μ : ℝ} (hμ : complexSpectralBound (S.complexGenerator hS) < (μ : EReal)) :
    IsPositiveOperator (LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)) := by
  intro x hx
  have htend := hE.tendsto_integral_resolvent_ofReal_of_nonneg hS hpos hμ hx
  refine hE.isClosed_nonneg.mem_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hint_cont : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s))).smul
      (S.continuous_realOperator_apply x)
  have hint_sub : IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x) (Set.Ioc 0 t) :=
    (hint_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine hE.intervalIntegral_nonneg ht hint_sub fun s _ ↦ ?_
  have hexp_eq : Complex.exp (-((μ : ℂ) * s)) • S.realOperator s x =
      Real.exp (-(μ * s)) • S.realOperator s x := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.coe_smul]
  rw [hexp_eq]
  exact hE.smul_nonneg (Real.exp_nonneg _) (hpos.realOperator_nonneg s hx)

private lemma linearPMap_congr_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    {P Q : X →ₗ.[ℝ] X} (h : P = Q) {x : X} (hxP : x ∈ P.domain) (hxQ : x ∈ Q.domain) :
    P ⟨x, hxP⟩ = Q ⟨x, hxQ⟩ := by
  subst h
  rfl

/-- Identification of a convergent improper Laplace integral with $\mathcal{R}(\lambda, A) x$
(`[\text{nagel-ln:2025, A-I, Prop. 1.11}]`, `ams-sec3.tex:120-123`). -/
theorem tendsto_integral_eq_resolvent_of_tendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {lam : ℂ}
    (hlam : lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) {x L : X}
    (htend : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * s)) • S.realOperator s x)
      atTop (𝓝 L)) :
    LinearPMap.resolvent (S.complexGenerator hS) lam x = L := by
  let S₀ : StronglyContinuousSemigroup X := (S.phaseShift hS lam.im).expShift lam.re
  have hS₀_apply {s : ℝ} (hs : 0 ≤ s) (y : X) :
      S₀.realOperator s y = Complex.exp (-(lam * s)) • S.realOperator s y := by
    dsimp only [S₀]
    rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ lam.re s hs,
      S.phaseShift_realOperator_apply_of_nonneg hS lam.im s hs,
      ← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    conv_rhs => rw [← Complex.re_add_im lam]
    push_cast
    ring
  let J : ℝ → X := fun t ↦ ∫ s in (0 : ℝ)..t, S₀.realOperator s x
  have hJ_cont : Continuous fun s : ℝ ↦ S₀.realOperator s x := S₀.continuous_realOperator_apply x
  have hJ_tend : Tendsto J atTop (𝓝 L) := by
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [J]
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hS₀_apply hs.1.le x).symm
  have hshift_L {h : ℝ} (hh : 0 < h) :
      S₀.realOperator h L - L = -∫ u in Set.Ioc 0 h, S₀.realOperator u x := by
    have hident {t : ℝ} (ht : 0 ≤ t) :
        S₀.realOperator h (J t) - J t = (J (t + h) - J t) - J h := by
      have hcomp : S₀.realOperator h (J t) =
          ∫ s in (0 : ℝ)..t, S₀.realOperator (s + h) x := by
        dsimp only [J]
        rw [← (S₀.realOperator h).intervalIntegral_comp_comm
          (hJ_cont.intervalIntegrable (μ := volume) 0 t),
          intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [← S₀.realOperator_add_apply h s hh.le hs.1.le, add_comm]
      have hchg : ∫ s in (0 : ℝ)..t, S₀.realOperator (s + h) x =
          ∫ u in h..(t + h), S₀.realOperator u x := by
        simpa [zero_add] using
          intervalIntegral.integral_comp_add_right (fun u ↦ S₀.realOperator u x) h (a := 0) (b := t)
      have hadj : J h + ∫ u in h..(t + h), S₀.realOperator u x = J (t + h) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hJ_cont.intervalIntegrable (μ := volume) 0 h)
          (hJ_cont.intervalIntegrable (μ := volume) h (t + h))
      rw [hcomp, hchg]
      calc (∫ u in h..(t + h), S₀.realOperator u x) - J t
          = (J h + ∫ u in h..(t + h), S₀.realOperator u x) - J t - J h := by abel
        _ = (J (t + h) - J t) - J h := by rw [hadj]
    have ht1 : Tendsto (fun t : ℝ ↦ S₀.realOperator h (J t) - J t) atTop
        (𝓝 (S₀.realOperator h L - L)) :=
      (((S₀.realOperator h).continuous.tendsto L).comp hJ_tend).sub hJ_tend
    have ht2 : Tendsto (fun t : ℝ ↦ (J (t + h) - J t) - J h) atTop (𝓝 (-J h)) := by
      have hshift_tend : Tendsto (fun t : ℝ ↦ J (t + h)) atTop (𝓝 L) :=
        hJ_tend.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using (hshift_tend.sub hJ_tend).sub tendsto_const_nhds
    have heq := tendsto_nhds_unique ht1
      (ht2.congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hident ht).symm))
    dsimp only [J] at heq
    rw [heq, neg_inj, intervalIntegral.integral_of_le hh.le]
  have hquot : Tendsto (fun h : ℝ ↦ (1 / h) • (S₀.realOperator h L - L))
      (𝓝[>] (0 : ℝ)) (𝓝 (-x)) := by
    have havg := (S₀.tendsto_average_orbit_zero x).neg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hshift_L hh, smul_neg]
  have hL_domS₀ : L ∈ S₀.domain := (S₀.mem_domain_iff_tendsto L).mpr ⟨-x, hquot⟩
  have hgenS₀ : S₀.generator ⟨L, by rw [S₀.generator_domain]; exact hL_domS₀⟩ = -x :=
    S₀.generator_eq_of_tendsto hL_domS₀ hquot
  have hdom_eq : S₀.domain = S.domain := by
    dsimp only [S₀]
    rw [← ((S.phaseShift hS lam.im).expShift lam.re).generator_domain,
      StronglyContinuousSemigroup.generator_expShift, LinearPMap.subScalar_domain,
      StronglyContinuousSemigroup.generator_domain, S.phaseShift_domain hS lam.im]
  have hL_domS : L ∈ S.domain := hdom_eq ▸ hL_domS₀
  have hL_domA : L ∈ (S.complexGenerator hS).domain := by
    rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
  have hgen_rel : S₀.generator ⟨L, by rw [S₀.generator_domain]; exact hL_domS₀⟩ =
      S.complexGenerator hS ⟨L, hL_domA⟩ - lam • L := by
    have h1 : S₀.generator = LinearPMap.subScalar (S.phaseShift hS lam.im).generator lam.re :=
      (S.phaseShift hS lam.im).generator_expShift lam.re
    have hval1 : S₀.generator ⟨L, by rw [S₀.generator_domain]; exact hL_domS₀⟩ =
        (S.phaseShift hS lam.im).generator
          ⟨L, by
            rw [StronglyContinuousSemigroup.generator_domain, S.phaseShift_domain]
            exact hL_domS⟩ -
          lam.re • L := by
      have hc := linearPMap_congr_apply h1 (by rw [S₀.generator_domain]; exact hL_domS₀)
        (by rw [LinearPMap.subScalar_domain, StronglyContinuousSemigroup.generator_domain,
          S.phaseShift_domain]; exact hL_domS)
      exact hc.trans (LinearPMap.subScalar_apply _ _ _)
    rw [hval1, S.generator_phaseShift_apply hS lam.im hL_domS, S.complexGenerator_apply hS]
    rw [← Complex.coe_smul, sub_sub, ← add_smul]
    congr 2
    conv_rhs => rw [← Complex.re_add_im lam]
    ring
  rw [hgen_rel] at hgenS₀
  have hsmul_sub : lam • L - S.complexGenerator hS ⟨L, hL_domA⟩ = x := by
    calc lam • L - S.complexGenerator hS ⟨L, hL_domA⟩
        = -(S.complexGenerator hS ⟨L, hL_domA⟩ - lam • L) := by abel
      _ = -(-x) := by rw [hgenS₀]
      _ = x := neg_neg x
  rw [← hsmul_sub]
  exact LinearPMap.resolvent_smul_sub_apply hlam ⟨L, hL_domA⟩

/-- **Theorem 3.1 (Unified `IsJordanOrderedSpace` form, Eq. (3), `ams-sec3.tex:13-124`)**: for any
complex-linear positive $C_0$-semigroup $S$ with generator $A$ on a complete space $E$ satisfying
`IsJordanOrderedSpace E`, any $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > \mathrm{s}(A)$,
and any $x \in E$, $\mathcal{R}(\lambda, A) x =
\lim_{t \to \infty} \int_0^t \mathrm{e}^{-\lambda s} T(s) x\,\mathrm{d}s$. -/
theorem IsJordanOrderedSpace.tendsto_integral_resolvent
    (hE : IsJordanOrderedSpace E)
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {lam : ℂ} (hlam : complexSpectralBound (S.complexGenerator hS) < (lam.re : EReal)) (x : E) :
    Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * s)) • S.realOperator s x)
      atTop (𝓝 (LinearPMap.resolvent (S.complexGenerator hS) lam x)) := by
  set μ : ℝ := lam.re
  obtain ⟨x_j, hx_pos, hx_eq⟩ := hE.exists_sum_four_nonneg x
  let abs_x : E := ∑ j : Fin 4, x_j j
  have habs_x_pos : 0 ≤ abs_x := hE.finset_sum_nonneg Finset.univ fun j _ ↦ hx_pos j
  have htend_abs : Tendsto
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x)
      atTop (𝓝 (LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) abs_x)) :=
    hE.tendsto_integral_resolvent_ofReal_of_nonneg hS hpos hlam habs_x_pos
  have hcauchy_abs : CauchySeq
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x) :=
    htend_abs.cauchySeq
  have hnorm_slice {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
      ‖∫ s in r..t, Complex.exp (-(lam * s)) • S.realOperator s x‖ ≤
        4 * ‖∫ s in r..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x‖ := by
    refine NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun φ ↦ ?_
    obtain ⟨φ_k, hφ_pos, hφ_norm, hφ_eq⟩ := hE.exists_sum_four_dual_nonneg φ
    let abs_φ : StrongDual ℂ E := ∑ k : Fin 4, φ_k k
    have habs_φ_pos : IsPositiveFunctional abs_φ := by
      intro y hy
      simp only [abs_φ, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun k _ ↦ hφ_pos k y hy
    have habs_φ_norm : ‖abs_φ‖ ≤ 4 * ‖φ‖ := by
      calc ‖∑ k : Fin 4, φ_k k‖
          ≤ ∑ k : Fin 4, ‖φ_k k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin 4, ‖φ‖ := Finset.sum_le_sum fun k _ ↦ hφ_norm k
        _ = 4 * ‖φ‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat]
    have hpt_bound {s : ℝ} (hs : 0 ≤ s) :
        ‖φ (S.realOperator s x)‖ ≤ (abs_φ (S.realOperator s abs_x)).re := by
      have hexpand : φ (S.realOperator s x) =
          ∑ k : Fin 4, ∑ j : Fin 4,
            Complex.I ^ ((k : ℕ) + (j : ℕ)) * φ_k k (S.realOperator s (x_j j)) := by
        have hx_app : S.realOperator s x =
            ∑ j : Fin 4, Complex.I ^ (j : ℕ) • S.realOperator s (x_j j) := by
          conv_lhs => rw [hx_eq]
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ hS.realOperator_map_smul s _ _
        rw [hx_app]
        conv_lhs => rw [hφ_eq]
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum,
          map_smul, smul_eq_mul, Finset.mul_sum, pow_add]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hexpand_abs : (abs_φ (S.realOperator s abs_x)).re =
          ∑ k : Fin 4, ∑ j : Fin 4, (φ_k k (S.realOperator s (x_j j))).re := by
        have habs_app : S.realOperator s abs_x = ∑ j : Fin 4, S.realOperator s (x_j j) :=
          map_sum (S.realOperator s) _ _
        rw [habs_app]
        simp only [abs_φ, FunLike.coe_sum, Finset.sum_apply, map_sum, Complex.re_sum]
        rw [Finset.sum_comm]
      rw [hexpand, hexpand_abs]
      calc ‖∑ k : Fin 4, ∑ j : Fin 4,
              Complex.I ^ ((k : ℕ) + (j : ℕ)) * φ_k k (S.realOperator s (x_j j))‖
          ≤ ∑ k : Fin 4, ‖∑ j : Fin 4,
              Complex.I ^ ((k : ℕ) + (j : ℕ)) * φ_k k (S.realOperator s (x_j j))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : Fin 4, ∑ j : Fin 4,
              ‖Complex.I ^ ((k : ℕ) + (j : ℕ)) * φ_k k (S.realOperator s (x_j j))‖ :=
            Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _
        _ = ∑ k : Fin 4, ∑ j : Fin 4, (φ_k k (S.realOperator s (x_j j))).re := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
              (hφ_pos k).norm_apply_eq_re (hpos.realOperator_nonneg s (hx_pos j))]
    have hint_lam : Continuous fun s : ℝ ↦ Complex.exp (-(lam * s)) • S.realOperator s x :=
      (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-(lam * s))).smul
        (S.continuous_realOperator_apply x)
    have hint_μ : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x :=
      (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s))).smul
        (S.continuous_realOperator_apply abs_x)
    have hint_rhs_re : Continuous fun s : ℝ ↦
        Real.exp (-(μ * s)) * (abs_φ (S.realOperator s abs_x)).re :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(μ * s))).mul
        (Complex.continuous_re.comp (abs_φ.continuous.comp (S.continuous_realOperator_apply abs_x)))
    change ‖φ (∫ s in r..t, Complex.exp (-(lam * s)) • S.realOperator s x)‖ ≤ _
    rw [← φ.intervalIntegral_comp_comm (hint_lam.intervalIntegrable (μ := volume) r t),
      intervalIntegral.integral_of_le hrt]
    calc ‖∫ s in Set.Ioc r t, φ (Complex.exp (-(lam * s)) • S.realOperator s x)‖
        ≤ ∫ s in Set.Ioc r t, Real.exp (-(μ * s)) * (abs_φ (S.realOperator s abs_x)).re := by
          refine norm_integral_le_of_norm_le
            ((hint_rhs_re.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) ?_
          refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
          rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_exp]
          have hre_exp : (-(lam * (s : ℂ))).re = -(μ * s) := by
            simp [μ]
          rw [hre_exp]
          exact mul_le_mul_of_nonneg_left (hpt_bound (hr.trans hs.1.le)) (Real.exp_nonneg _)
      _ = (abs_φ (∫ s in r..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x)).re := by
          have hint_abs_μ : Continuous fun s : ℝ ↦
              abs_φ (Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x) :=
            abs_φ.continuous.comp hint_μ
          rw [← intervalIntegral.integral_of_le hrt,
            ← abs_φ.intervalIntegral_comp_comm (hint_μ.intervalIntegrable (μ := volume) r t),
            ← Complex.reCLM_apply,
            ← Complex.reCLM.intervalIntegral_comp_comm
              (hint_abs_μ.intervalIntegrable (μ := volume) r t)]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          change _ = (abs_φ (Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x)).re
          rw [map_smul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
            ← Complex.ofReal_exp, Complex.re_ofReal_mul]
      _ ≤ ‖abs_φ (∫ s in r..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x)‖ :=
          Complex.re_le_norm _
      _ ≤ ‖abs_φ‖ * ‖∫ s in r..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x‖ :=
          abs_φ.le_opNorm _
      _ ≤ (4 * ‖φ‖) * ‖∫ s in r..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x‖ :=
          mul_le_mul_of_nonneg_right habs_φ_norm (norm_nonneg _)
      _ = 4 * ‖∫ s in r..t, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x‖ * ‖φ‖ := by
          ring
  have hcauchy_lam : CauchySeq
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * s)) • S.realOperator s x) := by
    rw [Metric.cauchySeq_iff] at hcauchy_abs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_abs (ε / 4) (by positivity)
    set N₀ : ℝ := max N 0
    refine ⟨N₀, fun a ha b hb ↦ ?_⟩
    have hint_lam : Continuous fun s : ℝ ↦ Complex.exp (-(lam * s)) • S.realOperator s x :=
      (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-(lam * s))).smul
        (S.continuous_realOperator_apply x)
    have hint_μ : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x :=
      (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((μ : ℂ) * s))).smul
        (S.continuous_realOperator_apply abs_x)
    have hbound_le {u v : ℝ} (hu : N₀ ≤ u) (huv : u ≤ v) :
        dist (∫ s in (0 : ℝ)..v, Complex.exp (-(lam * s)) • S.realOperator s x)
          (∫ s in (0 : ℝ)..u, Complex.exp (-(lam * s)) • S.realOperator s x) < ε := by
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := u) (c := v)
        (hint_lam.intervalIntegrable (μ := volume) 0 u)
        (hint_lam.intervalIntegrable (μ := volume) u v)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := u) (c := v)
        (hint_μ.intervalIntegrable (μ := volume) 0 u)
        (hint_μ.intervalIntegrable (μ := volume) u v)
      rw [dist_eq_norm, ← hadj1, add_sub_cancel_left]
      have h1 := hnorm_slice ((le_max_right N 0).trans hu) huv
      have h2 : ‖∫ s in u..v, Complex.exp (-((μ : ℂ) * s)) • S.realOperator s abs_x‖ < ε / 4 := by
        have hd := hN v (((le_max_left N 0).trans hu).trans huv) u ((le_max_left N 0).trans hu)
        rwa [dist_eq_norm, ← hadj2, add_sub_cancel_left] at hd
      linarith
    rcases le_total a b with hab | hba
    · rw [dist_comm]
      exact hbound_le ha hab
    · exact hbound_le hb hba
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_lam
  have hmem_res : lam ∈ LinearPMap.resolventSet (S.complexGenerator hS) :=
    mem_resolventSet_of_complexSpectralBound_lt hlam
  rwa [tendsto_integral_eq_resolvent_of_tendsto hS hmem_res hL]

/-- **Theorem 3.1 ($C^*$-algebra form, Eq. (3), `ams-sec3.tex:13-21`)**: let $\mathfrak{A}$ be a
(possibly non-unital) $C^*$-algebra and let $A$ be the generator of a positive complex-linear
$C_0$-semigroup $(T(t))_{t \ge 0}$ on $\mathfrak{A}$. Then for all $\lambda \in \mathbb{C}$ with
$\mathrm{Re}(\lambda) > \mathrm{s}(A)$ and $x \in \mathfrak{A}$, $\mathcal{R}(\lambda, A) x =
\lim_{t \to \infty} \int_0^t \mathrm{e}^{-\lambda s} T(s) x\,\mathrm{d}s$. -/
theorem theorem_3_1_cstar
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StronglyContinuousSemigroup A} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {lam : ℂ} (hlam : complexSpectralBound (S.complexGenerator hS) < (lam.re : EReal)) (x : A) :
    Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * s)) • S.realOperator s x)
      atTop (𝓝 (LinearPMap.resolvent (S.complexGenerator hS) lam x)) :=
  cstarIsJordanOrderedSpace.tendsto_integral_resolvent hS hpos hlam x

/-- **Theorem 3.1 ($W^*$-algebra predual form, Eq. (3), `ams-sec3.tex:13-21`)**: let
$E = \mathfrak{M}_*$ be the predual of a $W^*$-algebra $\mathfrak{M}$ (`WStarPredual M E`) and
let $A$ be the generator of a positive complex-linear $C_0$-semigroup $(T(t))_{t \ge 0}$ on $E$.
Then for all $\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > \mathrm{s}(A)$ and $x \in E$,
$\mathcal{R}(\lambda, A) x =
\lim_{t \to \infty} \int_0^t \mathrm{e}^{-\lambda s} T(s) x\,\mathrm{d}s$. -/
theorem theorem_3_1_wstar_predual
    {M P : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P] [PartialOrder P]
    (hW : WStarPredual M P)
    {S : StronglyContinuousSemigroup P} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {lam : ℂ} (hlam : complexSpectralBound (S.complexGenerator hS) < (lam.re : EReal)) (x : P) :
    Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Complex.exp (-(lam * s)) • S.realOperator s x)
      atTop (𝓝 (LinearPMap.resolvent (S.complexGenerator hS) lam x)) :=
  hW.toIsJordanOrderedSpace.tendsto_integral_resolvent hS hpos hlam x

end Theorem31

/-! ### Corollary 3.2: Resolvent Inequality for Positive $C_0$-Semigroups
(`ams-sec3.tex:128-137`) -/

section Corollary32

/-- **Corollary 3.2 (Unified `IsJordanOrderedSpace` form, Eq. (8), `ams-sec3.tex:128-137`)**: for
any positive complex-linear $C_0$-semigroup $S$ with generator $A$ on a complete space $E$
satisfying `IsJordanOrderedSpace E`, $0 \le \phi \in E^*$, $0 \le x \in E$, and
$\mathrm{Re}(\lambda) > \mathrm{s}(A)$, $|\langle \mathcal{R}(\lambda, A) x, \phi \rangle| \le
\langle \mathcal{R}(\mathrm{Re}(\lambda), A) x, \phi \rangle$. -/
theorem IsJordanOrderedSpace.resolvent_inequality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [PartialOrder E]
    (hE : IsJordanOrderedSpace E)
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {lam : ℂ} (hlam : complexSpectralBound (S.complexGenerator hS) < (lam.re : EReal))
    {φ : StrongDual ℂ E} (hφ : IsPositiveFunctional φ) {x : E} (hx : 0 ≤ x) :
    (‖φ (LinearPMap.resolvent (S.complexGenerator hS) lam x)‖ : ℂ) ≤
      φ (LinearPMap.resolvent (S.complexGenerator hS) (lam.re : ℂ) x) := by
  have hpos_re : 0 ≤ φ (LinearPMap.resolvent (S.complexGenerator hS) (lam.re : ℂ) x) :=
    hφ _ ((hE.isPositiveOperator_resolvent_ofReal hS hpos hlam) x hx)
  rw [Complex.le_def]
  refine ⟨?_, by simpa using (Complex.nonneg_iff.mp hpos_re).2⟩
  simp only [Complex.ofReal_re]
  have ht_lam := ((φ.continuous.tendsto _).comp
    (hE.tendsto_integral_resolvent hS hpos hlam x)).norm
  have ht_re := (Complex.continuous_re.tendsto _).comp
    ((φ.continuous.tendsto _).comp
      (hE.tendsto_integral_resolvent hS hpos (lam := (lam.re : ℂ)) (by simpa using hlam) x))
  refine le_of_tendsto_of_tendsto ht_lam ht_re ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hint_lam : Continuous fun s : ℝ ↦ Complex.exp (-(lam * s)) • S.realOperator s x :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-(lam * s))).smul
      (S.continuous_realOperator_apply x)
  have hint_re : Continuous fun s : ℝ ↦ Complex.exp (-((lam.re : ℂ) * s)) • S.realOperator s x :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((lam.re : ℂ) * s))).smul
      (S.continuous_realOperator_apply x)
  have hint_rhs : Continuous fun s : ℝ ↦
      Real.exp (-(lam.re * s)) * (φ (S.realOperator s x)).re :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(lam.re * s))).mul
      (Complex.continuous_re.comp (φ.continuous.comp (S.continuous_realOperator_apply x)))
  have hint_φ_re : Continuous fun s : ℝ ↦
      φ (Complex.exp (-((lam.re : ℂ) * s)) • S.realOperator s x) :=
    φ.continuous.comp hint_re
  change ‖φ (∫ s in (0 : ℝ)..t, Complex.exp (-(lam * s)) • S.realOperator s x)‖ ≤
    (φ (∫ s in (0 : ℝ)..t, Complex.exp (-((lam.re : ℂ) * s)) • S.realOperator s x)).re
  rw [← φ.intervalIntegral_comp_comm (hint_lam.intervalIntegrable (μ := volume) 0 t),
    ← φ.intervalIntegral_comp_comm (hint_re.intervalIntegrable (μ := volume) 0 t),
    ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm
      (hint_φ_re.intervalIntegrable (μ := volume) 0 t),
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  have hrhs_eq : ∫ s in Set.Ioc 0 t,
      Complex.reCLM (φ (Complex.exp (-((lam.re : ℂ) * s)) • S.realOperator s x)) =
      ∫ s in Set.Ioc 0 t, Real.exp (-(lam.re * s)) * (φ (S.realOperator s x)).re := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    change (φ (Complex.exp (-((lam.re : ℂ) * s)) • S.realOperator s x)).re = _
    rw [map_smul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  rw [hrhs_eq]
  refine norm_integral_le_of_norm_le
    ((hint_rhs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_
  rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_exp]
  have hexp_re : (-(lam * (s : ℂ))).re = -(lam.re * s) := by simp
  rw [hexp_re, hφ.norm_apply_eq_re (hpos.realOperator_nonneg s hx)]

/-- **Corollary 3.2 ($C^*$-algebra form, Eq. (8), `ams-sec3.tex:128-137`)**: for any positive
complex-linear $C_0$-semigroup $S$ with generator $A$ on a (possibly non-unital) $C^*$-algebra
$\mathfrak{A}$, $0 \le \phi \in \mathfrak{A}^*$, $0 \le x \in \mathfrak{A}$, and
$\mathrm{Re}(\lambda) > \mathrm{s}(A)$, $|\phi(\mathcal{R}(\lambda, A) x)| \le
\phi(\mathcal{R}(\mathrm{Re}(\lambda), A) x)$. -/
theorem corollary_3_2_cstar
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StronglyContinuousSemigroup A} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {lam : ℂ} (hlam : complexSpectralBound (S.complexGenerator hS) < (lam.re : EReal))
    {φ : StrongDual ℂ A} (hφ : IsPositiveFunctional φ) {x : A} (hx : 0 ≤ x) :
    (‖φ (LinearPMap.resolvent (S.complexGenerator hS) lam x)‖ : ℂ) ≤
      φ (LinearPMap.resolvent (S.complexGenerator hS) (lam.re : ℂ) x) :=
  cstarIsJordanOrderedSpace.resolvent_inequality hS hpos hlam hφ hx

/-- **Corollary 3.2 ($W^*$-algebra predual form, Eq. (8), `ams-sec3.tex:128-137`)**: for any
positive complex-linear $C_0$-semigroup $S$ with generator $A$ on the predual $E = \mathfrak{M}_*$
of a $W^*$-algebra $\mathfrak{M}$, $0 \le \phi \in E^*$, $0 \le x \in E$, and
$\mathrm{Re}(\lambda) > \mathrm{s}(A)$, $|\phi(\mathcal{R}(\lambda, A) x)| \le
\phi(\mathcal{R}(\mathrm{Re}(\lambda), A) x)$. -/
theorem corollary_3_2_wstar_predual
    {M P : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P] [PartialOrder P]
    (hW : WStarPredual M P)
    {S : StronglyContinuousSemigroup P} (hS : S.IsComplexLinear) (hpos : IsPositiveSemigroup S)
    {lam : ℂ} (hlam : complexSpectralBound (S.complexGenerator hS) < (lam.re : EReal))
    {φ : StrongDual ℂ P} (hφ : IsPositiveFunctional φ) {x : P} (hx : 0 ≤ x) :
    (‖φ (LinearPMap.resolvent (S.complexGenerator hS) lam x)‖ : ℂ) ≤
      φ (LinearPMap.resolvent (S.complexGenerator hS) (lam.re : ℂ) x) :=
  hW.toIsJordanOrderedSpace.resolvent_inequality hS hpos hlam hφ hx

end Corollary32

end Papers.arxiv_2601_05025
