module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2605_04660.NodalSolver
public import Papers.arxiv_2605_04660.SpecificVolumeAccuracy

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2605_04660.MeshAsymptotics

/-!
# Nodal Velocity Correction Asymptotics (Lemma 2, Appendix B)

Formalization of the smooth-field 4-neighbor star cancellation (`eq. 2612`), the desingularized
even-in-$h$ linear solver family, Lemma 2 (Appendix B, `main.tex` lines 2593–2715; the
$\mathcal{O}(h^2)$, $\mathcal{O}(h^3)$, and $\mathcal{O}(h^4)$ asymptotic estimates for
$\delta\tilde{\mathbf{v}}$),
a non-orthogonal curved witness via `warpDiffeo`, and the multiplicative `w(1 + O(h^2))`
discrepancy counterexample from Appendix B of Zhang, Wang, Shen, and Yang, *"A third-order
multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D nodal solver"*
(`main.tex`, lines 2465–2527 and 2586–2715).

## Main declarations

- **4-neighbor star solver & smooth cancellation**: `starDirStep`, `starNeighborNodes`,
  `meshStarNodalVel`, `meshDeltaVel`, `meshStarNodalVel_zero`, `meshDeltaVel_zero`,
  `not_isBigO_meshDeltaVel_nhds_zero`, `meshStarNodalVel_alpha_zero`,
  `meshStarNodalVel_indep_pressure`, `meshDeltaVel_indep_pressure`,
  `meshStarNodalVel_eq_ansVel_smooth`.
- **Desingularized smooth family**: `dirTangentAvg`, `dirNormalUnit`, `dirW`, `desingMat`,
  `desingRhs`, `desingDeltaVel`, `desingDeltaVel_neg`, `det_desingMat_zero_pos`,
  `inner_desingDeltaVel_zero`, `contDiffAt_desingDeltaVel`,
  `eventually_meshDeltaVel_eq_smul_desingDeltaVel`.
- **Lemma 2 (Appendix B)**: `meshDeltaVel_isBigO`, `meshDeltaVel_diffX_isBigO`,
  `meshDeltaVel_diffY_isBigO`, `meshDeltaVel_sumX_isBigO`, `meshDeltaVel_sumY_isBigO`,
  `lem_deltaV_properties`.
- **Witness & discrepancy counterexample**: `warpDiffeo_deltaVel_witness`,
  `multiplicative_w_erratum_counterexample`.

## Formalization Notes

- `main.tex` lines 2588 and 2601 assume only a smooth homeomorphism $\varphi$ without invertible
  differential $D\varphi(p)$ or positive acoustic impedance $\alpha(\varphi(p)) > 0$; both are
  required for a nondegenerate nodal matrix (if $\alpha \equiv 0$, `meshStarNodalVel` vanishes
  identically (`meshStarNodalVel_alpha_zero`), and at $h = 0$ all edge lengths vanish, so
  `meshStarNodalVel ... 0 = 0` and `meshDeltaVel ... 0 = -v(φ(p))`, making `=O[𝓝 0] (· ^ 2)` fail
  whenever `v(φ(p)) ≠ 0`, so the asymptotics hold on `𝓝[≠] (0 : ℝ)`).
- `main.tex` lines 2683, 2687, and 2691 write multiplicative `(1 + O(h^2))` factors around
  $w_{k+1/2,l}$, which fail when $w_{k+1/2,l} = 0$ while neighboring corrections are nonzero
  (`multiplicative_w_erratum_counterexample`); the additive form `+ O(h^4)` holds unconditionally.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_04660
namespace LagrangianMCV
open Asymptotics Filter IsoparametricMCV Topology
open scoped ContDiff Interval Matrix

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev e0 : E2 := EuclideanSpace.single 0 1
private abbrev e1 : E2 := EuclideanSpace.single 1 1
private lemma inner_e2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
private def rotNeg90CLM : E2 →L[ℝ] E2 :=
  { toFun := rotNeg90, map_add' := rotNeg90_add, map_smul' := fun _ _ ↦ by simp
    cont := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact (coordCLM 1).continuous; exact (coordCLM 0).continuous.neg])).congr
        fun v ↦ (rotNeg90_def v).symm }
private lemma contDiffAt_toLp2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {f₀ f₁ : X → ℝ} {x : X} (hf₀ : ContDiffAt ℝ n f₀ x)
    (hf₁ : ContDiffAt ℝ n f₁ x) : ContDiffAt ℝ n (fun y ↦ WithLp.toLp 2 ![f₀ y, f₁ y]) x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.2 fun i ↦ by fin_cases i <;> [exact hf₀; exact hf₁])
private lemma scaled_rotNeg90_unit {h : ℝ} (hh0 : h ≠ 0) {T : E2} :
    ‖h • T‖⁻¹ • rotNeg90 (h • T) = (if 0 < h then (1 : ℝ) else -1) • (‖T‖⁻¹ • rotNeg90 T) := by
  rw [rotNeg90_smul, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]; congr 1
  by_cases hT : ‖T‖ = 0; · simp [hT]
  split_ifs with hp
  · rw [abs_of_pos hp]; field_simp [hh0, hT]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hh0)]; field_simp [hh0, hT]
private lemma isBigO_inner {l : Filter ℝ} {u v : ℝ → E2} {f g : ℝ → ℝ}
    (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun h ↦ inner ℝ (u h) (v h)) =O[l] (fun h ↦ f h * g h) := by
  obtain ⟨Cu, hCu⟩ := hu.bound; obtain ⟨Cv, hCv⟩ := hv.bound
  refine isBigO_iff.2 ⟨max Cu 0 * max Cv 0, ?_⟩
  filter_upwards [hCu, hCv] with h h1 h2
  have ha := h1.trans (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (norm_nonneg _))
  have hb := h2.trans (mul_le_mul_of_nonneg_right (le_max_left Cv 0) (norm_nonneg _))
  simp only [Real.norm_eq_abs] at ha hb ⊢; rw [abs_mul]
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul ha hb (norm_nonneg _)
    (by positivity))).trans_eq (by ring)
private lemma cross_cont_at {φ : E2 → E2} {p : E2} (hφ : ContDiffAt ℝ 3 φ p) :
    ContinuousAt (fun z : E2 ↦ (fderiv ℝ φ z e0) 0 * (fderiv ℝ φ z e1) 1 -
      (fderiv ℝ φ z e0) 1 * (fderiv ℝ φ z e1) 0) p := by
  have hk : ∀ i j, ContinuousAt (fun z : E2 ↦ fderiv ℝ φ z (EuclideanSpace.single i 1) j) p :=
    fun i j ↦ (coordCLM j).continuous.continuousAt.comp
      ((hφ.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const)
  exact ((hk 0 0).mul (hk 1 1)).sub ((hk 0 1).mul (hk 1 0))

/-! ### Section 1: Calculus Tools for Midpoint Curvature and Symmetric Taylor Remainder -/
section CalculusTools

private lemma seg_ftc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : E → F} {x₀ u : E} {h : ℝ}
    (hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ g (x₀ + (t * h) • u))
    (hc : ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (x₀ + (t * h) • u) u) (Set.uIcc 0 1)) :
    g (x₀ + h • u) - g x₀ = h • ∫ t in (0 : ℝ)..1, fderiv ℝ g (x₀ + (t * h) • u) u := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x₀ + (s * h) • u) (h • u) t := by
      simpa [one_mul] using (((hasDerivAt_id t).mul_const h).smul_const u).const_add x₀
    have h1 := (hd t ht).hasFDerivAt.comp_hasDerivAt t hγ; rwa [map_smul] at h1)
    (hc.const_smul h).intervalIntegrable
  simp only [Pi.smul_apply] at hftc
  rw [intervalIntegral.integral_smul] at hftc; simpa using hftc.symm

private lemma symm_second_diff_isBigO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E2 × ℝ → F} {p : E2} {c u : ℝ → E2 × ℝ}
    (hc : Tendsto c (𝓝 (0 : ℝ)) (𝓝 (p, 0))) (hg : ContDiffAt ℝ 2 g (p, 0))
    (hu : ∃ C ≥ 0, ∀ h : ℝ, ‖u h‖ ≤ C * |h|) :
    (fun h : ℝ ↦ g (c h + u h) + g (c h - u h) - 2 • g (c h)) =O[𝓝 (0 : ℝ)] (· ^ 2) := by
  obtain ⟨r₀, hr₀, hb⟩ := contDiffAt_nbhd_ball hg
  let r := r₀ / 2; have hr : 0 < r := half_pos hr₀
  have hcd := hb.mono (Metric.ball_subset_ball (half_lt_self hr₀).le)
  have hDg := hcd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (p, (0 : ℝ)) r).exists_bound_of_continuousOn
    (((hb.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      Metric.isOpen_ball le_rfl).norm.mono (Metric.closedBall_subset_ball (half_lt_self hr₀)))
  let M := max M₀ 0
  have hbd : ∀ y ∈ Metric.ball (p, (0 : ℝ)) r, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M := fun y hy ↦
    (le_abs_self _).trans <| by simpa only [Real.norm_eq_abs] using
      (hM₀ y (Metric.ball_subset_closedBall hy)).trans (le_max_left M₀ 0)
  obtain ⟨C, hC, huC⟩ := hu; refine isBigO_iff.2 ⟨2 * M * C ^ 2, ?_⟩
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (p, 0) (half_pos hr)),
    Metric.ball_mem_nhds (0 : ℝ) (div_pos hr (by positivity : 0 < 2 * (C + 1)))] with h hcm hhm
  have hsu : ∀ {t : ℝ}, |t| ≤ 1 → c h + t • u h ∈ Metric.ball (p, (0 : ℝ)) r := fun {t} ht ↦ by
    have hha : |h| < r / (2 * (C + 1)) := by simpa [Metric.mem_ball, Real.dist_eq] using hhm
    have hcd0 : ‖c h - (p, (0 : ℝ))‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hcm
    have h1 : |t| * ‖u h‖ ≤ C * |h| :=
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (by simpa using huC h)
    have h2 : C * |h| < r / 2 := (mul_le_mul_of_nonneg_left hha.le hC).trans_lt
      (by rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith)
    have hna := norm_add_le (c h - (p, 0)) (t • u h); simp only [norm_smul, Real.norm_eq_abs] at hna
    rw [Metric.mem_ball, dist_eq_norm,
      show c h + t • u h - (p, 0) = (c h - (p, 0)) + t • u h by abel]; linarith
  have hpm : ∀ s ∈ Set.Icc (0 : ℝ) 1, c h + s • u h ∈ Metric.ball (p, (0 : ℝ)) r ∧
      c h - s • u h ∈ Metric.ball (p, (0 : ℝ)) r := fun s hs ↦
    ⟨hsu (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩), by
      rw [sub_eq_add_neg, ← neg_smul]
      exact hsu (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)⟩
  let ψ : ℝ → F := fun s ↦ g (c h + s • u h) + g (c h - s • u h) - 2 • g (c h)
  have hdg : ∀ y ∈ Metric.ball (p, (0 : ℝ)) r, HasFDerivAt g (fderiv ℝ g y) y := fun y hy ↦
    ((hcd.differentiableOn (by norm_num) _ hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)).hasFDerivAt
  have hψ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ
      (fderiv ℝ g (c h + s • u h) (u h) - fderiv ℝ g (c h - s • u h) (u h)) s := fun s hs ↦ by
    simpa [ψ, sub_eq_add_neg] using ((hdg _ (hpm s hs).1).comp_hasDerivAt s (by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const (u h)).const_add (c h)) |>.add
      (((hdg _ (hpm s hs).2).comp_hasDerivAt s (by
        simpa [sub_eq_add_neg, one_smul] using
          (((hasDerivAt_id s).smul_const (u h)).neg).const_add (c h))).congr_deriv
        (map_neg _ _))).sub_const (2 • g (c h))
  have hψ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv ψ s‖ ≤ 2 * M * ‖u h‖ ^ 2 := fun s hs ↦ by
    rw [(hψ' s hs).deriv]
    have hmvt := (convex_ball (p, (0 : ℝ)) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hDg.differentiableOn one_ne_zero _ hy).differentiableAt
        (Metric.isOpen_ball.mem_nhds hy)) hbd (hpm s hs).2 (hpm s hs).1
    have hdx : ‖(c h + s • u h) - (c h - s • u h)‖ ≤ 2 * ‖u h‖ := by
      rw [show (c h + s • u h) - (c h - s • u h) = (2 * s) • u h by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (norm_nonneg _)
    calc ‖fderiv ℝ g (c h + s • u h) (u h) - fderiv ℝ g (c h - s • u h) (u h)‖
        ≤ ‖fderiv ℝ g (c h + s • u h) - fderiv ℝ g (c h - s • u h)‖ * ‖u h‖ :=
          (fderiv ℝ g (c h + s • u h) - fderiv ℝ g (c h - s • u h)).le_opNorm (u h)
      _ ≤ (M * (2 * ‖u h‖)) * ‖u h‖ := by gcongr; exact hmvt.trans (by gcongr)
      _ = 2 * M * ‖u h‖ ^ 2 := by ring
  have hsym := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hψ' s hs).differentiableAt) hψ_bd (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simp only [ψ, one_smul, zero_smul, add_zero, norm_one, mul_one, sub_zero, ← two_nsmul,
    sub_self] at hsym
  calc ‖g (c h + u h) + g (c h - u h) - 2 • g (c h)‖ ≤ 2 * M * ‖u h‖ ^ 2 := hsym
    _ ≤ 2 * M * (C * |h|) ^ 2 := by gcongr; exact huC h
    _ = 2 * M * C ^ 2 * ‖h ^ 2‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), mul_pow, sq_abs]; ring

private lemma even_second_slot_isBigO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E2 × ℝ → F} {p : E2} {z : ℝ → E2} (hz : Tendsto z (𝓝 (0 : ℝ)) (𝓝 p))
    (hg : ContDiffAt ℝ 2 g (p, 0)) (heven : ∃ r₀ > 0, ∀ z' ∈ Metric.ball p r₀,
      ∀ h ∈ Metric.ball (0 : ℝ) r₀, g (z', -h) = g (z', h)) :
    (fun h : ℝ ↦ g (z h, h) - g (z h, 0)) =O[𝓝 (0 : ℝ)] (· ^ 2) := by
  obtain ⟨r₀, hr₀, hev⟩ := heven
  refine ((symm_second_diff_isBigO (c := fun h ↦ (z h, (0 : ℝ))) (u := fun h ↦ ((0 : E2), h))
    (hz.prodMk_nhds tendsto_const_nhds) hg ⟨1, zero_le_one, fun h ↦ by
      simp [Prod.norm_def, Real.norm_eq_abs]⟩).const_smul_left (1 / 2 : ℝ)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [hz.eventually (Metric.ball_mem_nhds p hr₀),
    Metric.ball_mem_nhds (0 : ℝ) hr₀] with h hzm hhm
  dsimp only [Pi.smul_apply]
  rw [show (z h, (0 : ℝ)) + ((0 : E2), h) = (z h, h) by ext <;> simp,
    show (z h, (0 : ℝ)) - ((0 : E2), h) = (z h, -h) by ext <;> simp, hev (z h) hzm h hhm,
    ← Nat.cast_smul_eq_nsmul ℝ 2]; module

private lemma midpoint_second_diff_eq_double_integral {v : E2 → E2} {y₀ : E2} {r : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball y₀ r)) {a T : E2} {h : ℝ}
    (hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, a + (u * h) • T ∈ Metric.ball y₀ r) :
    let b := a + h • T; let m := (1 / 2 : ℝ) • (a + b)
    v m - (1 / 2 : ℝ) • v a - (1 / 2 : ℝ) • v b = -(h ^ 2 / 8 : ℝ) •
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        fderiv ℝ (fderiv ℝ v) (a + (((t + s) / 2) * h) • T) T T := by
  intro b m; have hDv := hv.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)
  have hD2v := hDv.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hmem : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 → ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (a + (c * h) • T) + (t * (h / 2)) • T ∈ Metric.ball y₀ r := fun c _ _ t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa [show a + (c * h) • T + (t * (h / 2)) • T = a + ((t / 2 + c) * h) • T by module] using
      hseg (t / 2 + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhalf : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 → v (a + ((c + 1 / 2) * h) • T) - v (a + (c * h) • T) =
      (h / 2) • ∫ t in (0 : ℝ)..1, fderiv ℝ v (a + ((t / 2 + c) * h) • T) T := fun c hc0 hc1 ↦ by
    have h1 := seg_ftc (fun t ht ↦ (hv.differentiableOn (by norm_num) _
      (hmem c hc0 hc1 t ht)).differentiableAt (Metric.isOpen_ball.mem_nhds (hmem c hc0 hc1 t ht)))
      ((hDv.continuousOn.clm_apply continuousOn_const).comp (by fun_prop) (hmem c hc0 hc1))
    rw [show a + (c * h) • T + (h / 2) • T = a + ((c + 1 / 2) * h) • T by module] at h1
    rw [h1]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by congr 2; module
  have h1 : v m - v a = (h / 2) • ∫ t in (0 : ℝ)..1, fderiv ℝ v (a + ((t / 2) * h) • T) T := by
    have ht := hhalf 0 le_rfl (by norm_num)
    rw [show a + ((0 + 1 / 2 : ℝ) * h) • T = m from by dsimp [m, b]; module, zero_mul,
      zero_smul] at ht; simpa only [add_zero] using ht
  have h2 : v b - v m =
      (h / 2) • ∫ t in (0 : ℝ)..1, fderiv ℝ v (a + ((t / 2 + 1 / 2) * h) • T) T := by
    have ht := hhalf (1 / 2) (by norm_num) le_rfl
    rwa [show a + ((1 / 2 + 1 / 2 : ℝ) * h) • T = b from by dsimp [b]; module,
      show a + ((1 / 2 : ℝ) * h) • T = m from by dsimp [m, b]; module] at ht
  have hfd : ∀ y ∈ Metric.ball y₀ r,
      fderiv ℝ (fun z ↦ fderiv ℝ v z T) y T = fderiv ℝ (fderiv ℝ v) y T T := fun y hy ↦ by
    simp [(((hDv.differentiableOn one_ne_zero _ hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)).hasFDerivAt.clm_apply (hasFDerivAt_const T y)).fderiv]
  have hdiff : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      fderiv ℝ v (a + ((t / 2 + 1 / 2) * h) • T) T - fderiv ℝ v (a + ((t / 2) * h) • T) T =
      (h / 2) • ∫ s in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v) (a + (((t + s) / 2) * h) • T) T T :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmt := hmem (t / 2) (by linarith [ht.1]) (by linarith [ht.2])
      have h3 := seg_ftc (fun s hs ↦ ((hDv.differentiableOn one_ne_zero _
        (hmt s hs)).differentiableAt (Metric.isOpen_ball.mem_nhds (hmt s hs))).clm_apply
        (differentiableAt_const T)) ((((hD2v.clm_apply continuousOn_const).clm_apply
          continuousOn_const).comp (by fun_prop) hmt).congr fun s hs ↦ hfd _ (hmt s hs))
      rw [show a + ((t / 2) * h) • T + (h / 2) • T =
        a + ((t / 2 + 1 / 2) * h) • T by module] at h3
      rw [h3]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [hfd _ (hmt s hs)]; congr 3; module
  have hi : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 → IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ v (a + ((t / 2 + c) * h) • T) T) MeasureTheory.volume 0 1 :=
    fun c hc0 hc1 ↦ ((hDv.continuousOn.clm_apply continuousOn_const).comp (by fun_prop) fun t ht ↦
      by simpa [show a + (c * h) • T + (t * (h / 2)) • T =
        a + ((t / 2 + c) * h) • T by module] using hmem c hc0 hc1 t ht).intervalIntegrable
  rw [show v m - (1 / 2 : ℝ) • v a - (1 / 2 : ℝ) • v b = (1 / 2 : ℝ) • ((v m - v a) - (v b - v m))
      by module, h1, h2, ← smul_sub, ← intervalIntegral.integral_sub
      (by simpa using hi 0 le_rfl (by norm_num)) (hi (1 / 2) (by norm_num) le_rfl),
    show ∫ t in (0 : ℝ)..1, (fderiv ℝ v (a + ((t / 2) * h) • T) T -
        fderiv ℝ v (a + ((t / 2 + 1 / 2) * h) • T) T) = -(h / 2) • ∫ t in (0 : ℝ)..1,
        ∫ s in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v) (a + (((t + s) / 2) * h) • T) T T by
      rw [← intervalIntegral.integral_smul]; exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [← neg_sub, hdiff t ht, neg_smul], smul_smul, smul_smul]; congr 1; ring

end CalculusTools

/-! ### Section 2: 4-Neighbor Star Nodal Solver and Smooth Cancellation (`eq. 2612`) -/
section SmoothStarCancellation
/-- Unit coordinate step vectors `[e₀, e₁, -e₀, -e₁]` indexing the 4 half-edges around a node. -/
def starDirStep : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    -EuclideanSpace.single 0 1, -EuclideanSpace.single 1 1]
@[simp, grind =] theorem starDirStep_zero : starDirStep 0 = EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem starDirStep_one : starDirStep 1 = EuclideanSpace.single 1 1 := by rfl
@[simp, grind =] theorem starDirStep_two : starDirStep 2 = -EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem starDirStep_three : starDirStep 3 = -EuclideanSpace.single 1 1 := by rfl
@[simp, grind =] theorem norm_starDirStep (d : Fin 4) : ‖starDirStep d‖ = 1 := by
  fin_cases d <;> simp [starDirStep]
@[simp, grind =] theorem starDirStep_add_two (d : Fin 4) :
    starDirStep (d + 2) = -starDirStep d := by fin_cases d <;> simp [starDirStep]
private lemma star_fderiv_ne {φ : E2 → E2} {p : E2}
    (hdet : (fderiv ℝ φ p e0) 0 * (fderiv ℝ φ p e1) 1 -
      (fderiv ℝ φ p e0) 1 * (fderiv ℝ φ p e1) 0 ≠ 0) :
    ∀ d : Fin 4, fderiv ℝ φ p (starDirStep d) ≠ 0 := fun d ↦ by
  have hne := fderiv_basis_ne_zero_of_det_ne_zero hdet
  fin_cases d <;> simp [starDirStep, hne.1, hne.2]
variable (φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
variable (P α : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ)
/-- The 4 neighboring mesh vertices `[(k+1,l), (k,l+1), (k-1,l), (k,l-1)]` around `(k, l)`. -/
def starNeighborNodes : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![meshNode φ p (k + 1) l h, meshNode φ p k (l + 1) h,
    meshNode φ p (k - 1) l h, meshNode φ p k (l - 1) h]

/-- Augmented 2D nodal velocity `\tilde{\mathbf{v}}_{k,l}` on the 4-neighbor mesh star around
`meshNode φ p k l h` for continuous physical fields `v, P, α`. -/
def meshStarNodalVel : EuclideanSpace ℝ (Fin 2) :=
  let x₀ := meshNode φ p k l h; let x₁ := starNeighborNodes φ p k l h
  let xm : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun d ↦ (1 / 2 : ℝ) • (x₀ + x₁ d)
  let L : Fin 4 → ℝ := fun d ↦ (1 / 2 : ℝ) * ‖x₁ d - x₀‖
  let n : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun d ↦ ‖x₁ d - x₀‖⁻¹ • rotNeg90 (x₁ d - x₀)
  ansVel Finset.univ L n (fun _ ↦ P x₀) (fun d ↦ P (xm d)) (fun _ ↦ P x₀) (fun d ↦ P (xm d))
    (fun _ ↦ α x₀) (fun d ↦ α (xm d)) (fun _ ↦ α x₀) (fun d ↦ α (xm d)) (fun _ ↦ v x₀)
    (fun d ↦ v (xm d)) (fun d ↦ v (x₁ d)) (fun _ ↦ v x₀) (fun d ↦ v (xm d)) (fun d ↦ v (x₁ d))

/-- Nodal velocity correction `\delta\tilde{\mathbf{v}}_{k,l} = \tilde{\mathbf{v}}_{k,l} -
\mathbf{v}(\mathbf{x}_{k,l})` around mesh vertex `(k, l)`. -/
def meshDeltaVel : EuclideanSpace ℝ (Fin 2) :=
  meshStarNodalVel φ v P α p k l h - v (meshNode φ p k l h)
theorem meshDeltaVel_def :
    meshDeltaVel φ v P α p k l h = meshStarNodalVel φ v P α p k l h - v (meshNode φ p k l h) :=
  by rfl
/-- At `h = 0`, all neighbor edge lengths collapse to `0`, so `meshStarNodalVel` evaluates to
`0`. -/
@[simp, grind =] theorem meshStarNodalVel_zero : meshStarNodalVel φ v P α p k l 0 = 0 := by
  have hx : ∀ d : Fin 4, starNeighborNodes φ p k l 0 d = φ p := fun d ↦ by
    fin_cases d <;> simp [starNeighborNodes]
  simp [meshStarNodalVel, ansVel_def, nodalVel_def, nodalSystemRHS_def, hx]
/-- At `h = 0`, `meshDeltaVel` evaluates to `-v (φ p)`. -/
@[simp, grind =] theorem meshDeltaVel_zero : meshDeltaVel φ v P α p k l 0 = -v (φ p) := by
  simp [meshDeltaVel_def, meshStarNodalVel_zero]
/-- Whenever `v (φ p) ≠ 0`, `meshDeltaVel =O[𝓝 0] (· ^ 2)` fails on the unpunctured neighborhood
`𝓝 (0 : ℝ)`, justifying the punctured filter `𝓝[≠] (0 : ℝ)` in `lem_deltaV_properties`. -/
theorem not_isBigO_meshDeltaVel_nhds_zero (hv0 : v (φ p) ≠ 0) :
    ¬ meshDeltaVel φ v P α p k l =O[𝓝 (0 : ℝ)] (· ^ 2) := by
  intro hO; obtain ⟨c, hc⟩ := hO.bound
  have h0 : ‖meshDeltaVel φ v P α p k l 0‖ ≤ c * ‖(0 : ℝ) ^ 2‖ := hc.self_of_nhds
  simp only [meshDeltaVel_zero, norm_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, norm_zero, mul_zero] at h0
  exact hv0 (norm_le_zero_iff.mp h0)
/-- When acoustic impedance vanishes identically (`α = 0`), the star solver weights vanish and
`meshStarNodalVel` evaluates to `0` for all `h`. -/
@[simp, grind =] theorem meshStarNodalVel_alpha_zero :
    meshStarNodalVel φ v P (fun _ ↦ 0) p k l h = 0 := by
  simp [meshStarNodalVel, ansVel_def, nodalVel_def, nodalSystemRHS_def, ansEffImpedance_def]

/-- Pressure drops out identically in `meshStarNodalVel` for continuous fields. -/
theorem meshStarNodalVel_indep_pressure :
    meshStarNodalVel φ v P α p k l h = meshStarNodalVel φ v (fun _ ↦ 0) α p k l h := by
  simp only [meshStarNodalVel, ansVel_def, nodalVel_def, nodalSystemRHS_def,
    ansNormalVel_def, ansEffPressure_def, ansVelCorrection_def, inner_neg_right]
  congr 1; apply congrArg; apply congrArg; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; ring

/-- Pressure drops out identically in `meshDeltaVel` for continuous fields. -/
theorem meshDeltaVel_indep_pressure :
    meshDeltaVel φ v P α p k l h = meshDeltaVel φ v (fun _ ↦ 0) α p k l h := by
  rw [meshDeltaVel, meshDeltaVel, meshStarNodalVel_indep_pressure]

/-- Smooth-field 4-neighbor star cancellation (`main.tex` eq. 2612): under positive edge lengths,
positive acoustic impedances, and non-collinear normals, `P` cancels completely and
`δv = meshDeltaVel φ v P α p k l h` iff `δv` solves eq. (2612). -/
theorem meshStarNodalVel_eq_ansVel_smooth {φ v P α p k l h}
    (hL : ∀ d : Fin 4, starNeighborNodes φ p k l h d ≠ meshNode φ p k l h)
    (hα₀ : 0 < α (meshNode φ p k l h))
    (hαm : ∀ d : Fin 4,
      0 < α ((1 / 2 : ℝ) • (meshNode φ p k l h + starNeighborNodes φ p k l h d)))
    (hnc : meshEdgeNormalX φ p k l h 0 * meshEdgeNormalY φ p k l h 1 -
      meshEdgeNormalX φ p k l h 1 * meshEdgeNormalY φ p k l h 0 ≠ 0)
    (δv : EuclideanSpace ℝ (Fin 2)) :
    let x₀ := meshNode φ p k l h; let x₁ := starNeighborNodes φ p k l h
    let xm : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun d ↦ (1 / 2 : ℝ) • (x₀ + x₁ d)
    let n : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun d ↦ ‖x₁ d - x₀‖⁻¹ • rotNeg90 (x₁ d - x₀)
    δv = meshDeltaVel φ v P α p k l h ↔
      ∑ d : Fin 4, (‖x₁ d - x₀‖ * (((1 / 3 : ℝ) * α x₀ + (2 / 3 : ℝ) * α (xm d)) *
        inner ℝ δv (n d) - α (xm d) * ansVelCorrection (v x₀) (v (xm d)) (v (x₁ d)) (n d))) •
        n d = 0 := by
  intro x₀ x₁ xm n
  have hnc' : ∃ d₁ ∈ (Finset.univ : Finset (Fin 4)), ∃ d₂ ∈ (Finset.univ : Finset (Fin 4)),
      n d₁ 0 * n d₂ 1 - n d₁ 1 * n d₂ 0 ≠ 0 := ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, by
    simpa only [n, x₁, x₀, starNeighborNodes, Matrix.cons_val_zero, Matrix.cons_val_one,
      meshEdgeNormalX_def, meshEdgeNormalY_def, meshEdgeLenX_def, meshEdgeLenY_def,
      meshEdgeVecX_def, meshEdgeVecY_def] using hnc⟩
  have hiff := ansBalance_iff_ansVel (L := fun d : Fin 4 ↦ (1 / 2 : ℝ) * ‖x₁ d - x₀‖)
    (P_r_pos := fun _ ↦ P x₀) (P_m_pos := fun d ↦ P (xm d)) (P_k_neg := fun _ ↦ P x₀)
    (P_m_neg := fun d ↦ P (xm d)) (fun d _ ↦ mul_pos (by norm_num)
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hL d)))) (fun _ _ ↦ hα₀) (fun d _ ↦ hαm d)
    (fun _ _ ↦ hα₀) (fun d _ ↦ hαm d) hnc' (fun _ ↦ v x₀) (fun d ↦ v (xm d)) (fun d ↦ v (x₁ d))
    (fun _ ↦ v x₀) (fun d ↦ v (xm d)) (fun d ↦ v (x₁ d)) (v x₀ + δv)
  have hbal : ansBalance Finset.univ (fun d : Fin 4 ↦ (1 / 2 : ℝ) * ‖x₁ d - x₀‖) n
      (fun _ ↦ P x₀) (fun d ↦ P (xm d)) (fun _ ↦ P x₀) (fun d ↦ P (xm d)) (fun _ ↦ α x₀)
      (fun d ↦ α (xm d)) (fun _ ↦ α x₀) (fun d ↦ α (xm d)) (fun _ ↦ v x₀) (fun d ↦ v (xm d))
      (fun d ↦ v (x₁ d)) (fun _ ↦ v x₀) (fun d ↦ v (xm d)) (fun d ↦ v (x₁ d)) (v x₀ + δv) =
      -(∑ d : Fin 4, (‖x₁ d - x₀‖ * (((1 / 3 : ℝ) * α x₀ + (2 / 3 : ℝ) * α (xm d)) *
        inner ℝ δv (n d) - α (xm d) * ansVelCorrection (v x₀) (v (xm d)) (v (x₁ d)) (n d))) •
        n d) := by
    rw [ansBalance_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [ansHalfPressureLeft_def, ansVelCorrection_def, add_sub_cancel_left,
      inner_neg_right, ← neg_smul]; congr 1; ring
  exact (by rw [meshDeltaVel, eq_sub_iff_add_eq', add_comm] :
    (δv = meshDeltaVel φ v P α p k l h) ↔ (v x₀ + δv = meshStarNodalVel φ v P α p k l h)).trans
    (hiff.symm.trans (by rw [hbal, neg_eq_zero]))
end SmoothStarCancellation

/-! ### Section 3: Desingularized Smooth System and Regularity at `(p, 0)` -/
section DesingularizedFamily
private def offsetTangentAvg (φ : E2 → E2) (z s : E2) (c h : ℝ) : E2 :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ φ (z + ((t + c) * h) • s) s
variable (φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
variable (α : EuclideanSpace ℝ (Fin 2) → ℝ) (z s : EuclideanSpace ℝ (Fin 2)) (h : ℝ)
/-- Desingularized directional tangent average `∫₀¹ Dφ(z + (th) s) s dt`. -/
def dirTangentAvg : EuclideanSpace ℝ (Fin 2) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ φ (z + (t * h) • s) s
@[simp, grind =] theorem dirTangentAvg_zero : dirTangentAvg φ z s 0 = fderiv ℝ φ z s := by
  simp [dirTangentAvg]
private lemma dirTangentAvg_neg : dirTangentAvg φ z (-s) (-h) = -dirTangentAvg φ z s h := by
  rw [dirTangentAvg, dirTangentAvg, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [mul_neg, smul_neg, neg_smul, neg_neg, map_neg]
/-- Desingularized unit normal `‖T‖⁻¹ • rotNeg90 T` for `T = dirTangentAvg φ z s h`. -/
def dirNormalUnit : EuclideanSpace ℝ (Fin 2) :=
  ‖dirTangentAvg φ z s h‖⁻¹ • rotNeg90 (dirTangentAvg φ z s h)
private lemma dirNormalUnit_neg : dirNormalUnit φ z (-s) (-h) = -dirNormalUnit φ z s h := by
  rw [dirNormalUnit, dirNormalUnit, dirTangentAvg_neg, norm_neg, rotNeg90_neg, smul_neg]

/-- Desingularized curvature coefficient `dirW` satisfying `w = sign(h) * h^2 * dirW`. -/
def dirW : ℝ :=
  -(1 / 12 : ℝ) * inner ℝ (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
    fderiv ℝ (fderiv ℝ v) (φ z + (((t + u) / 2) * h) • dirTangentAvg φ z s h)
      (dirTangentAvg φ z s h) (dirTangentAvg φ z s h)) (dirNormalUnit φ z s h)

private lemma dirW_neg : dirW φ v z (-s) (-h) = -dirW φ v z s h := by
  rw [dirW, dirW, dirTangentAvg_neg, dirNormalUnit_neg, inner_neg_right,
    show ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v)
      (φ z + (((t + u) / 2) * -h) • -dirTangentAvg φ z s h)
      (-dirTangentAvg φ z s h) (-dirTangentAvg φ z s h) =
      ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v)
        (φ z + (((t + u) / 2) * h) • dirTangentAvg φ z s h)
        (dirTangentAvg φ z s h) (dirTangentAvg φ z s h) from
      intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
        rw [mul_neg, smul_neg, neg_smul, neg_neg, map_neg, map_neg, neg_apply, neg_neg] ]
  ring

/-- Desingularized $2 \times 2$ star system matrix `desingMat φ α z h`. -/
def desingMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∑ d : Fin 4, ‖dirTangentAvg φ z (starDirStep d) h‖ *
    ((1 / 3 : ℝ) * α (φ z) + (2 / 3 : ℝ) * α ((1 / 2 : ℝ) • (φ z + φ (z + h • starDirStep d)))) *
    (dirNormalUnit φ z (starDirStep d) h i * dirNormalUnit φ z (starDirStep d) h j)

@[simp, grind =] theorem desingMat_apply (i j : Fin 2) :
    desingMat φ α z h i j = ∑ d : Fin 4, ‖dirTangentAvg φ z (starDirStep d) h‖ *
      ((1 / 3 : ℝ) * α (φ z) +
        (2 / 3 : ℝ) * α ((1 / 2 : ℝ) • (φ z + φ (z + h • starDirStep d)))) *
      (dirNormalUnit φ z (starDirStep d) h i * dirNormalUnit φ z (starDirStep d) h j) := by rfl

/-- Desingularized star right-hand side `desingRhs φ v α z h`. -/
def desingRhs : EuclideanSpace ℝ (Fin 2) :=
  ∑ d : Fin 4, (‖dirTangentAvg φ z (starDirStep d) h‖ *
    α ((1 / 2 : ℝ) • (φ z + φ (z + h • starDirStep d))) *
    dirW φ v z (starDirStep d) h) • dirNormalUnit φ z (starDirStep d) h

/-- Desingularized nodal velocity correction `desingDeltaVel φ v α z h`, given by the $2 \times 2$
Cramer solution of `desingMat * δ = desingRhs`. -/
def desingDeltaVel : EuclideanSpace ℝ (Fin 2) :=
  let M := desingMat φ α z h; let b := desingRhs φ v α z h
  let detM := M 0 0 * M 1 1 - M 0 1 * M 1 0
  WithLp.toLp 2 ![(M 1 1 * b 0 - M 0 1 * b 1) / detM, (-M 1 0 * b 0 + M 0 0 * b 1) / detM]

/-- Exact evenness of `desingDeltaVel` in `h`. -/
theorem desingDeltaVel_neg : desingDeltaVel φ v α z (-h) = desingDeltaVel φ v α z h := by
  have hM : desingMat φ α z (-h) = desingMat φ α z h := by
    ext i j; simp only [desingMat_apply]; rw [← Equiv.sum_comp (Equiv.addRight (2 : Fin 4))]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Equiv.coe_addRight, starDirStep_add_two, dirTangentAvg_neg, norm_neg,
        dirNormalUnit_neg, neg_smul, smul_neg, neg_neg, PiLp.neg_apply, neg_mul_neg]
  have hb : desingRhs φ v α z (-h) = desingRhs φ v α z h := by
    rw [desingRhs, desingRhs, ← Equiv.sum_comp (Equiv.addRight (2 : Fin 4))]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Equiv.coe_addRight, starDirStep_add_two, dirTangentAvg_neg, norm_neg, dirW_neg,
        dirNormalUnit_neg, neg_smul, smul_neg, neg_neg, mul_neg]
  simp only [desingDeltaVel, hM, hb]

private lemma normal_zero_cross_ne_zero {φ : E2 → E2} {z : E2}
    (hdet : (fderiv ℝ φ z e0) 0 * (fderiv ℝ φ z e1) 1 -
      (fderiv ℝ φ z e0) 1 * (fderiv ℝ φ z e1) 0 ≠ 0) :
    dirNormalUnit φ z e0 0 0 * dirNormalUnit φ z e1 0 1 -
      dirNormalUnit φ z e0 0 1 * dirNormalUnit φ z e1 0 0 ≠ 0 := by
  have hne := fderiv_basis_ne_zero_of_det_ne_zero hdet
  rw [show dirNormalUnit φ z e0 0 0 * dirNormalUnit φ z e1 0 1 -
      dirNormalUnit φ z e0 0 1 * dirNormalUnit φ z e1 0 0 =
      (‖fderiv ℝ φ z e0‖ * ‖fderiv ℝ φ z e1‖)⁻¹ *
      ((fderiv ℝ φ z e0) 0 * (fderiv ℝ φ z e1) 1 - (fderiv ℝ φ z e0) 1 * (fderiv ℝ φ z e1) 0) by
    simp only [dirNormalUnit, dirTangentAvg_zero, rotNeg90_def, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hne.1)
    (norm_ne_zero_iff.mpr hne.2))) hdet

private lemma desingMat_zero_eq (φ : E2 → E2) (α : E2 → ℝ) (z : E2) (i j : Fin 2) :
    desingMat φ α z 0 i j =
      (2 * ‖fderiv ℝ φ z e0‖ * α (φ z)) * (dirNormalUnit φ z e0 0 i * dirNormalUnit φ z e0 0 j) +
      (2 * ‖fderiv ℝ φ z e1‖ * α (φ z)) *
        (dirNormalUnit φ z e1 0 i * dirNormalUnit φ z e1 0 j) := by
  have h0n : ∀ t : E2, dirNormalUnit φ z (-t) 0 = -dirNormalUnit φ z t 0 := fun t ↦ by
    simpa only [neg_zero] using dirNormalUnit_neg φ z t 0
  simp only [desingMat_apply, Fin.sum_univ_four, starDirStep_zero, starDirStep_one,
    starDirStep_two, starDirStep_three, zero_smul, add_zero, ← two_smul ℝ (φ z), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, dirTangentAvg_zero, h0n, map_neg, norm_neg,
    PiLp.neg_apply]; ring

/-- Strict positivity of `det (desingMat φ α z 0)` when `det Dφ(z) ≠ 0` and `0 < α (φ z)`. -/
theorem det_desingMat_zero_pos {φ α z}
    (hdet : (fderiv ℝ φ z (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ z (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ z (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ z (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hα : 0 < α (φ z)) : 0 < (desingMat φ α z 0).det := by
  have hne := fderiv_basis_ne_zero_of_det_ne_zero hdet
  have ha : 0 < 2 * ‖fderiv ℝ φ z e0‖ * α (φ z) := by have := norm_pos_iff.mpr hne.1; positivity
  have hb : 0 < 2 * ‖fderiv ℝ φ z e1‖ * α (φ z) := by have := norm_pos_iff.mpr hne.2; positivity
  rw [Matrix.det_fin_two, desingMat_zero_eq, desingMat_zero_eq, desingMat_zero_eq,
    desingMat_zero_eq]
  set n₀ := dirNormalUnit φ z e0 0; set n₁ := dirNormalUnit φ z e1 0
  rw [show (_ * (n₀ 0 * n₀ 0) + _ * (n₁ 0 * n₁ 0)) * (_ * (n₀ 1 * n₀ 1) + _ * (n₁ 1 * n₁ 1)) -
      (_ * (n₀ 0 * n₀ 1) + _ * (n₁ 0 * n₁ 1)) * (_ * (n₀ 1 * n₀ 0) + _ * (n₁ 1 * n₁ 0)) =
      (2 * ‖fderiv ℝ φ z e0‖ * α (φ z)) * (2 * ‖fderiv ℝ φ z e1‖ * α (φ z)) *
      (n₀ 0 * n₁ 1 - n₀ 1 * n₁ 0) ^ 2 by ring]
  exact mul_pos (mul_pos ha hb) (sq_pos_iff.mpr (normal_zero_cross_ne_zero hdet))

private lemma desingMat_mulVec_desingDeltaVel {φ v : E2 → E2} {α : E2 → ℝ} {z : E2} {h : ℝ}
    (hdet : (desingMat φ α z h).det ≠ 0) :
    desingMat φ α z h *ᵥ (desingDeltaVel φ v α z h).ofLp = (desingRhs φ v α z h).ofLp := by
  rw [Matrix.det_fin_two] at hdet; set M := desingMat φ α z h; set b := desingRhs φ v α z h
  set D := M 0 0 * M 1 1 - M 0 1 * M 1 0; ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, desingDeltaVel, WithLp.ofLp_toLp,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i <;> [change M 0 0 * ((M 1 1 * b 0 - M 0 1 * b 1) / D) +
      M 0 1 * ((-M 1 0 * b 0 + M 0 0 * b 1) / D) = b 0;
    change M 1 0 * ((M 1 1 * b 0 - M 0 1 * b 1) / D) +
      M 1 1 * ((-M 1 0 * b 0 + M 0 0 * b 1) / D) = b 1] <;> (field_simp [hdet]; ring)

/-- At `h = 0`, `desingDeltaVel` matches `dirW` along both coordinate edge normals. -/
theorem inner_desingDeltaVel_zero {φ v α z}
    (hdet : (fderiv ℝ φ z (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ z (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ z (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ z (EuclideanSpace.single 1 1)) 0 ≠ 0) (hα : 0 < α (φ z)) :
    inner ℝ (desingDeltaVel φ v α z 0) (dirNormalUnit φ z (EuclideanSpace.single 0 1) 0) =
      dirW φ v z (EuclideanSpace.single 0 1) 0 ∧
    inner ℝ (desingDeltaVel φ v α z 0) (dirNormalUnit φ z (EuclideanSpace.single 1 1) 0) =
      dirW φ v z (EuclideanSpace.single 1 1) 0 := by
  let n₀ := dirNormalUnit φ z e0 0; let n₁ := dirNormalUnit φ z e1 0
  let δ := desingDeltaVel φ v α z 0; have hne := fderiv_basis_ne_zero_of_det_ne_zero hdet
  have hmul := desingMat_mulVec_desingDeltaVel (v := v) (det_desingMat_zero_pos hdet hα).ne'
  have hr0 : desingRhs φ v α z 0 = (2 * ‖fderiv ℝ φ z e0‖ * α (φ z) * dirW φ v z e0 0) • n₀ +
      (2 * ‖fderiv ℝ φ z e1‖ * α (φ z) * dirW φ v z e1 0) • n₁ := by
    have h0n : ∀ t : E2, dirNormalUnit φ z (-t) 0 = -dirNormalUnit φ z t 0 := fun t ↦ by
      simpa only [neg_zero] using dirNormalUnit_neg φ z t 0
    have h0w : ∀ t : E2, dirW φ v z (-t) 0 = -dirW φ v z t 0 := fun t ↦ by
      simpa only [neg_zero] using dirW_neg φ v z t 0
    simp only [desingRhs, Fin.sum_univ_four, starDirStep_zero, starDirStep_one,
      starDirStep_two, starDirStep_three, zero_smul, add_zero, ← two_smul ℝ (φ z), smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, dirTangentAvg_zero, h0n, h0w, map_neg,
      norm_neg, mul_neg, neg_smul, smul_neg, neg_neg]; module
  have hlin : ∀ i : Fin 2,
      (2 * ‖fderiv ℝ φ z e0‖ * α (φ z) * (inner ℝ δ n₀ - dirW φ v z e0 0)) * n₀ i +
      (2 * ‖fderiv ℝ φ z e1‖ * α (φ z) * (inner ℝ δ n₁ - dirW φ v z e1 0)) * n₁ i = 0 := fun i ↦ by
    have hi := congrFun hmul i; have hr := congrArg (fun u : E2 ↦ u i) hr0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, desingMat_zero_eq] at hi
    change _ = (desingRhs φ v α z 0) i at hi
    rw [hr, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    rw [inner_e2, inner_e2]; linear_combination hi
  have hcr := normal_zero_cross_ne_zero hdet
  have h01 : 2 * ‖fderiv ℝ φ z e0‖ * α (φ z) * (inner ℝ δ n₀ - dirW φ v z e0 0) = 0 :=
    (mul_eq_zero.mp (show (n₀ 0 * n₁ 1 - n₀ 1 * n₁ 0) *
      (2 * ‖fderiv ℝ φ z e0‖ * α (φ z) * (inner ℝ δ n₀ - dirW φ v z e0 0)) = 0 by
      linear_combination n₁ 1 * hlin 0 - n₁ 0 * hlin 1)).resolve_left hcr
  have h10 : 2 * ‖fderiv ℝ φ z e1‖ * α (φ z) * (inner ℝ δ n₁ - dirW φ v z e1 0) = 0 :=
    (mul_eq_zero.mp (show (n₀ 0 * n₁ 1 - n₀ 1 * n₁ 0) *
      (2 * ‖fderiv ℝ φ z e1‖ * α (φ z) * (inner ℝ δ n₁ - dirW φ v z e1 0)) = 0 by
      linear_combination -n₀ 1 * hlin 0 + n₀ 0 * hlin 1)).resolve_left hcr
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left
      (by have := norm_pos_iff.mpr hne.1; positivity)),
    sub_eq_zero.mp ((mul_eq_zero.mp h10).resolve_left
      (by have := norm_pos_iff.mpr hne.2; positivity))⟩

private lemma contDiffAt_offsetTangentAvg {φ : E2 → E2} {p s : E2} (hφ : ContDiffAt ℝ 3 φ p)
    (c : ℝ) : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ offsetTangentAvg φ q.1 s c q.2) (p, 0) := by
  obtain ⟨r, hr, hball⟩ := contDiffAt_nbhd_ball hφ
  have hfd := (hball.fderiv_of_isOpen Metric.isOpen_ball (m := 2) (by norm_num)).clm_apply
    (contDiffOn_const (c := s))
  let R : ℝ := 2 * (1 + |c|) * (‖s‖ + 1) + 1; have hR : 0 < R := by positivity
  have hmaps : Set.MapsTo (fun w : (E2 × ℝ) × ℝ ↦ w.1.1 + ((w.2 + c) * w.1.2) • s)
      ((Metric.ball p (r / 2) ×ˢ Metric.ball (0 : ℝ) (r / R)) ×ˢ Set.uIcc (0 : ℝ) 1)
      (Metric.ball p r) := fun ⟨⟨z, h⟩, t⟩ ⟨⟨hz, hh⟩, ht⟩ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have htc : |t + c| ≤ 1 + |c| :=
      (abs_add_le t c).trans (add_le_add (by rw [abs_of_nonneg ht.1]; exact ht.2) le_rfl)
    have hbd : (1 + |c|) * (r / R) * (‖s‖ + 1) ≤ r / 2 := by
      rw [show (1 + |c|) * (r / R) * (‖s‖ + 1) = r * ((1 + |c|) * (‖s‖ + 1) / R) by ring,
        show r / 2 = r * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left
        (by rw [div_le_div_iff₀ hR two_pos]; dsimp [R]; linarith) hr.le
    calc ‖z + ((t + c) * h) • s - p‖ = ‖(z - p) + ((t + c) * h) • s‖ := by congr 1; abel
      _ ≤ ‖z - p‖ + |t + c| * |h| * ‖s‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (z - p) (((t + c) * h) • s)
      _ ≤ ‖z - p‖ + (1 + |c|) * |h| * (‖s‖ + 1) := by gcongr; linarith
      _ < r / 2 + (1 + |c|) * (r / R) * (‖s‖ + 1) := by
          have hpos : 0 < (1 + |c|) * (‖s‖ + 1) := by positivity
          exact add_lt_add hz (by nlinarith)
      _ ≤ r := by linarith
  exact ((hfd.comp (by fun_prop : ContDiff ℝ (2 : ℕ∞) fun w : (E2 × ℝ) × ℝ ↦
      w.1.1 + ((w.2 + c) * w.1.2) • s).contDiffOn hmaps).parametric_intervalIntegral
    (Metric.isOpen_ball.prod Metric.isOpen_ball)).contDiffAt ((Metric.isOpen_ball.prod
      Metric.isOpen_ball).mem_nhds ⟨Metric.mem_ball_self (half_pos hr),
        Metric.mem_ball_self (div_pos hr hR)⟩)

private lemma contDiffAt_dirTangentAvg {φ : E2 → E2} {p s : E2} (hφ : ContDiffAt ℝ 3 φ p) :
    ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ dirTangentAvg φ q.1 s q.2) (p, 0) := by
  simpa only [dirTangentAvg, offsetTangentAvg, add_zero] using contDiffAt_offsetTangentAvg hφ 0

private lemma contDiffAt_doubleIntegral_hessian {v : E2 → E2} {p y₀ : E2} {a' T' : E2 × ℝ → E2}
    (hv : ContDiffAt ℝ 4 v y₀) (ha_eq : a' (p, 0) = y₀) (ha : ContDiffAt ℝ 2 a' (p, 0))
    (hT : ContDiffAt ℝ 2 T' (p, 0)) : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ ∫ t in (0 : ℝ)..1,
      ∫ u in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v) (a' q + (((t + u) / 2) * q.2) • T' q)
        (T' q) (T' q)) (p, 0) := by
  obtain ⟨r_v, hr_v, hball_v⟩ := contDiffAt_nbhd_ball hv
  have hD2v := (hball_v.fderiv_of_isOpen Metric.isOpen_ball (m := 3) (by norm_num)).fderiv_of_isOpen
    Metric.isOpen_ball (m := 2) (by norm_num)
  obtain ⟨r_a, hr_a, hcd_a⟩ := contDiffAt_nbhd_ball ha
  obtain ⟨r_T, hr_T, hcd_T⟩ := contDiffAt_nbhd_ball hT
  let MT : ℝ := ‖T' (p, 0)‖ + 1; have hMT : 0 < MT := by positivity
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp
    (((ha.continuousAt.tendsto.mono_right (by rw [ha_eq])).eventually
      (Metric.ball_mem_nhds y₀ (half_pos hr_v))).and (hT.continuousAt.norm.tendsto.eventually
        (gt_mem_nhds (by change ‖T' (p, 0)‖ < MT; linarith))))
  let δ := min r_a (min r_T (min δ₁ (r_v / (4 * MT))))
  let U : Set (E2 × ℝ) := Metric.ball (p, 0) δ
  let V : Set ((E2 × ℝ) × ℝ) := U ×ˢ Metric.ball (1 / 2 : ℝ) 1
  have hW_T : ContDiffOn ℝ (2 : ℕ∞) (fun w : ((E2 × ℝ) × ℝ) × ℝ ↦ T' w.1.1) (V ×ˢ Set.uIcc 0 1) :=
    (hcd_T.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))).comp
      (contDiff_fst.comp contDiff_fst).contDiffOn fun _ hw ↦ hw.1.1
  have hW_a : ContDiffOn ℝ (2 : ℕ∞) (fun w : ((E2 × ℝ) × ℝ) × ℝ ↦ a' w.1.1) (V ×ˢ Set.uIcc 0 1) :=
    (hcd_a.mono (Metric.ball_subset_ball (min_le_left _ _))).comp
      (contDiff_fst.comp contDiff_fst).contDiffOn fun _ hw ↦ hw.1.1
  have hW_γ : ContDiffOn ℝ (2 : ℕ∞) (fun w : ((E2 × ℝ) × ℝ) × ℝ ↦
      a' w.1.1 + (((w.1.2 + w.2) / 2) * w.1.1.2) • T' w.1.1) (V ×ˢ Set.uIcc 0 1) :=
    hW_a.add (((((contDiff_snd.comp contDiff_fst).add contDiff_snd).div_const (2 : ℝ)).mul
      (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).contDiffOn.smul hW_T)
  have hmaps : Set.MapsTo (fun w : ((E2 × ℝ) × ℝ) × ℝ ↦
      a' w.1.1 + (((w.1.2 + w.2) / 2) * w.1.1.2) • T' w.1.1) (V ×ˢ Set.uIcc 0 1)
      (Metric.ball y₀ r_v) := fun ⟨⟨q, t⟩, u⟩ ⟨⟨hq, ht⟩, hu⟩ ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    obtain ⟨haq, hTq⟩ := hsub₁ (Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hq)
    have hqd : |q.2| < r_v / (4 * MT) := (show |q.2| ≤ dist q (p, (0 : ℝ)) by
      simp [Prod.dist_eq]).trans_lt ((Metric.mem_ball.mp hq).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have htu : |(t + u) / 2| < 2 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ two_pos, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
    dsimp only; rw [Metric.mem_ball, dist_eq_norm]
    calc ‖a' q + (((t + u) / 2) * q.2) • T' q - y₀‖
        = ‖(a' q - y₀) + (((t + u) / 2) * q.2) • T' q‖ := by congr 1; abel
      _ ≤ ‖a' q - y₀‖ + |(t + u) / 2| * |q.2| * ‖T' q‖ := by
          have h1 := norm_add_le (a' q - y₀) ((((t + u) / 2) * q.2) • T' q)
          rwa [norm_smul, Real.norm_eq_abs, abs_mul] at h1
      _ < r_v / 2 + 2 * (r_v / (4 * MT)) * MT := add_lt_add (by rwa [← dist_eq_norm])
          ((mul_le_mul_of_nonneg_right (mul_le_mul htu.le hqd.le (abs_nonneg _) (by positivity))
            (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hTq (by positivity)))
      _ = r_v := by field_simp [hMT.ne']; ring
  have hpara : ContDiffOn ℝ (2 : ℕ∞) (Function.uncurry fun (q : E2 × ℝ) (t : ℝ) ↦
      ∫ u in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v) (a' q + (((t + u) / 2) * q.2) • T' q)
        (T' q) (T' q)) V :=
    (((hD2v.comp hW_γ hmaps).clm_apply hW_T).clm_apply hW_T).parametric_intervalIntegral
      (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hinner : ContDiffOn ℝ (2 : ℕ∞) (Function.uncurry fun (q : E2 × ℝ) (t : ℝ) ↦
      ∫ u in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v) (a' q + (((t + u) / 2) * q.2) • T' q)
        (T' q) (T' q)) (U ×ˢ Set.uIcc 0 1) := hpara.mono fun ⟨q, t⟩ ⟨hq, ht⟩ ↦ ⟨hq, by
      rw [Set.uIcc_of_le zero_le_one] at ht; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]⟩
  exact (hinner.parametric_intervalIntegral Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds
    (p, 0) (lt_min hr_a (lt_min hr_T (lt_min hδ₁ (div_pos hr_v (by positivity))))))

private lemma contDiffAt_dirNormalUnit {φ : E2 → E2} {p s : E2} (hφ : ContDiffAt ℝ 3 φ p)
    (hs : fderiv ℝ φ p s ≠ 0) :
    ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ dirNormalUnit φ q.1 s q.2) (p, 0) := by
  have hT := contDiffAt_dirTangentAvg (s := s) hφ
  have hT0 : dirTangentAvg φ p s 0 ≠ 0 := by simpa only [dirTangentAvg_zero] using hs
  exact ((hT.norm ℝ hT0).inv (norm_ne_zero_iff.mpr hT0)).smul
    (rotNeg90CLM.contDiff.contDiffAt.comp (p, 0) hT)

private lemma contDiffAt_alpha_mid {φ : E2 → E2} {α : E2 → ℝ} {p s : E2}
    (hφ : ContDiffAt ℝ 2 φ p) (hα : ContDiffAt ℝ 2 α (φ p)) :
    ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ α ((1 / 2 : ℝ) • (φ q.1 + φ (q.1 + q.2 • s)))) (p, 0) :=
  (show ContDiffAt ℝ 2 α ((1 / 2 : ℝ) • (φ p + φ (p + (0 : ℝ) • s))) by
    simpa [← two_smul ℝ (φ p), smul_smul] using hα).comp (p, 0)
    ((contDiffAt_const (c := (1 / 2 : ℝ))).smul ((hφ.comp (p, 0) contDiff_fst.contDiffAt).add
      ((show ContDiffAt ℝ 2 φ (p + (0 : ℝ) • s) by simpa using hφ).comp (p, 0)
        (contDiff_fst.add (contDiff_snd.smul contDiff_const)).contDiffAt)))

private lemma contDiffAt_desingMat_entry {φ : E2 → E2} {α : E2 → ℝ} {p : E2}
    (hφ : ContDiffAt ℝ 3 φ p) (hdet : (fderiv ℝ φ p e0) 0 * (fderiv ℝ φ p e1) 1 -
      (fderiv ℝ φ p e0) 1 * (fderiv ℝ φ p e1) 0 ≠ 0)
    (hα : ContDiffAt ℝ 2 α (φ p)) (i j : Fin 2) :
    ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ desingMat φ α q.1 q.2 i j) (p, 0) := by
  have hsd := star_fderiv_ne hdet; have hφ2 : ContDiffAt ℝ 2 φ p := hφ.of_le (by norm_num)
  have hαz : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ α (φ q.1)) (p, 0) :=
    hα.comp (p, 0) (hφ2.comp (p, 0) contDiff_fst.contDiffAt)
  simp_rw [desingMat_apply]; refine ContDiffAt.sum fun d _ ↦ ?_
  have hT := contDiffAt_dirTangentAvg (s := starDirStep d) hφ
  have hn := contDiffAt_dirNormalUnit (s := starDirStep d) hφ (hsd d)
  exact ((hT.norm ℝ (by simpa only [dirTangentAvg_zero] using hsd d)).mul
    (((contDiffAt_const (c := (1 / 3 : ℝ))).mul hαz).add
      ((contDiffAt_const (c := (2 / 3 : ℝ))).mul (contDiffAt_alpha_mid hφ2 hα)))).mul
    (((coordCLM i).contDiff.contDiffAt.comp (p, 0) hn).mul
      ((coordCLM j).contDiff.contDiffAt.comp (p, 0) hn))

/-- Joint $C^2$ regularity of `desingDeltaVel` at `(p, 0)`. -/
theorem contDiffAt_desingDeltaVel {φ v α} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) :
    ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ desingDeltaVel φ v α q.1 q.2) (p, 0) := by
  have hsd := star_fderiv_ne hdet; have hcd_M := contDiffAt_desingMat_entry hφ hdet hα
  have hcd_rhs : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ desingRhs φ v α q.1 q.2) (p, 0) :=
    ContDiffAt.sum fun d _ ↦ by
      have hT := contDiffAt_dirTangentAvg (s := starDirStep d) hφ
      have hn := contDiffAt_dirNormalUnit (s := starDirStep d) hφ (hsd d)
      have hW : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ dirW φ v q.1 (starDirStep d) q.2) (p, 0) :=
        contDiffAt_const.mul ((contDiffAt_doubleIntegral_hessian hv rfl
          ((hφ.of_le (by norm_num)).comp (p, 0) contDiff_fst.contDiffAt) hT).inner ℝ hn)
      exact (((hT.norm ℝ (by simpa only [dirTangentAvg_zero] using hsd d)).mul
        (contDiffAt_alpha_mid (hφ.of_le (by norm_num)) hα)).mul hW).smul hn
  have hcd_b : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ desingRhs φ v α q.1 q.2 i) (p, 0) :=
    fun i ↦ (coordCLM i).contDiff.contDiffAt.comp (p, 0) hcd_rhs
  have hdet0 : (desingMat φ α p 0).det ≠ 0 := (det_desingMat_zero_pos hdet hα_pos).ne'
  rw [Matrix.det_fin_two] at hdet0
  have hcd_det := ((hcd_M 0 0).mul (hcd_M 1 1)).sub ((hcd_M 0 1).mul (hcd_M 1 0))
  exact contDiffAt_toLp2
    ((((hcd_M 1 1).mul (hcd_b 0)).sub ((hcd_M 0 1).mul (hcd_b 1))).div hcd_det hdet0)
    (((((hcd_M 1 0).neg).mul (hcd_b 0)).add ((hcd_M 0 0).mul (hcd_b 1))).div hcd_det hdet0)

private lemma segment_edge_and_mid_diff {φ v : E2 → E2} {p s : E2} {r_φ r_v MT : ℝ}
    (hball_φ : ContDiffOn ℝ 1 φ (Metric.ball p r_φ))
    (hball_v : ContDiffOn ℝ 2 v (Metric.ball (φ p) r_v)) (hs : ‖s‖ = 1) (hMT : 0 < MT)
    {a : E2} {h : ℝ} (haφ : dist a p < r_φ / 2) (hhφ : |h| < r_φ / 2)
    (hav : dist (φ a) (φ p) < r_v / 2) (hhv : |h| < r_v / (2 * MT))
    (hTbd : ‖dirTangentAvg φ a s h‖ < MT) :
    φ (a + h • s) - φ a = h • dirTangentAvg φ a s h ∧
    v ((1 / 2 : ℝ) • (φ a + φ (a + h • s))) - (1 / 2 : ℝ) • v (φ a) -
      (1 / 2 : ℝ) • v (φ (a + h • s)) = -(h ^ 2 / 8 : ℝ) • ∫ t in (0 : ℝ)..1,
      ∫ u in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ v) (φ a + (((t + u) / 2) * h) •
        dirTangentAvg φ a s h) (dirTangentAvg φ a s h) (dirTangentAvg φ a s h) := by
  have hr_v : 0 < r_v := by linarith [dist_nonneg (x := φ a) (y := φ p)]
  have hseg_φ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, a + (t * h) • s ∈ Metric.ball p r_φ := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [Metric.mem_ball, dist_eq_norm]
    have hth : |t| * |h| < r_φ / 2 := (mul_le_mul_of_nonneg_right
      (show |t| ≤ 1 by rw [abs_of_nonneg ht.1]; exact ht.2) (abs_nonneg _)).trans_lt (by simpa)
    calc ‖a + (t * h) • s - p‖ = ‖(a - p) + (t * h) • s‖ := by congr 1; abel
      _ ≤ dist a p + |t| * |h| := by
          simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, hs] using
            norm_add_le (a - p) ((t * h) • s)
      _ < r_φ := by linarith
  have hvec : φ (a + h • s) - φ a = h • dirTangentAvg φ a s h := seg_ftc
    (fun t ht ↦ (hball_φ.differentiableOn one_ne_zero _ (hseg_φ t ht)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hseg_φ t ht)))
    (((hball_φ.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
      continuousOn_const).comp (by fun_prop) hseg_φ)
  have hseg_v : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      φ a + (u * h) • dirTangentAvg φ a s h ∈ Metric.ball (φ p) r_v := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : |u| * |h| < r_v / (2 * MT) := (mul_le_mul_of_nonneg_right
      (show |u| ≤ 1 by rw [abs_of_nonneg hu.1]; exact hu.2) (abs_nonneg _)).trans_lt (by simpa)
    calc ‖φ a + (u * h) • dirTangentAvg φ a s h - φ p‖
        = ‖(φ a - φ p) + (u * h) • dirTangentAvg φ a s h‖ := by congr 1; abel
      _ ≤ dist (φ a) (φ p) + |u| * |h| * ‖dirTangentAvg φ a s h‖ := by
          simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs] using
            norm_add_le (φ a - φ p) ((u * h) • dirTangentAvg φ a s h)
      _ < r_v / 2 + (r_v / (2 * MT)) * MT := add_lt_add hav
          ((mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left hTbd (div_pos hr_v (mul_pos two_pos hMT))))
      _ = r_v := by field_simp [hMT.ne']; ring
  have hm := midpoint_second_diff_eq_double_integral hball_v hseg_v
  dsimp only at hm; rw [← hvec, add_sub_cancel] at hm; exact ⟨hvec, hm⟩

/-- On `𝓝[≠] (0 : ℝ)`, `meshDeltaVel` factors identically as `h ^ 2 • desingDeltaVel`. -/
theorem eventually_meshDeltaVel_eq_smul_desingDeltaVel {φ v}
    (P : EuclideanSpace ℝ (Fin 2) → ℝ) (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p))
    (k l : ℤ) : ∀ᶠ h in 𝓝[≠] (0 : ℝ), meshDeltaVel φ v P α p k l h = h ^ 2 • desingDeltaVel φ v α
      (p + ((k : ℝ) * h) • EuclideanSpace.single 0 1 +
        ((l : ℝ) * h) • EuclideanSpace.single 1 1) h := by
  let z : ℝ → E2 := fun h ↦ p + ((k : ℝ) * h) • e0 + ((l : ℝ) * h) • e1
  have hz_lim0 : Tendsto z (𝓝 0) (𝓝 p) := by
    simpa [z] using (by dsimp [z]; fun_prop : Continuous z).continuousAt (x := (0 : ℝ)).tendsto
  have hz_lim := hz_lim0.prodMk_nhds tendsto_id
  have hφ1 : ContDiffAt ℝ 1 φ p := hφ.of_le (by norm_num)
  obtain ⟨r_φ, hr_φ, hball_φ⟩ := contDiffAt_nbhd_ball hφ1
  obtain ⟨r_v, hr_v, hball_v⟩ :=
    contDiffAt_nbhd_ball (hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
  have hsd := star_fderiv_ne hdet
  have hT_c : ∀ d : Fin 4, ContinuousAt (fun q : E2 × ℝ ↦
      dirTangentAvg φ q.1 (starDirStep d) q.2) (p, 0) :=
    fun d ↦ (contDiffAt_dirTangentAvg (s := starDirStep d) hφ).continuousAt
  let MT0 := 1 + max (‖fderiv ℝ φ p e0‖) (‖fderiv ℝ φ p e1‖); have hMT0 : 0 < MT0 := by positivity
  have hev_Tne : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ d : Fin 4, dirTangentAvg φ (z h) (starDirStep d) h ≠ 0 :=
    Filter.eventually_all.2 fun d ↦
      ((hT_c d).tendsto.comp hz_lim).eventually_ne (by simpa using hsd d)
  have hev_detT : ∀ᶠ h in 𝓝 (0 : ℝ),
      dirNormalUnit φ (z h) (starDirStep 0) h 0 * dirNormalUnit φ (z h) (starDirStep 1) h 1 -
      dirNormalUnit φ (z h) (starDirStep 0) h 1 * dirNormalUnit φ (z h) (starDirStep 1) h 0 ≠ 0 :=
    have hn0 := (contDiffAt_dirNormalUnit hφ (hsd 0)).continuousAt
    have hn1 := (contDiffAt_dirNormalUnit hφ (hsd 1)).continuousAt
    ((((coordCLM 0).continuous.continuousAt.comp hn0).mul
        ((coordCLM 1).continuous.continuousAt.comp hn1)).sub
      (((coordCLM 1).continuous.continuousAt.comp hn0).mul
        ((coordCLM 0).continuous.continuousAt.comp hn1)) |>.tendsto.comp hz_lim).eventually_ne
      (normal_zero_cross_ne_zero hdet)
  have hev_desingDet : ∀ᶠ h in 𝓝 (0 : ℝ), (desingMat φ α (z h) h).det ≠ 0 := by
    have hm := fun i j ↦ (contDiffAt_desingMat_entry hφ hdet hα i j).continuousAt
    exact ((show ContinuousAt (fun q : E2 × ℝ ↦ (desingMat φ α q.1 q.2).det) (p, 0) by
      simp_rw [Matrix.det_fin_two]; exact ((hm 0 0).mul (hm 1 1)).sub ((hm 0 1).mul (hm 1 0)))
      |>.tendsto.comp hz_lim).eventually_ne (det_desingMat_zero_pos hdet hα_pos).ne'
  have hev_αm : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ d : Fin 4,
      0 < α ((1 / 2 : ℝ) • (φ (z h) + φ (z h + h • starDirStep d))) :=
    Filter.eventually_all.2 fun d ↦
      ((contDiffAt_alpha_mid (s := starDirStep d)
        (hφ.of_le (by norm_num)) hα).continuousAt.tendsto.comp hz_lim).eventually
        (lt_mem_nhds (by simpa [← two_smul ℝ (φ p), smul_smul] using hα_pos))
  have hev_Tbd : ∀ᶠ h in 𝓝 (0 : ℝ),
      ∀ d : Fin 4, ‖dirTangentAvg φ (z h) (starDirStep d) h‖ < MT0 :=
    Filter.eventually_all.2 fun d ↦ ((hT_c d).norm.tendsto.comp hz_lim).eventually
      (gt_mem_nhds (by
        rw [dirTangentAvg_zero]; dsimp only [MT0]
        fin_cases d <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, starDirStep_zero,
          starDirStep_one, starDirStep_two, starDirStep_three, map_neg, norm_neg] <;>
          linarith [le_max_left ‖fderiv ℝ φ p e0‖ ‖fderiv ℝ φ p e1‖,
            le_max_right ‖fderiv ℝ φ p e0‖ ‖fderiv ℝ φ p e1‖]))
  have hev_r : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < α (φ (z h)) ∧ dist (z h) p < r_φ / 2 ∧ |h| < r_φ / 2 ∧
      dist (φ (z h)) (φ p) < r_v / 2 ∧ |h| < r_v / (2 * MT0) :=
    (((hα.continuousAt.comp hφ1.continuousAt).tendsto.comp hz_lim0).eventually
      (lt_mem_nhds hα_pos)).and ((hz_lim0.eventually (Metric.ball_mem_nhds p (half_pos hr_φ))).and
      ((Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (half_pos hr_φ))
        fun _ hh ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hh).and
      (((hφ1.continuousAt.tendsto.comp hz_lim0).eventually
        (Metric.ball_mem_nhds (φ p) (half_pos hr_v))).and
      (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (div_pos hr_v (mul_pos two_pos hMT0)))
        fun _ hh ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hh))))
  filter_upwards [self_mem_nhdsWithin,
    (hev_Tne.and (hev_detT.and (hev_desingDet.and (hev_αm.and (hev_Tbd.and hev_r)))))
      |>.filter_mono nhdsWithin_le_nhds] with h hh0
    ⟨hTne, hdetT, hdesingDet, hαm_h, hTbd, hα0_h, hzφ, hhφ, hφv, hhv⟩
  let T : Fin 4 → E2 := fun d ↦ dirTangentAvg φ (z h) (starDirStep d) h
  let nu : Fin 4 → E2 := fun d ↦ dirNormalUnit φ (z h) (starDirStep d) h
  let am : Fin 4 → ℝ := fun d ↦ α ((1 / 2 : ℝ) • (φ (z h) + φ (z h + h • starDirStep d)))
  let W : Fin 4 → ℝ := fun d ↦ dirW φ v (z h) (starDirStep d) h
  let δ := desingDeltaVel φ v α (z h) h; let sgn : ℝ := if 0 < h then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hseg_d := fun d : Fin 4 ↦ segment_edge_and_mid_diff hball_φ hball_v (norm_starDirStep d)
    hMT0 hzφ hhφ hφv hhv (hTbd d)
  have hstar : ∀ d : Fin 4, starNeighborNodes φ p k l h d = φ (z h + h • starDirStep d) :=
    fun d ↦ by
      fin_cases d <;> (simp only [starNeighborNodes, meshNode_def, starDirStep, z, Int.cast_add,
        Int.cast_sub, Int.cast_one, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 1; module)
  have hL_ne : ∀ d : Fin 4, starNeighborNodes φ p k l h d ≠ meshNode φ p k l h := fun d ↦ by
    rw [hstar d, show meshNode φ p k l h = φ (z h) from rfl, ← sub_ne_zero, (hseg_d d).1]
    exact smul_ne_zero hh0 (hTne d)
  have hnc_mesh : meshEdgeNormalX φ p k l h 0 * meshEdgeNormalY φ p k l h 1 -
      meshEdgeNormalX φ p k l h 1 * meshEdgeNormalY φ p k l h 0 ≠ 0 := by
    have h0 : meshEdgeNormalX φ p k l h = sgn • nu 0 := by
      rw [meshEdgeNormalX_def, meshEdgeLenX_def, meshEdgeVecX_def,
        show meshNode φ p (k + 1) l h - meshNode φ p k l h = h • T 0 by
          have := (hseg_d 0).1; rwa [← hstar 0] at this]; exact scaled_rotNeg90_unit hh0
    have h1 : meshEdgeNormalY φ p k l h = sgn • nu 1 := by
      rw [meshEdgeNormalY_def, meshEdgeLenY_def, meshEdgeVecY_def,
        show meshNode φ p k (l + 1) h - meshNode φ p k l h = h • T 1 by
          have := (hseg_d 1).1; rwa [← hstar 1] at this]; exact scaled_rotNeg90_unit hh0
    rw [h0, h1]; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show sgn * nu 0 0 * (sgn * nu 1 1) - sgn * nu 0 1 * (sgn * nu 1 0) =
      sgn ^ 2 * (nu 0 0 * nu 1 1 - nu 0 1 * nu 1 0) by ring, hsgn_sq, one_mul]; exact hdetT
  refine Eq.symm ((meshStarNodalVel_eq_ansVel_smooth hL_ne hα0_h
    (fun d ↦ by rw [hstar d]; exact hαm_h d) hnc_mesh _).mpr ?_)
  dsimp only
  have hbal_term : ∀ d : Fin 4,
      let x₀ := meshNode φ p k l h; let x₁ := starNeighborNodes φ p k l h
      let xm := (1 / 2 : ℝ) • (x₀ + x₁ d); let n := ‖x₁ d - x₀‖⁻¹ • rotNeg90 (x₁ d - x₀)
      (‖x₁ d - x₀‖ * (((1 / 3 : ℝ) * α x₀ + (2 / 3 : ℝ) * α xm) * inner ℝ (h ^ 2 • δ) n -
        α xm * ansVelCorrection (v x₀) (v xm) (v (x₁ d)) n)) • n =
      (|h| * h ^ 2) • (‖T d‖ * (((1 / 3 : ℝ) * α (φ (z h)) + (2 / 3 : ℝ) * am d) *
        inner ℝ δ (nu d) - am d * W d)) • nu d := fun d ↦ by
    intro x₀ x₁ xm n
    have hdv : x₁ d - x₀ = h • T d := by dsimp [x₁, x₀]; rw [hstar d]; exact (hseg_d d).1
    have hn_eq : n = sgn • nu d := by dsimp [n]; rw [hdv]; exact scaled_rotNeg90_unit hh0
    have hxm_eq : xm = (1 / 2 : ℝ) • (φ (z h) + φ (z h + h • starDirStep d)) := by
      dsimp [xm, x₀, x₁]; rw [hstar d]; rfl
    have hw_eq : ansVelCorrection (v x₀) (v xm) (v (x₁ d)) n = sgn * h ^ 2 * W d := by
      rw [ansVelCorrection_def, hxm_eq]; dsimp [x₁, x₀]
      rw [hstar d, show meshNode φ p k l h = φ (z h) from rfl, (hseg_d d).2, hn_eq,
        real_inner_smul_left, real_inner_smul_right,
        show W d = dirW φ v (z h) (starDirStep d) h from rfl, dirW]; ring
    rw [show ‖x₁ d - x₀‖ = |h| * ‖T d‖ by rw [hdv, norm_smul, Real.norm_eq_abs], hw_eq, hn_eq,
      show x₀ = φ (z h) from rfl, hxm_eq]
    simp only [real_inner_smul_left, real_inner_smul_right, smul_smul]; congr 1
    linear_combination (|h| * h ^ 2 * (‖T d‖ * (((1 / 3 : ℝ) * α (φ (z h)) + (2 / 3 : ℝ) * am d) *
      inner ℝ δ (nu d) - am d * W d))) * hsgn_sq
  rw [Finset.sum_congr rfl fun d _ ↦ hbal_term d, ← Finset.smul_sum]
  suffices hzero : (∑ d : Fin 4, (‖T d‖ * (((1 / 3 : ℝ) * α (φ (z h)) + (2 / 3 : ℝ) * am d) *
      inner ℝ δ (nu d) - am d * W d)) • nu d) = 0 by rw [hzero, smul_zero]
  have hmul := desingMat_mulVec_desingDeltaVel (v := v) hdesingDet
  ext i; have hi := congrFun hmul i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, desingMat_apply, desingRhs,
    Finset.sum_mul] at hi
  have hsi : ∀ (f : Fin 4 → E2), (∑ d : Fin 4, f d) i = ∑ d : Fin 4, f d i := fun f ↦ by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  rw [hsi, PiLp.zero_apply]
  have hhi : (∑ d : Fin 4, ‖T d‖ * ((1 / 3 : ℝ) * α (φ (z h)) + (2 / 3 : ℝ) * am d) *
        (nu d i * nu d 0) * δ 0 +
      ∑ d : Fin 4, ‖T d‖ * ((1 / 3 : ℝ) * α (φ (z h)) + (2 / 3 : ℝ) * am d) *
        (nu d i * nu d 1) * δ 1) =
      ∑ d : Fin 4, ((‖T d‖ * am d * W d) • nu d) i := by simpa only [← hsi] using hi
  rw [← Finset.sum_add_distrib] at hhi; rw [← sub_eq_zero.mpr hhi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, inner_e2]; ring

end DesingularizedFamily

/-! ### Section 4: Lemma 2 (All Three Parts) -/

section DeltaVProperties

private def midTangentAvg (φ : E2 → E2) (z s : E2) (h : ℝ) : E2 :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ φ (z + ((t - 1 / 2 : ℝ) * h) • s) s

private lemma midTangentAvg_eq_dir (φ : E2 → E2) (z s : E2) (h : ℝ) :
    midTangentAvg φ z s h = dirTangentAvg φ (z - (h / 2) • s) s h :=
  intervalIntegral.integral_congr fun _ _ ↦ by congr 2; module

private lemma midTangentAvg_neg (φ : E2 → E2) (z s : E2) (h : ℝ) :
    midTangentAvg φ z s (-h) = midTangentAvg φ z s h := by
  have hc := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ fderiv ℝ φ (z + ((t - 1 / 2 : ℝ) * h) • s) s) (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_self, sub_zero] at hc; rw [midTangentAvg, midTangentAvg, ← hc]
  exact intervalIntegral.integral_congr fun _ _ ↦ by congr 2; module

private def midNormalUnit (φ : E2 → E2) (z s : E2) (h : ℝ) : E2 :=
  ‖midTangentAvg φ z s h‖⁻¹ • rotNeg90 (midTangentAvg φ z s h)

private def midW (φ v : E2 → E2) (z s : E2) (h : ℝ) : ℝ :=
  -(1 / 12 : ℝ) * inner ℝ (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
    fderiv ℝ (fderiv ℝ v) (φ (z - (h / 2) • s) + (((t + u) / 2) * h) • midTangentAvg φ z s h)
      (midTangentAvg φ z s h) (midTangentAvg φ z s h)) (midNormalUnit φ z s h)

private lemma contDiffAt_midNormalUnit {φ : E2 → E2} {p s : E2} (hφ : ContDiffAt ℝ 3 φ p)
    (hs : fderiv ℝ φ p s ≠ 0) :
    ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ midNormalUnit φ q.1 s q.2) (p, 0) := by
  have hT : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ midTangentAvg φ q.1 s q.2) (p, 0) := by
    simpa only [midTangentAvg, offsetTangentAvg, sub_eq_add_neg] using
      contDiffAt_offsetTangentAvg hφ (-(1 / 2))
  have hT0 : midTangentAvg φ p s 0 ≠ 0 := by simpa [midTangentAvg] using hs
  exact ((hT.norm ℝ hT0).inv (norm_ne_zero_iff.mpr hT0)).smul
    (rotNeg90CLM.contDiff.contDiffAt.comp (p, 0) hT)

variable {φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
variable (P : EuclideanSpace ℝ (Fin 2) → ℝ) {α : EuclideanSpace ℝ (Fin 2) → ℝ}
variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Lemma 2, part 1: `meshDeltaVel = O(h^2)` along `𝓝[≠] 0`. -/
theorem meshDeltaVel_isBigO (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p))
    (k l : ℤ) : meshDeltaVel φ v P α p k l =O[𝓝[≠] (0 : ℝ)] (· ^ 2) := by
  let z : ℝ → E2 := fun h ↦ p + ((k : ℝ) * h) • e0 + ((l : ℝ) * h) • e1
  have hz : Tendsto (fun h : ℝ ↦ (z h, h)) (𝓝 (0 : ℝ)) (𝓝 (p, 0)) := by
    simpa [z] using (by dsimp [z]; fun_prop : Continuous fun h : ℝ ↦ (z h, h)).continuousAt
      (x := (0 : ℝ)).tendsto
  have hO2 : (fun h : ℝ ↦ h ^ 2 • desingDeltaVel φ v α (z h) h) =O[𝓝 (0 : ℝ)] (· ^ 2) :=
    ((isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 (0 : ℝ))).smul
      (((contDiffAt_desingDeltaVel hφ hdet hv hα hα_pos).continuousAt.tendsto.comp
        hz).isBigO_one ℝ)).congr_right fun _ ↦ by simp
  exact (hO2.mono nhdsWithin_le_nhds).congr'
    ((eventually_meshDeltaVel_eq_smul_desingDeltaVel P α hφ hdet hv hα hα_pos k l).mono
      fun _ hh ↦ hh.symm) EventuallyEq.rfl

private lemma meshDeltaVel_diff_isBigO_gen (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p e0) 0 * (fderiv ℝ φ p e1) 1 -
      (fderiv ℝ φ p e0) 1 * (fderiv ℝ φ p e1) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p))
    (k l k' l' : ℤ) : (fun h ↦ meshDeltaVel φ v P α p k' l' h -
      meshDeltaVel φ v P α p k l h) =O[𝓝[≠] (0 : ℝ)] (· ^ 3) := by
  let z : ℤ → ℤ → ℝ → E2 := fun r s h ↦ p + ((r : ℝ) * h) • e0 + ((s : ℝ) * h) • e1
  have hsub : ∀ r s : ℤ, (fun h : ℝ ↦ desingDeltaVel φ v α (z r s h) h -
      desingDeltaVel φ v α p 0) =O[𝓝 (0 : ℝ)] id := fun r s ↦ by
    let g : ℝ → E2 × ℝ := fun h ↦ (z r s h, h)
    have hcd' : DifferentiableAt ℝ (fun q : E2 × ℝ ↦ desingDeltaVel φ v α q.1 q.2) (g 0) := by
      simpa [g, z] using
        (contDiffAt_desingDeltaVel hφ hdet hv hα hα_pos).differentiableAt (by norm_num)
    exact (DifferentiableAt.comp (0 : ℝ) hcd' (by dsimp [g, z]; fun_prop)).isBigO_sub.congr'
      (Eventually.of_forall fun _ ↦ by simp [g, z]) (Eventually.of_forall fun _ ↦ by simp)
  have h3 : (fun h : ℝ ↦ h ^ 2 • desingDeltaVel φ v α (z k' l' h) h -
      h ^ 2 • desingDeltaVel φ v α (z k l h) h) =O[𝓝 (0 : ℝ)] (· ^ 3) :=
    ((isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 (0 : ℝ))).smul
      (((hsub k' l').sub (hsub k l)).congr_left fun _ ↦ by abel)).congr'
      (Eventually.of_forall fun _ ↦ smul_sub _ _ _)
      (Eventually.of_forall fun _ ↦ by simp [pow_succ])
  refine (h3.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_meshDeltaVel_eq_smul_desingDeltaVel P α hφ hdet hv hα hα_pos k l,
    eventually_meshDeltaVel_eq_smul_desingDeltaVel P α hφ hdet hv hα hα_pos k' l'] with h h0 h1
  rw [h0, h1]

/-- Lemma 2, part 2 (horizontal edge). -/
theorem meshDeltaVel_diffX_isBigO (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) (k l : ℤ) :
    (fun h ↦ meshDeltaVel φ v P α p (k + 1) l h - meshDeltaVel φ v P α p k l h) =O[𝓝[≠] (0 : ℝ)]
      (· ^ 3) := meshDeltaVel_diff_isBigO_gen P hφ hdet hv hα hα_pos k l (k + 1) l

/-- Lemma 2, part 2 (vertical edge). -/
theorem meshDeltaVel_diffY_isBigO (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) (k l : ℤ) :
    (fun h ↦ meshDeltaVel φ v P α p k (l + 1) h - meshDeltaVel φ v P α p k l h) =O[𝓝[≠] (0 : ℝ)]
      (· ^ 3) := meshDeltaVel_diff_isBigO_gen P hφ hdet hv hα hα_pos k l k (l + 1)

private lemma mid_diff_eq_double_integral_near_origin {s₀ : E2} (hφ : ContDiffAt ℝ 3 φ p)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hs₀ : ‖s₀‖ = 1) :
    ∃ r₀ > 0, ∀ z' ∈ Metric.ball p r₀, ∀ h ∈ Metric.ball (0 : ℝ) r₀,
      v ((1 / 2 : ℝ) • (φ (z' - (h / 2) • s₀) + φ (z' + (h / 2) • s₀))) -
        (1 / 2 : ℝ) • v (φ (z' - (h / 2) • s₀)) - (1 / 2 : ℝ) • v (φ (z' + (h / 2) • s₀)) =
      -(h ^ 2 / 8 : ℝ) • ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        fderiv ℝ (fderiv ℝ v) (φ (z' - (h / 2) • s₀) +
          (((t + u) / 2) * h) • midTangentAvg φ z' s₀ h)
          (midTangentAvg φ z' s₀ h) (midTangentAvg φ z' s₀ h) := by
  have hφ1 : ContDiffAt ℝ 1 φ p := hφ.of_le (by norm_num)
  obtain ⟨r_φ, hr_φ, hball_φ⟩ := contDiffAt_nbhd_ball hφ1
  obtain ⟨r_v, hr_v, hball_v⟩ :=
    contDiffAt_nbhd_ball (hv.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
  have ha_c : ContinuousAt (fun q : E2 × ℝ ↦ φ (q.1 - (q.2 / 2) • s₀)) (p, 0) :=
    (show ContinuousAt φ (p - ((0 : ℝ) / 2) • s₀) by simpa using hφ1.continuousAt).comp
      (f := fun q : E2 × ℝ ↦ q.1 - (q.2 / 2) • s₀)
      (continuousAt_fst.sub ((continuousAt_snd.div_const (2 : ℝ)).smul continuousAt_const))
  have hT_c : ContinuousAt (fun q : E2 × ℝ ↦ midTangentAvg φ q.1 s₀ q.2) (p, 0) := by
    simpa only [midTangentAvg, offsetTangentAvg, sub_eq_add_neg] using
      (contDiffAt_offsetTangentAvg hφ (-(1 / 2))).continuousAt
  let MT : ℝ := 1 + ‖fderiv ℝ φ p s₀‖; have hMT : 0 < MT := by positivity
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (((ha_c.tendsto.mono_right (by simp)).eventually (Metric.ball_mem_nhds (φ p)
      (half_pos hr_v))).and (hT_c.norm.tendsto.eventually
      (gt_mem_nhds (by change ‖midTangentAvg φ p s₀ 0‖ < MT; simp [midTangentAvg, MT]))))
  let r₀ := min δ (min (r_φ / 4) (r_v / (2 * MT)))
  refine ⟨r₀, lt_min hδ (lt_min (by positivity) (div_pos hr_v (by positivity))),
    fun z' hz' h hh ↦ ?_⟩
  have hzd : dist z' p < r₀ := Metric.mem_ball.mp hz'
  have hhd : |h| < r₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
  obtain ⟨haq, hTq⟩ := hsub (show (z', h) ∈ Metric.ball (p, (0 : ℝ)) δ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hzd.trans_le (min_le_left _ _),
      by simpa [Real.dist_eq] using hhd.trans_le (min_le_left _ _)⟩)
  have hh4 : |h| < r_φ / 4 := hhd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haφ : dist (z' - (h / 2) • s₀) p < r_φ / 2 := by
    have hns := norm_sub_le (z' - p) ((h / 2) • s₀)
    simp only [norm_smul, Real.norm_eq_abs, hs₀, mul_one, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hns
    rw [dist_eq_norm, show z' - (h / 2) • s₀ - p = (z' - p) - (h / 2) • s₀ by abel]
    have := hzd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [dist_eq_norm] at this; linarith
  simpa only [show z' - (h / 2) • s₀ + h • s₀ = z' + (h / 2) • s₀ by module,
    ← midTangentAvg_eq_dir] using (segment_edge_and_mid_diff hball_φ hball_v hs₀ hMT haφ
      (by linarith) haq (hhd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (by rwa [← midTangentAvg_eq_dir])).2

private lemma meshDeltaVel_sum_edge_isBigO_gen {s₀ : E2} (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p e0) 0 * (fderiv ℝ φ p e1) 1 -
      (fderiv ℝ φ p e0) 1 * (fderiv ℝ φ p e1) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p))
    (hs₀ : s₀ = e0 ∨ s₀ = e1) (z_mid : ℝ → E2) (hz_cont : Continuous z_mid) (hz0 : z_mid 0 = p)
    {k l k' l' : ℤ}
    (hz_minus : ∀ h : ℝ, z_mid h - (h / 2) • s₀ = p + ((k : ℝ) * h) • e0 + ((l : ℝ) * h) • e1)
    (hz_plus : ∀ h : ℝ, z_mid h + (h / 2) • s₀ = p + ((k' : ℝ) * h) • e0 + ((l' : ℝ) * h) • e1)
    (n_edge : ℝ → E2) (hn_eq : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      n_edge h = (if 0 < h then (1 : ℝ) else -1) • midNormalUnit φ (z_mid h) s₀ h)
    (m_edge : ℝ → E2) (hm_eq : ∀ h : ℝ,
      m_edge h = (1 / 2 : ℝ) • (meshNode φ p k l h + meshNode φ p k' l' h)) :
    (fun h ↦ inner ℝ (n_edge h) (meshDeltaVel φ v P α p k l h + meshDeltaVel φ v P α p k' l' h) -
      2 * ansVelCorrection (v (meshNode φ p k l h)) (v (m_edge h))
        (v (meshNode φ p k' l' h)) (n_edge h)) =O[𝓝[≠] (0 : ℝ)] (· ^ 4) := by
  have hz_lim : Tendsto z_mid (𝓝 (0 : ℝ)) (𝓝 p) := by
    simpa [hz0] using hz_cont.continuousAt (x := (0 : ℝ)).tendsto
  have hne := fderiv_basis_ne_zero_of_det_ne_zero hdet
  have hs₀_ne : fderiv ℝ φ p s₀ ≠ 0 := by rcases hs₀ with rfl | rfl <;> [exact hne.1; exact hne.2]
  have hs₀_norm : ‖s₀‖ = 1 := by rcases hs₀ with rfl | rfl <;> simp
  have hδ_cd := contDiffAt_desingDeltaVel hφ hdet hv hα hα_pos
  obtain ⟨r₀, hr₀, hmid_eq⟩ := mid_diff_eq_double_integral_near_origin hφ hv hs₀_norm
  have ha_sub : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ φ (q.1 - (q.2 / 2) • s₀)) (p, 0) :=
    (show ContDiffAt ℝ 2 φ (p - ((0 : ℝ) / 2) • s₀) by simpa using hφ.of_le (by norm_num)).comp
      (p, 0) (contDiff_fst.sub ((contDiff_snd.div_const (2 : ℝ)).smul contDiff_const)).contDiffAt
  have hW_cd : ContDiffAt ℝ 2 (fun q : E2 × ℝ ↦ midW φ v q.1 s₀ q.2) (p, 0) :=
    contDiffAt_const.mul ((contDiffAt_doubleIntegral_hessian hv (by simp) ha_sub
      (by simpa only [midTangentAvg, offsetTangentAvg, sub_eq_add_neg] using
        contDiffAt_offsetTangentAvg hφ (-(1 / 2)))).inner ℝ (contDiffAt_midNormalUnit hφ hs₀_ne))
  have hn_O2 := even_second_slot_isBigO hz_lim (contDiffAt_midNormalUnit hφ hs₀_ne)
    ⟨1, one_pos, fun z' _ h _ ↦ by simp [midNormalUnit, midTangentAvg_neg]⟩
  have hW_O2 := even_second_slot_isBigO hz_lim hW_cd ⟨r₀, hr₀, fun z' hz' h hh ↦ by
    by_cases hh0 : h = 0; · subst hh0; simp
    have hpos := hmid_eq z' hz' h hh
    have hneg := hmid_eq z' hz' (-h) (by simpa [Metric.mem_ball, Real.dist_eq] using hh)
    rw [show v ((1 / 2 : ℝ) • (φ (z' - (-h / 2) • s₀) + φ (z' + (-h / 2) • s₀))) -
          (1 / 2 : ℝ) • v (φ (z' - (-h / 2) • s₀)) - (1 / 2 : ℝ) • v (φ (z' + (-h / 2) • s₀)) =
        v ((1 / 2 : ℝ) • (φ (z' - (h / 2) • s₀) + φ (z' + (h / 2) • s₀))) -
          (1 / 2 : ℝ) • v (φ (z' - (h / 2) • s₀)) - (1 / 2 : ℝ) • v (φ (z' + (h / 2) • s₀)) by
        rw [show z' - (-h / 2) • s₀ = z' + (h / 2) • s₀ by module,
          show z' + (-h / 2) • s₀ = z' - (h / 2) • s₀ by module,
          add_comm (φ (z' + (h / 2) • s₀))]; abel,
      hpos, show -((-h) ^ 2 / 8 : ℝ) = -(h ^ 2 / 8 : ℝ) by ring] at hneg
    have hint_eq := smul_right_injective _ (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hh0)
      (by norm_num : (8 : ℝ) ≠ 0))) hneg.symm
    rw [midW, midW, hint_eq]; simp [midNormalUnit, midTangentAvg_neg]⟩
  have hδ_sum_O2 : (fun h : ℝ ↦ desingDeltaVel φ v α (z_mid h - (h / 2) • s₀) h +
      desingDeltaVel φ v α (z_mid h + (h / 2) • s₀) h -
      (2 : ℝ) • desingDeltaVel φ v α (z_mid h) 0) =O[𝓝 (0 : ℝ)] (· ^ 2) := by
    have hmid := (symm_second_diff_isBigO (c := fun h ↦ (z_mid h, h))
      (u := fun h ↦ ((h / 2) • s₀, (0 : ℝ))) (hz_lim.prodMk_nhds tendsto_id) hδ_cd
      ⟨1 / 2, by norm_num, fun h ↦ by
        simp only [Prod.norm_def, norm_zero, max_le_iff, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), hs₀_norm, mul_one]
        exact ⟨by linarith [abs_nonneg h], by positivity⟩⟩).congr_left fun h ↦ by
      rw [show (z_mid h, h) + ((h / 2) • s₀, (0 : ℝ)) = (z_mid h + (h / 2) • s₀, h) by ext <;> simp,
        show (z_mid h, h) - ((h / 2) • s₀, (0 : ℝ)) = (z_mid h - (h / 2) • s₀, h) by ext <;> simp]
    refine (hmid.add ((even_second_slot_isBigO hz_lim hδ_cd
      ⟨1, one_pos, fun z' _ h _ ↦ desingDeltaVel_neg φ v α z' h⟩).const_smul_left (2 : ℝ)))
      |>.congr_left fun h ↦ ?_
    change (desingDeltaVel φ v α (z_mid h + (h / 2) • s₀) h +
      desingDeltaVel φ v α (z_mid h - (h / 2) • s₀) h - 2 • desingDeltaVel φ v α (z_mid h) h) +
      (2 : ℝ) • (desingDeltaVel φ v α (z_mid h) h - desingDeltaVel φ v α (z_mid h) 0) = _
    rw [← Nat.cast_smul_eq_nsmul ℝ 2]; module
  have hinner_O2 : (fun h : ℝ ↦ inner ℝ (midNormalUnit φ (z_mid h) s₀ h)
      (desingDeltaVel φ v α (z_mid h - (h / 2) • s₀) h +
        desingDeltaVel φ v α (z_mid h + (h / 2) • s₀) h) -
      inner ℝ (midNormalUnit φ (z_mid h) s₀ 0) ((2 : ℝ) • desingDeltaVel φ v α (z_mid h) 0))
      =O[𝓝 (0 : ℝ)] (· ^ 2) :=
    (((isBigO_inner (((contDiffAt_midNormalUnit hφ hs₀_ne).continuousAt.tendsto.comp
        (hz_lim.prodMk_nhds tendsto_id)).isBigO_one ℝ) hδ_sum_O2).congr_right
        fun _ ↦ one_mul _).add
      ((isBigO_inner hn_O2 (((hδ_cd.continuousAt.tendsto.comp (hz_lim.prodMk_nhds
        tendsto_const_nhds)).isBigO_one ℝ).const_smul_left (2 : ℝ))).congr_right
        fun _ ↦ mul_one _)).congr_left fun h ↦ by
      change inner ℝ (midNormalUnit φ (z_mid h) s₀ h) _ +
        inner ℝ (midNormalUnit φ (z_mid h) s₀ h - midNormalUnit φ (z_mid h) s₀ 0)
          ((2 : ℝ) • desingDeltaVel φ v α (z_mid h) 0) = _
      rw [inner_sub_right, inner_sub_left]; ring
  have hev_eq0 : ∀ᶠ h in 𝓝 (0 : ℝ),
      inner ℝ (midNormalUnit φ (z_mid h) s₀ 0) ((2 : ℝ) • desingDeltaVel φ v α (z_mid h) 0) =
      2 * midW φ v (z_mid h) s₀ 0 := by
    have hα_c := ((hα.continuousAt.comp (hφ.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuousAt).tendsto.comp hz_lim).eventually
      (lt_mem_nhds hα_pos)
    filter_upwards [((cross_cont_at hφ).tendsto.comp hz_lim).eventually_ne hdet, hα_c]
      with h hd hαh
    have hi := inner_desingDeltaVel_zero (v := v) hd hαh
    rw [show midNormalUnit φ (z_mid h) s₀ 0 = dirNormalUnit φ (z_mid h) s₀ 0 by
        simp [midNormalUnit, dirNormalUnit, midTangentAvg],
      show midW φ v (z_mid h) s₀ 0 = dirW φ v (z_mid h) s₀ 0 by
        simp [midW, dirW, midTangentAvg, midNormalUnit, dirNormalUnit],
      real_inner_smul_right, real_inner_comm]
    rcases hs₀ with rfl | rfl <;> [exact congrArg (2 * ·) hi.1; exact congrArg (2 * ·) hi.2]
  have hsgn_O1 : (fun h : ℝ ↦ if 0 < h then (1 : ℝ) else -1) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    isBigO_iff.2 ⟨1, Eventually.of_forall fun h ↦ by
      rw [Real.norm_eq_abs, norm_one, mul_one]; split_ifs <;> norm_num⟩
  have hcore_O4 : (fun h : ℝ ↦ (if 0 < h then (1 : ℝ) else -1) * h ^ 2 *
      (inner ℝ (midNormalUnit φ (z_mid h) s₀ h)
        (desingDeltaVel φ v α (z_mid h - (h / 2) • s₀) h +
          desingDeltaVel φ v α (z_mid h + (h / 2) • s₀) h) -
        2 * midW φ v (z_mid h) s₀ h)) =O[𝓝 (0 : ℝ)] (· ^ 4) :=
    ((hsgn_O1.mul (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 (0 : ℝ)))).mul
      ((hinner_O2.sub (hW_O2.const_mul_left 2)).congr'
        (hev_eq0.mono fun _ heq ↦ by dsimp only; linarith) EventuallyEq.rfl)).congr_right
      fun _ ↦ by ring
  refine (hcore_O4.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [hn_eq,
    (hz_lim.eventually (Metric.ball_mem_nhds p hr₀)).filter_mono nhdsWithin_le_nhds,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr₀),
    eventually_meshDeltaVel_eq_smul_desingDeltaVel P α hφ hdet hv hα hα_pos k l,
    eventually_meshDeltaVel_eq_smul_desingDeltaVel P α hφ hdet hv hα hα_pos k' l']
    with h hne_h hz_m hh_m hδ0 hδ1
  have hw_h : ansVelCorrection (v (meshNode φ p k l h)) (v (m_edge h))
      (v (meshNode φ p k' l' h)) (n_edge h) =
      (if 0 < h then (1 : ℝ) else -1) * h ^ 2 * midW φ v (z_mid h) s₀ h := by
    rw [ansVelCorrection_def, hm_eq h, meshNode_def, meshNode_def, ← hz_minus h, ← hz_plus h,
      hmid_eq (z_mid h) hz_m h hh_m, hne_h, real_inner_smul_left, real_inner_smul_right,
      midW]; ring
  rw [hδ0, hδ1, ← hz_minus h, ← hz_plus h, hw_h, hne_h, ← smul_add, real_inner_smul_left,
    real_inner_smul_right]; ring

/-- Lemma 2, part 3 (horizontal edge):
`⟪n_{k+1/2,l}, δṽ_{k,l} + δṽ_{k+1,l}⟫ - 2 w_{k+1/2,l} = O(h^4)` along `𝓝[≠] (0 : ℝ)`. -/
theorem meshDeltaVel_sumX_isBigO (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) (k l : ℤ) :
    (fun h ↦ inner ℝ (meshEdgeNormalX φ p k l h)
        (meshDeltaVel φ v P α p k l h + meshDeltaVel φ v P α p (k + 1) l h) -
      2 * ansVelCorrection (v (meshNode φ p k l h)) (v (meshEdgeMidX φ p k l h))
        (v (meshNode φ p (k + 1) l h)) (meshEdgeNormalX φ p k l h)) =O[𝓝[≠] (0 : ℝ)] (· ^ 4) := by
  let z_mid : ℝ → E2 := fun h ↦ p + (((k : ℝ) + 1 / 2) * h) • e0 + ((l : ℝ) * h) • e1
  refine meshDeltaVel_sum_edge_isBigO_gen P hφ hdet hv hα hα_pos (Or.inl rfl) z_mid
    (by dsimp [z_mid]; fun_prop) (by simp [z_mid]) (fun _ ↦ by dsimp [z_mid]; module)
    (fun _ ↦ by dsimp [z_mid]; push_cast; module) (meshEdgeNormalX φ p k l) ?_
    (meshEdgeMidX φ p k l) (fun h ↦ meshEdgeMidX_def φ p k l h)
  filter_upwards [self_mem_nhdsWithin, (eventually_meshEdgeVecX_eq_smul_tangentAvgX
    (hφ.of_le (by norm_num)) k l).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))] with h hh0 hv_eq
  rw [meshEdgeNormalX_def, meshEdgeLenX_def, hv_eq,
    show meshTangentAvgX φ p k l h = midTangentAvg φ (z_mid h) e0 h from by
      rw [meshTangentAvgX_def]
      exact intervalIntegral.integral_congr fun _ _ ↦ by congr 2; dsimp [z_mid]; module]
  exact scaled_rotNeg90_unit hh0

/-- Lemma 2, part 3 (vertical edge):
`⟪n_{k,l+1/2}, δṽ_{k,l} + δṽ_{k,l+1}⟫ - 2 w_{k,l+1/2} = O(h^4)` along `𝓝[≠] (0 : ℝ)`. -/
theorem meshDeltaVel_sumY_isBigO (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) (k l : ℤ) :
    (fun h ↦ inner ℝ (meshEdgeNormalY φ p k l h)
        (meshDeltaVel φ v P α p k l h + meshDeltaVel φ v P α p k (l + 1) h) -
      2 * ansVelCorrection (v (meshNode φ p k l h)) (v (meshEdgeMidY φ p k l h))
        (v (meshNode φ p k (l + 1) h)) (meshEdgeNormalY φ p k l h)) =O[𝓝[≠] (0 : ℝ)] (· ^ 4) := by
  let z_mid : ℝ → E2 := fun h ↦ p + ((k : ℝ) * h) • e0 + (((l : ℝ) + 1 / 2) * h) • e1
  refine meshDeltaVel_sum_edge_isBigO_gen P hφ hdet hv hα hα_pos (Or.inr rfl) z_mid
    (by dsimp [z_mid]; fun_prop) (by simp [z_mid]) (fun _ ↦ by dsimp [z_mid]; module)
    (fun _ ↦ by dsimp [z_mid]; push_cast; module) (meshEdgeNormalY φ p k l) ?_
    (meshEdgeMidY φ p k l) (fun h ↦ meshEdgeMidY_def φ p k l h)
  filter_upwards [self_mem_nhdsWithin, (eventually_meshEdgeVecY_eq_smul_tangentAvgY
    (hφ.of_le (by norm_num)) k l).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))] with h hh0 hv_eq
  rw [meshEdgeNormalY_def, meshEdgeLenY_def, hv_eq,
    show meshTangentAvgY φ p k l h = midTangentAvg φ (z_mid h) e1 h from by
      rw [meshTangentAvgY_def]
      exact intervalIntegral.integral_congr fun _ _ ↦ by congr 2; dsimp [z_mid]; module]
  exact scaled_rotNeg90_unit hh0

/-- Combined Lemma 2 (Appendix B, `main.tex` lines 2593–2715):
all three properties of `meshDeltaVel` along `𝓝[≠] (0 : ℝ)` for both horizontal and vertical
edges. -/
theorem lem_deltaV_properties (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p))
    (k l : ℤ) :
    meshDeltaVel φ v P α p k l =O[𝓝[≠] (0 : ℝ)] (· ^ 2) ∧
    (fun h ↦ meshDeltaVel φ v P α p (k + 1) l h - meshDeltaVel φ v P α p k l h) =O[𝓝[≠] (0 : ℝ)]
      (· ^ 3) ∧
    (fun h ↦ meshDeltaVel φ v P α p k (l + 1) h - meshDeltaVel φ v P α p k l h) =O[𝓝[≠] (0 : ℝ)]
      (· ^ 3) ∧
    (fun h ↦ inner ℝ (meshEdgeNormalX φ p k l h)
        (meshDeltaVel φ v P α p k l h + meshDeltaVel φ v P α p (k + 1) l h) -
      2 * ansVelCorrection (v (meshNode φ p k l h)) (v (meshEdgeMidX φ p k l h))
        (v (meshNode φ p (k + 1) l h)) (meshEdgeNormalX φ p k l h)) =O[𝓝[≠] (0 : ℝ)] (· ^ 4) ∧
    (fun h ↦ inner ℝ (meshEdgeNormalY φ p k l h)
        (meshDeltaVel φ v P α p k l h + meshDeltaVel φ v P α p k (l + 1) h) -
      2 * ansVelCorrection (v (meshNode φ p k l h)) (v (meshEdgeMidY φ p k l h))
        (v (meshNode φ p k (l + 1) h)) (meshEdgeNormalY φ p k l h)) =O[𝓝[≠] (0 : ℝ)] (· ^ 4) :=
  ⟨meshDeltaVel_isBigO P hφ hdet hv hα hα_pos k l,
    meshDeltaVel_diffX_isBigO P hφ hdet hv hα hα_pos k l,
    meshDeltaVel_diffY_isBigO P hφ hdet hv hα hα_pos k l,
    meshDeltaVel_sumX_isBigO P hφ hdet hv hα hα_pos k l,
    meshDeltaVel_sumY_isBigO P hφ hdet hv hα hα_pos k l⟩

end DeltaVProperties

/-! ### Section 5: Non-Orthogonal Curved Witness and Multiplicative-`w` Erratum Counterexample -/
section WitnessesAndErrata

/-- Non-orthogonal curved diffeomorphism witness (`warpDiffeo` at `p = 0` with
`v(x, y) = (x^2 + y^2, 0)`, `P ≡ 1`, `α ≡ 1`) inhabiting all five conclusions of
`lem_deltaV_properties`. -/
theorem warpDiffeo_deltaVel_witness (k l : ℤ) :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2, 0]
    meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 k l =O[𝓝[≠] (0 : ℝ)] (· ^ 2) ∧
    (fun h ↦ meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 (k + 1) l h -
      meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 k l h) =O[𝓝[≠] (0 : ℝ)] (· ^ 3) ∧
    (fun h ↦ meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 k (l + 1) h -
      meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 k l h) =O[𝓝[≠] (0 : ℝ)] (· ^ 3) ∧
    (fun h ↦ inner ℝ (meshEdgeNormalX warpDiffeo 0 k l h)
        (meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 k l h +
          meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 (k + 1) l h) -
      2 * ansVelCorrection (v (meshNode warpDiffeo 0 k l h)) (v (meshEdgeMidX warpDiffeo 0 k l h))
        (v (meshNode warpDiffeo 0 (k + 1) l h)) (meshEdgeNormalX warpDiffeo 0 k l h))
      =O[𝓝[≠] (0 : ℝ)] (· ^ 4) ∧
    (fun h ↦ inner ℝ (meshEdgeNormalY warpDiffeo 0 k l h)
        (meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 k l h +
          meshDeltaVel warpDiffeo v (fun _ ↦ 1) (fun _ ↦ 1) 0 k (l + 1) h) -
      2 * ansVelCorrection (v (meshNode warpDiffeo 0 k l h)) (v (meshEdgeMidY warpDiffeo 0 k l h))
        (v (meshNode warpDiffeo 0 k (l + 1) h)) (meshEdgeNormalY warpDiffeo 0 k l h))
      =O[𝓝[≠] (0 : ℝ)] (· ^ 4) := by
  intro v
  let d0 : E2 →L[ℝ] ℝ := (coordCLM 0) + (1 / 2 : ℝ) • (coordCLM 1)
  let d1 : E2 →L[ℝ] ℝ := (coordCLM 1) + (1 / 2 : ℝ) • d0
  have hu : HasFDerivAt (fun x : E2 ↦ x 0 + (1 / 2 : ℝ) * Real.sin (x 1)) d0 0 := by
    simpa [d0, coordCLM_apply] using (coordCLM 0).hasFDerivAt.fun_add
      (((Real.hasDerivAt_sin (coordCLM 1 0)).comp_hasFDerivAt 0
        (coordCLM 1).hasFDerivAt).const_mul (1 / 2 : ℝ))
  have hv_m : HasFDerivAt (fun x : E2 ↦
      x 1 + (1 / 2 : ℝ) * Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1))) d1 0 := by
    simpa [d1, coordCLM_apply] using (coordCLM 1).hasFDerivAt.fun_add
      (((Real.hasDerivAt_sin _).comp_hasFDerivAt 0 hu).const_mul (1 / 2 : ℝ))
  have hL : HasFDerivAt warpDiffeo
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ if i = 0 then d0 else d1)) 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp 0
      (hasFDerivAt_pi.2 fun i ↦ by
        fin_cases i
        · exact hu.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ warpDiffeo_zero y)
        · exact hv_m.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ warpDiffeo_one y))
  have hdet : (fderiv ℝ warpDiffeo 0 e0) 0 * (fderiv ℝ warpDiffeo 0 e1) 1 -
      (fderiv ℝ warpDiffeo 0 e0) 1 * (fderiv ℝ warpDiffeo 0 e1) 0 ≠ 0 := by
    rw [hL.fderiv]; simp [d0, d1]
  exact lem_deltaV_properties (fun _ ↦ 1) (contDiff_warpDiffeo.of_le (by simp)).contDiffAt hdet
    ((contDiff_toLp2 (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2))
      contDiff_const).of_le (by simp)).contDiffAt contDiffAt_const one_pos k l

/-- Counterexample to the multiplicative `(1 + O(h^2))` form in `main.tex` lines 2683, 2687, and
2691: for `φ(x, y) = (x + y^2, y)`, `v(x, y) = (0, y^2)`, and `P ≡ α ≡ 1` on `(0, 0) → (1, 0)`,
`w_{1/2,0} = 0` identically while `⟪n_{1/2,0}, δṽ_{0,0} + δṽ_{1,0}⟫ =
h^4 / (3 (√(1 + h^2) + h^2)) > 0` for all `h > 0`. -/
theorem multiplicative_w_erratum_counterexample :
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + x 1 ^ 2, x 1]
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![0, x 1 ^ 2]
    (∀ h : ℝ, ansVelCorrection (v (meshNode φ 0 0 0 h)) (v (meshEdgeMidX φ 0 0 0 h))
      (v (meshNode φ 0 1 0 h)) (meshEdgeNormalX φ 0 0 0 h) = 0) ∧
    (∀ h : ℝ, 0 < h → inner ℝ (meshEdgeNormalX φ 0 0 0 h)
        (meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 h +
          meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 1 0 h) =
      h ^ 4 / (3 * (Real.sqrt (1 + h ^ 2) + h ^ 2))) ∧
    ¬ ∃ r : ℝ → ℝ, r =O[𝓝[>] (0 : ℝ)] (· ^ 2) ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
        inner ℝ (meshEdgeNormalX φ 0 0 0 h)
          (meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 h +
            meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 1 0 h) =
        2 * ansVelCorrection (v (meshNode φ 0 0 0 h)) (v (meshEdgeMidX φ 0 0 0 h))
          (v (meshNode φ 0 1 0 h)) (meshEdgeNormalX φ 0 0 0 h) * (1 + r h) := by
  intro φ v
  have hnode : ∀ (a b : ℤ) (h : ℝ),
      meshNode φ 0 a b h = WithLp.toLp 2 ![(a : ℝ) * h + ((b : ℝ) * h) ^ 2, (b : ℝ) * h] :=
    fun a b h ↦ by ext i; fin_cases i <;> simp [φ, meshNode_def, EuclideanSpace.single]
  have hw0 : ∀ h : ℝ, ansVelCorrection (v (meshNode φ 0 0 0 h)) (v (meshEdgeMidX φ 0 0 0 h))
      (v (meshNode φ 0 1 0 h)) (meshEdgeNormalX φ 0 0 0 h) = 0 := fun h ↦ by
    rw [ansVelCorrection_def,
      show v (meshNode φ 0 0 0 h) = 0 by ext i; fin_cases i <;> simp [v, hnode],
      show v (meshNode φ 0 1 0 h) = 0 by ext i; fin_cases i <;> simp [v, hnode],
      show v (meshEdgeMidX φ 0 0 0 h) = 0 by
        ext i; fin_cases i <;> simp [v, meshEdgeMidX_def, hnode] ]
    simp
  have hnorm_e2 : ∀ a b : ℝ, ‖WithLp.toLp 2 ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := fun a b ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnx : ∀ (k : ℤ) {h : ℝ}, 0 < h →
      meshEdgeNormalX φ 0 k 0 h = WithLp.toLp 2 ![0, -1] := fun k h hh ↦ by
    have hvx : meshEdgeVecX φ 0 k 0 h = WithLp.toLp 2 ![h, 0] := by
      rw [meshEdgeVecX_def]; ext i; fin_cases i <;> simp [hnode]; ring
    rw [meshEdgeNormalX_def, meshEdgeLenX_def, hvx, hnorm_e2,
      show Real.sqrt (h ^ 2 + 0 ^ 2) = h by simp [Real.sqrt_sq hh.le], rotNeg90_def]
    ext i; fin_cases i <;> simp [hh.ne']
  have hdelta_k : ∀ (k : ℤ) {h : ℝ}, 0 < h →
      meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 k 0 h =
        WithLp.toLp 2 ![0, -(h ^ 4 / (6 * (Real.sqrt (1 + h ^ 2) + h ^ 2)))] := fun k h hh ↦ by
    let S := Real.sqrt (1 + h ^ 2); have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hS_sq : S ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
    have hD_pos : 0 < S + h ^ 2 := by positivity
    let x₀ := meshNode φ 0 k 0 h; let x₁ := starNeighborNodes φ 0 k 0 h
    let δ : E2 := WithLp.toLp 2 ![0, -(h ^ 4 / (6 * (S + h ^ 2)))]
    let Ls : Fin 4 → ℝ := ![h, h * S, h, h * S]
    let ns : Fin 4 → E2 :=
      ![WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![S⁻¹, -(h * S⁻¹)],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-S⁻¹, -(h * S⁻¹)] ]
    let vs : Fin 4 → E2 :=
      ![(0 : E2), WithLp.toLp 2 ![0, -(h ^ 2 / 4)], 0, WithLp.toLp 2 ![0, -(h ^ 2 / 4)] ]
    have hd_vec : ∀ d : Fin 4, x₁ d - x₀ =
        (![WithLp.toLp 2 ![h, 0], WithLp.toLp 2 ![h ^ 2, h],
          WithLp.toLp 2 ![-h, 0], WithLp.toLp 2 ![h ^ 2, -h] ] : Fin 4 → E2) d := fun d ↦ by
      fin_cases d <;> ext i <;> fin_cases i <;> simp [x₀, x₁, starNeighborNodes, hnode] <;> ring
    have hL_ne : ∀ d : Fin 4, x₁ d ≠ x₀ := fun d hEq ↦ by
      have h0 := sub_eq_zero.mpr hEq; rw [hd_vec d] at h0
      fin_cases d <;> [have := congrArg (fun u : E2 ↦ u 0) h0;
        have := congrArg (fun u : E2 ↦ u 1) h0; have := congrArg (fun u : E2 ↦ u 0) h0;
        have := congrArg (fun u : E2 ↦ u 1) h0] <;> simp at this <;> linarith
    have hlen : ∀ d : Fin 4, ‖x₁ d - x₀‖ = Ls d := fun d ↦ by
      rw [hd_vec d]; fin_cases d <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hnorm_e2, Ls]
      · simp [Real.sqrt_sq hh.le]
      · rw [show (h ^ 2) ^ 2 + h ^ 2 = h ^ 2 * (1 + h ^ 2) by ring, Real.sqrt_mul (sq_nonneg h),
          Real.sqrt_sq hh.le]
      · rw [neg_sq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hh.le]
      · rw [neg_sq, show (h ^ 2) ^ 2 + h ^ 2 = h ^ 2 * (1 + h ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
    have hnv : ∀ d : Fin 4, ‖x₁ d - x₀‖⁻¹ • rotNeg90 (x₁ d - x₀) = ns d := fun d ↦ by
      rw [hlen d, hd_vec d]; fin_cases d <;> (ext i; fin_cases i <;>
        simp [Ls, ns, rotNeg90_def] <;> field_simp [hh.ne', hS_pos.ne'])
    have hnc : meshEdgeNormalX φ 0 k 0 h 0 * meshEdgeNormalY φ 0 k 0 h 1 -
        meshEdgeNormalX φ 0 k 0 h 1 * meshEdgeNormalY φ 0 k 0 h 0 ≠ 0 := by
      have hny : meshEdgeNormalY φ 0 k 0 h = ns 1 := by
        simpa [meshEdgeNormalY_def, meshEdgeLenY_def, meshEdgeVecY_def, x₀, x₁,
          starNeighborNodes] using hnv 1
      rw [hnx k hh, hny]; simp [ns, hS_pos.ne']
    refine Eq.symm
      ((meshStarNodalVel_eq_ansVel_smooth hL_ne one_pos (fun _ ↦ one_pos) hnc δ).mpr ?_)
    have hv_d : ∀ d : Fin 4, v ((1 / 2 : ℝ) • (x₀ + x₁ d)) - (1 / 2 : ℝ) • v x₀ -
        (1 / 2 : ℝ) • v (x₁ d) = vs d := fun d ↦ by
      fin_cases d <;>
        (ext i; fin_cases i <;> simp [v, x₀, x₁, vs, starNeighborNodes, hnode]) <;> ring
    dsimp only; rw [Finset.sum_congr rfl fun d _ ↦ by
      change (‖x₁ d - x₀‖ * (((1 / 3 : ℝ) * 1 + (2 / 3 : ℝ) * 1) *
        inner ℝ δ (‖x₁ d - x₀‖⁻¹ • rotNeg90 (x₁ d - x₀)) -
        1 * ansVelCorrection (v x₀) (v ((1 / 2 : ℝ) • (x₀ + x₁ d))) (v (x₁ d))
          (‖x₁ d - x₀‖⁻¹ • rotNeg90 (x₁ d - x₀)))) • (‖x₁ d - x₀‖⁻¹ • rotNeg90 (x₁ d - x₀)) =
        (Ls d * (inner ℝ δ (ns d) - (2 / 3 : ℝ) * inner ℝ (vs d) (ns d))) • ns d
      rw [ansVelCorrection_def, hnv d, hlen d, hv_d d]; norm_num, Fin.sum_univ_four]
    ext i; fin_cases i
    · simp [inner_e2, δ, Ls, ns, vs]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, inner_e2, δ,
        Ls, ns, vs, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hS2 : S * S = 1 + h ^ 2 := by rw [← sq, hS_sq]
      field_simp [hS_pos.ne', hD_pos.ne']; nlinarith [hS2]
  have hval : ∀ h : ℝ, 0 < h → inner ℝ (meshEdgeNormalX φ 0 0 0 h)
        (meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 h +
          meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 1 0 h) =
      h ^ 4 / (3 * (Real.sqrt (1 + h ^ 2) + h ^ 2)) := fun h hh ↦ by
    rw [hnx 0 hh, hdelta_k 0 hh, hdelta_k 1 hh, inner_e2]
    simp only [PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hD : 0 < Real.sqrt (1 + h ^ 2) + h ^ 2 := by positivity
    field_simp [hD.ne']; ring
  refine ⟨hw0, hval, ?_⟩; rintro ⟨r, _, hev⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let h := δ / 2; have hh : 0 < h := half_pos hδ
  have hzero : inner ℝ (meshEdgeNormalX φ 0 0 0 h)
      (meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 0 0 h +
        meshDeltaVel φ v (fun _ ↦ 1) (fun _ ↦ 1) 0 1 0 h) =
      2 * ansVelCorrection (v (meshNode φ 0 0 0 h)) (v (meshEdgeMidX φ 0 0 0 h))
        (v (meshNode φ 0 1 0 h)) (meshEdgeNormalX φ 0 0 0 h) * (1 + r h) :=
    hsub ⟨by simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh]
             exact half_lt_self hδ, hh⟩
  rw [hval h hh, hw0 h, mul_zero, zero_mul] at hzero
  linarith [show 0 < h ^ 4 / (3 * (Real.sqrt (1 + h ^ 2) + h ^ 2)) by positivity]
end WitnessesAndErrata
end LagrangianMCV
end Papers.arxiv_2605_04660
end
