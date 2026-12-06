module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.ReferenceStates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Incoherence Domain Area Formulas and Analytic Regularity of $A(z)$

Analytic properties of the area shape function $A(z)$ ($C^1$ regularity on $[0, 1]$, derivative
formula including $A'(0) = 0$, strict monotonicity, and strict convexity), exact two-dimensional
Lebesgue areas of $\mathsf{CH}_{\ell, 0}^\complement(q_*^+)$ and
$\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)$, partial derivatives, threshold monotonicity,
and vanishing limits, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».areaShapeA_zero`, `areaShapeA_eq_poly`, `hasDerivAt_areaShapeA`,
  `deriv_areaShapeA`, `contDiffOn_areaShapeA`, `areaShapeA_strictMonoOn`,
  `areaShapeA_strictConvexOn`, `areaShapeA_pos`, `areaConst2_pos`: $C^1$ regularity,
  convexity, and monotonicity of $A(z)$ on $[0, 1]$.
* `Papers.«arxiv-2610.18242».volume_real_incoherenceLeftOne`, `areaConst1_eq`,
  `areaConst1_pos`, `volume_real_incoherenceLeftZero`: exact 2D Lebesgue measures of
  $\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)$ and
  $\mathsf{CH}_{\ell, 0}^\complement(q_*^+)$.
* `Papers.«arxiv-2610.18242».hasDerivAt_volume_real_incoherenceLeftOne_left`,
  `hasDerivAt_volume_real_incoherenceLeftOne_right`,
  `strictMonoOn_volume_real_incoherenceLeftOne_left`,
  `strictAntiOn_volume_real_incoherenceLeftOne_right`,
  `tendsto_volume_real_incoherenceLeftOne_zero`,
  `tendsto_volume_real_incoherenceLeftOne_atTop`: partial derivatives, monotonicity in $q_*^\pm$,
  and vanishing limits as $q_*^- \to 0^+$ and $q_*^+ \to +\infty$.

## Source correspondence

* `arXiv:2610.18242v1`, Section 5 (`\label{s:main}`): Proposition 5.4 (`\label{p:area}`,
  `\label{e:keeel}`, `\label{e:kkwj}`, `\label{e:A}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff

/-! ### Private analytic helpers -/

private def auxArg (z : ℝ) : ℝ := 1 - 27 * z ^ 2 / (2 * Real.exp 1 ^ 2)

private lemma auxArg_gt_neg_one {z : ℝ} (hz : |z| < 2 * Real.exp 1 / (3 * Real.sqrt 3)) :
    -1 < auxArg z := by
  have hsq : z ^ 2 < (2 * Real.exp 1 / (3 * Real.sqrt 3)) ^ 2 := by
    rw [← sq_abs z]; exact sq_lt_sq' (by linarith [abs_nonneg z]) hz
  have h3 : (3 * Real.sqrt 3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [div_pow, h3, lt_div_iff₀ (by norm_num : (0 : ℝ) < 27)] at hsq
  unfold auxArg
  linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.exp 1 ^ 2)).mpr (by nlinarith :
    27 * z ^ 2 < 2 * (2 * Real.exp 1 ^ 2))]

private lemma one_lt_auxLimit : (1 : ℝ) < 2 * Real.exp 1 / (3 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_lt_div (by positivity)]
  have hsq : (3 * Real.sqrt 3) ^ 2 < (2 * Real.exp 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow]; nlinarith [Real.exp_one_gt_d9]
  nlinarith [Real.exp_pos 1]

private lemma auxArg_le_one (z : ℝ) : auxArg z ≤ 1 := by
  unfold auxArg; linarith [show 0 ≤ 27 * z ^ 2 / (2 * Real.exp 1 ^ 2) by positivity]

private lemma integral_shockCurveZero {a ρ₀ R : ℝ} (hR : 0 ≤ R) :
    ∫ ρ in (0 : ℝ)..R, shockCurveZero a ρ₀ ρ =
      a * ((2 / 3) * Real.sqrt ρ₀ * R ^ ((3 : ℝ) / 2) -
        (2 / 5) * R ^ ((5 : ℝ) / 2) / Real.sqrt ρ₀) := by
  let G : ℝ → ℝ := fun ρ ↦ a * ((2 / 3) * Real.sqrt ρ₀ * ρ ^ ((3 : ℝ) / 2) -
    (2 / 5) * ρ ^ ((5 : ℝ) / 2) / Real.sqrt ρ₀)
  have hcont : ContinuousOn G (Icc 0 R) :=
    (continuous_const.mul ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).sub
      ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).div_const _))).continuousOn
  have hderiv : ∀ ρ ∈ Ioo 0 R, HasDerivAt G (shockCurveZero a ρ₀ ρ) ρ := fun ρ hρ ↦ by
    have hd3 := Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl hρ.1.ne')
    have hd5 := Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 2) (Or.inl hρ.1.ne')
    refine (((hd3.const_mul ((2 / 3) * Real.sqrt ρ₀)).sub
      ((hd5.const_mul (2 / 5)).div_const (Real.sqrt ρ₀))).const_mul a).congr_deriv ?_
    rw [shockCurveZero_def]
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, show (5 : ℝ) / 2 - 1 = 3 / 2 by norm_num]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont hderiv
    ((continuous_shockCurveZero a ρ₀).intervalIntegrable 0 R)]
  simp only [G, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0),
    Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0), mul_zero, zero_div, sub_zero]

/-! ### Analytic properties of $A(z)$ and exact incoherence areas -/

/-- At $z = 0$, the area shape function vanishes: $A(0) = 0$. -/
theorem areaShapeA_zero : areaShapeA 0 = 0 := by rw [areaShapeA_def, areaAuxS_zero]; ring

private lemma areaShapeA_eq_poly_of_lt {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 2 * Real.exp 1 / (3 * Real.sqrt 3)) :
    areaShapeA z = (2 / Real.sqrt 3) * areaAuxS z ^ 3 * (5 - 12 * areaAuxS z ^ 2) := by
  have harg : -1 < auxArg z ∧ auxArg z ≤ 1 :=
    ⟨auxArg_gt_neg_one (by rwa [abs_of_nonneg hz0]), auxArg_le_one z⟩
  have hnn := Real.arccos_nonneg (auxArg z)
  have halt : Real.arccos (auxArg z) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨harg.1.le, harg.2⟩ harg.1
  set φ := Real.arccos (auxArg z) / 6
  have hcos6 : Real.cos (6 * φ) = auxArg z := by
    rw [show 6 * φ = Real.arccos (auxArg z) by dsimp [φ]; ring, Real.cos_arccos harg.1.le harg.2]
  have hcos_dbl : Real.cos (6 * φ) = 1 - 2 * Real.sin (3 * φ) ^ 2 := by
    rw [show 6 * φ = 2 * (3 * φ) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hs3_nn : 0 ≤ Real.sin (3 * φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [φ]; linarith)
      (by dsimp [φ]; linarith [Real.pi_pos])
  have hsin_sq : Real.sin (3 * φ) ^ 2 = ((3 * Real.sqrt 3 / (2 * Real.exp 1)) * z) ^ 2 := by
    have h1 : 2 * Real.sin (3 * φ) ^ 2 = 27 * z ^ 2 / (2 * Real.exp 1 ^ 2) := by
      unfold auxArg at hcos6; linarith
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.exp_pos 1).ne'] at h1 ⊢; nlinarith
  have hsin3 : Real.sin (3 * φ) = (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z := by
    have : 0 ≤ (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z := by positivity
    nlinarith [sq_nonneg (Real.sin (3 * φ) - (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z)]
  have hcub : 3 * areaAuxS z - 4 * areaAuxS z ^ 3 = (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z := by
    have h3s : Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 := by
      rw [show 3 * φ = 2 * φ + φ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
      linear_combination (3 * Real.sin φ) * Real.cos_sq' φ
    rw [areaAuxS_def]; change 3 * Real.sin φ - 4 * Real.sin φ ^ 3 = _; linarith
  have h15 :
      (15 / Real.exp 1) * z = (10 / Real.sqrt 3) * (3 * areaAuxS z - 4 * areaAuxS z ^ 3) := by
    rw [hcub]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [(Real.exp_pos 1).ne']; nlinarith
  rw [areaShapeA_def, h15]; ring

/-- Polynomial representation $A(z) = \frac{2}{\sqrt{3}} S(z)^3 (5 - 12 S(z)^2)$ on $[0, 1]$. -/
theorem areaShapeA_eq_poly {z : ℝ} (hz : z ∈ Icc 0 1) :
    areaShapeA z = (2 / Real.sqrt 3) * areaAuxS z ^ 3 * (5 - 12 * areaAuxS z ^ 2) :=
  areaShapeA_eq_poly_of_lt hz.1 (lt_of_le_of_lt hz.2 one_lt_auxLimit)

private lemma continuous_areaAuxS : Continuous areaAuxS := by
  have hEq : areaAuxS = fun x ↦ Real.sin (Real.arccos (auxArg x) / 6) := by
    ext x; rw [areaAuxS_def]; rfl
  rw [hEq]
  exact Real.continuous_sin.comp
    ((Real.continuous_arccos.comp (by unfold auxArg; fun_prop)).div_const 6)

private lemma areaAuxS_le_linear {z : ℝ} (hz : |z| ≤ 1) :
    areaAuxS z ≤ (3 * Real.sqrt 3 / (4 * Real.exp 1)) * |z| := by
  have hsym : areaAuxS z = areaAuxS |z| := by rw [areaAuxS_def, areaAuxS_def, sq_abs]
  rw [hsym]
  have hcub := areaAuxS_cubic_identity ⟨abs_nonneg z, hz⟩
  have hs := areaAuxS_mem_Ico ⟨abs_nonneg z, hz⟩
  have hsq : areaAuxS |z| ^ 2 < 1 / 4 := by
    have := sq_lt_sq' (by linarith [hs.1]) hs.2; linarith
  have h1 : 2 * areaAuxS |z| ≤ 3 * areaAuxS |z| - 4 * areaAuxS |z| ^ 3 := by nlinarith [hs.1]
  rw [hcub] at h1
  linarith [show (3 * Real.sqrt 3 / (2 * Real.exp 1)) * |z| =
    2 * ((3 * Real.sqrt 3 / (4 * Real.exp 1)) * |z|) by ring]

private lemma hasDerivAt_areaAuxS_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    HasDerivAt areaAuxS ((Real.sqrt 3 / (2 * Real.exp 1)) / (1 - 4 * areaAuxS z ^ 2)) z := by
  have hlim : z < 2 * Real.exp 1 / (3 * Real.sqrt 3) := lt_of_le_of_lt hz1 one_lt_auxLimit
  have hgt : -1 < auxArg z := auxArg_gt_neg_one (by rwa [abs_of_pos hz0])
  have hlt : auxArg z < 1 := by
    unfold auxArg; linarith [show 0 < 27 * z ^ 2 / (2 * Real.exp 1 ^ 2) by positivity]
  have hs_diff : DifferentiableAt ℝ areaAuxS z := by
    have hEq : areaAuxS = fun x ↦ Real.sin (Real.arccos (auxArg x) / 6) := by
      ext x; rw [areaAuxS_def]; rfl
    rw [hEq]
    have hd : DifferentiableAt ℝ auxArg z := by unfold auxArg; fun_prop
    exact Real.differentiableAt_sin.comp z
      (((Real.hasDerivAt_arccos hgt.ne' hlt.ne).differentiableAt.comp z hd).div_const 6)
  have hs_deriv := hs_diff.hasDerivAt
  have hcub_ev : (fun x ↦ 3 * areaAuxS x - 4 * areaAuxS x ^ 3) =ᶠ[𝓝 z]
      fun x ↦ (3 * Real.sqrt 3 / (2 * Real.exp 1)) * x := by
    rcases eq_or_lt_of_le hz1 with rfl | hz1'
    · filter_upwards [isOpen_Ioo.mem_nhds ⟨zero_lt_one, one_lt_auxLimit⟩] with x hx
      have harg : -1 < auxArg x ∧ auxArg x ≤ 1 :=
        ⟨auxArg_gt_neg_one (by rw [abs_of_pos hx.1]; exact hx.2), auxArg_le_one x⟩
      have hnn := Real.arccos_nonneg (auxArg x)
      have halt : Real.arccos (auxArg x) < Real.pi := by
        rw [← Real.arccos_neg_one]
        exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨harg.1.le, harg.2⟩ harg.1
      set φ := Real.arccos (auxArg x) / 6
      have hcos6 : Real.cos (6 * φ) = auxArg x := by
        rw [show 6 * φ = Real.arccos (auxArg x) by dsimp [φ]; ring,
          Real.cos_arccos harg.1.le harg.2]
      have hcos_dbl : Real.cos (6 * φ) = 1 - 2 * Real.sin (3 * φ) ^ 2 := by
        rw [show 6 * φ = 2 * (3 * φ) by ring, Real.cos_two_mul', Real.cos_sq']; ring
      have hs3_nn : 0 ≤ Real.sin (3 * φ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [φ]; linarith)
          (by dsimp [φ]; linarith [Real.pi_pos])
      have hsin_sq : Real.sin (3 * φ) ^ 2 = ((3 * Real.sqrt 3 / (2 * Real.exp 1)) * x) ^ 2 := by
        have h1 : 2 * Real.sin (3 * φ) ^ 2 = 27 * x ^ 2 / (2 * Real.exp 1 ^ 2) := by
          unfold auxArg at hcos6; linarith
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        field_simp [(Real.exp_pos 1).ne'] at h1 ⊢; nlinarith
      have hsin3 : Real.sin (3 * φ) = (3 * Real.sqrt 3 / (2 * Real.exp 1)) * x := by
        have : 0 ≤ (3 * Real.sqrt 3 / (2 * Real.exp 1)) * x := by
          have := hx.1.le; positivity
        nlinarith [sq_nonneg (Real.sin (3 * φ) - (3 * Real.sqrt 3 / (2 * Real.exp 1)) * x)]
      have h3s : Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 := by
        rw [show 3 * φ = 2 * φ + φ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
        linear_combination (3 * Real.sin φ) * Real.cos_sq' φ
      rw [areaAuxS_def]; change 3 * Real.sin φ - 4 * Real.sin φ ^ 3 = _; linarith
    · filter_upwards [isOpen_Ioo.mem_nhds ⟨hz0, hz1'⟩] with x hx
      exact areaAuxS_cubic_identity ⟨hx.1.le, hx.2.le⟩
  have hleft : HasDerivAt (fun x ↦ 3 * areaAuxS x - 4 * areaAuxS x ^ 3)
      ((3 - 12 * areaAuxS z ^ 2) * deriv areaAuxS z) z := by
    convert (hs_deriv.const_mul 3).sub ((hs_deriv.pow 3).const_mul 4) using 1; ring
  have hright : HasDerivAt (fun x ↦ (3 * Real.sqrt 3 / (2 * Real.exp 1)) * x)
      (3 * Real.sqrt 3 / (2 * Real.exp 1)) z := by
    simpa using (hasDerivAt_id z).const_mul (3 * Real.sqrt 3 / (2 * Real.exp 1))
  have heq := (hleft.congr_of_eventuallyEq hcub_ev.symm).unique hright
  have hs_mem := areaAuxS_mem_Ico ⟨hz0.le, hz1⟩
  have hden : 0 < 1 - 4 * areaAuxS z ^ 2 := by
    have := sq_lt_sq' (by linarith [hs_mem.1]) hs_mem.2; linarith
  have hval : deriv areaAuxS z = (Real.sqrt 3 / (2 * Real.exp 1)) / (1 - 4 * areaAuxS z ^ 2) := by
    rw [eq_div_iff hden.ne']; linear_combination heq / 3
  rwa [hval] at hs_deriv

/-- The area shape function $A$ is differentiable at every $z \in [0, 1]$ with derivative
$A'(z) = \frac{15}{e} S(z)^2$ (including two-sided derivative $A'(0) = 0$ at $z = 0$). -/
theorem hasDerivAt_areaShapeA {z : ℝ} (hz : z ∈ Icc 0 1) :
    HasDerivAt areaShapeA ((15 / Real.exp 1) * areaAuxS z ^ 2) z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · rw [areaAuxS_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    set M := 16 / Real.sqrt 3 + 20 / Real.sqrt 3 + 15 / Real.exp 1
    set K := (3 * Real.sqrt 3 / (4 * Real.exp 1)) ^ 2 * M
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (areaShapeA (0 + t) - areaShapeA 0)‖ ≤ K * |t| := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩ :
        Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ)), self_mem_nhdsWithin] with t ht ht0
      have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      have hs_mem : areaAuxS t ∈ Ico 0 (1 / 2) := by
        rw [areaAuxS_def, ← sq_abs t, ← areaAuxS_def]; exact areaAuxS_mem_Ico ⟨abs_nonneg t, habs⟩
      have hbr : |(16 / Real.sqrt 3) * areaAuxS t ^ 3 - (20 / Real.sqrt 3) * areaAuxS t +
          (15 / Real.exp 1) * t| ≤ M := by
        have h1 : |(16 / Real.sqrt 3) * areaAuxS t ^ 3| ≤ 16 / Real.sqrt 3 := by
          rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (pow_nonneg hs_mem.1 3)]
          exact mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ hs_mem.1 (by linarith [hs_mem.2]))
        have h2 : |(20 / Real.sqrt 3) * areaAuxS t| ≤ 20 / Real.sqrt 3 := by
          rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg hs_mem.1]
          exact mul_le_of_le_one_right (by positivity) (by linarith [hs_mem.2])
        have h3 : |(15 / Real.exp 1) * t| ≤ 15 / Real.exp 1 := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) habs
        have htri1 := abs_add_le
          ((16 / Real.sqrt 3) * areaAuxS t ^ 3 - (20 / Real.sqrt 3) * areaAuxS t)
          ((15 / Real.exp 1) * t)
        have htri2 := abs_sub ((16 / Real.sqrt 3) * areaAuxS t ^ 3)
          ((20 / Real.sqrt 3) * areaAuxS t)
        dsimp only [M]; linarith
      rw [zero_add, areaShapeA_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        areaShapeA_def, abs_mul, abs_of_nonneg (sq_nonneg (areaAuxS t))]
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have hs2 : areaAuxS t ^ 2 ≤ (3 * Real.sqrt 3 / (4 * Real.exp 1)) ^ 2 * |t| ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hs_mem.1 (areaAuxS_le_linear habs) 2
      have hM : 0 ≤ M := by positivity
      calc |t|⁻¹ * (areaAuxS t ^ 2 * |(16 / Real.sqrt 3) * areaAuxS t ^ 3 -
              (20 / Real.sqrt 3) * areaAuxS t + (15 / Real.exp 1) * t|)
          ≤ |t|⁻¹ * (((3 * Real.sqrt 3 / (4 * Real.exp 1)) ^ 2 * |t| ^ 2) * M) := by gcongr
        _ = K * |t| := by dsimp only [K]; field_simp [ht_pos.ne']
    have hc : Continuous (fun t : ℝ ↦ K * |t|) := by fun_prop
    have hzero : Tendsto (fun t : ℝ ↦ K * |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact squeeze_zero_norm' hbound hzero
  · have hs_d := hasDerivAt_areaAuxS_pos hz_pos hz.2
    have hpoly_diff : HasDerivAt
        (fun x ↦ (2 / Real.sqrt 3) * areaAuxS x ^ 3 * (5 - 12 * areaAuxS x ^ 2))
        ((15 / Real.exp 1) * areaAuxS z ^ 2) z := by
      have h1 := (hs_d.pow 3).const_mul (2 / Real.sqrt 3)
      have h2 := (hasDerivAt_const z (5 : ℝ)).sub ((hs_d.pow 2).const_mul 12)
      refine (h1.mul h2).congr_deriv ?_
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      change 2 / Real.sqrt 3 * (3 * areaAuxS z ^ 2 *
          (Real.sqrt 3 / (2 * Real.exp 1) / (1 - 4 * areaAuxS z ^ 2))) * (5 - 12 * areaAuxS z ^ 2) +
        2 / Real.sqrt 3 * areaAuxS z ^ 3 * (0 - 12 * (2 * areaAuxS z *
          (Real.sqrt 3 / (2 * Real.exp 1) / (1 - 4 * areaAuxS z ^ 2)))) =
        (15 / Real.exp 1) * areaAuxS z ^ 2
      have hs_mem := areaAuxS_mem_Ico hz
      have hden : 1 - 4 * areaAuxS z ^ 2 ≠ 0 := by
        have := sq_lt_sq' (by linarith [hs_mem.1]) hs_mem.2; linarith
      have hden' : 1 - areaAuxS z ^ 2 * 4 ≠ 0 := fun h ↦ hden (by linarith)
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [(Real.exp_pos 1).ne', hden, hden', hs3]; ring
    have hev : areaShapeA =ᶠ[𝓝 z]
        fun x ↦ (2 / Real.sqrt 3) * areaAuxS x ^ 3 * (5 - 12 * areaAuxS x ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        ⟨hz_pos, lt_of_le_of_lt hz.2 one_lt_auxLimit⟩] with x hx
      exact areaShapeA_eq_poly_of_lt hx.1.le hx.2
    exact hpoly_diff.congr_of_eventuallyEq hev

/-- Explicit formula for the derivative $A'(z) = \frac{15}{e} S(z)^2$ on $[0, 1]$. -/
theorem deriv_areaShapeA {z : ℝ} (hz : z ∈ Icc 0 1) :
    deriv areaShapeA z = (15 / Real.exp 1) * areaAuxS z ^ 2 :=
  (hasDerivAt_areaShapeA hz).deriv

/-- The area shape function $A$ is continuously differentiable ($C^1$) on $[0, 1]$. -/
theorem contDiffOn_areaShapeA : ContDiffOn ℝ 1 areaShapeA (Icc 0 1) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  change ContDiffOn ℝ ((1 : ℕ) : ℕ∞ω) areaShapeA (Icc 0 1)
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hud]
  have hdiff : DifferentiableOn ℝ areaShapeA (Icc 0 1) := fun z hz ↦
    (hasDerivAt_areaShapeA hz).differentiableAt.differentiableWithinAt
  have hcontS := continuous_areaAuxS
  have hderiv_eq : EqOn (derivWithin areaShapeA (Icc 0 1))
      (fun z ↦ (15 / Real.exp 1) * areaAuxS z ^ 2) (Icc 0 1) := fun z hz ↦
    (hasDerivAt_areaShapeA hz).hasDerivWithinAt.derivWithin (hud z hz)
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · interval_cases m
    · simpa using hdiff.continuousOn
    · rw [iteratedDerivWithin_one]
      exact (Continuous.continuousOn (by fun_prop)).congr hderiv_eq
  · interval_cases m; simpa using hdiff

/-- The area shape function $A$ is strictly increasing on $[0, 1]$. -/
theorem areaShapeA_strictMonoOn : StrictMonoOn areaShapeA (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) contDiffOn_areaShapeA.continuousOn
  intro z hz; rw [interior_Icc] at hz; rw [deriv_areaShapeA ⟨hz.1.le, hz.2.le⟩]
  have hs := areaAuxS_pos ⟨hz.1, hz.2.le⟩; positivity

/-- The area shape function $A$ is strictly convex on $[0, 1]$. -/
theorem areaShapeA_strictConvexOn : StrictConvexOn ℝ (Icc 0 1) areaShapeA := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) contDiffOn_areaShapeA.continuousOn
  rw [interior_Icc]; intro x hx y hy hxy
  rw [deriv_areaShapeA ⟨hx.1.le, hx.2.le⟩, deriv_areaShapeA ⟨hy.1.le, hy.2.le⟩]
  have hsx := areaAuxS_pos ⟨hx.1, hx.2.le⟩
  have hlt := areaAuxS_strictMonoOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy
  exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hlt) (by positivity)

/-- On $(0, 1]$, the area shape function is strictly positive. -/
theorem areaShapeA_pos {z : ℝ} (hz : z ∈ Ioc 0 1) : 0 < areaShapeA z := by
  rw [← areaShapeA_zero]; exact areaShapeA_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hz.1.le, hz.2⟩ hz.1

/-- The dimensionless constant $C_2 = 4 e^2 / 45$ is strictly positive. -/
theorem areaConst2_pos : 0 < areaConst2 := by rw [areaConst2_def]; positivity

private lemma volume_regionBetween_shockCurveZero {a q qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hle : q ≤ qStarPlus) :
    let ρ₀ := Real.exp 1 * qStarPlus / a
    let R := ρ₀ * ((4 / 3) * areaAuxS (q / qStarPlus) ^ 2)
    volume.real (regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus))
      (fun _ ↦ q) (Ioo 0 R)) =
      (areaConst2 / a) * areaShapeA (q / qStarPlus) * qStarPlus ^ 2 := by
  intro ρ₀ R
  have hqp : 0 < qStarPlus := lt_of_lt_of_le hq hle
  have hρ₀ : 0 < ρ₀ := by positivity
  have hz : q / qStarPlus ∈ Ioc 0 1 := ⟨div_pos hq hqp, (div_le_one hqp).mpr hle⟩
  have hs_pos := areaAuxS_pos hz
  have hs_mem := areaAuxS_mem_Ico ⟨hz.1.le, hz.2⟩
  have hr_pos : 0 < (4 / 3) * areaAuxS (q / qStarPlus) ^ 2 := by positivity
  have hr_lt3 : (4 / 3) * areaAuxS (q / qStarPlus) ^ 2 < 1 / 3 := by
    have := sq_lt_sq' (by linarith [hs_mem.1]) hs_mem.2; linarith
  have hR_pos : 0 < R := mul_pos hρ₀ hr_pos
  have hR_lt : R < ρ₀ := by dsimp only [R]; exact (mul_lt_iff_lt_one_right hρ₀).mpr (by linarith)
  have hu0 : uStarZeroPlus a qStarPlus = (ρ₀, 0) :=
    Prod.ext (by rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hqp]) (by rw [uStarZeroPlus_snd])
  have hreg_eq : regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus))
      (fun _ ↦ q) (Ioo 0 R) = regionBetween (shockCurveZero a ρ₀) (fun _ ↦ q) (Ioo 0 R) := by
    ext ⟨ρ, y⟩; simp only [regionBetween, mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩
    · rw [hu0, backwardLaxCurve_uStarZeroPlus_eq_shockCurveZero hρ₀ h1 (lt_trans h2 hR_lt)] at h3
      exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rw [hu0, backwardLaxCurve_uStarZeroPlus_eq_shockCurveZero hρ₀ h1 (lt_trans h2 hR_lt)]
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  have hle_on : ∀ ρ ∈ Ioo 0 R, shockCurveZero a ρ₀ ρ ≤ q := fun ρ hρ ↦ by
    rw [← backwardLaxCurve_uStarZeroPlus_eq_shockCurveZero hρ₀ hρ.1 (lt_trans hρ.2 hR_lt),
      backwardLaxCurve_uStarZeroPlus_eq_reduced hρ₀ hρ.1 (lt_trans hρ.2 hR_lt)]
    have hlt_r : ρ / ρ₀ < (4 / 3) * areaAuxS (q / qStarPlus) ^ 2 :=
      (div_lt_iff₀ hρ₀).mpr (by simpa [R, mul_comm] using hρ.2)
    have hmono := shockReduced_strictMonoOn ⟨(div_pos hρ.1 hρ₀).le, by linarith⟩
      ⟨hr_pos.le, hr_lt3.le⟩ hlt_r
    rw [shockReduced_root_eq ⟨hz.1.le, hz.2⟩] at hmono
    have hmul := mul_lt_mul_of_pos_left hmono (by positivity : 0 < a * ρ₀)
    have hrhs : a * ρ₀ * (q / qStarPlus / Real.exp 1) = q := by
      dsimp only [ρ₀]; field_simp [ha.ne', hqp.ne', (Real.exp_pos 1).ne']
    linarith
  have hcont_f := continuous_shockCurveZero a ρ₀
  have hf_int : IntegrableOn (shockCurveZero a ρ₀) (Ioo 0 R) volume :=
    hcont_f.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg_int : IntegrableOn (fun _ : ℝ ↦ q) (Ioo 0 R) volume :=
    continuous_const.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hvol : volume (regionBetween (shockCurveZero a ρ₀) (fun _ ↦ q) (Ioo 0 R)) =
      ENNReal.ofReal (∫ ρ in Ioo 0 R, (q - shockCurveZero a ρ₀ ρ)) := by
    rw [Measure.volume_eq_prod]
    simpa [Pi.sub_apply] using
      volume_regionBetween_eq_integral hf_int hg_int measurableSet_Ioo hle_on
  have hint_nn : 0 ≤ ∫ ρ in Ioo 0 R, (q - shockCurveZero a ρ₀ ρ) :=
    setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ by linarith [hle_on ρ hρ]
  rw [hreg_eq, measureReal_def, hvol, ENNReal.toReal_ofReal hint_nn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 R)
      (hcont_f.intervalIntegrable 0 R),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_shockCurveZero hR_pos.le]
  set s := areaAuxS (q / qStarPlus)
  have hR_rpow32 : R ^ ((3 : ℝ) / 2) =
      ρ₀ * Real.sqrt ρ₀ * ((4 / 3) * s ^ 2) * ((2 / Real.sqrt 3) * s) := by
    have hsqrt_r : Real.sqrt ((4 / 3) * s ^ 2) = (2 / Real.sqrt 3) * s := by
      have : (4 / 3 : ℝ) * s ^ 2 = ((2 / Real.sqrt 3) * s) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hR_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, show R = ρ₀ * ((4 / 3) * s ^ 2) from rfl,
      Real.sqrt_mul hρ₀.le, hsqrt_r]; ring
  have hR_rpow52 : R ^ ((5 : ℝ) / 2) =
      ρ₀ ^ 2 * Real.sqrt ρ₀ * ((4 / 3) * s ^ 2) ^ 2 * ((2 / Real.sqrt 3) * s) := by
    rw [show (5 : ℝ) / 2 = 1 + (3 : ℝ) / 2 by norm_num, Real.rpow_add hR_pos, Real.rpow_one,
      hR_rpow32]; dsimp only [R]; ring
  rw [hR_rpow32, hR_rpow52, areaConst2_def, areaShapeA_def]
  have hs0 : Real.sqrt ρ₀ ≠ 0 := (Real.sqrt_pos.mpr hρ₀).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hstep : R * q - a * ((2 / 3) * Real.sqrt ρ₀ *
        (ρ₀ * Real.sqrt ρ₀ * ((4 / 3) * s ^ 2) * ((2 / Real.sqrt 3) * s)) -
      (2 / 5) * (ρ₀ ^ 2 * Real.sqrt ρ₀ * ((4 / 3) * s ^ 2) ^ 2 * ((2 / Real.sqrt 3) * s)) /
        Real.sqrt ρ₀) =
      R * q - a * ρ₀ ^ 2 * ((4 / 3) * s ^ 2) * ((2 / Real.sqrt 3) * s) *
        (2 / 3 - (2 / 5) * ((4 / 3) * s ^ 2)) := by
    field_simp; rw [Real.sq_sqrt hρ₀.le]; ring
  rw [hstep]; dsimp only [R, ρ₀]
  field_simp [(Real.exp_pos 1).ne', ha.ne', hqp.ne']; ring

/-- Exact two-dimensional Lebesgue measure of $\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)$
for $0 \le q_*^- \le q_*^+$ and $q_*^+ > 0$. -/
theorem volume_real_incoherenceLeftOne {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 ≤ qStarMinus) (hle : qStarMinus ≤ qStarPlus) (hqp : 0 < qStarPlus) :
    volume.real (incoherenceLeftOne a qStarMinus qStarPlus) =
      (areaConst2 / a) * areaShapeA (qStarMinus / qStarPlus) * qStarPlus ^ 2 := by
  rcases eq_or_lt_of_le hqm with rfl | hqm_pos
  · rw [incoherenceLeftOne_zero ha hqp, zero_div, areaShapeA_zero]; simp
  · have hset : incoherenceLeftOne a qStarMinus qStarPlus =
        regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus)) (fun _ ↦ qStarMinus)
          (Ioo 0 ((Real.exp 1 * qStarPlus / a) *
            ((4 / 3) * areaAuxS (qStarMinus / qStarPlus) ^ 2))) := by
      ext u
      simp only [mem_incoherenceLeftOne_iff, regionBetween, mem_ofPred_eq, mem_Ioo,
        uStarA0MinusRho_eq ha hqm_pos hle]
      tauto
    rw [hset]; exact volume_regionBetween_shockCurveZero ha hqm_pos hle

/-- Relation $C_1 = C_2 A(1)$ between the two dimensionless area constants. -/
theorem areaConst1_eq : areaConst1 = areaConst2 * areaShapeA 1 := by
  set s := areaAuxS 1
  have hs_pos : 0 < s := areaAuxS_pos ⟨zero_lt_one, le_rfl⟩
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hsqrt_k : Real.sqrt kappaConst = Real.sqrt 3 / (2 * Real.sqrt (Real.exp 1) * s) := by
    rw [kappaConst_def]
    have h1 : 1 / (Real.exp 1 * ((4 / 3 : ℝ) * s ^ 2)) =
        (Real.sqrt 3 / (2 * Real.sqrt (Real.exp 1) * s)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt he.le]
      field_simp [he.ne', hs_pos.ne']; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [areaConst1_def, areaConst2_def, areaShapeA_def, hsqrt_k, kappaConst_def]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hse : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  field_simp [hs_pos.ne', he.ne']; rw [Real.sq_sqrt he.le]; ring

/-- The dimensionless constant $C_1$ is strictly positive. -/
theorem areaConst1_pos : 0 < areaConst1 := by
  rw [areaConst1_eq]; exact mul_pos areaConst2_pos (areaShapeA_pos ⟨zero_lt_one, le_rfl⟩)

/-- Exact two-dimensional Lebesgue measure of $\mathsf{CH}_{\ell, 0}^\complement(q_*^+)$. -/
theorem volume_real_incoherenceLeftZero {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    volume.real (incoherenceLeftZero a qStarPlus) = (areaConst1 / a) * qStarPlus ^ 2 := by
  set R := (Real.exp 1 * qStarPlus / a) * ((4 / 3) * areaAuxS 1 ^ 2)
  have hR_eq : uStarA0PlusRho a qStarPlus = R := by
    rw [uStarA0PlusRho_eq ha hq, kappaConst_def]
    have hs1 : areaAuxS 1 ≠ 0 := (areaAuxS_pos ⟨zero_lt_one, le_rfl⟩).ne'
    dsimp only [R]; field_simp [(Real.exp_pos 1).ne', ha.ne']
  have hreg_sub : regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus))
      (fun _ ↦ qStarPlus) (Ioo 0 R) ⊆ incoherenceLeftZero a qStarPlus := by
    rintro u ⟨⟨h1, h2⟩, h3, h4⟩
    rw [mem_incoherenceLeftZero_iff]; exact ⟨h1, hR_eq.symm ▸ h2, h3, h4.le⟩
  have hdiff_sub : incoherenceLeftZero a qStarPlus ⊆
      regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus)) (fun _ ↦ qStarPlus)
        (Ioo 0 R) ∪ (Ioo 0 R ×ˢ ({qStarPlus} : Set ℝ)) := fun u hu ↦ by
    rw [mem_incoherenceLeftZero_iff] at hu
    rcases eq_or_lt_of_le hu.2.2.2 with hEq | hlt
    · exact Or.inr ⟨⟨hu.1, hR_eq ▸ hu.2.1⟩, mem_singleton_iff.mpr hEq⟩
    · exact Or.inl ⟨⟨hu.1, hR_eq ▸ hu.2.1⟩, hu.2.2.1, hlt⟩
  have hnull : volume (Ioo 0 R ×ˢ ({qStarPlus} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hvol_eq : volume (incoherenceLeftZero a qStarPlus) =
      volume (regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus))
        (fun _ ↦ qStarPlus) (Ioo 0 R)) := by
    refine le_antisymm ?_ (measure_mono hreg_sub)
    calc volume (incoherenceLeftZero a qStarPlus)
        ≤ volume (regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus))
            (fun _ ↦ qStarPlus) (Ioo 0 R) ∪ (Ioo 0 R ×ˢ ({qStarPlus} : Set ℝ))) :=
          measure_mono hdiff_sub
      _ ≤ volume (regionBetween (backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus))
            (fun _ ↦ qStarPlus) (Ioo 0 R)) + volume (Ioo 0 R ×ˢ ({qStarPlus} : Set ℝ)) :=
          measure_union_le _ _
      _ = _ := by rw [hnull, add_zero]
  rw [measureReal_def, hvol_eq, ← measureReal_def]
  have hmain := volume_regionBetween_shockCurveZero ha hq le_rfl
  rw [div_self hq.ne'] at hmain; rw [hmain, areaConst1_eq]; ring

/-- Partial derivative of $|\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)|$ with respect to
$q_*^-$ for $0 < q_*^- < q_*^+$. -/
theorem hasDerivAt_volume_real_incoherenceLeftOne_left {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hlt : qStarMinus < qStarPlus) :
    HasDerivAt (fun q ↦ volume.real (incoherenceLeftOne a q qStarPlus))
      ((4 * Real.exp 1 / (3 * a)) * qStarPlus * areaAuxS (qStarMinus / qStarPlus) ^ 2)
      qStarMinus := by
  have hqp : 0 < qStarPlus := lt_trans hqm hlt
  have hev : (fun q ↦ volume.real (incoherenceLeftOne a q qStarPlus)) =ᶠ[𝓝 qStarMinus]
      fun q ↦ (areaConst2 / a) * areaShapeA (q / qStarPlus) * qStarPlus ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hqm, hlt⟩] with q hq
    exact volume_real_incoherenceLeftOne ha hq.1.le hq.2.le hqp
  have hA := (hasDerivAt_areaShapeA ⟨(div_pos hqm hqp).le, (div_le_one hqp).mpr hlt.le⟩).comp
    qStarMinus ((hasDerivAt_id qStarMinus).div_const qStarPlus)
  refine (((hA.const_mul (areaConst2 / a)).mul_const (qStarPlus ^ 2)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [areaConst2_def]; field_simp [(Real.exp_pos 1).ne', ha.ne', hqp.ne']; ring

/-- Partial derivative of $|\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)|$ with respect to
$q_*^+$ for $0 < q_*^- < q_*^+$. -/
theorem hasDerivAt_volume_real_incoherenceLeftOne_right {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hlt : qStarMinus < qStarPlus) :
    HasDerivAt (fun q ↦ volume.real (incoherenceLeftOne a qStarMinus q))
      (-(4 * Real.exp 1 / (135 * a)) * qStarPlus * areaAuxS (qStarMinus / qStarPlus) ^ 2 *
        (16 * Real.sqrt 3 * Real.exp 1 * areaAuxS (qStarMinus / qStarPlus) -
          9 * (qStarMinus / qStarPlus))) qStarPlus := by
  have hqp : 0 < qStarPlus := lt_trans hqm hlt
  have hev : (fun q ↦ volume.real (incoherenceLeftOne a qStarMinus q)) =ᶠ[𝓝 qStarPlus]
      fun q ↦ (areaConst2 / a) * areaShapeA (qStarMinus / q) * q ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hlt] with q hq
    exact volume_real_incoherenceLeftOne ha hqm.le hq.le (lt_trans hqm hq)
  set z := qStarMinus / qStarPlus
  have hz : z ∈ Icc 0 1 := ⟨(div_pos hqm hqp).le, (div_le_one hqp).mpr hlt.le⟩
  have hdiv : HasDerivAt (fun q : ℝ ↦ qStarMinus / q) (-qStarMinus / qStarPlus ^ 2) qStarPlus := by
    convert (hasDerivAt_inv hqp.ne').const_mul qStarMinus using 1
    · ext q; ring
    · ring
  have hprod := (((hasDerivAt_areaShapeA hz).comp qStarPlus hdiv).const_mul (areaConst2 / a)).mul
    ((hasDerivAt_id qStarPlus).pow 2)
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, mul_one]
  change (areaConst2 / a) * ((15 / Real.exp 1) * areaAuxS z ^ 2 * (-qStarMinus / qStarPlus ^ 2)) *
      qStarPlus ^ 2 + (areaConst2 / a) * areaShapeA z * (2 * qStarPlus) =
    -(4 * Real.exp 1 / (135 * a)) * qStarPlus * areaAuxS z ^ 2 *
      (16 * Real.sqrt 3 * Real.exp 1 * areaAuxS z - 9 * z)
  rw [areaShapeA_eq_poly hz, areaConst2_def]
  have hcub := areaAuxS_cubic_identity hz
  set s := areaAuxS z
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hqm_eq : qStarMinus = z * qStarPlus := by dsimp [z]; field_simp [hqp.ne']
  have hz_eq : z = (2 * Real.exp 1 / (3 * Real.sqrt 3)) * (3 * s - 4 * s ^ 3) := by
    rw [hcub]; field_simp [(Real.exp_pos 1).ne', hs3]
  rw [hqm_eq, hz_eq]
  field_simp [(Real.exp_pos 1).ne', ha.ne', hqp.ne', hs3]; rw [hsq3]; ring

/-- Strict monotonicity of $q_*^- \mapsto |\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)|$ on
$[0, q_*]$ for $0 < q_* \le q_*^+$. -/
theorem strictMonoOn_volume_real_incoherenceLeftOne_left {a qStar qStarPlus : ℝ}
    (ha : 0 < a) (hq : 0 < qStar) (hle : qStar ≤ qStarPlus) :
    StrictMonoOn (fun qStarMinus ↦ volume.real (incoherenceLeftOne a qStarMinus qStarPlus))
      (Icc 0 qStar) := by
  have hqp : 0 < qStarPlus := lt_of_lt_of_le hq hle
  intro x hx y hy hxy
  change volume.real (incoherenceLeftOne a x qStarPlus) <
    volume.real (incoherenceLeftOne a y qStarPlus)
  rw [volume_real_incoherenceLeftOne ha hx.1 (le_trans hx.2 hle) hqp,
    volume_real_incoherenceLeftOne ha hy.1 (le_trans hy.2 hle) hqp]
  have hlt := areaShapeA_strictMonoOn
    ⟨div_nonneg hx.1 hqp.le, (div_le_one hqp).mpr (le_trans hx.2 hle)⟩
    ⟨div_nonneg hy.1 hqp.le, (div_le_one hqp).mpr (le_trans hy.2 hle)⟩
    (div_lt_div_of_pos_right hxy hqp)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (div_pos areaConst2_pos ha))
    (sq_pos_of_pos hqp)

/-- Strict antitonicity of $q_*^+ \mapsto |\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)|$ on
$[q_*, +\infty)$ for $0 < q_*^- \le q_*$. -/
theorem strictAntiOn_volume_real_incoherenceLeftOne_right {a qStarMinus qStar : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hle : qStarMinus ≤ qStar) :
    StrictAntiOn (fun qStarPlus ↦ volume.real (incoherenceLeftOne a qStarMinus qStarPlus))
      (Ici qStar) := by
  have hq : 0 < qStar := lt_of_lt_of_le hqm hle
  have hcont : ContinuousOn
      (fun q ↦ volume.real (incoherenceLeftOne a qStarMinus q)) (Ici qStar) := by
    refine ContinuousOn.congr ?_ fun q hq_mem ↦
      volume_real_incoherenceLeftOne ha hqm.le (le_trans hle hq_mem) (lt_of_lt_of_le hq hq_mem)
    have hcontA : ContinuousOn (fun q ↦ areaShapeA (qStarMinus / q)) (Ici qStar) :=
      contDiffOn_areaShapeA.continuousOn.comp
        (continuousOn_const.div continuousOn_id fun q hq_mem ↦ (lt_of_lt_of_le hq hq_mem).ne')
        fun q hq_mem ↦
          ⟨(div_pos hqm (lt_of_lt_of_le hq hq_mem)).le,
            (div_le_one (lt_of_lt_of_le hq hq_mem)).mpr (le_trans hle hq_mem)⟩
    exact (continuousOn_const.mul hcontA).mul (continuousOn_id.pow 2)
  apply strictAntiOn_of_deriv_neg (convex_Ici qStar) hcont
  intro q hq_int; rw [interior_Ici] at hq_int
  have hlt : qStarMinus < q := lt_of_le_of_lt hle hq_int
  have hqp : 0 < q := lt_trans hqm hlt
  rw [(hasDerivAt_volume_real_incoherenceLeftOne_right ha hqm hlt).deriv]
  set z := qStarMinus / q
  have hz : z ∈ Ioc 0 1 := ⟨div_pos hqm hqp, (div_le_one hqp).mpr hlt.le⟩
  have hs_pos := areaAuxS_pos hz
  have hcub := areaAuxS_cubic_identity ⟨hz.1.le, hz.2⟩
  have hpos_factor : 0 < 16 * Real.sqrt 3 * Real.exp 1 * areaAuxS z - 9 * z := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h9z : 9 * z = 2 * Real.sqrt 3 * Real.exp 1 * (3 * areaAuxS z - 4 * areaAuxS z ^ 3) := by
      rw [hcub]; field_simp [(Real.exp_pos 1).ne']; rw [hsq3]; ring
    rw [h9z, show 16 * Real.sqrt 3 * Real.exp 1 * areaAuxS z -
        2 * Real.sqrt 3 * Real.exp 1 * (3 * areaAuxS z - 4 * areaAuxS z ^ 3) =
        2 * Real.sqrt 3 * Real.exp 1 * (5 * areaAuxS z + 4 * areaAuxS z ^ 3) by ring]
    positivity
  have hpre : 0 < (4 * Real.exp 1 / (135 * a)) * q * areaAuxS z ^ 2 := by positivity
  nlinarith

/-- Vanishing limit $\lim_{q_*^- \to 0^+} |\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)| = 0$. -/
theorem tendsto_volume_real_incoherenceLeftOne_zero {a qStarPlus : ℝ}
    (ha : 0 < a) (hqp : 0 < qStarPlus) :
    Tendsto (fun qStarMinus ↦ volume.real (incoherenceLeftOne a qStarMinus qStarPlus))
      (𝓝[Ioi 0] 0) (𝓝 0) := by
  have hev : (fun q ↦ volume.real (incoherenceLeftOne a q qStarPlus)) =ᶠ[𝓝[Ioi 0] 0]
      fun q ↦ (areaConst2 / a) * areaShapeA (q / qStarPlus) * qStarPlus ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hqp] with q hq
    exact volume_real_incoherenceLeftOne ha hq.1.le hq.2.le hqp
  refine Tendsto.congr' hev.symm ?_
  have hcontS := continuous_areaAuxS
  have hcontA : Continuous areaShapeA := by
    have hEq : areaShapeA = fun z ↦ areaAuxS z ^ 2 *
        ((16 / Real.sqrt 3) * areaAuxS z ^ 3 - (20 / Real.sqrt 3) * areaAuxS z +
          (15 / Real.exp 1) * z) := by ext z; exact areaShapeA_def z
    rw [hEq]; fun_prop
  have hcont : Continuous
      (fun q ↦ (areaConst2 / a) * areaShapeA (q / qStarPlus) * qStarPlus ^ 2) := by fun_prop
  have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [zero_div, areaShapeA_zero] using ht

/-- Vanishing limit
$\lim_{q_*^+ \to +\infty} |\mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)| = 0$. -/
theorem tendsto_volume_real_incoherenceLeftOne_atTop {a qStarMinus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) :
    Tendsto (fun qStarPlus ↦ volume.real (incoherenceLeftOne a qStarMinus qStarPlus))
      atTop (𝓝 0) := by
  let C := (areaConst2 / a) * (10 / Real.sqrt 3) *
    (3 * Real.sqrt 3 / (4 * Real.exp 1)) ^ 3 * qStarMinus ^ 3
  have hle_ev : ∀ᶠ q in atTop,
      volume.real (incoherenceLeftOne a qStarMinus q) ≤ C * q⁻¹ := by
    filter_upwards [eventually_ge_atTop qStarMinus] with q hq
    have hq_pos : 0 < q := lt_of_lt_of_le hqm hq
    rw [volume_real_incoherenceLeftOne ha hqm.le hq hq_pos]
    set z := qStarMinus / q
    have hz : z ∈ Icc 0 1 := ⟨(div_pos hqm hq_pos).le, (div_le_one hq_pos).mpr hq⟩
    have hs_mem := areaAuxS_mem_Ico hz
    have hs_lin : areaAuxS z ≤ (3 * Real.sqrt 3 / (4 * Real.exp 1)) * z := by
      have habs : |z| = z := abs_of_nonneg hz.1
      have := areaAuxS_le_linear (by rw [habs]; exact hz.2)
      rwa [habs] at this
    have hA_le : areaShapeA z ≤ (10 / Real.sqrt 3) * areaAuxS z ^ 3 := by
      rw [areaShapeA_eq_poly hz]
      have h1 : 0 ≤ (2 / Real.sqrt 3) * areaAuxS z ^ 3 :=
        mul_nonneg (by positivity) (pow_nonneg hs_mem.1 3)
      have h2 : 5 - 12 * areaAuxS z ^ 2 ≤ 5 := by nlinarith [sq_nonneg (areaAuxS z)]
      calc (2 / Real.sqrt 3) * areaAuxS z ^ 3 * (5 - 12 * areaAuxS z ^ 2)
          ≤ (2 / Real.sqrt 3) * areaAuxS z ^ 3 * 5 := mul_le_mul_of_nonneg_left h2 h1
        _ = (10 / Real.sqrt 3) * areaAuxS z ^ 3 := by ring
    have hs3_le : areaAuxS z ^ 3 ≤ (3 * Real.sqrt 3 / (4 * Real.exp 1)) ^ 3 * z ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hs_mem.1 hs_lin 3
    have hA_bound : areaShapeA z ≤
        (10 / Real.sqrt 3) * ((3 * Real.sqrt 3 / (4 * Real.exp 1)) ^ 3 * z ^ 3) :=
      le_trans hA_le (mul_le_mul_of_nonneg_left hs3_le (by positivity))
    have hc : 0 ≤ areaConst2 / a := (div_pos areaConst2_pos ha).le
    calc (areaConst2 / a) * areaShapeA z * q ^ 2
        ≤ (areaConst2 / a) *
            ((10 / Real.sqrt 3) * ((3 * Real.sqrt 3 / (4 * Real.exp 1)) ^ 3 * z ^ 3)) * q ^ 2 := by
          gcongr
      _ = C * q⁻¹ := by dsimp only [C, z]; field_simp [hq_pos.ne']
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hle_ev
    (by simpa using tendsto_inv_atTop_zero.const_mul C)

end Papers.arxiv_2610_18242

end
