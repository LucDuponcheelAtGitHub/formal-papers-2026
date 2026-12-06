module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_25535.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Overlap Fixed-Point Equation and Contraction Theory (Lemma 1)

Regularity and $1$-Lipschitz continuity of the scalar overlap map
$g(x) = \mathbb{E}[\mathrm{Tanh}(\sqrt{x}\,\xi)^2]$ via Gaussian integration by parts, Banach
contraction analysis of the vector fixed-point system $q^{(n)} = t S^{(n)} g(q^{(n)})$, complete
proof of **Lemma 1**, and the scalar high-temperature
fixed point $q = t g(q)$ used in Corollaries 3 and 4.

## Main declarations

- `Papers.arxiv_2604_25535.lipschitzWith_skOverlapFun`: global $1$-Lipschitz bound on
  `skOverlapFun h`.
- `Papers.arxiv_2604_25535.overlapSol`: canonical nonnegative fixed point $q^{(n)}$ of
  $q = t S g(q)$ in the high-temperature contraction regime.
- `Papers.arxiv_2604_25535.existsUnique_isOverlapSolution`,
  `tendsto_qIter_overlapSol`, `iSup_norm_overlapSol_lt_log_two`, `lemma_q`:
  **Lemma 1**: existence and uniqueness of $q^{(n)} \in \mathbb{R}_+^n$, global
  convergence of $q^{(n), l+1} = t S^{(n)} g(q^{(n), l})$ from any $q^{(n), 0} \in \mathbb{R}_+^n$,
  and uniform bound $\sup_{n > 0} \|q^{(n)}\|_\infty < \log 2$.
- `Papers.arxiv_2604_25535.IsScalarOverlapSolution`, `scalarOverlapSol`,
  `existsUnique_isScalarOverlapSolution`, `overlapSol_eq_const_scalarOverlapSol`:
  unique scalar fixed point $q = t g(q)$ on $\mathbb{R}_+$ for doubly stochastic profiles.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Lemma 1 (`arxiv.tex`, lines 334--341) and Appendix A
    (lines 2101--2113).
  - Scalar overlap reduction for doubly stochastic matrices (`arxiv.tex`, lines 364--383).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Elementary bound $\log 2 < 1$ and basic bounds on `skOverlapFun` -/

theorem log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by positivity) h2
    _ = 1 := Real.log_exp 1

private lemma integrable_skTanh_sq_comp_sqrt (h x : ℝ) :
    Integrable (fun ξ : ℝ ↦ skTanh h (Real.sqrt x * ξ) ^ 2) (gaussianReal 0 1) := by
  refine Integrable.of_bound
    (((measurable_skTanh h).comp (measurable_const_mul _)).pow_const 2).aestronglyMeasurable
    1 (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_skTanh_le_one h _)

private lemma integrable_skTanhDeriv_comp_sqrt (h x : ℝ) :
    Integrable (fun ξ : ℝ ↦ skTanhDeriv h (Real.sqrt x * ξ)) (gaussianReal 0 1) := by
  refine Integrable.of_bound
    ((measurable_skTanhDeriv h).comp (measurable_const_mul _)).aestronglyMeasurable
    1 (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_skTanhDeriv_le_one h _

theorem skOverlapFun_nonneg (h x : ℝ) : 0 ≤ skOverlapFun h x := by
  rw [skOverlapFun_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem one_sub_skOverlapFun_eq_integral_deriv (h x : ℝ) :
    1 - skOverlapFun h x = ∫ ξ, skTanhDeriv h (Real.sqrt x * ξ) ∂gaussianReal 0 1 := by
  have hsub :
      ∫ ξ, skTanhDeriv h (Real.sqrt x * ξ) ∂gaussianReal 0 1 =
        ∫ ξ, ((1 : ℝ) - skTanh h (Real.sqrt x * ξ) ^ 2) ∂gaussianReal 0 1 := by
    simp only [skTanhDeriv_eq_one_sub_sq]
  rw [hsub, integral_sub (integrable_const 1) (integrable_skTanh_sq_comp_sqrt h x),
    integral_const, probReal_univ, one_smul, skOverlapFun_def]

theorem skOverlapFun_lt_one (h x : ℝ) : skOverlapFun h x < 1 := by
  suffices 0 < 1 - skOverlapFun h x by linarith
  rw [one_sub_skOverlapFun_eq_integral_deriv]
  rw [integral_pos_iff_support_of_nonneg (fun ξ ↦ (skTanhDeriv_pos h _).le)
    (integrable_skTanhDeriv_comp_sqrt h x)]
  have hsupp : (Function.support fun ξ : ℝ ↦ skTanhDeriv h (Real.sqrt x * ξ)) = Set.univ := by
    ext ξ
    simp only [Function.mem_support, ne_eq, (skTanhDeriv_pos h (Real.sqrt x * ξ)).ne',
      not_false_eq_true, Set.mem_univ]
  rw [hsupp, measure_univ]
  exact zero_lt_one

theorem skOverlapFun_le_one (h x : ℝ) : skOverlapFun h x ≤ 1 :=
  (skOverlapFun_lt_one h x).le

theorem skOverlapFun_of_nonpos (h : ℝ) {x : ℝ} (hx : x ≤ 0) :
    skOverlapFun h x = skTanh h 0 ^ 2 := by
  rw [skOverlapFun_def, Real.sqrt_eq_zero_of_nonpos hx]
  simp

theorem continuous_skOverlapFun (h : ℝ) : Continuous (skOverlapFun h) := by
  have heq : skOverlapFun h =
      fun x : ℝ ↦ ∫ ξ, skTanh h (Real.sqrt x * ξ) ^ 2 ∂gaussianReal 0 1 :=
    funext (skOverlapFun_def h)
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (fun x ↦ (((measurable_skTanh h).comp
      (measurable_const_mul _)).pow_const 2).aestronglyMeasurable)
    (bound := fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_
  · intro x
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_skTanh_le_one h _)
  · refine Eventually.of_forall fun ξ ↦ ?_
    exact ((continuous_skTanh h).comp (Real.continuous_sqrt.mul continuous_const)).pow 2

/-! ### Gaussian IBP derivative and $1$-Lipschitz property of `skOverlapFun` -/

private noncomputable def skTanhSqDeriv (h z : ℝ) : ℝ :=
  2 * skTanh h z * skTanhDeriv h z

/-- Second derivative $((\mathrm{Tanh})^2)''(z) = 2(1 - \mathrm{Tanh}(z)^2)(1 -
3\,\mathrm{Tanh}(z)^2)$ appearing in the Gaussian integration-by-parts formula for $g'(x)$. -/
noncomputable def skTanhSqSecondDeriv (h z : ℝ) : ℝ :=
  2 * (1 - skTanh h z ^ 2) * (1 - 3 * skTanh h z ^ 2)

private lemma hasDerivAt_skTanh_sq (h z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ skTanh h w ^ 2) (skTanhSqDeriv h z) z := by
  have hd := (hasDerivAt_skTanh h z).pow 2
  convert hd using 1
  simp [skTanhSqDeriv]

private lemma abs_skTanhSqDeriv_le_two (h z : ℝ) : |skTanhSqDeriv h z| ≤ 2 := by
  simp only [skTanhSqDeriv]
  calc |2 * skTanh h z * skTanhDeriv h z|
      = 2 * |skTanh h z| * |skTanhDeriv h z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * 1 * 1 := by
        gcongr
        · exact abs_skTanh_le_one h z
        · exact abs_skTanhDeriv_le_one h z
    _ = 2 := by ring

private lemma hasDerivAt_skTanhSqDeriv (h z : ℝ) :
    HasDerivAt (skTanhSqDeriv h) (skTanhSqSecondDeriv h z) z := by
  have h1 : HasDerivAt (fun w : ℝ ↦ 2 * skTanh h w) (2 * skTanhDeriv h z) z :=
    (hasDerivAt_skTanh h z).const_mul 2
  have h2 : HasDerivAt (skTanhDeriv h) (-skTanhSqDeriv h z) z := by
    have hsub : skTanhDeriv h = fun w ↦ (1 : ℝ) - skTanh h w ^ 2 := by
      ext w; exact skTanhDeriv_eq_one_sub_sq h w
    rw [hsub]
    have hd := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_skTanh_sq h z)
    simpa [Pi.sub_def] using hd
  have hprod := h1.mul h2
  change HasDerivAt (skTanhSqDeriv h) _ z at hprod
  convert hprod using 1
  simp only [skTanhSqSecondDeriv, skTanhSqDeriv, skTanhDeriv_eq_one_sub_sq]
  ring

private lemma deriv_skTanhSqDeriv (h : ℝ) :
    deriv (skTanhSqDeriv h) = skTanhSqSecondDeriv h := by
  ext z
  exact (hasDerivAt_skTanhSqDeriv h z).deriv

private lemma contDiff_one_skTanhSqDeriv (h : ℝ) : ContDiff ℝ 1 (skTanhSqDeriv h) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_skTanhSqDeriv h z).differentiableAt, ?_⟩
  rw [deriv_skTanhSqDeriv]
  have heq : skTanhSqSecondDeriv h =
      fun z : ℝ ↦ 2 * (1 - skTanh h z ^ 2) * (1 - 3 * skTanh h z ^ 2) := by rfl
  rw [heq]
  exact (continuous_const.mul (continuous_const.sub ((continuous_skTanh h).pow 2))).mul
    (continuous_const.sub (continuous_const.mul ((continuous_skTanh h).pow 2)))

private lemma abs_skTanhSqSecondDeriv_le_two (h z : ℝ) :
    |skTanhSqSecondDeriv h z| ≤ 2 := by
  simp only [skTanhSqSecondDeriv]
  set u : ℝ := skTanh h z ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by
    have hsq : |skTanh h z| ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_le_one h z) 2
    simpa [u, sq_abs] using hsq
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (u - 2 / 3)]
  · nlinarith

/-- Derivative of `skOverlapFun h` on $(0, \infty)$ expressed via Gaussian integration by parts:
$g'(x) = \mathbb{E}[(1 - \mathrm{Tanh}(\sqrt{x}\,\xi)^2)
(1 - 3\,\mathrm{Tanh}(\sqrt{x}\,\xi)^2)]$. -/
theorem hasDerivAt_skOverlapFun (h : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (skOverlapFun h)
      ((1 / 2 : ℝ) * ∫ ξ, skTanhSqSecondDeriv h (Real.sqrt x₀ * ξ) ∂gaussianReal 0 1) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x ξ ↦ skTanh h (Real.sqrt x * ξ) ^ 2
  let F' : ℝ → ℝ → ℝ :=
    fun x ξ ↦ skTanhSqDeriv h (Real.sqrt x * ξ) * ((1 / (2 * Real.sqrt x)) * ξ)
  let s : Set ℝ := Metric.ball x₀ (x₀ / 2)
  have hs : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hx₀)
  have hs_lower : ∀ x ∈ s, x₀ / 2 < x := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    linarith
  have hsqrt_pos : 0 < Real.sqrt (x₀ / 2) := Real.sqrt_pos.mpr (half_pos hx₀)
  let bound : ℝ → ℝ := fun ξ ↦ (Real.sqrt (x₀ / 2))⁻¹ * |ξ|
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt (x₀ / 2))⁻¹
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := F) (F' := F') (x₀ := x₀) (s := s) (bound := bound) hs
    (Eventually.of_forall fun x ↦
      (((measurable_skTanh h).comp (measurable_const_mul _)).pow_const 2).aestronglyMeasurable)
    (integrable_skTanh_sq_comp_sqrt h x₀)
    ((((contDiff_one_skTanhSqDeriv h).continuous.measurable.comp
        (measurable_const_mul _)).mul
        (measurable_const_mul _)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ x hx ↦ ?_)
    hbound_int
    (Eventually.of_forall fun ξ x hx ↦ ?_)
  · have hd := hparam.2
    have hfun : (fun x ↦ ∫ ξ, F x ξ ∂gaussianReal 0 1) = skOverlapFun h :=
      funext fun x ↦ (skOverlapFun_def h x).symm
    rw [hfun] at hd
    convert hd using 1
    have hrewrite :
        (∫ ξ, F' x₀ ξ ∂gaussianReal 0 1) =
          (1 / (2 * Real.sqrt x₀)) *
            ∫ ξ, ξ * skTanhSqDeriv h (0 + Real.sqrt x₀ * ξ) ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [F', zero_add]
      ring
    rw [hrewrite, TauCeti.Probability.integral_mul_comp_affine_gaussianReal
      (contDiff_one_skTanhSqDeriv h) (abs_skTanhSqDeriv_le_two h)
      (fun z ↦ by rw [deriv_skTanhSqDeriv]; exact abs_skTanhSqSecondDeriv_le_two h z)
      0 (Real.sqrt x₀)]
    have hxsqrt : Real.sqrt x₀ ≠ 0 := (Real.sqrt_pos.mpr hx₀).ne'
    simp only [deriv_skTanhSqDeriv, zero_add]
    field_simp [hxsqrt]
  · have hx_pos : 0 < x := (half_pos hx₀).trans (hs_lower x hx)
    have hsq_le : Real.sqrt (x₀ / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt (hs_lower x hx).le
    rw [Real.norm_eq_abs]
    simp only [F', bound]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt x))]
    have hinv_le : 1 / (2 * Real.sqrt x) ≤ 1 / (2 * Real.sqrt (x₀ / 2)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc |skTanhSqDeriv h (Real.sqrt x * ξ)| * (1 / (2 * Real.sqrt x) * |ξ|)
        ≤ 2 * ((1 / (2 * Real.sqrt (x₀ / 2))) * |ξ|) := by
          gcongr
          exact abs_skTanhSqDeriv_le_two h _
      _ = (Real.sqrt (x₀ / 2))⁻¹ * |ξ| := by field_simp [hsqrt_pos.ne']
  · have hx_pos : 0 < x := (half_pos hx₀).trans (hs_lower x hx)
    have hinner : HasDerivAt (fun w : ℝ ↦ Real.sqrt w * ξ) ((1 / (2 * Real.sqrt x)) * ξ) x :=
      (Real.hasDerivAt_sqrt hx_pos.ne').mul_const ξ
    exact (hasDerivAt_skTanh_sq h (Real.sqrt x * ξ)).comp x hinner

private lemma abs_deriv_skOverlapFun_le_one (h x : ℝ) :
    |(1 / 2 : ℝ) * ∫ ξ, skTanhSqSecondDeriv h (Real.sqrt x * ξ) ∂gaussianReal 0 1| ≤ 1 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hint_le :
      |∫ ξ, skTanhSqSecondDeriv h (Real.sqrt x * ξ) ∂gaussianReal 0 1| ≤ 2 := by
    calc |∫ ξ, skTanhSqSecondDeriv h (Real.sqrt x * ξ) ∂gaussianReal 0 1|
        ≤ ∫ ξ, |skTanhSqSecondDeriv h (Real.sqrt x * ξ)| ∂gaussianReal 0 1 :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ξ, (2 : ℝ) ∂gaussianReal 0 1 := by
          refine integral_mono ?_ (integrable_const 2) (fun ξ ↦ abs_skTanhSqSecondDeriv_le_two h _)
          refine Integrable.of_bound ?_ 2 (Eventually.of_forall fun ξ ↦ ?_)
          · have hcont : Continuous fun z ↦ |skTanhSqSecondDeriv h z| := by
              rw [← deriv_skTanhSqDeriv]
              exact ((contDiff_one_iff_deriv.mp (contDiff_one_skTanhSqDeriv h)).2).abs
            exact (hcont.measurable.comp (measurable_const_mul _)).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_abs]
            exact abs_skTanhSqSecondDeriv_le_two h _
      _ = 2 := by simp
  linarith

private lemma abs_skOverlapFun_sub_le_of_nonneg (h : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    |skOverlapFun h y - skOverlapFun h x| ≤ y - x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (skOverlapFun h)
      (fun z ↦ (1 / 2 : ℝ) * ∫ ξ, skTanhSqSecondDeriv h (Real.sqrt z * ξ) ∂gaussianReal 0 1)
      hlt (continuous_skOverlapFun h).continuousOn
      (fun z hz ↦ hasDerivAt_skOverlapFun h (hx.trans_lt hz.1))
    have hbound := abs_deriv_skOverlapFun_le_one h c
    have hdiff : skOverlapFun h y - skOverlapFun h x =
        ((1 / 2 : ℝ) * ∫ ξ, skTanhSqSecondDeriv h (Real.sqrt c * ξ) ∂gaussianReal 0 1) *
          (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hslope
      linarith
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    nlinarith [sub_pos.mpr hlt]

theorem abs_skOverlapFun_sub_le (h x y : ℝ) :
    |skOverlapFun h x - skOverlapFun h y| ≤ |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (skOverlapFun h x), abs_sub_comm x y]
    exact this y x (le_of_not_ge hle)
  rw [abs_sub_comm (skOverlapFun h x), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  by_cases hy : y ≤ 0
  · rw [skOverlapFun_of_nonpos h (hle.trans hy), skOverlapFun_of_nonpos h hy]
    simp only [sub_self, abs_zero]
    linarith
  · push Not at hy
    by_cases hx : 0 ≤ x
    · exact abs_skOverlapFun_sub_le_of_nonneg h hx hle
    · push Not at hx
      rw [skOverlapFun_of_nonpos h hx.le, ← skOverlapFun_zero h]
      exact (abs_skOverlapFun_sub_le_of_nonneg h le_rfl hy.le).trans (by linarith)

/-- The scalar overlap map $g(x) = \mathbb{E}[\mathrm{Tanh}(\sqrt{x}\,\xi)^2]$ is globally
$1$-Lipschitz. -/
theorem lipschitzWith_skOverlapFun (h : ℝ) : LipschitzWith 1 (skOverlapFun h) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_skOverlapFun_sub_le h x y

/-! ### Vector contraction properties of `qIterStep` and Lemma 1 -/

theorem qIterStep_nonneg {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hS : ∀ i j : Fin n, 0 ≤ S i j) (q : Fin n → ℝ) (i : Fin n) :
    0 ≤ qIterStep t h S q i := by
  rw [qIterStep_apply]
  exact mul_nonneg ht (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS i j) (skOverlapFun_nonneg h _))

theorem qIter_nonneg {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hS : ∀ i j : Fin n, 0 ≤ S i j) {q₀ : Fin n → ℝ}
    (hq₀ : ∀ i : Fin n, 0 ≤ q₀ i) (l : ℕ) (i : Fin n) :
    0 ≤ qIter t h S q₀ l i := by
  induction l generalizing i with
  | zero => rw [qIter_zero]; exact hq₀ i
  | succ l _ => rw [qIter_succ]; exact qIterStep_nonneg ht hS _ i

theorem qIter_eq_iterate {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (q₀ : Fin n → ℝ) (l : ℕ) :
    qIter t h S q₀ l = (qIterStep t h S)^[l] q₀ := by
  induction l with
  | zero => rw [qIter_zero, Function.iterate_zero_apply]
  | succ l ih => rw [qIter_succ, Function.iterate_succ_apply', ih]

theorem norm_qIterStep_le {n : ℕ} {t h : ℝ} (ht : 0 ≤ t)
    (S : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    ‖qIterStep t h S q‖ ≤ t * rowSumNorm S := by
  rw [qIterStep_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hg_norm : ‖skOverlapFun h ∘ q‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (skOverlapFun_nonneg h (q j))]
    exact skOverlapFun_le_one h (q j)
  calc t * ‖S *ᵥ (skOverlapFun h ∘ q)‖
      ≤ t * (rowSumNorm S * ‖skOverlapFun h ∘ q‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le_rowSumNorm S _) ht
    _ ≤ t * (rowSumNorm S * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hg_norm (rowSumNorm_nonneg S)) ht
    _ = t * rowSumNorm S := by ring

theorem norm_qIterStep_sub_le {n : ℕ} {t h : ℝ} (ht : 0 ≤ t)
    (S : Matrix (Fin n) (Fin n) ℝ) (q₁ q₂ : Fin n → ℝ) :
    ‖qIterStep t h S q₁ - qIterStep t h S q₂‖ ≤ (t * rowSumNorm S) * ‖q₁ - q₂‖ := by
  have hsub : qIterStep t h S q₁ - qIterStep t h S q₂ =
      t • (S *ᵥ ((skOverlapFun h ∘ q₁) - (skOverlapFun h ∘ q₂))) := by
    ext i
    simp only [Pi.sub_apply, qIterStep_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply]
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hlip : ‖(skOverlapFun h ∘ q₁) - (skOverlapFun h ∘ q₂)‖ ≤ ‖q₁ - q₂‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (q₁ - q₂))]
    intro j
    simp only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs]
    exact (abs_skOverlapFun_sub_le h (q₁ j) (q₂ j)).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) j)
  calc t * ‖S *ᵥ ((skOverlapFun h ∘ q₁) - (skOverlapFun h ∘ q₂))‖
      ≤ t * (rowSumNorm S * ‖(skOverlapFun h ∘ q₁) - (skOverlapFun h ∘ q₂)‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le_rowSumNorm S _) ht
    _ ≤ t * (rowSumNorm S * ‖q₁ - q₂‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlip (rowSumNorm_nonneg S)) ht
    _ = (t * rowSumNorm S) * ‖q₁ - q₂‖ := by ring

theorem contractingWith_qIterStep {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hcontr : t * rowSumNorm S < 1) :
    ContractingWith ⟨t * rowSumNorm S, mul_nonneg ht (rowSumNorm_nonneg S)⟩
      (qIterStep t h S) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_⟩
  · exact_mod_cast hcontr
  · change dist (qIterStep t h S q₁) (qIterStep t h S q₂) ≤
        (t * rowSumNorm S) * dist q₁ q₂
    simpa only [dist_eq_norm] using norm_qIterStep_sub_le ht S q₁ q₂

/-- Canonical overlap fixed-point vector $q^{(n)} \in \mathbb{R}_+^n$ solving
$q = t S g(q)$ when $0 \le t$, $t \lvert\!\lvert\!\lvert S
\rvert\!\rvert\!\rvert < 1$, and $S$ has nonnegative entries (and `0` outside that regime). -/
noncomputable def overlapSol {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ := by
  classical
  exact if hc : 0 ≤ t ∧ t * rowSumNorm S < 1 ∧ (∀ i j : Fin n, 0 ≤ S i j) then
    (contractingWith_qIterStep (h := h) hc.1 hc.2.1).fixedPoint (qIterStep t h S)
  else
    0

theorem overlapSol_eq_fixedPoint {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hcontr : t * rowSumNorm S < 1) (hS : ∀ i j : Fin n, 0 ≤ S i j) :
    overlapSol t h S =
      (contractingWith_qIterStep (h := h) ht hcontr).fixedPoint (qIterStep t h S) := by
  classical
  rw [overlapSol]
  split_ifs with hc
  · rfl
  · exact False.elim (hc ⟨ht, hcontr, hS⟩)

theorem isOverlapSolution_overlapSol {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hcontr : t * rowSumNorm S < 1) (hS : ∀ i j : Fin n, 0 ≤ S i j) :
    IsOverlapSolution t h S (overlapSol t h S) := by
  have hfp : qIterStep t h S (overlapSol t h S) = overlapSol t h S := by
    rw [overlapSol_eq_fixedPoint ht hcontr hS]
    exact (contractingWith_qIterStep (h := h) ht hcontr).fixedPoint_isFixedPt
  refine isOverlapSolution_iff.mpr ⟨fun i ↦ ?_, hfp.symm⟩
  rw [← hfp]
  exact qIterStep_nonneg ht hS _ i

theorem overlapSol_unique {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hcontr : t * rowSumNorm S < 1) (hS : ∀ i j : Fin n, 0 ≤ S i j)
    {q : Fin n → ℝ} (hq : IsOverlapSolution t h S q) :
    q = overlapSol t h S := by
  rw [overlapSol_eq_fixedPoint ht hcontr hS]
  exact (contractingWith_qIterStep (h := h) ht hcontr).fixedPoint_unique hq.eq_step.symm

theorem tendsto_qIter_overlapSol {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hcontr : t * rowSumNorm S < 1) (hS : ∀ i j : Fin n, 0 ≤ S i j)
    (q₀ : Fin n → ℝ) :
    Tendsto (qIter t h S q₀) atTop (𝓝 (overlapSol t h S)) := by
  rw [overlapSol_eq_fixedPoint ht hcontr hS]
  have heq : qIter t h S q₀ = fun l : ℕ ↦ (qIterStep t h S)^[l] q₀ :=
    funext (qIter_eq_iterate t h S q₀)
  rw [heq]
  exact (contractingWith_qIterStep (h := h) ht hcontr).tendsto_iterate_fixedPoint q₀

theorem norm_qIter_sub_overlapSol_le {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hcontr : t * rowSumNorm S < 1) (hS : ∀ i j : Fin n, 0 ≤ S i j)
    (q₀ : Fin n → ℝ) (l : ℕ) :
    ‖qIter t h S q₀ l - overlapSol t h S‖ ≤
      ‖q₀ - qIterStep t h S q₀‖ * (t * rowSumNorm S) ^ l / (1 - t * rowSumNorm S) := by
  rw [overlapSol_eq_fixedPoint ht hcontr hS, qIter_eq_iterate]
  have hap := (contractingWith_qIterStep (h := h) ht hcontr).apriori_dist_iterate_fixedPoint_le q₀ l
  change dist ((qIterStep t h S)^[l] q₀) _ ≤
    dist q₀ (qIterStep t h S q₀) * (t * rowSumNorm S) ^ l / (1 - t * rowSumNorm S) at hap
  simpa only [dist_eq_norm] using hap

theorem norm_overlapSol_le {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (hcontr : t * rowSumNorm S < 1) (hS : ∀ i j : Fin n, 0 ≤ S i j) :
    ‖overlapSol t h S‖ ≤ t * rowSumNorm S := by
  have hsol := isOverlapSolution_overlapSol (h := h) ht hcontr hS
  rw [hsol.eq_step]
  exact norm_qIterStep_le ht S _

/-- Under Assumptions 1 and 2 (including $t = 0$), $t \lvert\!\lvert\!\lvert S^{(n)}
\rvert\!\rvert\!\rvert < \log 2 < 1$ for every $n > 0$. -/
theorem mul_rowSumNorm_lt_log_two {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    {n : ℕ} (hn : 0 < n) :
    t * rowSumNorm (S n) < Real.log 2 :=
  (mul_le_mul_of_nonneg_left (hK.rowSumNorm_le_cRow hn) ht.nonneg).trans_lt ht.mul_cRow_lt

theorem mul_rowSumNorm_lt_one {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    {n : ℕ} (hn : 0 < n) :
    t * rowSumNorm (S n) < 1 :=
  (mul_rowSumNorm_lt_log_two hK ht hn).trans log_two_lt_one

/-- **Lemma 1, Part 1**: Under Assumptions 1 and 2, for every $n > 0$, Equation (2)
admits a unique solution $q^{(n)} \in \mathbb{R}_+^n$
(namely `overlapSol t h (S n)`). -/
theorem existsUnique_isOverlapSolution {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHT t S)
    (h : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃! q : Fin n → ℝ, IsOverlapSolution t h (S n) q := by
  have hcontr := mul_rowSumNorm_lt_one hK ht.toNonneg hn
  have hS := (hK.isVarianceProfile hn).nonneg
  exact ⟨overlapSol t h (S n),
    isOverlapSolution_overlapSol ht.pos.le hcontr hS,
    fun q hq ↦ overlapSol_unique ht.pos.le hcontr hS hq⟩

/-- **Lemma 1, Part 2**: Under Assumptions 1 and 2, for every $n > 0$ and any
initial vector $q_0 \in \mathbb{R}_+^n$, the fixed-point iteration
$q^{(n), l+1} = t S^{(n)} g(q^{(n), l})$ remains in $\mathbb{R}_+^n$ and converges to the unique
solution `overlapSol t h (S n)`. -/
theorem tendsto_qIter_of_assK {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHT t S)
    (h : ℝ) {n : ℕ} (hn : 0 < n) {q₀ : Fin n → ℝ} (hq₀ : ∀ i : Fin n, 0 ≤ q₀ i) :
    (∀ (l : ℕ) (i : Fin n), 0 ≤ qIter t h (S n) q₀ l i) ∧
      Tendsto (qIter t h (S n) q₀) atTop (𝓝 (overlapSol t h (S n))) := by
  have hcontr := mul_rowSumNorm_lt_one hK ht.toNonneg hn
  have hS := (hK.isVarianceProfile hn).nonneg
  exact ⟨qIter_nonneg ht.pos.le hS hq₀, tendsto_qIter_overlapSol ht.pos.le hcontr hS q₀⟩

/-- **Lemma 1, Part 3**: Under Assumptions 1 and 2,
$\sup_{n > 0} \|q^{(n)}\|_\infty < \log 2$. -/
theorem iSup_norm_overlapSol_lt_log_two {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHT t S) (h : ℝ) :
    (⨆ n : {n : ℕ // 0 < n}, ‖overlapSol t h (S n.1)‖) < Real.log 2 := by
  have hle : (⨆ n : {n : ℕ // 0 < n}, ‖overlapSol t h (S n.1)‖) ≤ t * cRow S := by
    refine ciSup_le fun n ↦ ?_
    have hcontr := mul_rowSumNorm_lt_one hK ht.toNonneg n.2
    have hS := (hK.isVarianceProfile n.2).nonneg
    exact (norm_overlapSol_le ht.pos.le hcontr hS).trans
      (mul_le_mul_of_nonneg_left (hK.rowSumNorm_le_cRow n.2) ht.pos.le)
  exact hle.trans_lt ht.mul_cRow_lt

/-- **Lemma 1** (combined statement): Under Assumptions 1 and 2, Equation (2) admits a unique
solution $q^{(n)} \in \mathbb{R}_+^n$ for every $n > 0$, the iteration
$q^{(n), l+1} = t S^{(n)} g(q^{(n), l})$ converges to $q^{(n)}$ from every
$q^{(n), 0} \in \mathbb{R}_+^n$, and $\sup_{n > 0} \|q^{(n)}\|_\infty < \log 2$. -/
theorem lemma_q {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {K : ℕ → ℝ} {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHT t S) (h : ℝ) :
    (∀ n : ℕ, 0 < n → IsOverlapSolution t h (S n) (overlapSol t h (S n)) ∧
      (∀ q : Fin n → ℝ, IsOverlapSolution t h (S n) q → q = overlapSol t h (S n)) ∧
      ∀ q₀ : Fin n → ℝ, (∀ i : Fin n, 0 ≤ q₀ i) →
        Tendsto (qIter t h (S n) q₀) atTop (𝓝 (overlapSol t h (S n)))) ∧
    (⨆ n : {n : ℕ // 0 < n}, ‖overlapSol t h (S n.1)‖) < Real.log 2 := by
  refine ⟨fun n hn ↦ ?_, iSup_norm_overlapSol_lt_log_two hK ht h⟩
  have hcontr := mul_rowSumNorm_lt_one hK ht.toNonneg hn
  have hS := (hK.isVarianceProfile hn).nonneg
  exact ⟨isOverlapSolution_overlapSol ht.pos.le hcontr hS,
    fun q hq ↦ overlapSol_unique ht.pos.le hcontr hS hq,
    fun q₀ _ ↦ tendsto_qIter_overlapSol ht.pos.le hcontr hS q₀⟩

/-! ### Scalar overlap fixed point $q = t g(q)$ for Corollaries 3 and 4 -/

/-- Solution predicate for the scalar overlap equation $q = t g(q)$ on $\mathbb{R}_+$. -/
def IsScalarOverlapSolution (t h q : ℝ) : Prop :=
  0 ≤ q ∧ q = t * skOverlapFun h q

theorem isScalarOverlapSolution_def (t h q : ℝ) :
    IsScalarOverlapSolution t h q = (0 ≤ q ∧ q = t * skOverlapFun h q) := by rfl

@[simp]
theorem isScalarOverlapSolution_iff {t h q : ℝ} :
    IsScalarOverlapSolution t h q ↔ 0 ≤ q ∧ q = t * skOverlapFun h q := by rfl

theorem contractingWith_scalarOverlapStep {t h : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ContractingWith ⟨t, ht⟩ (fun q : ℝ ↦ t * skOverlapFun h q) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · exact_mod_cast ht1
  · change |t * skOverlapFun h x - t * skOverlapFun h y| ≤ t * |x - y|
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (abs_skOverlapFun_sub_le h x y) ht

/-- Canonical scalar solution $q \in \mathbb{R}_+$ to $q = t g(q)$ when $0 \le t < 1$. -/
noncomputable def scalarOverlapSol (t h : ℝ) : ℝ := by
  classical
  exact if hc : 0 ≤ t ∧ t < 1 then
    (contractingWith_scalarOverlapStep (h := h) hc.1 hc.2).fixedPoint
      (fun q : ℝ ↦ t * skOverlapFun h q)
  else
    0

theorem isScalarOverlapSolution_scalarOverlapSol {t h : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    IsScalarOverlapSolution t h (scalarOverlapSol t h) := by
  have hfp : t * skOverlapFun h (scalarOverlapSol t h) = scalarOverlapSol t h := by
    classical
    rw [scalarOverlapSol]
    split_ifs with hc
    · exact (contractingWith_scalarOverlapStep (h := h) ht ht1).fixedPoint_isFixedPt
    · exact False.elim (hc ⟨ht, ht1⟩)
  exact ⟨by rw [← hfp]; exact mul_nonneg ht (skOverlapFun_nonneg h _), hfp.symm⟩

theorem scalarOverlapSol_unique {t h : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    {q : ℝ} (hq : IsScalarOverlapSolution t h q) :
    q = scalarOverlapSol t h := by
  classical
  rw [scalarOverlapSol]
  split_ifs with hc
  · exact (contractingWith_scalarOverlapStep (h := h) ht ht1).fixedPoint_unique hq.2.symm
  · exact False.elim (hc ⟨ht, ht1⟩)

theorem existsUnique_isScalarOverlapSolution {t h : ℝ} (ht : 0 ≤ t) (ht_log : t < Real.log 2) :
    ∃! q : ℝ, IsScalarOverlapSolution t h q := by
  have ht1 : t < 1 := ht_log.trans log_two_lt_one
  exact ⟨scalarOverlapSol t h,
    isScalarOverlapSolution_scalarOverlapSol ht ht1,
    fun q hq ↦ scalarOverlapSol_unique ht ht1 hq⟩

/-- When $S$ is entrywise nonnegative and every row sums to $1$ (in particular when
$S \in \mathrm{doublyStochastic}\ \mathbb{R}\ (\mathrm{Fin}\ n)$), the constant vector
$q 1_n = \mathrm{fun}\ \_ \mapsto \mathrm{scalarOverlapSol}\ t\ h$ is the unique vector overlap
solution `overlapSol t h S`. -/
theorem overlapSol_eq_const_scalarOverlapSol {n : ℕ} {t h : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (ht : 0 ≤ t) (ht_log : t < Real.log 2)
    (hS_nonneg : ∀ i j : Fin n, 0 ≤ S i j)
    (hS_row : ∀ i : Fin n, ∑ j : Fin n, S i j = 1) :
    overlapSol t h S = fun _ ↦ scalarOverlapSol t h := by
  have ht1 : t < 1 := ht_log.trans log_two_lt_one
  have hrow_le : rowSumNorm S ≤ 1 := by
    rw [rowSumNorm_le_iff S zero_le_one]
    intro i
    exact (calc ∑ j : Fin n, |S i j|
        = ∑ j : Fin n, S i j := Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hS_nonneg i j)
      _ = 1 := hS_row i).le
  have hcontr : t * rowSumNorm S < 1 :=
    (mul_le_mul_of_nonneg_left hrow_le ht).trans_lt (by linarith)
  have hsc := isScalarOverlapSolution_scalarOverlapSol (h := h) ht ht1
  refine (overlapSol_unique ht hcontr hS_nonneg ?_).symm
  refine isOverlapSolution_iff.mpr ⟨fun _ ↦ hsc.1, ?_⟩
  ext i
  rw [qIterStep_apply]
  simp only [← Finset.sum_mul, hS_row i, one_mul]
  exact hsc.2

end Papers.arxiv_2604_25535
