module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.DirichletConv
public import Papers.arxiv_2610_13355.Integrity
public import Papers.arxiv_2610_13355.PointwiseRegularity
public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Section 6 Numerical Benchmark and Unconditional Non-Vacuity Witnesses

Formalizes the Section 6 two-dimensional numerical benchmark specification (Equations
`(6.1)`–`(6.5)` in `cnt/num.tex`) and establishes unconditional non-degenerate joint-hypothesis
witness theorems exercising every headline well-posedness, convergence, integrity, regularity, and
Dirichlet theorem in `Papers.arxiv_2610_13355`.

## Main declarations

- **Cone kernel `(6.1)`**: `Papers.arxiv_2610_13355.coneKernel`,
  `Papers.arxiv_2610_13355.isConvergentKernel_coneKernel`,
  `Papers.arxiv_2610_13355.kernelConstL_coneKernel` ($\mathcal{L} = 36E / \delta^2$).
- **Section 6 parameters & data `(6.2)`–`(6.4)`**: `Papers.arxiv_2610_13355.sec6Domain`,
  `Papers.arxiv_2610_13355.sec6Thresholds`, `Papers.arxiv_2610_13355.sec6BodyForceRaw`,
  `Papers.arxiv_2610_13355.sec6BodyForceScaledRaw`, `Papers.arxiv_2610_13355.eoc` (`(6.5)`),
  `Papers.arxiv_2610_13355.eoc_exact_order`.
- **Joint non-degenerate witness theorems**:
  `Papers.arxiv_2610_13355.exists_nondegenerate_continuous_and_regularity_witness`,
  `Papers.arxiv_2610_13355.exists_nondegenerate_fullyDiscrete_and_integrity_witness`,
  `Papers.arxiv_2610_13355.exists_nondegenerate_dirichlet_witness`.

## Source correspondence

- Cone kernel `(6.1)` and parameters: `cnt/num.tex:4–27` (`\label{eqn:defker2d}`,
  `\label{eqn:problset}`, `\label{eqn:bnd2dexpl}`).
- Scaled force `(6.4)` and EOC `(6.5)`: `cnt/num.tex:42–64` (`\label{eqn:problsetscaled}`,
  `\label{eqn:eoc}`).
-/

public section

open MeasureTheory Set Filter Asymptotics Real
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### 1. Section 6 Two-Dimensional Cone Kernel `(6.1)` and Exact Constant $\mathcal{L}$ -/

section ConeKernel

/-- Two-dimensional cone weighting kernel (`cnt/num.tex`, `(6.1)`):
$\omega_\delta(r) = \frac{36 E}{\delta^3 \pi} (1 - r / \delta)$ for $r \le \delta$ and $0$
otherwise. -/
noncomputable def coneKernel (E δ r : ℝ) : ℝ :=
  if r ≤ δ then (36 * E / (δ ^ 3 * Real.pi)) * (1 - r / δ) else 0

/-- Explicit piecewise formula for `coneKernel`. -/
theorem coneKernel_def (E δ r : ℝ) :
    coneKernel E δ r = if r ≤ δ then (36 * E / (δ ^ 3 * Real.pi)) * (1 - r / δ) else 0 := by
  rfl

/-- Evaluation of `coneKernel` for $r \le \delta$. -/
theorem coneKernel_of_le {E δ r : ℝ} (hr : r ≤ δ) :
    coneKernel E δ r = (36 * E / (δ ^ 3 * Real.pi)) * (1 - r / δ) := by
  rw [coneKernel_def]; exact ite_eq_left_of_eq_true _ _ (eq_true hr)

/-- Vanishing of `coneKernel` outside the horizon ($r > \delta$). -/
theorem coneKernel_of_gt {E δ r : ℝ} (hr : δ < r) : coneKernel E δ r = 0 := by
  rw [coneKernel_def]; exact ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hr))

/-- Non-negativity of `coneKernel` for $E \ge 0$ and $\delta > 0$. -/
theorem coneKernel_nonneg {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 < δ) (r : ℝ) :
    0 ≤ coneKernel E δ r := by
  rw [coneKernel_def]; split_ifs with h
  · have h1 : 0 ≤ 1 - r / δ := sub_nonneg.mpr ((div_le_one hδ).mpr h)
    positivity
  · exact le_rfl

/-- Antitonicity of `coneKernel E δ` on $(0, \infty)$ for $E \ge 0$ and $\delta > 0$. -/
theorem antitoneOn_coneKernel {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 < δ) :
    AntitoneOn (coneKernel E δ) (Set.Ioi 0) := by
  intro r₁ _ r₂ _ hr
  rw [coneKernel_def, coneKernel_def]
  by_cases h₂ : r₂ ≤ δ
  · have h₁ : r₁ ≤ δ := hr.trans h₂
    rw [ite_eq_left_of_eq_true _ _ (eq_true h₂), ite_eq_left_of_eq_true _ _ (eq_true h₁)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hr hδ.le) 1)
      (by positivity)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h₂)]
    by_cases h₁ : r₁ ≤ δ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁)]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hδ).mpr h₁))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁)]

/-- Measurability of `coneKernel E δ`. -/
theorem measurable_coneKernel (E δ : ℝ) : Measurable (coneKernel E δ) := by
  unfold coneKernel
  refine Measurable.ite measurableSet_Iic ?_ measurable_const
  exact measurable_const.mul (measurable_const.sub (measurable_id.div_const δ))

private theorem coneKernel_radial_eq {E δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    r ^ (2 - 1) • (coneKernel E δ r / r) =
      (Set.Ioo (0 : ℝ) δ).indicator (fun t ↦ (36 * E / (δ ^ 3 * Real.pi)) * (1 - t / δ)) r := by
  simp only [Nat.reduceSub, pow_one, smul_eq_mul, coneKernel_def, indicator, mem_Ioo]
  by_cases hrδ : r < δ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrδ.le),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hr, hrδ⟩)]
    field_simp [hr.ne']
  · by_cases hle : r ≤ δ
    · have heq : r = δ := le_antisymm hle (not_lt.mp hrδ)
      rw [heq, ite_eq_left_of_eq_true _ _ (eq_true le_rfl),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ lt_irrefl δ h.2)),
        div_self hδ.ne', sub_self, mul_zero, zero_div, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle), zero_div, mul_zero,
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hle h.2.le))]

private theorem integrableOn_coneKernel_radial {E δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 - 1) • (coneKernel E δ r / r)) (Set.Ioi 0) volume := by
  have heq : Set.EqOn (fun r : ℝ ↦ r ^ (2 - 1) • (coneKernel E δ r / r))
      ((Set.Ioo (0 : ℝ) δ).indicator (fun t ↦ (36 * E / (δ ^ 3 * Real.pi)) * (1 - t / δ)))
      (Set.Ioi 0) :=
    fun r hr ↦ coneKernel_radial_eq hδ hr
  refine (integrableOn_congr_fun heq measurableSet_Ioi).mpr ?_
  rw [integrableOn_iff_integrable_of_support_subset
    (support_indicator_subset.trans (Ioo_subset_Ioi_self)),
    integrable_indicator_iff measurableSet_Ioo]
  exact ((continuous_const.mul (continuous_const.sub
    (continuous_id.div_const δ))).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

private theorem integral_coneKernel_radial {E δ : ℝ} (hδ : 0 < δ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 - 1) • (coneKernel E δ r / r) =
      (36 * E / (δ ^ 3 * Real.pi)) * (δ / 2) := by
  have heq : Set.EqOn (fun r : ℝ ↦ r ^ (2 - 1) • (coneKernel E δ r / r))
      ((Set.Ioo (0 : ℝ) δ).indicator (fun t ↦ (36 * E / (δ ^ 3 * Real.pi)) * (1 - t / δ)))
      (Set.Ioi 0) :=
    fun r hr ↦ coneKernel_radial_eq hδ hr
  have hint_sub : ∫ x in (0 : ℝ)..δ, (1 - x / δ) = δ / 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 δ := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ ↦ x / δ) volume 0 δ :=
      (continuous_id.div_const δ).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one]
    have hdiv : ∫ x in (0 : ℝ)..δ, x / δ = δ ^ 2 / (2 * δ) := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_id,
        zero_pow two_ne_zero, sub_zero]; ring
    rw [hdiv]; field_simp [hδ.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_const_mul, hint_sub]

/-- Integrability of the two-dimensional cone kernel $\zeta \mapsto \omega_\delta(\|\zeta\|_2) /
\|\zeta\|_2$ on $\mathbb{R}^2$ (`cnt/num.tex`, `(6.1)`). -/
theorem integrable_coneKernel_div_norm (E : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ coneKernel E δ ‖ζ‖ / ‖ζ‖) := by
  let g : ℝ → ℝ := fun r ↦ coneKernel E δ r / r
  have hg_int : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) •
      g r) (Set.Ioi 0) volume := by
    simpa [finrank_euclideanSpace_fin] using integrableOn_coneKernel_radial (E := E) hδ
  simpa [g] using ((integrable_fun_norm_addHaar (μ := volume) (f := g)).mpr hg_int)

/-- Two-dimensional cone kernel (`(6.1)`) satisfies `IsConvergentKernel 2 δ (coneKernel E δ)`
whenever $E \ge 0$ and $\delta > 0$. -/
theorem isConvergentKernel_coneKernel {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 < δ) :
    IsConvergentKernel 2 δ (coneKernel E δ) where
  measurable := measurable_coneKernel E δ
  nonneg r _ := coneKernel_nonneg hE hδ r
  integrable := integrable_coneKernel_div_norm E hδ
  delta_pos := hδ
  support_le _ hr := coneKernel_of_gt hr
  antitoneOn := antitoneOn_coneKernel hE hδ

/-- Exact computation of $\mathcal{L} = \int_{\mathbb{R}^2} \omega_\delta(\|\zeta\|_2) /
\|\zeta\|_2\,\mathrm{d}\zeta = \frac{36 E}{\delta^2}$ (`cnt/num.tex:27`, `eqn:bnd2dexpl`). -/
theorem kernelConstL_coneKernel (E : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    kernelConstL 2 (coneKernel E δ) = 36 * E / δ ^ 2 := by
  rw [kernelConstL_def, integral_fun_norm_addHaar (μ := volume) (fun r ↦ coneKernel E δ r / r),
    finrank_euclideanSpace_fin, integral_coneKernel_radial hδ]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hvol, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hδ.ne', hpi]

end ConeKernel

/-! ### 2. Section 6 Domain, Thresholds, Body Force, and EOC Formula `(6.2)`–`(6.5)` -/

section Sec6Model

/-- Rectangular 2D spatial domain $\Omega = (0, 2) \times (0, 1) \subset \mathbb{R}^2$ from
Section 6 (`cnt/num.tex:4`). -/
def sec6Domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

private theorem mem_sec6Domain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ sec6Domain ↔ x 0 ∈ Set.Ioo (0 : ℝ) 2 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Openness of `sec6Domain`. -/
theorem isOpen_sec6Domain : IsOpen sec6Domain :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- Measurability of `sec6Domain`. -/
theorem measurableSet_sec6Domain : MeasurableSet sec6Domain :=
  isOpen_sec6Domain.measurableSet

/-- Boundedness of `sec6Domain`. -/
theorem isBounded_sec6Domain : Bornology.IsBounded sec6Domain := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 5, fun x hx ↦ ?_⟩
  rw [mem_sec6Domain_iff] at hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : ‖x 0‖ ^ 2 ≤ 4 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2]
  have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.2.1, hx.2.2]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Convexity of `sec6Domain`. -/
theorem convex_sec6Domain : Convex ℝ sec6Domain := by
  intro x hx y hy a b ha hb hab
  rw [mem_sec6Domain_iff] at hx hy ⊢
  exact ⟨convex_Ioo 0 2 hx.1 hy.1 ha hb hab, convex_Ioo 0 1 hx.2 hy.2 ha hb hab⟩

/-- Non-empty interior of `sec6Domain` (`(1, 1/2) ∈ interior sec6Domain`). -/
theorem nonempty_interior_sec6Domain : (interior sec6Domain).Nonempty := by
  rw [isOpen_sec6Domain.interior_eq]
  refine ⟨WithLp.toLp 2 ![1, 1 / 2], ?_⟩
  rw [mem_sec6Domain_iff]; constructor <;> norm_num

/-- `sec6Domain` satisfies an interior cone condition via
`Convex.exists_hasInteriorConeCondition`. -/
theorem exists_hasInteriorConeCondition_sec6Domain :
    ∃ R > 0, ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), Metric.HasInteriorConeCondition R θ sec6Domain :=
  convex_sec6Domain.exists_hasInteriorConeCondition isBounded_sec6Domain
    nonempty_interior_sec6Domain

/-- Homogeneous Dirichlet collar $\Omega_I = ((-\delta, 0) \times (0, 1)) \cup
((2, 2 + \delta) \times (0, 1))$ disjoint from `sec6Domain`. -/
def sec6DirichletCollar (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 ∈ Set.Ioo (-δ) 0 ∨ x 0 ∈ Set.Ioo 2 (2 + δ)) ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

private theorem mem_sec6DirichletCollar_iff (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ sec6DirichletCollar δ ↔
      (x 0 ∈ Set.Ioo (-δ) 0 ∨ x 0 ∈ Set.Ioo 2 (2 + δ)) ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Openness of `sec6DirichletCollar δ`. -/
theorem isOpen_sec6DirichletCollar (δ : ℝ) : IsOpen (sec6DirichletCollar δ) :=
  ((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).union
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous)).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- Boundedness of `sec6DirichletCollar δ` for $\delta > 0$. -/
theorem isBounded_sec6DirichletCollar {δ : ℝ} (_hδ : 0 < δ) :
    Bornology.IsBounded (sec6DirichletCollar δ) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨(2 + δ) + 1, fun x hx ↦ ?_⟩
  rw [mem_sec6DirichletCollar_iff] at hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hx0 : |x 0| ≤ 2 + δ := by
    rcases hx.1 with h | h <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2]
  have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  calc Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
      ≤ ‖x 0‖ + ‖x 1‖ := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have h := sq_nonneg (‖x 0‖ - ‖x 1‖)
          nlinarith [norm_nonneg (x 0), norm_nonneg (x 1)]
    _ = |x 0| + |x 1| := by simp [Real.norm_eq_abs]
    _ ≤ (2 + δ) + 1 := add_le_add hx0 hx1

/-- `sec6Domain` and `sec6DirichletCollar δ` are disjoint. -/
theorem disjoint_sec6Domain_sec6DirichletCollar (δ : ℝ) :
    Disjoint sec6Domain (sec6DirichletCollar δ) := by
  refine Set.disjoint_left.mpr fun x hxΩ hxI ↦ ?_
  rw [mem_sec6Domain_iff] at hxΩ; rw [mem_sec6DirichletCollar_iff] at hxI
  rcases hxI.1 with h | h
  · linarith [hxΩ.1.1, h.2]
  · linarith [hxΩ.1.2, h.1]

/-- Critical positive stretch threshold $S_1^+ = \sqrt{\frac{5\pi G_0}{9 E \delta}}$ from
`cnt/num.tex:19` (`Bobaru2015Cracks`, Eq. 9). -/
noncomputable def sec6SPos1 (G₀ E δ : ℝ) : ℝ :=
  Real.sqrt (5 * Real.pi * G₀ / (9 * E * δ))

/-- Strict positivity of `sec6SPos1 G₀ E δ` when $G_0, E, \delta > 0$. -/
theorem sec6SPos1_pos {G₀ E δ : ℝ} (hG₀ : 0 < G₀) (hE : 0 < E) (hδ : 0 < δ) :
    0 < sec6SPos1 G₀ E δ :=
  Real.sqrt_pos.mpr (by positivity)

/-- Concrete Section 6 `StretchThresholds` with $S_1^- = -0.999$, $S_0^- = -0.998$,
$S_0^+ = 0.98 S_1^+$, and $S_1^+ = \sqrt{5\pi G_0 / (9 E \delta)}$. -/
noncomputable def sec6Thresholds {G₀ E δ : ℝ} (hG₀ : 0 < G₀) (hE : 0 < E) (hδ : 0 < δ) :
    StretchThresholds where
  sNeg1 := -999 / 1000
  sNeg0 := -998 / 1000
  sPos0 := (98 / 100) * sec6SPos1 G₀ E δ
  sPos1 := sec6SPos1 G₀ E δ
  gt_neg_one := by norm_num
  sNeg1_lt_sNeg0 := by norm_num
  sNeg0_lt_zero := by norm_num
  zero_lt_sPos0 := mul_pos (by norm_num) (sec6SPos1_pos hG₀ hE hδ)
  sPos0_lt_sPos1 := by
    have hs := sec6SPos1_pos hG₀ hE hδ
    linarith

/-- Raw Section 6 discontinuous body force field (`cnt/num.tex:12–18`, `(6.2)`):
$\mathbf{b}((x, y)) = (0, fx/2)^\top$ on $y \in [1 - \delta, 1]$, $-(0, fx/2)^\top$ on
$y \in [0, \delta]$, and $0$ otherwise (valid for $0 < \delta < 1/2$). -/
noncomputable def sec6BodyForceRaw (δ f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  if 1 - δ ≤ z 1 ∧ z 1 ≤ 1 then ![0, f * z 0 / 2]
  else if 0 ≤ z 1 ∧ z 1 ≤ δ then ![0, -(f * z 0 / 2)]
  else 0

/-- Scaled Section 6 body force (`cnt/num.tex:43–49`, `(6.4)`) with factor $(5\delta)^{-1}$. -/
noncomputable def sec6BodyForceScaledRaw (δ f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  sec6BodyForceRaw δ (f / (5 * δ)) z

/-- Experimental order of convergence (`cnt/num.tex:60–62`, `(6.5)`):
$\mathrm{EOC}_n = \frac{\log(d_n / d_{n+1})}{\log(\kappa_n / \kappa_{n+1})}$. -/
noncomputable def eoc (d₀ d₁ κ₀ κ₁ : ℝ) : ℝ :=
  Real.log (d₀ / d₁) / Real.log (κ₀ / κ₁)

/-- Exact recovery of convergence order $q$ when $d_n = C' \kappa_n^q$ with
$C', \kappa_0, \kappa_1 > 0$ and $\kappa_0 \ne \kappa_1$ (`cnt/num.tex:63`). -/
theorem eoc_exact_order {C' q κ₀ κ₁ : ℝ} (hC' : 0 < C') (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hne : κ₀ ≠ κ₁) : eoc (C' * κ₀ ^ q) (C' * κ₁ ^ q) κ₀ κ₁ = q := by
  have hlog : Real.log (κ₀ / κ₁) ≠ 0 := by
    rw [ne_eq, Real.log_eq_zero]
    rintro (h | h | h)
    · exact absurd h (div_pos hκ₀ hκ₁).ne'
    · exact absurd ((div_eq_one_iff_eq hκ₁.ne').mp h) hne
    · linarith [div_pos hκ₀ hκ₁]
  have hdiv : (C' * κ₀ ^ q) / (C' * κ₁ ^ q) = (κ₀ / κ₁) ^ q := by
    rw [Real.div_rpow hκ₀.le hκ₁.le]; field_simp [hC'.ne']
  rw [eoc, hdiv, Real.log_rpow (div_pos hκ₀ hκ₁), mul_div_cancel_right₀ _ hlog]

/-- Explicit Section 6 zero-force bound `(6.3)` for `coneKernel E δ` in dimension $d = 2$
evaluating $\mathcal{L} = 36 E / \delta^2$ (`cnt/num.tex:24–27`). -/
theorem zeroForceLipConst_coneKernel (E : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (th : StretchThresholds) (t : ℝ) :
    zeroForceLipConst 2 th (coneKernel E δ) t =
      (1 / 2) * t ^ 2 * (kernelLipDimConst 2 * forceScalarMax th + regConstCI 2 th) *
        (36 * E / δ ^ 2) *
        Real.cosh (t * Real.sqrt (regConstCII 2 th * (36 * E / δ ^ 2))) := by
  rw [zeroForceLipConst_def, kernelConstL_coneKernel E hδ]

end Sec6Model

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness Theorems -/

section NonDegenerateWitnesses

/-- Dyadic refinement sequence $\kappa_k = \kappa_0 / 2^k$. -/
noncomputable def sec6GridStep (κ₀ : ℝ) (k : ℕ) : ℝ := κ₀ / (2 : ℝ) ^ k

/-- Symmetric half-cell offset $(\kappa_k / 2, \kappa_k / 2)$. -/
noncomputable def sec6GridOffset (κ₀ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![sec6GridStep κ₀ k / 2, sec6GridStep κ₀ k / 2]

/-- Positivity of `sec6GridStep κ₀ k` when $\kappa_0 > 0$. -/
theorem sec6GridStep_pos {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (k : ℕ) : 0 < sec6GridStep κ₀ k :=
  div_pos hκ₀ (pow_pos (by norm_num) k)

/-- Convergence `sec6GridStep κ₀ k → 0` as $k \to \infty$. -/
theorem tendsto_sec6GridStep {κ₀ : ℝ} : Tendsto (sec6GridStep κ₀) atTop (nhds 0) := by
  have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun k : ℕ ↦ κ₀ * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
    simpa [mul_zero] using hhalf.const_mul κ₀
  refine hmul.congr fun k ↦ ?_
  simp [sec6GridStep, div_eq_mul_inv]

private def sec6VelFn (x : sec6Domain) : Fin 2 → ℝ := ![x.1 0, 0]

private theorem continuous_sec6VelFn : Continuous sec6VelFn := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  · exact continuous_const

private theorem bddAbove_sec6VelFn : BddAbove (Set.range fun x : sec6Domain ↦ ‖sec6VelFn x‖₊) := by
  refine ⟨(2 : ℝ≥0), fun r ⟨x, hx⟩ ↦ ?_⟩
  rw [← hx]
  change ‖sec6VelFn x‖ ≤ 2
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i; fin_cases i
  · have hx0 : x.1 0 ∈ Set.Ioo (0 : ℝ) 2 := ((mem_sec6Domain_iff x.1).mp x.2).1
    simpa [sec6VelFn, Real.norm_eq_abs, abs_le] using ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  · simp [sec6VelFn]

private noncomputable def sec6VelPtw : LinftyPtw sec6Domain (Fin 2 → ℝ) :=
  ⟨sec6VelFn, continuous_sec6VelFn.stronglyMeasurable, bddAbove_sec6VelFn⟩

private theorem lipschitzWith_sec6VelPtw : LipschitzWith 1 sec6VelPtw := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, pi_norm_le_iff_of_nonneg
    (norm_nonneg _)]
  intro i; fin_cases i
  · simpa [sec6VelPtw, sec6VelFn] using abs_coord_le_norm_euclidean (x.1 - y.1) 0
  · simp [sec6VelPtw, sec6VelFn]

private theorem iota_sec6VelPtw_ne_zero :
    LinftyPtw.iotaRestrictCLM measurableSet_sec6Domain volume sec6VelPtw ≠ 0 := by
  intro hv₀_zero
  have hv₀_ae : (LinftyPtw.iotaRestrictCLM measurableSet_sec6Domain volume sec6VelPtw :
      EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) =ᵐ[volume.restrict sec6Domain] 0 := by
    rw [hv₀_zero]; exact Lp.coeFn_zero _ _ _
  have hv₀_ptw_ae : (LinftyPtw.extZeroCLM measurableSet_sec6Domain sec6VelPtw :
      EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) =ᵐ[volume.restrict sec6Domain] 0 :=
    (LinftyPtw.iotaRestrictCLM_ae_eq measurableSet_sec6Domain volume sec6VelPtw).symm.trans hv₀_ae
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball z₀ (1 / 4 : ℝ)
  have hB_sub : B ⊆ sec6Domain := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz0 : |z 0 - 1| < 1 / 4 := by
      simpa [z₀] using (abs_coord_le_norm_euclidean (z - z₀) 0).trans_lt hz
    have hz1 : |z 1 - 1 / 2| < 1 / 4 := by
      simpa [z₀] using (abs_coord_le_norm_euclidean (z - z₀) 1).trans_lt hz
    rw [abs_lt] at hz0 hz1
    rw [mem_sec6Domain_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨z, hzB, hz0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos volume z₀ (by norm_num)).ne'
    (ae_mono (Measure.restrict_mono hB_sub le_rfl) hv₀_ptw_ae)
  rw [LinftyPtw.extZeroCLM_apply_of_mem measurableSet_sec6Domain sec6VelPtw (hB_sub hzB)] at hz0
  have h0eq : z 0 = 0 := by
    have := congr_fun hz0 0
    simpa [sec6VelPtw, sec6VelFn] using this
  rw [Metric.mem_ball, dist_eq_norm] at hzB
  have hz0' : |z 0 - 1| < 1 / 4 := by
    simpa [z₀] using (abs_coord_le_norm_euclidean (z - z₀) 0).trans_lt hzB
  rw [h0eq] at hz0'; norm_num at hz0'

/-- Section 6 horizon parameter $\delta = 1/5$. -/
noncomputable def sec6Delta : ℝ := 1 / 5
/-- Section 6 Young modulus $E = 100$. -/
noncomputable def sec6Young : ℝ := 100
/-- Section 6 energy release rate $G_0 = 1$. -/
noncomputable def sec6G0 : ℝ := 1
/-- Section 6 terminal time $T = 1/10$. -/
noncomputable def sec6T : ℝ := 1 / 10
/-- Section 6 cone kernel $\omega_\delta$ with $E = 100, \delta = 1/5$. -/
noncomputable def sec6Kernel : ℝ → ℝ := coneKernel sec6Young sec6Delta
/-- Section 6 stretch thresholds `sec6Thresholds` for $G_0 = 1, E = 100, \delta = 1/5$. -/
noncomputable def sec6Th : StretchThresholds :=
  sec6Thresholds (G₀ := sec6G0) (E := sec6Young) (δ := sec6Delta)
    one_pos (by norm_num [sec6Young]) (by norm_num [sec6Delta])

/-- Positivity of `sec6Delta`. -/
theorem sec6Delta_pos : (0 : ℝ) < sec6Delta := by norm_num [sec6Delta]
/-- Non-negativity of `sec6Young`. -/
theorem sec6Young_nonneg : (0 : ℝ) ≤ sec6Young := by norm_num [sec6Young]
/-- Positivity of `sec6T`. -/
theorem sec6T_pos : (0 : ℝ) < sec6T := by norm_num [sec6T]

/-- The Section 6 kernel `sec6Kernel` satisfies `IsConvergentKernel`. -/
theorem sec6Kernel_isConvergent : IsConvergentKernel 2 sec6Delta sec6Kernel :=
  isConvergentKernel_coneKernel sec6Young_nonneg sec6Delta_pos

private theorem sec6_zeroData_discrete_setup (hΩ_meas : MeasurableSet sec6Domain)
    (hΩ_bdd : Bornology.IsBounded sec6Domain) (hκ₀ : 0 < sec6T) :
    let u₀_cont : SpatialLp 2 sec6Domain := 0
    let b_cont : C(Set.Icc (0 : ℝ) sec6T, SpatialLp 2 sec6Domain) := 0
    let κ_seq := sec6GridStep sec6T
    let o_seq := sec6GridOffset sec6T
    let u₀_d : ∀ k, DiscrSpace hΩ_bdd (sec6GridStep_pos hκ₀ k) (o_seq k) := fun _ ↦ 0
    let b_d : ∀ k, C(Set.Icc (0 : ℝ) sec6T,
        DiscrSpace hΩ_bdd (sec6GridStep_pos hκ₀ k) (o_seq k)) := fun _ ↦ 0
    Tendsto (fun k ↦ ‖u₀_cont -
      embedOp hΩ_meas hΩ_bdd (sec6GridStep_pos hκ₀ k) (o_seq k) (u₀_d k)‖) atTop (nhds 0) ∧
    (fun k ↦ ‖u₀_cont -
      embedOp hΩ_meas hΩ_bdd (sec6GridStep_pos hκ₀ k) (o_seq k) (u₀_d k)‖) =O[atTop] κ_seq ∧
    Tendsto (fun k ↦ ‖b_cont -
      embedOpC0 hΩ_meas hΩ_bdd (sec6GridStep_pos hκ₀ k) (o_seq k) sec6T (b_d k)‖)
        atTop (nhds 0) ∧
    (fun k ↦ ‖b_cont -
      embedOpC0 hΩ_meas hΩ_bdd (sec6GridStep_pos hκ₀ k) (o_seq k) sec6T
        (b_d k)‖) =O[atTop] κ_seq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simpa using Asymptotics.isBigO_zero (sec6GridStep sec6T) atTop
  · simp
  · simpa using Asymptotics.isBigO_zero (sec6GridStep sec6T) atTop

/-- Unconditional non-degenerate joint-hypothesis witness theorem for the continuous model
(Theorem 2.4) and spatial regularity theorem (Proposition 5.4 / `(6.3)`): concrete $d = 2$,
$\Omega = (0, 2) \times (0, 1)$, $E = 100$, $\delta = 1/5$, $G_0 = 1$, $T = 1/10$, cone kernel
`(6.1)`, non-trivial initial velocity $v_0(x, y) = (x, 0)$, and vanishing body force satisfy all
standing assumptions simultaneously, producing non-trivial $C^2$ and pointwise regular solutions. -/
theorem exists_nondegenerate_continuous_and_regularity_witness :
    ∃ (u : C2Space sec6T (SpatialLp 2 sec6Domain))
      (u_ptw : C2Space sec6T (LinftyPtw sec6Domain (Fin 2 → ℝ))),
      IsConvergentKernel 2 sec6Delta sec6Kernel ∧
      kernelConstL 2 sec6Kernel = 36 * sec6Young / sec6Delta ^ 2 ∧
      (∀ t : Set.Icc (0 : ℝ) sec6T,
        LinftyPtw.iotaRestrictCLM measurableSet_sec6Domain volume (u_ptw t) = u t) ∧
      (∃ KStar : ℝ≥0, ∀ t : Set.Icc (0 : ℝ) sec6T, LipschitzWith KStar (u_ptw t)) ∧
      ∃ t : Set.Icc (0 : ℝ) sec6T, u.derivMap t ≠ 0 := by
  have hω := sec6Kernel_isConvergent
  have hL : kernelConstL 2 sec6Kernel = 36 * sec6Young / sec6Delta ^ 2 :=
    kernelConstL_coneKernel sec6Young sec6Delta_pos
  let b_ptw : C(Set.Icc (0 : ℝ) sec6T, LinftyPtw sec6Domain (Fin 2 → ℝ)) := 0
  let v₀ := LinftyPtw.iotaRestrictCLM measurableSet_sec6Domain volume sec6VelPtw
  let b := iotaForcingCLM sec6T measurableSet_sec6Domain b_ptw
  obtain ⟨u, hu, _⟩ := existsUnique_contSecondOrderSol_unit sec6Domain sec6Th
    hω.toIsAdmissibleKernel sec6T_pos b 0 v₀
  have hu_ptw_match : IsSecondOrderMemorySol sec6T_pos.le 1
      (contOperator sec6Th hω.toIsAdmissibleKernel sec6T_pos sec6Domain)
      (iotaForcingCLM sec6T measurableSet_sec6Domain b_ptw)
      (LinftyPtw.iotaRestrictCLM measurableSet_sec6Domain volume 0) v₀ u := by
    simpa [b, map_zero] using hu
  obtain ⟨u_ptw, _, hrep, _, _, hglob⟩ := exists_ptwRep_of_contSol (le_refl 2) sec6Th hω
    sec6T_pos measurableSet_sec6Domain isBounded_sec6Domain one_pos b_ptw 0 sec6VelPtw
    hu_ptw_match
  have hu0 : LipschitzWith 1 (0 : LinftyPtw sec6Domain (Fin 2 → ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [LinftyPtw.zero_apply]
  have hb_lip : ∀ s : Set.Icc (0 : ℝ) sec6T, LipschitzWith 1 (b_ptw s) := fun _ ↦ hu0
  obtain ⟨KStar, hKStar⟩ := hglob 1 hu0 lipschitzWith_sec6VelPtw hb_lip
  have hderiv_ne : u.derivMap ⟨0, le_rfl, sec6T_pos.le⟩ ≠ 0 := by
    have hinit : u.derivMap ⟨0, le_rfl, sec6T_pos.le⟩ = v₀ :=
      ((isSecondOrderMemorySol_def _ _ _ _ _ _ _).mp hu).2.2
    rw [hinit]; exact iota_sec6VelPtw_ne_zero
  exact ⟨u, u_ptw, hω, hL, hrep, ⟨KStar, hKStar⟩, ⟨0, le_rfl, sec6T_pos.le⟩, hderiv_ne⟩

/-- Unconditional non-degenerate joint-hypothesis witness theorem for semi-discrete convergence
(Theorem 3.15), fully discrete convergence & rate (Theorem 4.4), and integrity convergence
(Corollary 4.5) on $\Omega = (0, 2) \times (0, 1)$ with `coneKernel 100 (1/5)`,
`exactVolumeWeights`, and $N_k = k + 1$, $\kappa_k = \frac{1}{10} \cdot 2^{-k}$. -/
theorem exists_nondegenerate_fullyDiscrete_and_integrity_witness :
    let κ_seq := sec6GridStep sec6T
    let o_seq := sec6GridOffset sec6T
    let N : ℕ → ℕ := fun k ↦ k + 1
    ∃ (R θ : ℝ) (_ : Metric.HasInteriorConeCondition R θ sec6Domain)
      (u_cont : C2Space sec6T (SpatialLp 2 sec6Domain))
      (u_d : ∀ k, C2Space sec6T (DiscrSpace isBounded_sec6Domain
        (sec6GridStep_pos sec6T_pos k) (o_seq k)))
      (u₀_d v₀_d : ∀ k, DiscrSpace isBounded_sec6Domain
        (sec6GridStep_pos sec6T_pos k) (o_seq k))
      (b_d : ∀ k, C(Set.Icc (0 : ℝ) sec6T,
        DiscrSpace isBounded_sec6Domain (sec6GridStep_pos sec6T_pos k) (o_seq k))),
      IsSecondOrderMemorySol sec6T_pos.le 1
        (contOperator sec6Th sec6Kernel_isConvergent.toIsAdmissibleKernel
          sec6T_pos sec6Domain) 0 0 0 u_cont ∧
      (Tendsto (fun k ↦ ‖u_cont.toC1Space -
          embedOpC1 measurableSet_sec6Domain isBounded_sec6Domain
            (sec6GridStep_pos sec6T_pos k) (o_seq k) sec6T (u_d k).toC1Space‖)
          atTop (nhds 0)) ∧
      ((fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
          ‖u_cont (gridTime sec6T_pos.le (Nat.succ_pos k) n) -
            embedOp measurableSet_sec6Domain isBounded_sec6Domain
              (sec6GridStep_pos sec6T_pos k) (o_seq k)
              (fullDiscrSeq sec6T_pos.le sec6Th sec6Kernel isBounded_sec6Domain
                (sec6GridStep_pos sec6T_pos k) (o_seq k) (b_d k) (Nat.succ_pos k)
                (u₀_d k) (v₀_d k) n)‖)) =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k)) ∧
      ((fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun l ↦
          ‖contIntegrity sec6Th sec6Delta sec6Domain u_cont.toContinuousMap
              (gridTime sec6T_pos.le (Nat.succ_pos k) l) -
            embedScalarOp measurableSet_sec6Domain isBounded_sec6Domain
              (sec6GridStep_pos sec6T_pos k) (o_seq k)
              (discrIntegrity sec6Th isBounded_sec6Domain
                (sec6GridStep_pos sec6T_pos k) (o_seq k)
                (exactVolumeWeights sec6Delta (κ_seq k) (o_seq k))
                (fullDiscrSeq sec6T_pos.le sec6Th sec6Kernel isBounded_sec6Domain
                  (sec6GridStep_pos sec6T_pos k) (o_seq k) (b_d k) (Nat.succ_pos k)
                  (u₀_d k) (v₀_d k)) l)‖)) =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k)) := by
  let κ_seq := sec6GridStep sec6T
  let o_seq := sec6GridOffset sec6T
  let hκ_pos : ∀ k, 0 < κ_seq k := sec6GridStep_pos sec6T_pos
  let N : ℕ → ℕ := fun k ↦ k + 1
  have hN_tend : Tendsto N atTop atTop := tendsto_add_atTop_nat 1
  let u₀_d : ∀ k, DiscrSpace isBounded_sec6Domain (hκ_pos k) (o_seq k) := fun _ ↦ 0
  let v₀_d : ∀ k, DiscrSpace isBounded_sec6Domain (hκ_pos k) (o_seq k) := fun _ ↦ 0
  let b_d : ∀ k, C(Set.Icc (0 : ℝ) sec6T,
      DiscrSpace isBounded_sec6Domain (hκ_pos k) (o_seq k)) := fun _ ↦ 0
  obtain ⟨u_cont, hu_cont, _⟩ := existsUnique_contSecondOrderSol_unit sec6Domain sec6Th
    sec6Kernel_isConvergent.toIsAdmissibleKernel sec6T_pos 0 0 0
  choose u_d hu_d using fun k ↦ (existsUnique_semiDiscreteSol sec6T_pos one_pos sec6Th
    sec6Kernel_isConvergent.toIsMonotoneKernel measurableSet_sec6Domain isBounded_sec6Domain
    (hκ_pos k) (o_seq k) (b_d k) (u₀_d k) (v₀_d k)).exists
  obtain ⟨R, _, θ, _, hcone⟩ := exists_hasInteriorConeCondition_sec6Domain
  have hsetup := sec6_zeroData_discrete_setup measurableSet_sec6Domain isBounded_sec6Domain
    sec6T_pos
  have hsemi := tendsto_semiDiscreteSol_c1 (le_refl 2) sec6Kernel_isConvergent sec6T_pos one_pos
    sec6Th measurableSet_sec6Domain isBounded_sec6Domain hκ_pos o_seq 0 0 0 b_d u₀_d v₀_d u_cont
    hu_cont u_d hu_d tendsto_sec6GridStep hsetup.1 hsetup.1 hsetup.2.2.1
  have hfull := isBigO_fullDiscrSeq_c0_of_secondOrder (le_refl 2) sec6Kernel_isConvergent
    sec6T_pos sec6Th measurableSet_sec6Domain isBounded_sec6Domain hκ_pos tendsto_sec6GridStep
    o_seq N (fun k ↦ Nat.succ_pos k) hN_tend b_d u₀_d v₀_d u_cont hu_cont
    (LipschitzWith.const (0 : SpatialLp 2 sec6Domain)) hsetup.2.1 hsetup.2.1 hsetup.2.2.2
  have hw : ∀ k, IsPartialAreaWeights sec6Delta (κ_seq k) (o_seq k)
      (exactVolumeWeights sec6Delta (κ_seq k) (o_seq k)) :=
    fun k ↦ isPartialAreaWeights_exactVolume sec6Delta (hκ_pos k) (o_seq k)
  have hint := isBigO_integrity_c0 (le_refl 2) sec6Kernel_isConvergent sec6T_pos sec6Th
    measurableSet_sec6Domain isBounded_sec6Domain hcone hκ_pos tendsto_sec6GridStep o_seq N
    (fun k ↦ Nat.succ_pos k) hN_tend (fun k ↦ exactVolumeWeights sec6Delta (κ_seq k) (o_seq k))
    hw b_d u₀_d v₀_d u_cont hu_cont (LipschitzWith.const (0 : SpatialLp 2 sec6Domain))
    hsetup.2.1 hsetup.2.1 hsetup.2.2.2
  exact ⟨R, θ, hcone, u_cont, u_d, u₀_d, v₀_d, b_d, hu_cont, hsemi, hfull, hint⟩

/-- Unconditional non-degenerate joint-hypothesis witness theorem for the homogeneous Dirichlet
volume constraint formulation (Section 7: Propositions 7.1–7.2, Corollaries 7.3 & 7.5) on
$\Omega = (0, 2) \times (0, 1)$ and $\Omega_I = \mathrm{sec6DirichletCollar}(1/5)$. -/
theorem exists_nondegenerate_dirichlet_witness :
    let κ_seq := sec6GridStep sec6T
    let o_seq := sec6GridOffset sec6T
    let N : ℕ → ℕ := fun k ↦ k + 1
    ∃ (u_cont : C2Space sec6T (SpatialLp 2 sec6Domain))
      (u_d : ∀ k, C2Space sec6T (DiscrSpace isBounded_sec6Domain
        (sec6GridStep_pos sec6T_pos k) (o_seq k)))
      (u₀_d v₀_d : ∀ k, DiscrSpace isBounded_sec6Domain
        (sec6GridStep_pos sec6T_pos k) (o_seq k))
      (b_d : ∀ k, C(Set.Icc (0 : ℝ) sec6T,
        DiscrSpace isBounded_sec6Domain (sec6GridStep_pos sec6T_pos k) (o_seq k))),
      IsSecondOrderMemorySol sec6T_pos.le 1
        (dirichletContSumOp sec6Th sec6Kernel_isConvergent.toIsAdmissibleKernel
          sec6T_pos isOpen_sec6Domain.measurableSet
          (isOpen_sec6DirichletCollar sec6Delta).measurableSet) 0 0 0 u_cont ∧
      (Tendsto (fun k ↦ ‖u_cont.toC1Space -
          embedOpC1 isOpen_sec6Domain.measurableSet isBounded_sec6Domain
            (sec6GridStep_pos sec6T_pos k) (o_seq k) sec6T (u_d k).toC1Space‖)
          atTop (nhds 0)) ∧
      ((fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
          ‖u_cont (gridTime sec6T_pos.le (Nat.succ_pos k) n) -
            embedOp isOpen_sec6Domain.measurableSet isBounded_sec6Domain
              (sec6GridStep_pos sec6T_pos k) (o_seq k)
              (dirichletFullDiscrSeq sec6T_pos.le sec6Th sec6Kernel isBounded_sec6Domain
                (isBounded_sec6DirichletCollar sec6Delta_pos)
                (sec6GridStep_pos sec6T_pos k) (o_seq k) (b_d k) (Nat.succ_pos k)
                (u₀_d k) (v₀_d k) n)‖)) =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k)) := by
  let κ_seq := sec6GridStep sec6T
  let o_seq := sec6GridOffset sec6T
  let hκ_pos : ∀ k, 0 < κ_seq k := sec6GridStep_pos sec6T_pos
  let N : ℕ → ℕ := fun k ↦ k + 1
  have hN_tend : Tendsto N atTop atTop := tendsto_add_atTop_nat 1
  have hΩ_open := isOpen_sec6Domain
  have hΩI_open := isOpen_sec6DirichletCollar sec6Delta
  have hΩ_bdd := isBounded_sec6Domain
  have hΩI_bdd := isBounded_sec6DirichletCollar sec6Delta_pos
  have hdisj := disjoint_sec6Domain_sec6DirichletCollar sec6Delta
  let u₀_d : ∀ k, DiscrSpace hΩ_bdd (hκ_pos k) (o_seq k) := fun _ ↦ 0
  let v₀_d : ∀ k, DiscrSpace hΩ_bdd (hκ_pos k) (o_seq k) := fun _ ↦ 0
  let b_d : ∀ k, C(Set.Icc (0 : ℝ) sec6T, DiscrSpace hΩ_bdd (hκ_pos k) (o_seq k)) :=
    fun _ ↦ 0
  obtain ⟨u_cont, hu_cont, _⟩ := existsUnique_dirichletContSecondOrderSol sec6Domain
    (sec6DirichletCollar sec6Delta) sec6Th sec6Kernel_isConvergent.toIsAdmissibleKernel sec6T_pos
    one_pos hΩ_open.measurableSet hΩI_open.measurableSet 0 0 0
  choose u_d hu_d using fun k ↦ (existsUnique_dirichletSemiDiscreteSol sec6T_pos one_pos sec6Th
    sec6Kernel_isConvergent.toIsMonotoneKernel hΩ_open.measurableSet hΩI_open.measurableSet
    hΩ_bdd hΩI_bdd (hκ_pos k) (o_seq k) (b_d k) (u₀_d k) (v₀_d k)).exists
  have hsetup := sec6_zeroData_discrete_setup hΩ_open.measurableSet hΩ_bdd sec6T_pos
  have hsemi := tendsto_dirichletSemiDiscreteSol_c1_of_isOpen (le_refl 2) sec6Kernel_isConvergent
    sec6T_pos one_pos sec6Th hΩ_open hΩI_open hΩ_bdd hΩI_bdd hdisj hκ_pos o_seq 0 0 0 b_d u₀_d
    v₀_d u_cont hu_cont u_d hu_d tendsto_sec6GridStep hsetup.1 hsetup.1 hsetup.2.2.1
  have hfull := isBigO_dirichletFullDiscrSeq_c0_of_secondOrder (le_refl 2) sec6Kernel_isConvergent
    sec6T_pos sec6Th hΩ_open.measurableSet hΩI_open.measurableSet hΩ_bdd hΩI_bdd hdisj hκ_pos
    tendsto_sec6GridStep o_seq N (fun k ↦ Nat.succ_pos k) hN_tend b_d u₀_d v₀_d u_cont hu_cont
    (LipschitzWith.const (0 : SpatialLp 2 sec6Domain)) hsetup.2.1 hsetup.2.1 hsetup.2.2.2
  exact ⟨u_cont, u_d, u₀_d, v₀_d, b_d, hu_cont, hsemi, hfull⟩

end NonDegenerateWitnesses

end Papers.arxiv_2610_13355
