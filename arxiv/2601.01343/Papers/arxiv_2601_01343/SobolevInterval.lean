module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenjie Zhong, Zhipeng Li, Shangzhi Xu,
   Xiaohu Li, Luodan Zhang, Jianjun Yuan, "A Globally Convergent Variational Framework for Mode
   Number Detection via Spectral Cutting Curves", arXiv:2601.01343 (v3),
   https://arxiv.org/abs/2601.01343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Analysis.Sobolev.IntervalWirtinger

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional `H²(a, b)` Carrier, Clamped Traces, and Wirtinger Coercivity

Sets up the canonical interval Sobolev carrier `H2Interval a b := W^{2,2}(a, b)` on `(a, b)`
(`a < b`), its bounded linear value, first-derivative, second-derivative, continuous
representative, and clamped boundary trace operators, together with the double Dirichlet
Wirtinger coercivity inequality used throughout `Papers.arxiv_2601_01343`.

## Main declarations

* `Papers.arxiv_2601_01343.L2Interval`, `Papers.arxiv_2601_01343.H2Interval`: canonical
  `L²(a, b)` and `H²(a, b)` spaces.
* `Papers.arxiv_2601_01343.h2ValL`, `Papers.arxiv_2601_01343.h2D1L`,
  `Papers.arxiv_2601_01343.h2D2L`, `Papers.arxiv_2601_01343.h2RepL`,
  `Papers.arxiv_2601_01343.h2DerivRepL`, `Papers.arxiv_2601_01343.h2ClampedTraceL`:
  bounded linear projections, continuous representatives, and clamped endpoint traces.
* `Papers.arxiv_2601_01343.clampedSet`, `Papers.arxiv_2601_01343.isClosed_clampedSet`,
  `Papers.arxiv_2601_01343.convex_clampedSet`: affine subspace of clamped functions.
* `Papers.arxiv_2601_01343.wirtingerCoercivityConst`,
  `Papers.arxiv_2601_01343.norm_h2D1L_le_wirtinger`,
  `Papers.arxiv_2601_01343.norm_h2ValL_le_wirtinger`,
  `Papers.arxiv_2601_01343.wirtinger_mul_norm_sq_le_h2D2L_sq`: double Dirichlet Wirtinger
  coercivity on `H²₀(a, b)`.

## Source correspondence

* `main.tex` (`arXiv:2601.01343v3`):
  * Eq. `(\ref{con})` (lines 196–200): `h2ClampedTraceL`, `clampedSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval RealInnerProductSpace Topology

namespace Papers.arxiv_2601_01343

/-! ### Canonical interval Sobolev spaces, projections, and traces -/

/-- The Lebesgue Hilbert space `L²(a, b)` on an open interval `(a, b)`. -/
abbrev L2Interval (a b : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (Ioo a b))

/-- The second-order Sobolev space `H²(a, b) = W^{2,2}(a, b)` via `TauCeti.Wkp`. -/
abbrev H2Interval (a b : ℝ) : Type :=
  TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2

/-- The bounded linear `L²(a, b)` value projection `H²(a, b) →L[ℝ] L²(a, b)`. -/
def h2ValL (a b : ℝ) : H2Interval a b →L[ℝ] L2Interval a b :=
  TauCeti.Wkp.valueL 2

/-- Defining formula for `h2ValL`. -/
theorem h2ValL_apply (a b : ℝ) (u : H2Interval a b) :
    h2ValL a b u = TauCeti.Wkp.value 2 u :=
  TauCeti.Wkp.valueL_apply 2 u

/-- The bounded linear weak first-derivative map `H²(a, b) →L[ℝ] L²(a, b)`. -/
def h2D1L (a b : ℝ) : H2Interval a b →L[ℝ] L2Interval a b :=
  TauCeti.W1p.gradientL.comp (TauCeti.Wkp.lowerOrderL 1)

/-- Defining formula for `h2D1L`. -/
theorem h2D1L_apply (a b : ℝ) (u : H2Interval a b) :
    h2D1L a b u = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) := by
  let u1 : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrderL 1 u
  have h1 : h2D1L a b u = TauCeti.W1p.gradientL u1 := rfl
  rw [h1, TauCeti.W1p.gradientL_apply]
  congr 1
  exact TauCeti.Wkp.lowerOrderL_apply 1 u

/-- The bounded linear scalar weak second-derivative map `H²(a, b) →L[ℝ] L²(a, b)`. -/
def h2D2L (a b : ℝ) : H2Interval a b →L[ℝ] L2Interval a b :=
  TauCeti.W1p.gradientL.comp (TauCeti.Wkp.derivW1pL a b 2)

/-- Defining formula for `h2D2L`. -/
theorem h2D2L_apply (a b : ℝ) (u : H2Interval a b) :
    h2D2L a b u = TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 u) := by
  have h1 : h2D2L a b u = TauCeti.W1p.gradientL (TauCeti.Wkp.derivW1pL a b 2 u) := rfl
  rw [h1, TauCeti.W1p.gradientL_apply]

/-- Almost everywhere on `(a, b)`, `h2D2L a b u` agrees with `x ↦ iteratedGradient 1 u x 1`. -/
theorem h2D2L_ae_eq_iteratedGradient (a b : ℝ) (u : H2Interval a b) :
    (h2D2L a b u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 := by
  rw [h2D2L_apply]
  exact TauCeti.Wkp.gradient_derivW1pL_ae u

/-- In 1D, the `L²` norm of `h2D2L a b u` equals `‖TauCeti.Wkp.iteratedGradient 1 u‖`. -/
theorem norm_h2D2L (a b : ℝ) (u : H2Interval a b) :
    ‖h2D2L a b u‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hae : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖h2D2L a b u x‖ = ‖TauCeti.Wkp.iteratedGradient 1 u x‖ := by
    filter_upwards [h2D2L_ae_eq_iteratedGradient a b u] with x hx
    rw [hx, Real.norm_eq_abs]
    set A := TauCeti.Wkp.iteratedGradient 1 u x
    refine le_antisymm ?_ ?_
    · simpa using A.le_opNorm (1 : ℝ)
    · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
      have hv : A v = v * A 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
      rw [hv, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm |v| |A 1|]
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae

/-- For `u ∈ H²(a, b)`, `‖u‖² = ‖h2ValL a b u‖² + ‖h2D1L a b u‖² + ‖h2D2L a b u‖²`. -/
theorem norm_sq_h2Interval (a b : ℝ) (u : H2Interval a b) :
    ‖u‖ ^ 2 = ‖h2ValL a b u‖ ^ 2 + ‖h2D1L a b u‖ ^ 2 + ‖h2D2L a b u‖ ^ 2 := by
  have h1 := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
  have h2 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (TauCeti.Wkp.lowerOrder 1 u)
  rw [TauCeti.Wkp.value_lowerOrder_one] at h2
  have h2' : ‖TauCeti.Wkp.lowerOrder 1 u‖ ^ 2 =
      ‖TauCeti.Wkp.value 2 u‖ ^ 2 +
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)‖ ^ 2 := h2
  rw [h1, h2', ← h2ValL_apply, ← h2D1L_apply, ← norm_h2D2L]

/-- Continuous representative on `[a, b]` of `u ∈ H²(a, b)` as a bounded linear map. -/
def h2RepL {a b : ℝ} (hab : a < b) : H2Interval a b →L[ℝ] C(Icc a b, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL hab).comp (TauCeti.Wkp.lowerOrderL 1)

/-- Defining formula for `h2RepL`. -/
theorem h2RepL_apply {a b : ℝ} (hab : a < b) (u : H2Interval a b) :
    h2RepL hab u = TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 u) := by
  have h1 : h2RepL hab u =
      TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrderL 1 u) := rfl
  rw [h1, TauCeti.Wkp.lowerOrderL_apply]

/-- Almost everywhere on `(a, b)`, `h2ValL a b u` agrees with `h2RepL hab u` on `[a, b]`. -/
theorem h2ValL_ae_eq_h2RepL {a b : ℝ} (hab : a < b) (u : H2Interval a b) :
    (h2ValL a b u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ h2RepL hab u (projIcc a b hab.le t) := by
  rw [h2ValL_apply, ← TauCeti.Wkp.value_lowerOrder_one, h2RepL_apply]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 u)

/-- Continuous representative on `[a, b]` of the first derivative `u'` for `u ∈ H²(a, b)`. -/
def h2DerivRepL {a b : ℝ} (hab : a < b) : H2Interval a b →L[ℝ] C(Icc a b, ℝ) :=
  TauCeti.Wkp.derivIntervalRepresentativeL hab

/-- Almost everywhere on `(a, b)`, `h2D1L a b u` agrees with `h2DerivRepL hab u` on `[a, b]`. -/
theorem h2D1L_ae_eq_h2DerivRepL {a b : ℝ} (hab : a < b) (u : H2Interval a b) :
    (h2D1L a b u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ h2DerivRepL hab u (projIcc a b hab.le t) := by
  rw [h2D1L_apply]
  exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u

/-- At every `x ∈ (a, b)`, `h2RepL hab u` has classical derivative `h2DerivRepL hab u x`. -/
theorem hasDerivAt_h2RepL {a b : ℝ} (hab : a < b) (u : H2Interval a b) {x : ℝ}
    (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t ↦ h2RepL hab u (projIcc a b hab.le t))
      (h2DerivRepL hab u ⟨x, Ioo_subset_Icc_self hx⟩) x := by
  have h := TauCeti.Wkp.hasDerivAt_intervalRepresentativeL hab u hx
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by rw [h2RepL_apply])

/-- Endpoint value trace `(u(a), u(b))` for `u ∈ H²(a, b)`. -/
def h2TraceValL {a b : ℝ} (hab : a < b) : H2Interval a b →L[ℝ] ℝ × ℝ :=
  (TauCeti.W1p.intervalTraceL hab).comp (TauCeti.Wkp.lowerOrderL 1)

/-- Evaluating `h2RepL hab u` at the endpoints yields `h2TraceValL hab u`. -/
theorem h2TraceValL_eq_pair {a b : ℝ} (hab : a < b) (u : H2Interval a b) :
    h2TraceValL hab u =
      (h2RepL hab u ⟨a, left_mem_Icc.2 hab.le⟩,
        h2RepL hab u ⟨b, right_mem_Icc.2 hab.le⟩) := by
  let u1 : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := TauCeti.Wkp.lowerOrderL 1 u
  have h1 : h2TraceValL hab u = TauCeti.W1p.intervalTraceL hab u1 := rfl
  have hu1 : u1 = TauCeti.Wkp.lowerOrder 1 u := TauCeti.Wkp.lowerOrderL_apply 1 u
  rw [h1, TauCeti.W1p.intervalTraceL_apply, h2RepL_apply]
  simp only [hu1]

/-- Endpoint first-derivative trace `(u'(a), u'(b))` for `u ∈ H²(a, b)`. -/
def h2TraceDerivL {a b : ℝ} (hab : a < b) : H2Interval a b →L[ℝ] ℝ × ℝ :=
  (TauCeti.W1p.intervalTraceL hab).comp (TauCeti.Wkp.derivW1pL a b 2)

/-- Evaluating `h2DerivRepL hab u` at the endpoints yields `h2TraceDerivL hab u`. -/
theorem h2TraceDerivL_eq_pair {a b : ℝ} (hab : a < b) (u : H2Interval a b) :
    h2TraceDerivL hab u =
      (h2DerivRepL hab u ⟨a, left_mem_Icc.2 hab.le⟩,
        h2DerivRepL hab u ⟨b, right_mem_Icc.2 hab.le⟩) := by
  change TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.derivW1pL a b 2 u) = _
  rw [TauCeti.W1p.intervalTraceL_apply]
  have hdef : h2DerivRepL hab u =
      TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.derivW1pL a b 2 u) :=
    TauCeti.Wkp.derivIntervalRepresentativeL_def hab u
  rw [hdef]

/-- Combined clamped boundary trace `((u(a), u(b)), (u'(a), u'(b)))` for `u ∈ H²(a, b)`. -/
def h2ClampedTraceL {a b : ℝ} (hab : a < b) :
    H2Interval a b →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  (h2TraceValL hab).prod (h2TraceDerivL hab)

/-- Evaluating `h2ClampedTraceL` gives the endpoint value and derivative pairs. -/
theorem h2ClampedTraceL_apply {a b : ℝ} (hab : a < b) (u : H2Interval a b) :
    h2ClampedTraceL hab u = (h2TraceValL hab u, h2TraceDerivL hab u) :=
  rfl

/-- Affine clamped domain `{g ∈ H²(a, b) | h2ClampedTraceL hab g = bc}`. -/
def clampedSet {a b : ℝ} (hab : a < b) (bc : (ℝ × ℝ) × (ℝ × ℝ)) :
    Set (H2Interval a b) :=
  {g | h2ClampedTraceL hab g = bc}

/-- Defining membership characterization of `clampedSet`. -/
@[grind =]
theorem mem_clampedSet_iff {a b : ℝ} (hab : a < b) (bc : (ℝ × ℝ) × (ℝ × ℝ))
    {g : H2Interval a b} :
    g ∈ clampedSet hab bc ↔ h2ClampedTraceL hab g = bc :=
  Iff.rfl

/-- The clamped boundary domain `clampedSet hab bc` is norm-closed in `H²(a, b)`. -/
theorem isClosed_clampedSet {a b : ℝ} (hab : a < b) (bc : (ℝ × ℝ) × (ℝ × ℝ)) :
    IsClosed (clampedSet hab bc) :=
  isClosed_eq (h2ClampedTraceL hab).continuous continuous_const

/-- The clamped boundary domain `clampedSet hab bc` is convex in `H²(a, b)`. -/
theorem convex_clampedSet {a b : ℝ} (hab : a < b) (bc : (ℝ × ℝ) × (ℝ × ℝ)) :
    Convex ℝ (clampedSet hab bc) := by
  intro x hx y hy s t _ _ hst
  rw [mem_clampedSet_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy]
  have h11 : s * bc.1.1 + t * bc.1.1 = bc.1.1 := by linear_combination bc.1.1 * hst
  have h12 : s * bc.1.2 + t * bc.1.2 = bc.1.2 := by linear_combination bc.1.2 * hst
  have h21 : s * bc.2.1 + t * bc.2.1 = bc.2.1 := by linear_combination bc.2.1 * hst
  have h22 : s * bc.2.2 + t * bc.2.2 = bc.2.2 := by linear_combination bc.2.2 * hst
  ext <;> simp [h11, h12, h21, h22]

/-! ### Double Dirichlet Wirtinger coercivity on clamped `H²₀(a, b)` -/

/-- Explicit Poincaré–Wirtinger coercivity constant on `H²₀(a, b)` (`a < b`). -/
def wirtingerCoercivityConst (a b : ℝ) : ℝ :=
  (1 + ((b - a) / Real.pi) ^ 2 + ((b - a) / Real.pi) ^ 4)⁻¹

/-- Defining formula for `wirtingerCoercivityConst`. -/
theorem wirtingerCoercivityConst_def (a b : ℝ) :
    wirtingerCoercivityConst a b =
      (1 + ((b - a) / Real.pi) ^ 2 + ((b - a) / Real.pi) ^ 4)⁻¹ :=
  rfl

/-- Positivity of `wirtingerCoercivityConst a b`. -/
theorem wirtingerCoercivityConst_pos (a b : ℝ) : 0 < wirtingerCoercivityConst a b := by
  rw [wirtingerCoercivityConst_def]
  positivity

private lemma intervalIntegral_sq_eq_norm_sq {a b : ℝ} (hab : a ≤ b) (u : L2Interval a b) :
    ∫ x in a..b, u x ^ 2 = ‖u‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hsq := Lp.integral_norm_sq_eq_norm_sq u
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- First-order clamped Wirtinger inequality: if `w ∈ H²(a, b)` has `h2TraceDerivL hab w = (0, 0)`,
then `‖h2D1L a b w‖ ≤ ((b - a) / π) * ‖h2D2L a b w‖`. -/
theorem norm_h2D1L_le_wirtinger {a b : ℝ} (hab : a < b) {w : H2Interval a b}
    (hw : h2TraceDerivL hab w = (0, 0)) :
    ‖h2D1L a b w‖ ≤ ((b - a) / Real.pi) * ‖h2D2L a b w‖ := by
  have hw' : TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.derivW1pL a b 2 w) = (0, 0) := hw
  have hwirt := TauCeti.W1p.integral_value_sq_le_wirtinger hab (TauCeti.Wkp.derivW1pL a b 2 w) hw'
  have hval : TauCeti.W1p.value (TauCeti.Wkp.derivW1pL a b 2 w) = h2D1L a b w := by
    rw [TauCeti.Wkp.value_derivW1pL w, h2D1L_apply]
  have hgrad : TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL a b 2 w) = h2D2L a b w := by
    rw [h2D2L_apply]
  rw [hval, hgrad, intervalIntegral_sq_eq_norm_sq hab.le (h2D1L a b w),
    intervalIntegral_sq_eq_norm_sq hab.le (h2D2L a b w)] at hwirt
  have hcoef : ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖ ^ 2 =
      (((b - a) / Real.pi) * ‖h2D2L a b w‖) ^ 2 := by ring
  rw [hcoef] at hwirt
  have hrhs_nn : 0 ≤ ((b - a) / Real.pi) * ‖h2D2L a b w‖ :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hab.le) Real.pi_pos.le) (norm_nonneg _)
  nlinarith [norm_nonneg (h2D1L a b w)]

/-- Zero-order clamped Wirtinger inequality: if `w ∈ H²(a, b)` has zero clamped trace
`h2ClampedTraceL hab w = ((0, 0), (0, 0))`, then
`‖h2ValL a b w‖ ≤ ((b - a) / π) ^ 2 * ‖h2D2L a b w‖`. -/
theorem norm_h2ValL_le_wirtinger {a b : ℝ} (hab : a < b) {w : H2Interval a b}
    (hw : h2ClampedTraceL hab w = ((0, 0), (0, 0))) :
    ‖h2ValL a b w‖ ≤ ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖ := by
  have hw0 : TauCeti.W1p.intervalTraceL hab (TauCeti.Wkp.lowerOrder 1 w) = (0, 0) := by
    rw [← TauCeti.Wkp.lowerOrderL_apply 1 w]
    exact congrArg Prod.fst hw
  have hwirt := TauCeti.W1p.integral_value_sq_le_wirtinger hab (TauCeti.Wkp.lowerOrder 1 w) hw0
  rw [TauCeti.Wkp.value_lowerOrder_one, ← h2ValL_apply, ← h2D1L_apply,
    intervalIntegral_sq_eq_norm_sq hab.le (h2ValL a b w),
    intervalIntegral_sq_eq_norm_sq hab.le (h2D1L a b w)] at hwirt
  have h1 := norm_h2D1L_le_wirtinger hab (congrArg Prod.snd hw)
  have h1_sq : ‖h2D1L a b w‖ ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖ ^ 2 := by
    have hrhs_nn : 0 ≤ ((b - a) / Real.pi) * ‖h2D2L a b w‖ :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hab.le) Real.pi_pos.le) (norm_nonneg _)
    nlinarith [norm_nonneg (h2D1L a b w)]
  have hcoef_nn : 0 ≤ ((b - a) / Real.pi) ^ 2 := sq_nonneg _
  have h2 : ‖h2ValL a b w‖ ^ 2 ≤ (((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖) ^ 2 := by
    have hpow : ((b - a) / Real.pi) ^ 2 * (((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖ ^ 2) =
        (((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖) ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_left h1_sq hcoef_nn]
  have hrhs_nn : 0 ≤ ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖ :=
    mul_nonneg (sq_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (h2ValL a b w)]

/-- Full `H²(a, b)` coercivity on clamped zero-trace functions:
`wirtingerCoercivityConst a b * ‖w‖ ^ 2 ≤ ‖h2D2L a b w‖ ^ 2`. -/
theorem wirtinger_mul_norm_sq_le_h2D2L_sq {a b : ℝ} (hab : a < b) {w : H2Interval a b}
    (hw : h2ClampedTraceL hab w = ((0, 0), (0, 0))) :
    wirtingerCoercivityConst a b * ‖w‖ ^ 2 ≤ ‖h2D2L a b w‖ ^ 2 := by
  have h1 := norm_h2D1L_le_wirtinger hab (congrArg Prod.snd hw)
  have h0 := norm_h2ValL_le_wirtinger hab hw
  have h0_sq : ‖h2ValL a b w‖ ^ 2 ≤ ((b - a) / Real.pi) ^ 4 * ‖h2D2L a b w‖ ^ 2 := by
    have hnn : 0 ≤ ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖ := by positivity
    nlinarith [norm_nonneg (h2ValL a b w)]
  have h1_sq : ‖h2D1L a b w‖ ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ‖h2D2L a b w‖ ^ 2 := by
    have hnn : 0 ≤ ((b - a) / Real.pi) * ‖h2D2L a b w‖ :=
      mul_nonneg (div_nonneg (sub_nonneg.2 hab.le) Real.pi_pos.le) (norm_nonneg _)
    nlinarith [norm_nonneg (h2D1L a b w)]
  have hsum : ‖w‖ ^ 2 ≤
      (1 + ((b - a) / Real.pi) ^ 2 + ((b - a) / Real.pi) ^ 4) * ‖h2D2L a b w‖ ^ 2 := by
    rw [norm_sq_h2Interval]
    linarith
  have hden : 0 < 1 + ((b - a) / Real.pi) ^ 2 + ((b - a) / Real.pi) ^ 4 := by positivity
  rw [wirtingerCoercivityConst_def, inv_mul_le_iff₀ hden]
  exact hsum

/-- Equivalent upper form `‖w‖ ^ 2 ≤ (wirtingerCoercivityConst a b)⁻¹ * ‖h2D2L a b w‖ ^ 2`. -/
theorem norm_sq_le_wirtinger_mul_h2D2L_sq {a b : ℝ} (hab : a < b) {w : H2Interval a b}
    (hw : h2ClampedTraceL hab w = ((0, 0), (0, 0))) :
    ‖w‖ ^ 2 ≤ (wirtingerCoercivityConst a b)⁻¹ * ‖h2D2L a b w‖ ^ 2 := by
  have h := wirtinger_mul_norm_sq_le_h2D2L_sq hab hw
  have hc := wirtingerCoercivityConst_pos a b
  rw [le_inv_mul_iff₀ hc]
  linarith

end Papers.arxiv_2601_01343
