module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_08618.DiscreteDisplacement
public import Papers.arxiv_2602_08618.GeometricProgramming

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unconstrained Geometric Programming: Accelerated Convergence and Examples

Formalizes the geometric programming convergence rate, inline dual
estimation bounds (`L1324–L1328`) with the `x₀ ≠ 0` discrepancy counterexample and repair, and
the concrete two-dimensional lower-unbounded geometric programming example (`L1522–L1525`) from
Keiya Sakabe, *"Nesterov's Accelerated Gradient for Unbounded Convex Functions Finds the
Minimum-Norm Point in the Dual Space"* (`arXiv:2602.08618`), under standard Lean axioms.

## Main declarations

* Shifted-objective convergence for geometric programming:
  `shiftedObj_geomProg_nag_le_of_delta`, `geomProg_shiftedObj_nag_rate`,
  `geomProg_shiftedObj_nagTwo_rate`, `isBigO_geomProg_shiftedObj_nag`,
  `isBigO_geomProg_shiftedObj_nagTwo`, `geomProg_shiftedObj_eq_iInf_of_affineDim_zero`.
* Inline dual estimation bounds and `x₀ ≠ 0` discrepancy (`L1324–L1328`):
  `geomProg_nagPSeq_sub_minNormPoint_sq_le_zero`, `geomProg_nagQSeq_sub_minNormPoint_sq_le_zero`,
  `geomProg_nagPSeq_sub_minNormPoint_sq_le`, `geomProg_nagQSeq_sub_minNormPoint_sq_le`,
  `exists_geomProg_nonzero_init_counterexample`.
* Concrete 2D lower-unbounded geometric program (`L1522–L1525`) and joint non-vacuity witness:
  `gp2DWeight`, `gp2DExp`, `gp2D_affineDim`, `gp2D_lipschitz`, `gp2D_minNormPoint`,
  `gp2D_not_bddBelow`, `gp2D_iInf_shiftedObj`, `gp2D_joint_nonvacuity`.

## Source correspondence

* `main.tex`: Section 5.3 (`\label{sec:geometric}`, `L1324–L1328`, `L1349–L1360`), Section 6
  (`L1522–L1525`).

## Formalization Notes

* At `main.tex:1326–1327`, the inline dual-estimation inequalities for geometric programming write
  `B_k (f(x_0) - \log c_{\min})` and `\tilde B_k (f(x_0) - \log c_{\min})` directly from
  `\label{cor:NAG-detection}` (which assumes `x_0 = 0`). When `x_0 ≠ 0`, `f(x_0) - \log c_{\min}`
  can be negative while the left-hand side squared distances are nonnegative, so the literal
  inequalities fail (`exists_geomProg_nonzero_init_counterexample`). The zero-initialization
  versions hold (`geomProg_nagPSeq_sub_minNormPoint_sq_le_zero`,
  `geomProg_nagQSeq_sub_minNormPoint_sq_le_zero`), and the general `x_0` versions hold with the
  boundary term `‖x₀‖ * ‖∇f(x₀)‖` from `\label{prop:boundeddual}`
  (`geomProg_nagPSeq_sub_minNormPoint_sq_le`, `geomProg_nagQSeq_sub_minNormPoint_sq_le`).
-/

public section

noncomputable section

open Asymptotics Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2602_08618

/-! ### Shifted-Objective Convergence for Geometric Programming (`thm:geometric-g`) -/

section GeometricConvergenceRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Trade-off bound for geometric programming**: for `x₀ = 0`, `k ≥ 1`, and `0 < δ < 2 β`,
`g(x^{(k)}) - inf g ≤ δ + (2 / A_k) ((m / φ) log(2 β / δ))^2`. -/
theorem shiftedObj_geomProg_nag_le_of_delta {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hm : 1 ≤ Convex.affineDim (Set.range ω)) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x y z : ℕ → E}
    (hm_nag : IsNagMethod (geomProgObj c ω) A 0 x y z) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ : δ < 2 * geomProgBeta c) :
    shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u ≤
      δ + (2 / A k) *
        ((Convex.affineDim (Set.range ω) : ℝ) / geomProgFacetGap ω *
          Real.log (2 * geomProgBeta c / δ)) ^ 2 := by
  have hf := isSmoothConvex_geomProgObj hc (geomProgLipschitz_pos_of_affineDim_pos hm)
  obtain ⟨w, _, hw_norm, hw_val⟩ := exists_geomProg_shiftedObj_diameter_bound hc ω hδ₀ hδ
  have hnag := shiftedObj_nagDiscrete_le hf hA hm_nag w hk
  rw [sub_zero] at hnag
  have hAk_pos : 0 < A k := hA.pos hk
  have hsq : ‖w‖ ^ 2 ≤
      ((Convex.affineDim (Set.range ω) : ℝ) / geomProgFacetGap ω *
        Real.log (2 * geomProgBeta c / δ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
  have hmul : 2 * ‖w‖ ^ 2 / A k ≤
      (2 / A k) *
        ((Convex.affineDim (Set.range ω) : ℝ) / geomProgFacetGap ω *
          Real.log (2 * geomProgBeta c / δ)) ^ 2 :=
    (show 2 * ‖w‖ ^ 2 / A k = (2 / A k) * ‖w‖ ^ 2 by ring) ▸
      mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- **Main convergence rate for geometric programming**: for
`x₀ = 0` and any `k` with `A_k > m^2 / (β φ^2)`, proves `1 ≤ k` and both bounds
`‖∇f(x^{(k)}) - p⋆‖^2 / (2 L_Ω) ≤ g(x^{(k)}) - inf g ≤
(2 m^2 / (φ^2 A_k)) (1 + log^2 (β φ^2 A_k / m^2))`. -/
theorem geomProg_shiftedObj_nag_rate {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hm : 1 ≤ Convex.affineDim (Set.range ω)) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x y z : ℕ → E}
    (hm_nag : IsNagMethod (geomProgObj c ω) A 0 x y z) {k : ℕ}
    (hkA : (Convex.affineDim (Set.range ω) : ℝ) ^ 2 /
      (geomProgBeta c * geomProgFacetGap ω ^ 2) < A k) :
    1 ≤ k ∧
      ‖gradient (geomProgObj c ω) (x k) - minNormPoint (geomProgObj c ω)‖ ^ 2 /
          (2 * geomProgLipschitz ω) ≤
        shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u ∧
      shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u ≤
        (2 * (Convex.affineDim (Set.range ω) : ℝ) ^ 2 / (geomProgFacetGap ω ^ 2 * A k)) *
          (1 + Real.log (geomProgBeta c * geomProgFacetGap ω ^ 2 * A k /
            (Convex.affineDim (Set.range ω) : ℝ) ^ 2) ^ 2) := by
  set m : ℝ := (Convex.affineDim (Set.range ω) : ℝ)
  set β : ℝ := geomProgBeta c
  set φ : ℝ := geomProgFacetGap ω
  set L : ℝ := geomProgLipschitz ω
  set f : E → ℝ := geomProgObj c ω
  have hm_pos : 0 < m := by
    dsimp [m]; exact_mod_cast (by omega : 0 < Convex.affineDim (Set.range ω))
  have hβ : 0 < β := geomProgBeta_pos hc
  have hφ : 0 < φ := geomProgFacetGap_pos hm
  have hL : 0 < L := geomProgLipschitz_pos_of_affineDim_pos hm
  have hAk_pos : 0 < A k := lt_of_lt_of_le (by positivity) hkA.le
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, (isNagStepSize_iff.mp hA).1] at hAk_pos; exact lt_irrefl 0 hAk_pos
  have hf := isSmoothConvex_geomProgObj hc hL
  have hbdd := (hasMinNormPoint_iff_bddBelow_shiftedObj f).mp (hasMinNormPoint_geomProgObj hc ω)
  have hgrad_le : ‖gradient f (x k) - minNormPoint f‖ ^ 2 / (2 * L) ≤
      shiftedObj f (x k) - ⨅ u : E, shiftedObj f u := by
    have h1 := hf.shiftedObj_isSmoothConvex.norm_grad_sq_le_two_mul_sub_iInf hbdd (x k)
    rw [hf.gradient_shiftedObj (x k)] at h1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let δ : ℝ := 2 * m ^ 2 / (φ ^ 2 * A k)
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ < 2 * β := by
    have hmul : m ^ 2 < A k * (β * φ ^ 2) := (div_lt_iff₀ (by positivity)).mp hkA
    dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; linarith
  have htrade := shiftedObj_geomProg_nag_le_of_delta hc hm hA hm_nag hk hδ₀ hδ
  have hrhs : δ + (2 / A k) * (m / φ * Real.log (2 * β / δ)) ^ 2 =
      (2 * m ^ 2 / (φ ^ 2 * A k)) * (1 + Real.log (β * φ ^ 2 * A k / m ^ 2) ^ 2) := by
    rw [show 2 * β / δ = β * φ ^ 2 * A k / m ^ 2 by dsimp [δ]; field_simp]
    dsimp [δ]; field_simp
  rw [hrhs] at htrade
  exact ⟨hk, hgrad_le, htrade⟩

/-- **Two-sequence form of `\label{thm:geometric-g}`**: rate bound for `IsNagMethodTwo` with
initial point `x₀ = 0`. -/
theorem geomProg_shiftedObj_nagTwo_rate {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hm : 1 ≤ Convex.affineDim (Set.range ω)) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x y : ℕ → E}
    (hm_nag : IsNagMethodTwo (geomProgObj c ω) A 0 x y) {k : ℕ}
    (hkA : (Convex.affineDim (Set.range ω) : ℝ) ^ 2 /
      (geomProgBeta c * geomProgFacetGap ω ^ 2) < A k) :
    1 ≤ k ∧
      ‖gradient (geomProgObj c ω) (x k) - minNormPoint (geomProgObj c ω)‖ ^ 2 /
          (2 * geomProgLipschitz ω) ≤
        shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u ∧
      shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u ≤
        (2 * (Convex.affineDim (Set.range ω) : ℝ) ^ 2 / (geomProgFacetGap ω ^ 2 * A k)) *
          (1 + Real.log (geomProgBeta c * geomProgFacetGap ω ^ 2 * A k /
            (Convex.affineDim (Set.range ω) : ℝ) ^ 2) ^ 2) :=
  geomProg_shiftedObj_nag_rate hc hm hA
    (hm_nag.to_isNagMethod (isNagStepSize_iff.mp hA).1 fun j ↦ hA.pos_diff j) hkA

private lemma isBigO_of_eventually_nonneg_le {f g : ℕ → ℝ}
    (h : ∀ᶠ k in atTop, 0 ≤ f k ∧ f k ≤ g k) : IsBigO atTop f g :=
  IsBigO.of_bound 1 (h.mono fun _ ⟨hf0, hfg⟩ ↦ by
    rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg (hf0.trans hfg), one_mul]; exact hfg)

private lemma isBigO_geomProg_rhs {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hm : 1 ≤ Convex.affineDim (Set.range ω)) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) :
    IsBigO atTop
      (fun k : ℕ ↦
        (2 * (Convex.affineDim (Set.range ω) : ℝ) ^ 2 / (geomProgFacetGap ω ^ 2 * A k)) *
          (1 + Real.log (geomProgBeta c * geomProgFacetGap ω ^ 2 * A k /
            (Convex.affineDim (Set.range ω) : ℝ) ^ 2) ^ 2))
      (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
  set m : ℝ := (Convex.affineDim (Set.range ω) : ℝ)
  set β : ℝ := geomProgBeta c; set φ : ℝ := geomProgFacetGap ω
  have hm_pos : 0 < m := by
    dsimp [m]; exact_mod_cast (by omega : 0 < Convex.affineDim (Set.range ω))
  have hβ : 0 < β := geomProgBeta_pos hc; have hφ : 0 < φ := geomProgFacetGap_pos hm
  obtain ⟨_, _, _, _, b₁, b₂, _, _, _, _, hb1, hb12, hbd⟩ := hA.exists_step_bounds
  have hb2 : 0 < b₂ := hb1.trans_le hb12
  have hl3 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  let K₀ : ℝ := β * φ ^ 2 / m ^ 2
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  let C₁ : ℝ := |Real.log (K₀ * b₂)| / Real.log 3 + 2
  let C₂ : ℝ := (1 / Real.log 3) ^ 2 + C₁ ^ 2
  let C : ℝ := (2 * m ^ 2 / (φ ^ 2 * b₁)) * C₂
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 3,
    hA.tendsto_atTop.eventually_gt_atTop (m ^ 2 / (β * φ ^ 2))] with k hk3 hkA
  have hk1 : 1 ≤ k := by omega
  have hlog3 : Real.log 3 ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk3)
  have hAk_low : b₁ * (k : ℝ) ^ 2 ≤ A k := (hbd k hk1).2.2.1
  have hAk_up : A k ≤ b₂ * (k : ℝ) ^ 2 := (hbd k hk1).2.2.2
  have hAk_pos : 0 < A k := lt_of_lt_of_le (by positivity) hkA.le
  have harg_gt1 : 1 < K₀ * A k := by
    dsimp [K₀]; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
    exact ((div_lt_iff₀ (by positivity)).mp hkA).trans_eq (by ring)
  have hlog_arg_le : Real.log (K₀ * A k) ≤ C₁ * Real.log (k : ℝ) := by
    have h1 : Real.log (K₀ * A k) ≤ Real.log (K₀ * b₂) + 2 * Real.log (k : ℝ) :=
      (Real.log_le_log (by positivity) (by
        calc K₀ * A k ≤ K₀ * (b₂ * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hAk_up hK₀.le
          _ = K₀ * b₂ * (k : ℝ) ^ 2 := by ring)).trans_eq
        (by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat])
    have hratio : 1 ≤ Real.log (k : ℝ) / Real.log 3 := (one_le_div (by linarith)).mpr hlog3
    have hconst := (le_abs_self (Real.log (K₀ * b₂))).trans
      (le_mul_of_one_le_right (abs_nonneg _) hratio)
    dsimp [C₁]
    linarith [show |Real.log (K₀ * b₂)| * (Real.log (k : ℝ) / Real.log 3) =
      (|Real.log (K₀ * b₂)| / Real.log 3) * Real.log (k : ℝ) by ring]
  have hsq_arg : Real.log (K₀ * A k) ^ 2 ≤ C₁ ^ 2 * Real.log (k : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (Real.log_nonneg harg_gt1.le) hlog_arg_le 2).trans_eq (by ring)
  have h1_le : 1 ≤ (1 / Real.log 3) ^ 2 * Real.log (k : ℝ) ^ 2 := by
    have hratio : 1 ≤ (1 / Real.log 3) * Real.log (k : ℝ) := by
      rw [one_div_mul_eq_div, one_le_div (by linarith)]; exact hlog3
    nlinarith
  have hfac_le : 1 + Real.log (K₀ * A k) ^ 2 ≤ C₂ * Real.log (k : ℝ) ^ 2 := by
    dsimp [C₂]; linarith
  have hpre_le : 2 * m ^ 2 / (φ ^ 2 * A k) ≤ (2 * m ^ 2 / (φ ^ 2 * b₁)) / (k : ℝ) ^ 2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      calc φ ^ 2 * b₁ * (k : ℝ) ^ 2 = φ ^ 2 * (b₁ * (k : ℝ) ^ 2) := by ring
        _ ≤ φ ^ 2 * A k := mul_le_mul_of_nonneg_left hAk_low (sq_nonneg φ))
  rw [show β * φ ^ 2 * A k / m ^ 2 = K₀ * A k by dsimp [K₀]; ring,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul hpre_le hfac_le (by positivity) (by positivity)).trans_eq
    (by dsimp [C]; ring)

/-- **Asymptotic `O(k^{-2} \log^2 k)` convergence rate for geometric programming**: both the
shifted objective suboptimality and the shifted gradient
norm squared decay at rate `O(k^{-2} log^2 k)`. -/
theorem isBigO_geomProg_shiftedObj_nag {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hm : 1 ≤ Convex.affineDim (Set.range ω)) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x y z : ℕ → E}
    (hm_nag : IsNagMethod (geomProgObj c ω) A 0 x y z) :
    IsBigO atTop
        (fun k : ℕ ↦
          (2 * (Convex.affineDim (Set.range ω) : ℝ) ^ 2 / (geomProgFacetGap ω ^ 2 * A k)) *
            (1 + Real.log (geomProgBeta c * geomProgFacetGap ω ^ 2 * A k /
              (Convex.affineDim (Set.range ω) : ℝ) ^ 2) ^ 2))
        (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) ∧
      IsBigO atTop
        (fun k : ℕ ↦
          shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u)
        (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) ∧
      IsBigO atTop
        (fun k : ℕ ↦
          ‖gradient (geomProgObj c ω) (x k) - minNormPoint (geomProgObj c ω)‖ ^ 2 /
            (2 * geomProgLipschitz ω))
        (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
  have hrhs := isBigO_geomProg_rhs hc hm hA
  have hL : 0 < geomProgLipschitz ω := geomProgLipschitz_pos_of_affineDim_pos hm
  have hev := hA.tendsto_atTop.eventually_gt_atTop
    ((Convex.affineDim (Set.range ω) : ℝ) ^ 2 / (geomProgBeta c * geomProgFacetGap ω ^ 2))
  have hobj : IsBigO atTop
      (fun k : ℕ ↦ shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u)
      _ := isBigO_of_eventually_nonneg_le (hev.mono fun k hkA ↦ by
    obtain ⟨_, h1, h2⟩ := geomProg_shiftedObj_nag_rate hc hm hA hm_nag hkA
    exact ⟨le_trans (by positivity) h1, h2⟩)
  have hgrad : IsBigO atTop
      (fun k : ℕ ↦
        ‖gradient (geomProgObj c ω) (x k) - minNormPoint (geomProgObj c ω)‖ ^ 2 /
          (2 * geomProgLipschitz ω)) _ :=
    isBigO_of_eventually_nonneg_le (hev.mono fun k hkA ↦ by
      exact ⟨by positivity, (geomProg_shiftedObj_nag_rate hc hm hA hm_nag hkA).2.1⟩)
  exact ⟨hrhs, hobj.trans hrhs, hgrad.trans (hobj.trans hrhs)⟩

/-- **Two-sequence asymptotic rate for `\label{thm:geometric-g}`**: `O(k^{-2} log^2 k)` decay
for `IsNagMethodTwo` with `x₀ = 0`. -/
theorem isBigO_geomProg_shiftedObj_nagTwo {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hm : 1 ≤ Convex.affineDim (Set.range ω)) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x y : ℕ → E}
    (hm_nag : IsNagMethodTwo (geomProgObj c ω) A 0 x y) :
    IsBigO atTop
        (fun k : ℕ ↦
          (2 * (Convex.affineDim (Set.range ω) : ℝ) ^ 2 / (geomProgFacetGap ω ^ 2 * A k)) *
            (1 + Real.log (geomProgBeta c * geomProgFacetGap ω ^ 2 * A k /
              (Convex.affineDim (Set.range ω) : ℝ) ^ 2) ^ 2))
        (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) ∧
      IsBigO atTop
        (fun k : ℕ ↦
          shiftedObj (geomProgObj c ω) (x k) - ⨅ u : E, shiftedObj (geomProgObj c ω) u)
        (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) ∧
      IsBigO atTop
        (fun k : ℕ ↦
          ‖gradient (geomProgObj c ω) (x k) - minNormPoint (geomProgObj c ω)‖ ^ 2 /
            (2 * geomProgLipschitz ω))
        (fun k : ℕ ↦ Real.log (k : ℝ) ^ 2 / (k : ℝ) ^ 2) :=
  isBigO_geomProg_shiftedObj_nag hc hm hA
    (hm_nag.to_isNagMethod (isNagStepSize_iff.mp hA).1 fun j ↦ hA.pos_diff j)

/-- **Degenerate `m = 0` companion**: when `Convex.affineDim (Set.range ω) = 0`, all exponents
`ω i` coincide with `minNormPoint (geomProgObj c ω)`, so `shiftedObj (geomProgObj c ω)` is
constant and `gradient (geomProgObj c ω) z = minNormPoint (geomProgObj c ω)` everywhere. -/
theorem geomProg_shiftedObj_eq_iInf_of_affineDim_zero {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (ω : ι → E) (hm0 : Convex.affineDim (Set.range ω) = 0) (z : E) :
    shiftedObj (geomProgObj c ω) z = ⨅ u : E, shiftedObj (geomProgObj c ω) u ∧
      gradient (geomProgObj c ω) z = minNormPoint (geomProgObj c ω) := by
  have hs := Convex.affineDim_eq_zero_iff_subsingleton.mp hm0
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hω_eq : ∀ i : ι, ω i = ω i₀ := fun i ↦ hs ⟨i, rfl⟩ ⟨i₀, rfl⟩
  have hp_eq : minNormPoint (geomProgObj c ω) = ω i₀ := by
    have hsub := convexHull_mono (𝕜 := ℝ)
      (by rintro _ ⟨i, rfl⟩; simp [hω_eq i] : Set.range ω ⊆ {ω i₀})
    rw [convexHull_singleton] at hsub
    exact mem_singleton_iff.mp (hsub (minNormPoint_geomProgObj_mem hc ω))
  have hconst : ∀ u : E, shiftedObj (geomProgObj c ω) u = Real.log (∑ i : ι, c i) := fun u ↦ by
    rw [shiftedObj_apply, geomProgObj_apply, geomProgExpSum_apply, hp_eq]
    have hsum : ∑ i : ι, c i * Real.exp ⟪ω i, u⟫_ℝ = (∑ i : ι, c i) * Real.exp ⟪ω i₀, u⟫_ℝ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hω_eq i]
    have hc_pos : 0 < ∑ i : ι, c i := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
    rw [hsum, Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  refine ⟨by rw [hconst z, show ⨅ u : E, shiftedObj (geomProgObj c ω) u = _ from by
    simp_rw [hconst]; exact ciInf_const], ?_⟩
  rw [gradient_geomProgObj hc ω z]
  have hsum_w : ∑ i : ι, c i * Real.exp ⟪ω i, z⟫_ℝ / geomProgExpSum c ω z = 1 := by
    rw [← Finset.sum_div, ← geomProgExpSum_apply, div_self (geomProgExpSum_pos hc ω z).ne']
  calc ∑ i : ι, (c i * Real.exp ⟪ω i, z⟫_ℝ / geomProgExpSum c ω z) • ω i
      = ∑ i : ι, (c i * Real.exp ⟪ω i, z⟫_ℝ / geomProgExpSum c ω z) • ω i₀ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hω_eq i]
    _ = (∑ i : ι, c i * Real.exp ⟪ω i, z⟫_ℝ / geomProgExpSum c ω z) • ω i₀ := by
        rw [Finset.sum_smul]
    _ = minNormPoint (geomProgObj c ω) := by rw [hsum_w, one_smul, ← hp_eq]

end GeometricConvergenceRates

/-! ### Inline Dual Estimation Bounds and `x₀ ≠ 0` Discrepancy -/

section InlineDualBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma dualDivReal_geomProg_le {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ω : ι → E}
    (hL : 0 < geomProgLipschitz ω) (x₀ : E) :
    dualDivReal (geomProgObj c ω) x₀ (minNormPoint (geomProgObj c ω)) ≤
      geomProgObj c ω x₀ - Real.log (geomProgMinWeight c) +
        ‖x₀‖ * ‖gradient (geomProgObj c ω) x₀‖ := by
  have hf := isSmoothConvex_geomProgObj hc hL
  have hM := hasDualUpperBound_geomProgObj hc ω
  have hmin := hasMinNormPoint_geomProgObj hc ω
  have hM_le := hasDualUpperBound_iff.mp hM _ (hasMinNormPoint_iff.mp hmin)
  have hcs : -⟪minNormPoint (geomProgObj c ω), x₀⟫_ℝ ≤
      ‖minNormPoint (geomProgObj c ω)‖ * ‖x₀‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hnorm_le := hf.norm_minNormPoint_le_of_mem (gradient_mem_dualDomain hf x₀)
  have hmul : ‖minNormPoint (geomProgObj c ω)‖ * ‖x₀‖ ≤
      ‖x₀‖ * ‖gradient (geomProgObj c ω) x₀‖ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg x₀)
  rw [dualDivReal_def]; linarith

/-- **Inline dual estimation bound for `p^{(k)}` at `x₀ = 0`**:
`‖p^{(k)} - p⋆‖^2 ≤ B_k (f(0) - log c_min)`. -/
theorem geomProg_nagPSeq_sub_minNormPoint_sq_le_zero {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {ω : ι → E} (hL : 0 < geomProgLipschitz ω) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x y z : ℕ → E}
    (hm_nag : IsNagMethod (geomProgObj c ω) A 0 x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagPSeq A x k - minNormPoint (geomProgObj c ω)‖ ^ 2 ≤
      nagBCoeff A k * (geomProgObj c ω 0 - Real.log (geomProgMinWeight c)) := by
  have hbd := nagDetection_p_bound (isSmoothConvex_geomProgObj hc hL)
    (hasDualUpperBound_geomProgObj hc ω) hA hm_nag hk
  rwa [show -Real.log (geomProgMinWeight c) + geomProgObj c ω 0 =
    geomProgObj c ω 0 - Real.log (geomProgMinWeight c) by ring] at hbd

/-- **Inline dual estimation bound for `q^{(k)}` at `x₀ = 0`**:
`‖q^{(k)} - p⋆‖^2 ≤ \tilde B_k (f(0) - log c_min)`. -/
theorem geomProg_nagQSeq_sub_minNormPoint_sq_le_zero {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {ω : ι → E} (hL : 0 < geomProgLipschitz ω) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x y z : ℕ → E}
    (hm_nag : IsNagMethod (geomProgObj c ω) A 0 x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagQSeq A x 0 k - minNormPoint (geomProgObj c ω)‖ ^ 2 ≤
      nagTildeBCoeff A k * (geomProgObj c ω 0 - Real.log (geomProgMinWeight c)) := by
  have hbd := nagDetection_q_bound (isSmoothConvex_geomProgObj hc hL)
    (hasDualUpperBound_geomProgObj hc ω) hA hm_nag hk
  rwa [show -Real.log (geomProgMinWeight c) + geomProgObj c ω 0 =
    geomProgObj c ω 0 - Real.log (geomProgMinWeight c) by ring] at hbd

/-- **General initial point `x₀` dual estimation bound for `p^{(k)}`**: includes the boundary
term `‖x₀‖ * ‖∇f(x₀)‖`. -/
theorem geomProg_nagPSeq_sub_minNormPoint_sq_le {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {ω : ι → E} (hL : 0 < geomProgLipschitz ω) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x₀ : E} {x y z : ℕ → E}
    (hm_nag : IsNagMethod (geomProgObj c ω) A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagPSeq A x k - minNormPoint (geomProgObj c ω)‖ ^ 2 ≤
      nagBCoeff A k *
        (geomProgObj c ω x₀ - Real.log (geomProgMinWeight c) +
          ‖x₀‖ * ‖gradient (geomProgObj c ω) x₀‖) :=
  (norm_nagPSeq_sub_minNormPoint_sq_le (isSmoothConvex_geomProgObj hc hL)
    hA (hasMinNormPoint_geomProgObj hc ω) hm_nag hk).trans
    (mul_le_mul_of_nonneg_left (dualDivReal_geomProg_le hc hL x₀)
      (by rw [nagBCoeff_def]; positivity))

/-- **General initial point `x₀` dual estimation bound for `q^{(k)}`**: includes the boundary
term `‖x₀‖ * ‖∇f(x₀)‖`. -/
theorem geomProg_nagQSeq_sub_minNormPoint_sq_le {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {ω : ι → E} (hL : 0 < geomProgLipschitz ω) {A : ℕ → ℝ}
    (hA : IsNagStepSize (geomProgLipschitz ω) A) {x₀ : E} {x y z : ℕ → E}
    (hm_nag : IsNagMethod (geomProgObj c ω) A x₀ x y z) {k : ℕ} (hk : 1 ≤ k) :
    ‖nagQSeq A x x₀ k - minNormPoint (geomProgObj c ω)‖ ^ 2 ≤
      nagTildeBCoeff A k *
        (geomProgObj c ω x₀ - Real.log (geomProgMinWeight c) +
          ‖x₀‖ * ‖gradient (geomProgObj c ω) x₀‖) :=
  (norm_nagQSeq_sub_minNormPoint_sq_le (isSmoothConvex_geomProgObj hc hL)
    hA (hasMinNormPoint_geomProgObj hc ω) hm_nag hk).trans
    (mul_le_mul_of_nonneg_left (dualDivReal_geomProg_le hc hL x₀)
      (by rw [nagTildeBCoeff_def]; positivity))

end InlineDualBounds

/-- **Genuine-carrier counterexample for `x₀ ≠ 0` dual estimation**: for
`f(x) = log(e^x + e^{2x})` on `EuclideanSpace ℝ (Fin 1)` with `x₀ = -2` and `A_k = k(k+1)/L_Ω`,
all standing hypotheses hold, while both literal inequalities without `‖x₀‖ * ‖∇f(x₀)‖` fail at
`k = 1` because `f(x₀) - log c_min < 0` and `0 < B_1, \tilde B_1`. -/
theorem exists_geomProg_nonzero_init_counterexample :
    ∃ (c : Fin 2 → ℝ) (ω : Fin 2 → EuclideanSpace ℝ (Fin 1)) (A : ℕ → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (x y z : ℕ → EuclideanSpace ℝ (Fin 1)),
      x₀ ≠ 0 ∧ (∀ i, 0 < c i) ∧ 1 ≤ Convex.affineDim (Set.range ω) ∧
      IsSmoothConvex (geomProgLipschitz ω) (geomProgObj c ω) ∧
      IsNagStepSize (geomProgLipschitz ω) A ∧ IsNagMethod (geomProgObj c ω) A x₀ x y z ∧
      ¬ (‖nagPSeq A x 1 - minNormPoint (geomProgObj c ω)‖ ^ 2 ≤
          nagBCoeff A 1 * (geomProgObj c ω x₀ - Real.log (geomProgMinWeight c))) ∧
      ¬ (‖nagQSeq A x x₀ 1 - minNormPoint (geomProgObj c ω)‖ ^ 2 ≤
          nagTildeBCoeff A 1 * (geomProgObj c ω x₀ - Real.log (geomProgMinWeight c))) := by
  let c : Fin 2 → ℝ := ![1, 1]
  let ω : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 2]
  let A : ℕ → ℝ := quadASeq (geomProgLipschitz ω)
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-2)
  let x := nagTwoX (geomProgObj c ω) A x₀
  let y := nagTwoY (geomProgObj c ω) A x₀
  let z := nagThreeZ A x
  have hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp [x₀] at hev
  have hm : 1 ≤ Convex.affineDim (Set.range ω) := by
    by_contra hm0
    have hdim0 : Convex.affineDim (Set.range ω) = 0 := by omega
    have hs := Convex.affineDim_eq_zero_iff_subsingleton.mp hdim0
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hs ⟨0, rfl⟩ ⟨1, rfl⟩)
    simp [ω] at hev
  have hL : 0 < geomProgLipschitz ω := geomProgLipschitz_pos_of_affineDim_pos hm
  have hA := isNagStepSize_quadASeq hL
  have hnag := isNagMethod_nagTwo (geomProgObj c ω) (isNagStepSize_iff.mp hA).1
    (fun j ↦ hA.pos_diff j) x₀
  have hA1 := hA.pos le_rfl; have hA2 := hA.pos (by omega : 1 ≤ 2); have hd0 := hA.pos_diff 0
  have hS := hA.sum_mul_diff_pos (k := 1) le_rfl
  have hT := hA.sum_mul_prev_diff_pos (k := 1) le_rfl
  have hB_pos : 0 < nagBCoeff A 1 := by
    rw [nagBCoeff_def]
    have hnum : 0 < A 1 * Real.sqrt (A 2) +
        ∑ i ∈ Finset.Icc 1 1, Real.sqrt (A i) * (A i - A (i - 1)) := by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
      linarith [mul_pos hA1 (Real.sqrt_pos.mpr hA2), mul_nonneg (Real.sqrt_nonneg (A 1)) hd0.le]
    positivity
  have hTB_pos : 0 < nagTildeBCoeff A 1 := by
    rw [nagTildeBCoeff_def]
    have hnum : 0 < ∑ i ∈ Finset.Icc 1 1, Real.sqrt (A i) * (A i - A (i - 1)) := by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
      exact mul_pos (Real.sqrt_pos.mpr hA1) hd0
    positivity
  have hcmin : geomProgMinWeight c = 1 := by
    rw [geomProgMinWeight_def]
    exact le_antisymm (Finset.inf'_le c (Finset.mem_univ 0) |>.trans_eq (by simp [c]))
      (Finset.le_inf' Finset.univ_nonempty c fun i _ ↦ by fin_cases i <;> simp [c])
  have hf_neg : geomProgObj c ω x₀ - Real.log (geomProgMinWeight c) < 0 := by
    rw [hcmin, Real.log_one, sub_zero, geomProgObj_apply]
    refine Real.log_neg (geomProgExpSum_pos hc ω x₀) ?_
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
    have hsum_eq : geomProgExpSum c ω x₀ = (Real.exp 2)⁻¹ + (Real.exp 4)⁻¹ := by
      rw [geomProgExpSum_apply, Fin.sum_univ_two]
      simp [c, ω, x₀, EuclideanSpace.inner_single_left, Real.exp_neg]; norm_num
    rw [hsum_eq]
    linarith [inv_anti₀ (by norm_num) hexp2, inv_anti₀ (by norm_num) hexp4]
  refine ⟨c, ω, A, x₀, x, y, z, hx₀_ne, hc, hm, isSmoothConvex_geomProgObj hc hL, hA, hnag,
    fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have := mul_neg_of_pos_of_neg hB_pos hf_neg
    linarith [sq_nonneg ‖nagPSeq A x 1 - minNormPoint (geomProgObj c ω)‖]
  · have := mul_neg_of_pos_of_neg hTB_pos hf_neg
    linarith [sq_nonneg ‖nagQSeq A x x₀ 1 - minNormPoint (geomProgObj c ω)‖]

/-! ### Concrete 2D Unbounded Geometric Programming Example -/

section Concrete2DExample

/-- Unit weights `(1, 1, 1, 1)` for the two-dimensional geometric programming example. -/
def gp2DWeight : Fin 4 → ℝ := fun _ ↦ 1

/-- Unapplied defining identity for `gp2DWeight`. -/
theorem gp2DWeight_def : gp2DWeight = fun _ ↦ 1 := by rfl

/-- Evaluation formula for `gp2DWeight`. -/
@[simp]
theorem gp2DWeight_apply (i : Fin 4) : gp2DWeight i = 1 := by rfl

/-- Exponent vectors `{(3, 0), (0, 1), (1, 2), (3, 3)}` in `EuclideanSpace ℝ (Fin 2)` for the
two-dimensional lower-unbounded geometric programming example. -/
def gp2DExp : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![3, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 2]
  | 3 => WithLp.toLp 2 ![3, 3]

/-- Unapplied defining identity for `gp2DExp`. -/
theorem gp2DExp_def :
    gp2DExp =
      ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![3, 3]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Evaluation of `gp2DExp` at `0`. -/
@[simp]
theorem gp2DExp_zero : gp2DExp 0 = WithLp.toLp 2 ![3, 0] := by rfl

/-- Evaluation of `gp2DExp` at `1`. -/
@[simp]
theorem gp2DExp_one : gp2DExp 1 = WithLp.toLp 2 ![0, 1] := by rfl

/-- Evaluation of `gp2DExp` at `2`. -/
@[simp]
theorem gp2DExp_two : gp2DExp 2 = WithLp.toLp 2 ![1, 2] := by rfl

/-- Evaluation of `gp2DExp` at `3`. -/
@[simp]
theorem gp2DExp_three : gp2DExp 3 = WithLp.toLp 2 ![3, 3] := by rfl

private lemma gp2DWeight_pos : ∀ i : Fin 4, 0 < gp2DWeight i := fun _ ↦ by simp

/-- Affine dimension of the Newton polytope of `gp2DExp` is `2`. -/
theorem gp2D_affineDim : Convex.affineDim (Set.range gp2DExp) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [Convex.affineDim_def]; exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  · let W := vectorSpan ℝ (Set.range gp2DExp)
    let v : Fin 2 → W :=
      ![⟨gp2DExp 3 - gp2DExp 0,
          vsub_mem_vectorSpan ℝ (Set.mem_range_self 3) (Set.mem_range_self 0)⟩,
        ⟨gp2DExp 1 - gp2DExp 0,
          vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0)⟩]
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have hcoe := congrArg Subtype.val ha; rw [Fin.sum_univ_two] at hcoe
      have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hcoe
      have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hcoe
      simp [v] at hc0 hc1
      have ha1 : a 1 = 0 := by linarith
      have ha0 : a 0 = 0 := by linarith
      intro i; fin_cases i <;> assumption
    rw [Convex.affineDim_def]; simpa using hli.fintype_card_le_finrank

/-- Smoothness constant `L_Ω = max_i ‖gp2DExp i‖^2 = 18` (`‖(3, 3)‖^2 = 18`). -/
theorem gp2D_lipschitz : geomProgLipschitz gp2DExp = 18 := by
  have h3 : ‖gp2DExp 3‖ ^ 2 = 18 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp; norm_num
  refine le_antisymm ?_ (h3 ▸ le_geomProgLipschitz gp2DExp 3)
  rw [geomProgLipschitz_def]
  exact Finset.sup'_le _ _ fun i _ ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; fin_cases i <;> simp <;> norm_num

/-- Minimum-norm point of `convexHull ℝ (Set.range gp2DExp)` is `(3 / 10, 9 / 10)`. -/
theorem gp2D_minNormPoint :
    minNormPoint (geomProgObj gp2DWeight gp2DExp) = WithLp.toLp 2 ![3 / 10, 9 / 10] := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 9 / 10]
  have hp₀_eq : p₀ = (1 / 10 : ℝ) • gp2DExp 0 + (9 / 10 : ℝ) • gp2DExp 1 := by
    ext i; fin_cases i <;> simp [p₀]; norm_num
  have hp₀_conv : p₀ ∈ convexHull ℝ (Set.range gp2DExp) := by
    rw [hp₀_eq]
    exact (convex_convexHull ℝ (Set.range gp2DExp))
      (subset_convexHull ℝ _ (Set.mem_range_self 0))
      (subset_convexHull ℝ _ (Set.mem_range_self 1))
      (by norm_num) (by norm_num) (by norm_num)
  have hinner_vert : ∀ i : Fin 4, 0 ≤ ⟪gp2DExp i - p₀, p₀⟫_ℝ := fun i ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp [p₀] <;> norm_num
  have hinner_conv : ∀ q ∈ convexHull ℝ (Set.range gp2DExp), 0 ≤ ⟪q - p₀, p₀⟫_ℝ := fun q hq ↦
    convexHull_min (s := Set.range gp2DExp) (t := {r | 0 ≤ ⟪r - p₀, p₀⟫_ℝ})
      (by rintro _ ⟨i, rfl⟩; exact hinner_vert i) (fun a ha b hb u v hu hv huv ↦ by
        simp only [mem_ofPred_eq] at ha hb ⊢
        have hlin : u • a + v • b - p₀ = u • (a - p₀) + v • (b - p₀) := by
          calc u • a + v • b - p₀ = u • a + v • b - (u + v) • p₀ := by rw [huv, one_smul]
            _ = u • (a - p₀) + v • (b - p₀) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)) hq
  have hcl_eq : closure (dualDomain (geomProgObj gp2DWeight gp2DExp)) =
      convexHull ℝ (Set.range gp2DExp) := by
    rw [dualDomain_geomProgObj gp2DWeight_pos gp2DExp]
    exact (Set.Finite.isCompact_convexHull ℝ (Set.finite_range gp2DExp)).isClosed.closure_eq
  have hmin : ∀ q ∈ closure (dualDomain (geomProgObj gp2DWeight gp2DExp)), ‖p₀‖ ≤ ‖q‖ := by
    intro q hq; rw [hcl_eq] at hq
    have h1 := hinner_conv q hq
    have hsq : ‖p₀‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      have hexp : ‖q‖ ^ 2 = ‖p₀‖ ^ 2 + 2 * ⟪p₀, q - p₀⟫_ℝ + ‖q - p₀‖ ^ 2 := by
        simpa [add_sub_cancel] using norm_add_sq_real p₀ (q - p₀)
      rw [real_inner_comm] at hexp; linarith [sq_nonneg ‖q - p₀‖]
    exact (sq_le_sq₀ (norm_nonneg p₀) (norm_nonneg q)).mp hsq
  have hL : 0 < geomProgLipschitz gp2DExp := by rw [gp2D_lipschitz]; norm_num
  exact ((isSmoothConvex_geomProgObj gp2DWeight_pos hL).eq_minNormPoint_of_isMinOn
    (hcl_eq.symm ▸ hp₀_conv) hmin).symm

/-- Lower-unboundedness of `geomProgObj gp2DWeight gp2DExp`. -/
theorem gp2D_not_bddBelow : ¬ BddBelow (Set.range (geomProgObj gp2DWeight gp2DExp)) := by
  have hL : 0 < geomProgLipschitz gp2DExp := by rw [gp2D_lipschitz]; norm_num
  refine (isSmoothConvex_geomProgObj gp2DWeight_pos hL).not_bddBelow_of_minNormPoint_ne_zero ?_
  rw [gp2D_minNormPoint]
  exact fun h0 ↦ by have hev := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at hev

private lemma gp2D_shiftedObj_eq (x : EuclideanSpace ℝ (Fin 2)) :
    shiftedObj (geomProgObj gp2DWeight gp2DExp) x =
      Real.log (∑ i : Fin 4, Real.exp ⟪gp2DExp i - WithLp.toLp 2 ![3 / 10, 9 / 10], x⟫_ℝ) := by
  rw [shiftedObj_apply, gp2D_minNormPoint, geomProgObj_apply, geomProgExpSum_apply]
  have hp : (∑ i : Fin 4, Real.exp ⟪gp2DExp i - WithLp.toLp 2 ![3 / 10, 9 / 10], x⟫_ℝ) =
      (∑ i : Fin 4, gp2DWeight i * Real.exp ⟪gp2DExp i, x⟫_ℝ) *
        Real.exp (-⟪WithLp.toLp 2 ![3 / 10, 9 / 10], x⟫_ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gp2DWeight_apply, one_mul, inner_sub_left, sub_eq_add_neg, Real.exp_add]
  have hsum_pos : 0 < ∑ i : Fin 4, gp2DWeight i * Real.exp ⟪gp2DExp i, x⟫_ℝ :=
    Finset.sum_pos (fun i _ ↦ mul_pos (gp2DWeight_pos i) (Real.exp_pos _)) Finset.univ_nonempty
  rw [hp, Real.log_mul hsum_pos.ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]

private lemma gp2D_shiftedObj_ge (x : EuclideanSpace ℝ (Fin 2)) :
    Real.log ((3 : ℝ) ^ (1 / 5 : ℝ) + (3 : ℝ) ^ (-9 / 5 : ℝ)) ≤
      shiftedObj (geomProgObj gp2DWeight gp2DExp) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 9 / 10]
  let V : ℝ := (3 : ℝ) ^ (1 / 5 : ℝ) + (3 : ℝ) ^ (-9 / 5 : ℝ)
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  rw [gp2D_shiftedObj_eq x]
  let u₀ := ⟪gp2DExp 0 - p₀, x⟫_ℝ; let u₁ := ⟪gp2DExp 1 - p₀, x⟫_ℝ
  let a := Real.exp u₀; let b := Real.exp u₁
  have hrel : (1 / 10 : ℝ) * u₀ + (9 / 10 : ℝ) * u₁ = 0 := by
    dsimp [u₀, u₁]; rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    have hzero : (1 / 10 : ℝ) • (gp2DExp 0 - p₀) + (9 / 10 : ℝ) • (gp2DExp 1 - p₀) = 0 := by
      ext i; fin_cases i <;> simp [p₀] <;> norm_num
    rw [hzero, inner_zero_left]
  have hexp_prod : a ^ (1 / 10 : ℝ) * b ^ (9 / 10 : ℝ) = 1 := by
    dsimp [a, b]; rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    rw [show u₀ * (1 / 10 : ℝ) + u₁ * (9 / 10 : ℝ) =
        (1 / 10 : ℝ) * u₀ + (9 / 10 : ℝ) * u₁ by ring, hrel, Real.exp_zero]
  have hconst_prod : (10 : ℝ) ^ (1 / 10 : ℝ) * (10 / 9 : ℝ) ^ (9 / 10 : ℝ) = V := by
    have h9 : (9 : ℝ) ^ (9 / 10 : ℝ) = (3 : ℝ) ^ (9 / 5 : ℝ) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul h3_pos.le]; norm_num
    rw [Real.div_rpow (by norm_num) (by norm_num), mul_div_assoc', ← Real.rpow_add (by norm_num),
      show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num, Real.rpow_one, h9]
    have hinv : (10 : ℝ) / (3 : ℝ) ^ (9 / 5 : ℝ) =
        (3 : ℝ) ^ (2 : ℝ) * (3 : ℝ) ^ (-9 / 5 : ℝ) + (3 : ℝ) ^ (-9 / 5 : ℝ) := by
      rw [show (-9 / 5 : ℝ) = -(9 / 5) by norm_num, Real.rpow_neg h3_pos.le,
        show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]; ring
    rw [hinv, ← Real.rpow_add h3_pos, show (2 : ℝ) + (-9 / 5 : ℝ) = 1 / 5 by norm_num]
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1 / 10) (w₂ := 9 / 10) (p₁ := 10 * a) (p₂ := (10 / 9) * b)
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
    Real.mul_rpow (by norm_num) (Real.exp_pos _).le] at hamgm
  have hlhs : ((10 : ℝ) ^ (1 / 10 : ℝ) * a ^ (1 / 10 : ℝ)) *
      ((10 / 9 : ℝ) ^ (9 / 10 : ℝ) * b ^ (9 / 10 : ℝ)) = V := by
    calc _ = ((10 : ℝ) ^ (1 / 10 : ℝ) * (10 / 9 : ℝ) ^ (9 / 10 : ℝ)) *
            (a ^ (1 / 10 : ℝ) * b ^ (9 / 10 : ℝ)) := by ring
      _ = V := by rw [hconst_prod, hexp_prod, mul_one]
  have hV_le : V ≤ a + b := by
    have hrhs : (1 / 10 : ℝ) * (10 * a) + (9 / 10 : ℝ) * ((10 / 9) * b) = a + b := by ring
    linarith
  have hab_le_sum : a + b ≤ ∑ i : Fin 4, Real.exp ⟪gp2DExp i - p₀, x⟫_ℝ := by
    rw [Fin.sum_univ_four]; dsimp [a, b]
    linarith [Real.exp_pos ⟪gp2DExp 2 - p₀, x⟫_ℝ, Real.exp_pos ⟪gp2DExp 3 - p₀, x⟫_ℝ]
  exact Real.log_le_log hV_pos (hV_le.trans hab_le_sum)

/-- Exact infimum of the shifted objective in the two-dimensional geometric programming example:
`\inf g = \log (3^{1/5} + 3^{-9/5})`. -/
theorem gp2D_iInf_shiftedObj :
    ⨅ x : EuclideanSpace ℝ (Fin 2), shiftedObj (geomProgObj gp2DWeight gp2DExp) x =
      Real.log ((3 : ℝ) ^ (1 / 5 : ℝ) + (3 : ℝ) ^ (-9 / 5 : ℝ)) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 9 / 10]
  let V : ℝ := (3 : ℝ) ^ (1 / 5 : ℝ) + (3 : ℝ) ^ (-9 / 5 : ℝ)
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hbdd : BddBelow (Set.range (shiftedObj (geomProgObj gp2DWeight gp2DExp))) :=
    ⟨Real.log V, fun _ ⟨x, hx⟩ ↦ hx ▸ gp2D_shiftedObj_ge x⟩
  refine le_antisymm ?_ (le_ciInf gp2D_shiftedObj_ge)
  let ray : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-t, -3 * t + 2 * Real.log 3]
  have h0 (t : ℝ) : Real.exp ⟪gp2DExp 0 - p₀, ray t⟫_ℝ = (3 : ℝ) ^ (-9 / 5 : ℝ) := by
    have hin : ⟪gp2DExp 0 - p₀, ray t⟫_ℝ = (-9 / 5 : ℝ) * Real.log 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, ray]; ring
    rw [hin, mul_comm, ← Real.rpow_def_of_pos h3_pos]
  have h1 (t : ℝ) : Real.exp ⟪gp2DExp 1 - p₀, ray t⟫_ℝ = (3 : ℝ) ^ (1 / 5 : ℝ) := by
    have hin : ⟪gp2DExp 1 - p₀, ray t⟫_ℝ = (1 / 5 : ℝ) * Real.log 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, ray]; ring
    rw [hin, mul_comm, ← Real.rpow_def_of_pos h3_pos]
  have h2_tend : Tendsto (fun t : ℝ ↦ Real.exp ⟪gp2DExp 2 - p₀, ray t⟫_ℝ) atTop (𝓝 0) := by
    have hin (t : ℝ) : ⟪gp2DExp 2 - p₀, ray t⟫_ℝ = -4 * t + (11 / 5 : ℝ) * Real.log 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, ray]; ring
    simp_rw [hin]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0)).atBot_add
        tendsto_const_nhds)
  have h3_tend : Tendsto (fun t : ℝ ↦ Real.exp ⟪gp2DExp 3 - p₀, ray t⟫_ℝ) atTop (𝓝 0) := by
    have hin (t : ℝ) : ⟪gp2DExp 3 - p₀, ray t⟫_ℝ = -9 * t + (21 / 5 : ℝ) * Real.log 3 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, ray]; ring
    simp_rw [hin]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-9 : ℝ) < 0)).atBot_add
        tendsto_const_nhds)
  have hsum_tend :
      Tendsto (fun t : ℝ ↦ ∑ i : Fin 4, Real.exp ⟪gp2DExp i - p₀, ray t⟫_ℝ) atTop (𝓝 V) := by
    simp_rw [Fin.sum_univ_four, h0, h1]
    rw [show V = (3 : ℝ) ^ (-9 / 5 : ℝ) + (3 : ℝ) ^ (1 / 5 : ℝ) + 0 + 0 by dsimp [V]; ring]
    exact ((tendsto_const_nhds.add tendsto_const_nhds).add h2_tend).add h3_tend
  have hobj_tend : Tendsto (fun t : ℝ ↦ shiftedObj (geomProgObj gp2DWeight gp2DExp) (ray t))
      atTop (𝓝 (Real.log V)) := by
    simp_rw [gp2D_shiftedObj_eq]
    exact (Real.continuousAt_log hV_pos.ne').tendsto.comp hsum_tend
  exact ge_of_tendsto hobj_tend (Eventually.of_forall fun t ↦ ciInf_le hbdd (ray t))

/-- **Joint intended-domain non-vacuity witness** on the two-dimensional unbounded geometric
program with `A = quadASeq 18` and `x₀ = 0`, exhibiting an iterate `k` satisfying all
hypotheses and conclusions of `geomProg_shiftedObj_nag_rate`. -/
theorem gp2D_joint_nonvacuity :
    let c := gp2DWeight
    let ω := gp2DExp
    let f := geomProgObj c ω
    let L_Ω := geomProgLipschitz ω
    let β := geomProgBeta c
    let m := Convex.affineDim (Set.range ω)
    let φ := geomProgFacetGap ω
    let A := quadASeq L_Ω
    let x := nagTwoX f A 0
    let y := nagTwoY f A 0
    let z := nagThreeZ A x
    (∀ i, 0 < c i) ∧ 1 ≤ m ∧ 0 < L_Ω ∧ ¬ BddBelow (Set.range f) ∧
    IsSmoothConvex L_Ω f ∧ HasMinNormPoint f ∧ IsNagStepSize L_Ω A ∧
    IsNagMethod f A 0 x y z ∧ IsNagMethodTwo f A 0 x y ∧
    ∃ k : ℕ, 1 ≤ k ∧ (m : ℝ) ^ 2 / (β * φ ^ 2) < A k ∧
      ‖gradient f (x k) - minNormPoint f‖ ^ 2 / (2 * L_Ω) ≤
        shiftedObj f (x k) - ⨅ u, shiftedObj f u ∧
      shiftedObj f (x k) - ⨅ u, shiftedObj f u ≤
        (2 * (m : ℝ) ^ 2 / (φ ^ 2 * A k)) *
          (1 + Real.log (β * φ ^ 2 * A k / (m : ℝ) ^ 2) ^ 2) := by
  intro c ω f L_Ω β m φ A x y z
  have hc : ∀ i, 0 < c i := gp2DWeight_pos
  have hm : 1 ≤ m := by dsimp [m, ω]; rw [gp2D_affineDim]; decide
  have hL : 0 < L_Ω := geomProgLipschitz_pos_of_affineDim_pos hm
  have hA := isNagStepSize_quadASeq hL
  have hnag2 := isNagMethodTwo_nagTwo f A 0
  have hnag := hnag2.to_isNagMethod (isNagStepSize_iff.mp hA).1 fun j ↦ hA.pos_diff j
  obtain ⟨k, hkA⟩ := (hA.tendsto_atTop.eventually_gt_atTop ((m : ℝ) ^ 2 / (β * φ ^ 2))).exists
  obtain ⟨hk1, h1, h2⟩ := geomProg_shiftedObj_nag_rate hc hm hA hnag hkA
  exact ⟨hc, hm, hL, gp2D_not_bddBelow, isSmoothConvex_geomProgObj hc hL,
    hasMinNormPoint_geomProgObj hc ω, hA, hnag, hnag2, k, hk1, hkA, h1, h2⟩

end Concrete2DExample

end Papers.arxiv_2602_08618

end
