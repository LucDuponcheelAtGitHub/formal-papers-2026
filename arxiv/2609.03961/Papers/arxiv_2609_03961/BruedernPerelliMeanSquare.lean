module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Papers.arxiv_2609_03961.BruedernPerelliDefs
public import TauCeti.Analysis.Contour.Residue.SimplePole
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.Farey.Dissection
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.NumberTheory.DirichletCharacter.EulerProduct
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.LSeries.SmoothedSum

/-!
# Conditional Mean-Square Discrepancy Bounds (Brüdern–Perelli Lemma 4)

This module proves the conditional Lindelöf strip bounds and Cahen–Mellin contour representation
underlying the Brüdern–Perelli $L^2$ discrepancy estimates (`arXiv:2609.03961`,
`\eqref{eq:BP-lemma4}`) under `GeneralizedRiemannHypothesis`, in Lean with standard axioms:

1. **GRH implies Lindelöf vertical-strip bounds**: using radial primitives on half-plane discs,
   Borel–Carathéodory, Hadamard's three-circles theorem, and the functional equation,
   `GeneralizedRiemannHypothesis` yields upper and reciprocal bounds
   $\|L(s, \chi)\| \ll_{\delta,\varepsilon} (q (|t| + 8))^\varepsilon$ and
   $\|L(s, \chi)\|^{-1} \ll_{\delta,\varepsilon} (q (|t| + 8))^\varepsilon$ on
   $\mathrm{Re}(s) \ge \frac{1}{2} + \delta$, as well as
   $\|L(\frac{1}{4} + \delta + it, \chi)\| \ll_{\delta,\varepsilon}
   (q(|t|+8))^{1/4 - \delta + \varepsilon}$.
2. **Dirichlet $L$-series, principal residue, and divisor identity**: Dirichlet convolution relates
   the squarefree character series to $L(s, \chi) / L(2s, \chi^2)$, evaluates the simple-pole
   residue at $s = 1$ for principal characters, and identifies the resulting Farey-center divisor
   sum with `bpMultG`.

## Main declarations

- `Papers.arxiv_2609_03961.exists_norm_LFunction_le_of_grh`
- `Papers.arxiv_2609_03961.exists_inv_norm_LFunction_le_of_grh`
- `Papers.arxiv_2609_03961.exists_norm_LFunction_quarter_add_le_of_grh`
- `Papers.arxiv_2609_03961.exists_inv_norm_LFunction_two_mul_quarter_add_le_of_grh`
- `Papers.arxiv_2609_03961.lSeriesSummable_moebius_sq_mul_dirichlet`,
  `Papers.arxiv_2609_03961.lSeries_moebius_sq_mul_dirichlet_eq`
- `Papers.arxiv_2609_03961.residue_abel_integrand_at_one`,
  `Papers.arxiv_2609_03961.sum_divisors_moebius_sq_mul_moebius_div_totient_mul_prod_primeFactors`

## Source correspondence

Corresponds to Section 6 (`sec:three`, `\eqref{eq:BP-lemma4}`) of `arXiv:2609.03961`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2609_03961

/-! ### Part 1: GRH implies Lindelöf vertical-strip bounds -/

section GRHLindelof

private lemma radialLog_exists {f : ℂ → ℂ} {c₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball c₀ R))
    (hf_ne : ∀ z ∈ Metric.ball c₀ R, f z ≠ 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball c₀ R) ∧
      ∀ z ∈ Metric.ball c₀ R, Complex.exp (H z) = f z ∧ H c₀ = Complex.log (f c₀) := by
  have hconv : Convex ℝ (Metric.ball c₀ R) := convex_ball c₀ R
  have hopen : IsOpen (Metric.ball c₀ R) := Metric.isOpen_ball
  have hc₀ : c₀ ∈ Metric.ball c₀ R := Metric.mem_ball_self hR
  have hld_diff : DifferentiableOn ℂ (logDeriv f) (Metric.ball c₀ R) := fun z hz ↦ by
    have hfa : AnalyticAt ℂ f z := (hf_diff.analyticOnNhd hopen) z hz
    have hdiv : AnalyticAt ℂ (fun w ↦ deriv f w / f w) z := hfa.deriv.div hfa (hf_ne z hz)
    have heq : logDeriv f = fun w ↦ deriv f w / f w := funext (logDeriv_apply f)
    exact heq ▸ hdiv.differentiableAt.differentiableWithinAt
  obtain ⟨H, hHc₀, hH_deriv⟩ := hld_diff.isExactOn_ball.with_val_at c₀ (Complex.log (f c₀))
  refine ⟨H, fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  refine ⟨?_, hHc₀⟩
  let Q : ℂ → ℂ := fun w ↦ Complex.exp (-H w) * f w
  have hQ_deriv : ∀ w ∈ Metric.ball c₀ R, HasDerivAt Q 0 w := fun w hw ↦ by
    have hfw : HasDerivAt f (deriv f w) w :=
      ((hf_diff.analyticOnNhd hopen) w hw).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun u ↦ Complex.exp (-H u))
        (-(logDeriv f w) * Complex.exp (-H w)) w := by
      simpa [mul_comm] using (hH_deriv w hw).neg.cexp
    refine (h1.mul hfw).congr_deriv ?_
    rw [logDeriv_apply]
    field_simp [hf_ne w hw]
    ring
  have hQ_sub := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw ↦ (hQ_deriv w hw).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) hc₀ hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hQ_sub
  have hQc₀ : Q c₀ = 1 := by
    simp [Q, hHc₀, Complex.exp_neg, Complex.exp_log (hf_ne c₀ hc₀), inv_mul_cancel₀ (hf_ne c₀ hc₀)]
  have hQ_const : Q z = 1 := hQ_sub.trans hQc₀
  calc Complex.exp (H z) = Complex.exp (H z) * Q z := by rw [hQ_const, mul_one]
    _ = (Complex.exp (H z) * Complex.exp (-H z)) * f z := by simp [Q]; ring
    _ = f z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private lemma norm_LFunction_sub_one_lt_of_two_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖χ.LFunction s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs1
  have hsum1 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 2)) :=
    (summable_nat_add_iff 1).mpr hsum1
  have hzeta2 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa [add_comm, add_assoc] using h1
  rw [χ.LFunction_eq_LSeries hs1, LSeries, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add, LSeries.term_of_ne_zero one_ne_zero, Nat.cast_one,
    map_one, Complex.one_cpow, div_one, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hsum2.norm).trans ?_
  rw [← hzeta2.tsum_eq]
  refine hsum2.norm.tsum_le_tsum (fun n ↦ ?_) hzeta2.summable
  rw [LSeries.term_of_ne_zero (by omega), norm_div,
    Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 2)]
  have hn2 : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
    Real.rpow_le_rpow_of_exponent_le hn2 hs
  rw [Real.rpow_two] at hpow
  exact div_le_div₀ zero_le_one (χ.norm_le_one _) (by positivity) hpow

private lemma norm_log_LFunction_le_of_two_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖Complex.log (χ.LFunction s)‖ ≤ 6 := by
  have hsub := norm_LFunction_sub_one_lt_of_two_le_re χ hs
  have hpi : Real.pi ^ 2 / 6 - 1 < 4 / 5 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hre : (1 / 5 : ℝ) ≤ (χ.LFunction s).re := by
    have h := (abs_re_le_norm (χ.LFunction s - 1)).trans (hsub.trans hpi.le)
    rw [sub_re, one_re] at h
    linarith [(abs_le.mp h).1]
  have hnorm_lo : (1 / 5 : ℝ) ≤ ‖χ.LFunction s‖ :=
    hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hnorm_hi : ‖χ.LFunction s‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (χ.LFunction s) 1
    rw [norm_one] at h; linarith [hsub.trans hpi.le]
  have hlog_re : |Real.log ‖χ.LFunction s‖| ≤ Real.log 5 := by
    rw [abs_le]
    refine ⟨?_, (Real.log_le_log (by positivity) hnorm_hi).trans
      (Real.log_le_log (by norm_num) (by norm_num))⟩
    calc -Real.log 5 = Real.log (1 / 5 : ℝ) := by rw [one_div, Real.log_inv]
      _ ≤ Real.log ‖χ.LFunction s‖ := Real.log_le_log (by norm_num) hnorm_lo
  have hlog5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h2 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (5 : ℝ) < 2.5 * 2.5 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h2.le h2 (by norm_num) (by linarith)
      _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
      _ = Real.exp 2 := by norm_num
  calc ‖Complex.log (χ.LFunction s)‖
      ≤ |Real.log ‖χ.LFunction s‖| + |(χ.LFunction s).arg| := by
        simpa [Complex.log_re, Complex.log_im] using
          Complex.norm_le_abs_re_add_abs_im (Complex.log (χ.LFunction s))
    _ ≤ Real.log 5 + Real.pi := add_le_add hlog_re (Complex.abs_arg_le_pi _)
    _ ≤ 6 := by linarith [Real.pi_lt_d4]

private lemma rpow_log_le_const_add_eps_mul_log {θ ε C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : ℝ}, 1 ≤ X → C * (Real.log X) ^ θ ≤ K + ε * Real.log X := by
  by_cases hC0 : C = 0
  · subst hC0; refine ⟨0, le_rfl, fun {X} hX ↦ ?_⟩
    simp [mul_nonneg hε.le (Real.log_nonneg hX)]
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set M : ℝ := (C / ε) ^ (1 / (1 - θ))
  refine ⟨C * M ^ θ, by positivity, fun {X} hX ↦ ?_⟩
  set L : ℝ := Real.log X
  have hL : 0 ≤ L := Real.log_nonneg hX
  rcases le_or_gt L M with hLM | hML
  · have h1 : C * L ^ θ ≤ C * M ^ θ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL hLM hθ0) hCpos.le
    linarith [mul_nonneg hε.le hL]
  · have hM_pos : 0 < M := by positivity
    have hL_pos : 0 < L := hM_pos.trans hML
    have hM1θ : M ^ (1 - θ) = C / ε := by
      dsimp [M]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
    have hL1θ : C / ε ≤ L ^ (1 - θ) := by
      rw [← hM1θ]; exact Real.rpow_le_rpow hM_pos.le hML.le h1θ.le
    have h2 : (C / ε) * L ^ θ ≤ L := by
      have h := mul_le_mul_of_nonneg_right hL1θ (Real.rpow_nonneg hL_pos.le θ)
      rwa [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one] at h
    have hmul : C * L ^ θ ≤ ε * L := by
      calc C * L ^ θ = ε * ((C / ε) * L ^ θ) := by field_simp [hε.ne']
        _ ≤ ε * L := mul_le_mul_of_nonneg_left h2 hε.le
    linarith [show 0 ≤ C * M ^ θ by positivity]

private lemma grh_lindelof_primitive_aux (hGRH : GeneralizedRiemannHypothesis)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → (χ ≠ 1 ∨ 1 / 2 ≤ ‖s - 1‖) →
        ‖χ.LFunction s‖ ≤ C * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε ∧
        ‖χ.LFunction s‖⁻¹ ≤ C * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by
  let K_set : Set ℂ :=
    {s : ℂ | 1 / 2 + δ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 5 ∧ 1 / 2 ≤ ‖s - 1‖}
  have hK_compact : IsCompact K_set := by
    have hclosed : IsClosed K_set :=
      (isClosed_le continuous_const Complex.continuous_re).inter <|
        (isClosed_le Complex.continuous_re continuous_const).inter <|
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
    refine (isCompact_closedBall (0 : ℂ) 7).of_isClosed_subset hclosed fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hz.1], hz.2.1⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z, hz.2.2.1]
  have hK_cont : ContinuousOn riemannZeta K_set := fun z hz ↦
    (differentiableAt_riemannZeta fun h ↦ by
      subst h; simp [K_set] at hz; norm_num at hz).continuousAt.continuousWithinAt
  have hK_ne : ∀ z ∈ K_set, riemannZeta z ≠ 0 := fun z hz ↦
    riemannZeta_ne_zero_of_half_lt_re hGRH.riemannHypothesis (by linarith [hz.1])
      fun h ↦ by subst h; simp [K_set] at hz; norm_num at hz
  obtain ⟨C_zh, hC_zh⟩ := hK_compact.bddAbove_image hK_cont.norm
  set C_zeta_hi : ℝ := max 1 C_zh
  have hC_zeta_hi_ge : 1 ≤ C_zeta_hi := le_max_left _ _
  have hC_zeta_hi : ∀ y ∈ (fun x ↦ ‖riemannZeta x‖) '' K_set, y ≤ C_zeta_hi :=
    fun y hy ↦ (hC_zh hy).trans (le_max_right _ _)
  have hK_inv_cont : ContinuousOn (fun z ↦ ‖riemannZeta z‖⁻¹) K_set :=
    hK_cont.norm.inv₀ fun z hz ↦ norm_ne_zero_iff.mpr (hK_ne z hz)
  obtain ⟨C_zl, hC_zl⟩ := hK_compact.bddAbove_image hK_inv_cont
  set C_zeta_lo : ℝ := max 1 C_zl
  have hC_zeta_lo_ge : 1 ≤ C_zeta_lo := le_max_left _ _
  have hC_zeta_lo : ∀ y ∈ (fun z ↦ ‖riemannZeta z‖⁻¹) '' K_set, y ≤ C_zeta_lo :=
    fun y hy ↦ (hC_zl hy).trans (le_max_right _ _)
  set C_cpt : ℝ := max C_zeta_hi C_zeta_lo
  have hC_cpt_ge1 : 1 ≤ C_cpt := le_max_of_le_left hC_zeta_hi_ge
  obtain ⟨C_s, A_s, B_s, hCs_pos, hAs_ge1, hBs_ge1, hstrip_chi⟩ :=
    DirichletCharacter.exists_norm_LFunction_le_on_strip (1 / 2 + δ / 2) 8
  obtain ⟨C_z, A_z, hCz_pos, hAz_nn, hstrip_zeta⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 2 + δ / 2) 8
  set E_env : ℝ := max A_s (max B_s A_z)
  have hE_pos : 1 ≤ E_env := le_max_of_le_left hAs_ge1
  set C_env : ℝ := max 1 (max C_s C_z)
  have hCenv_ge1 : 1 ≤ C_env := le_max_left _ _
  set R : ℝ := 7 / 2 - δ / 2
  set r₁ : ℝ := 3 / 2
  set r₃ : ℝ := 7 / 2 - 3 * δ / 4
  set r₂_max : ℝ := 7 / 2 - δ
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; norm_num
  have hr₃_pos : 0 < r₃ := by dsimp [r₃]; linarith
  have hr_order : r₁ < r₂_max ∧ r₂_max < r₃ ∧ r₃ < R := by
    dsimp [r₁, r₂_max, r₃, R]; exact ⟨by linarith, by linarith, by linarith⟩
  have hR_pos : 0 < R := hr₁_pos.trans (hr_order.1.trans (hr_order.2.1.trans hr_order.2.2))
  set θ_max : ℝ := Real.log (r₂_max / r₁) / Real.log (r₃ / r₁)
  have hlog_r₃_pos : 0 < Real.log (r₃ / r₁) :=
    Real.log_pos ((one_lt_div hr₁_pos).mpr (hr_order.1.trans hr_order.2.1))
  have hθ_nonneg : 0 ≤ θ_max :=
    div_nonneg (Real.log_nonneg ((one_le_div hr₁_pos).mpr hr_order.1.le)) hlog_r₃_pos.le
  have hθ_lt_one : θ_max < 1 := by
    rw [div_lt_one hlog_r₃_pos]
    exact Real.log_lt_log (div_pos (hr₁_pos.trans hr_order.1) hr₁_pos)
      (div_lt_div_of_pos_right hr_order.2.1 hr₁_pos)
  set C_bc : ℝ := 2 * r₃ / (R - r₃) * (Real.log C_env + E_env) + 6 * (R + r₃) / (R - r₃)
  have hCbc_pos : 0 < C_bc := by
    have h1 : 0 < R - r₃ := sub_pos.mpr hr_order.2.2
    have h2 : 0 ≤ Real.log C_env := Real.log_nonneg hCenv_ge1
    positivity
  set C_had : ℝ := 6 * max 1 C_bc
  obtain ⟨K_y, hKy_nn, hYoung⟩ := rpow_log_le_const_add_eps_mul_log hθ_nonneg hθ_lt_one hε
    (show 0 ≤ C_had by positivity)
  set C_fin : ℝ := max C_cpt (Real.exp K_y * (2 : ℝ) ^ ε)
  refine ⟨C_fin, lt_of_lt_of_le zero_lt_one (le_max_of_le_left hC_cpt_ge1), ?_⟩
  intro q _ χ hχ s hs_lo hs_hi hnot_one
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have ht_ge1 : (1 : ℝ) ≤ |s.im| + 8 := by linarith [abs_nonneg s.im]
  by_cases hsmall : χ = 1 ∧ |s.im| ≤ 5
  · have hmem : s ∈ K_set := ⟨hs_lo, hs_hi, hsmall.2, hnot_one.resolve_left (not_not.mpr hsmall.1)⟩
    have hL_eq : χ.LFunction s = riemannZeta s := by
      have hq_eq : q = 1 := by
        have hc : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hsmall.1
        rw [← (DirichletCharacter.isPrimitive_def χ).mp hχ, hc]
      subst hq_eq; exact congrFun (DirichletCharacter.LFunction_modOne_eq (χ := χ)) s
    have h1_le_fac : (1 : ℝ) ≤ (q : ℝ) ^ ε * (|s.im| + 8) ^ ε :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq1 hε.le) (Real.one_le_rpow ht_ge1 hε.le)
    rw [hL_eq]
    refine ⟨?_, ?_⟩
    · calc ‖riemannZeta s‖ ≤ C_zeta_hi := hC_zeta_hi _ (Set.mem_image_of_mem _ hmem)
        _ ≤ C_fin := (le_max_left _ _).trans (le_max_left _ _)
        _ ≤ C_fin * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by
            rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) h1_le_fac
    · calc ‖riemannZeta s‖⁻¹ ≤ C_zeta_lo := hC_zeta_lo _ (Set.mem_image_of_mem _ hmem)
        _ ≤ C_fin := (le_max_right _ _).trans (le_max_left _ _)
        _ ≤ C_fin * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by
            rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) h1_le_fac
  · push Not at hsmall
    set t₀ : ℝ := s.im
    set c₀ : ℂ := (4 : ℂ) + (t₀ : ℂ) * Complex.I
    have hball_re_im : ∀ z ∈ Metric.ball c₀ R,
        1 / 2 + δ / 2 < z.re ∧ z.re < 8 ∧ |z.im| ≤ |t₀| + 4 ∧ (χ ≠ 1 ∨ 1 ≤ |z.im|) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_dist : |z.re - 4| ≤ ‖z - c₀‖ := by
        simpa [c₀] using Complex.abs_re_le_norm (z - c₀)
      have him_dist : |z.im - t₀| ≤ ‖z - c₀‖ := by
        simpa [c₀] using Complex.abs_im_le_norm (z - c₀)
      have hR_le4 : R ≤ 4 := by dsimp [R]; linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := (abs_lt.mp (hre_dist.trans_lt hz)).1
        dsimp [R] at this; linarith
      · have := (abs_lt.mp (hre_dist.trans_lt hz)).2
        linarith
      · have h1 := (abs_lt.mp (him_dist.trans_lt hz)).1
        have h2 := (abs_lt.mp (him_dist.trans_lt hz)).2
        rw [abs_le]; constructor <;> linarith [neg_abs_le t₀, le_abs_self t₀]
      · by_cases hχ1 : χ = 1
        · right
          have ht5 : 5 < |t₀| := hsmall hχ1
          have := abs_sub_abs_le_abs_sub t₀ z.im
          have hdz : |t₀ - z.im| ≤ R := by rw [abs_sub_comm]; exact (him_dist.trans_lt hz).le
          dsimp [R] at hdz; linarith
        · exact Or.inl hχ1
    have hf_diff : DifferentiableOn ℂ χ.LFunction (Metric.ball c₀ R) := fun z hz ↦ by
      have hz_p := hball_re_im z hz
      refine (DirichletCharacter.differentiableAt_LFunction χ z ?_).differentiableWithinAt
      rcases hz_p.2.2.2 with h | h
      · exact Or.inr h
      · exact Or.inl fun h1 ↦ by subst h1; simp at h; norm_num at h
    have hf_ne : ∀ z ∈ Metric.ball c₀ R, χ.LFunction z ≠ 0 := fun z hz ↦ by
      have hz_p := hball_re_im z hz
      rcases hz_p.2.2.2 with hχne | him1
      · exact hGRH.LFunction_ne_zero_of_half_lt_re_of_ne_one hχne (by linarith [hz_p.1])
      · exact hGRH.LFunction_ne_zero_of_half_lt_re χ (by linarith [hz_p.1])
          fun h1 ↦ by subst h1; simp at him1; norm_num at him1
    obtain ⟨H, hH_diff, hH_prop⟩ := radialLog_exists hR_pos hf_diff hf_ne
    have hH_on_ball2 : ∀ z ∈ Metric.ball c₀ 2, ‖H z‖ ≤ 6 := by
      have hre_pos : ∀ z ∈ Metric.ball c₀ 2, 0 < (χ.LFunction z).re := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hre2 : 2 ≤ z.re := by
          have := (abs_lt.mp ((Complex.abs_re_le_norm (z - c₀)).trans_lt hz)).1
          have hc₀re : c₀.re = 4 := by simp [c₀]
          rw [sub_re, hc₀re] at this; linarith
        have hsub := norm_LFunction_sub_one_lt_of_two_le_re χ hre2
        have hpi : Real.pi ^ 2 / 6 - 1 < 4 / 5 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
        have hab := (abs_re_le_norm (χ.LFunction z - 1)).trans (hsub.trans hpi.le)
        rw [sub_re, one_re] at hab
        linarith [(abs_le.mp hab).1]
      have hlog_eq : ∀ z ∈ Metric.ball c₀ 2, H z = Complex.log (χ.LFunction z) := by
        have hsub2R : Metric.ball c₀ 2 ⊆ Metric.ball c₀ R :=
          Metric.ball_subset_ball (by dsimp [R]; linarith)
        have hQ_deriv : ∀ w ∈ Metric.ball c₀ 2,
            HasDerivAt (fun u ↦ H u - Complex.log (χ.LFunction u)) 0 w := fun w hw ↦ by
          have hHw : DifferentiableAt ℂ H w :=
            hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub2R hw))
          have hfw : DifferentiableAt ℂ χ.LFunction w :=
            hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub2R hw))
          have hlog_d : HasDerivAt (fun u ↦ Complex.log (χ.LFunction u))
              (deriv χ.LFunction w / χ.LFunction w) w := by
            refine ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr
              (Or.inl (hre_pos w hw)))).comp w hfw.hasDerivAt).congr_deriv ?_
            rw [inv_mul_eq_div]
          have hderiv_H : deriv H w = deriv χ.LFunction w / χ.LFunction w := by
            have hcexp := hHw.hasDerivAt.cexp
            have heq : χ.LFunction =ᶠ[𝓝 w] fun u ↦ Complex.exp (H u) :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hsub2R hw))
                fun u hu ↦ (hH_prop u hu).1.symm
            have hder := (hcexp.congr_of_eventuallyEq heq).deriv
            rw [(hH_prop w (hsub2R hw)).1] at hder
            have hL_ne : χ.LFunction w ≠ 0 := hf_ne w (hsub2R hw)
            exact eq_div_of_mul_eq hL_ne (mul_comm (deriv H w) _ |>.trans hder.symm)
          have hd := hHw.hasDerivAt.sub hlog_d
          rw [hderiv_H, sub_self] at hd
          exact hd
        intro z hz
        have hdiff0 := (convex_ball c₀ 2).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw ↦ (hQ_deriv w hw).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le)
          (Metric.mem_ball_self two_pos) hz
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff0
        have hc0 := (hH_prop c₀ (Metric.mem_ball_self hR_pos)).2
        have hdiff0' : H z - Complex.log (χ.LFunction z) = H c₀ - Complex.log (χ.LFunction c₀) :=
          hdiff0
        rw [hc0, sub_self] at hdiff0'
        exact sub_eq_zero.mp hdiff0'
      intro z hz
      rw [hlog_eq z hz]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre2 : 2 ≤ z.re := by
        have := (abs_lt.mp ((Complex.abs_re_le_norm (z - c₀)).trans_lt hz)).1
        have hc₀re : c₀.re = 4 := by simp [c₀]
        rw [sub_re, hc₀re] at this; linarith
      exact norm_log_LFunction_le_of_two_le_re χ hre2
    set X : ℝ := (q : ℝ) * (|t₀| + 16)
    have hX_ge16 : (16 : ℝ) ≤ X := by nlinarith [hq1, abs_nonneg t₀]
    have hlogX_ge1 : (1 : ℝ) ≤ Real.log X :=
      (Real.le_log_iff_exp_le (by linarith)).mpr ((by linarith [Real.exp_one_lt_d9] :
        Real.exp 1 ≤ 16).trans hX_ge16)
    set M : ℝ := Real.log C_env + E_env * Real.log X
    have hM_pos : 0 < M := by
      have : 0 ≤ Real.log C_env := Real.log_nonneg hCenv_ge1
      nlinarith [hE_pos, hlogX_ge1]
    have hH_re_bd : ∀ z ∈ Metric.ball c₀ R, (H z).re ≤ M := fun z hz ↦ by
      have hzp := hball_re_im z hz
      rw [show (H z).re = Real.log ‖χ.LFunction z‖ by
        rw [← (hH_prop z hz).1, Complex.norm_exp, Real.log_exp]]
      have hLz : ‖χ.LFunction z‖ ≤ C_env * X ^ E_env := by
        have hzim4 : |z.im| + 4 ≤ |t₀| + 16 := by linarith [hzp.2.2.1]
        have hzim1 : 1 + |z.im| ≤ |t₀| + 16 := by linarith [hzp.2.2.1]
        by_cases hχne : χ ≠ 1
        · have hbd := hstrip_chi χ hχ hχne z hzp.1.le hzp.2.1.le
          have h1 : (|z.im| + 4) ^ B_s ≤ (|t₀| + 16) ^ E_env :=
            calc (|z.im| + 4) ^ B_s ≤ (|t₀| + 16) ^ B_s :=
                  Real.rpow_le_rpow (by positivity) hzim4 (by linarith)
              _ ≤ (|t₀| + 16) ^ E_env :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t₀])
                    ((le_max_left _ _).trans (le_max_right _ _))
          have h2 : (q : ℝ) ^ A_s ≤ (q : ℝ) ^ E_env :=
            Real.rpow_le_rpow_of_exponent_le hq1 (le_max_left _ _)
          calc ‖χ.LFunction z‖ ≤ C_s * (q : ℝ) ^ A_s * (|z.im| + 4) ^ B_s := hbd
            _ ≤ C_env * (q : ℝ) ^ E_env * (|t₀| + 16) ^ E_env := by
                  gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
            _ = C_env * X ^ E_env := by
                  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
        · rw [not_not] at hχne
          have hq_eq : q = 1 := by
            have hc : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hχne
            rw [← (DirichletCharacter.isPrimitive_def χ).mp hχ, hc]
          have him1 : 1 ≤ |z.im| := hzp.2.2.2.resolve_left (not_not.mpr hχne)
          have hL_eq : χ.LFunction z = riemannZeta z := by
            subst hq_eq; exact congrFun (DirichletCharacter.LFunction_modOne_eq (χ := χ)) z
          rw [hL_eq]
          have hbd := hstrip_zeta z hzp.1.le hzp.2.1.le him1
          have h1 : (1 + |z.im|) ^ A_z ≤ (|t₀| + 16) ^ E_env :=
            calc (1 + |z.im|) ^ A_z ≤ (|t₀| + 16) ^ A_z :=
                  Real.rpow_le_rpow (by positivity) hzim1 hAz_nn
              _ ≤ (|t₀| + 16) ^ E_env :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t₀])
                    ((le_max_right _ _).trans (le_max_right _ _))
          have hq1E : (q : ℝ) ^ E_env = 1 := by simp [hq_eq]
          have hCz_le : C_z ≤ C_env := (le_max_right _ _).trans (le_max_right _ _)
          calc ‖riemannZeta z‖ ≤ C_z * (1 + |z.im|) ^ A_z := hbd
            _ ≤ C_env * (|t₀| + 16) ^ E_env := by gcongr
            _ = C_env * X ^ E_env := by simp [X, hq_eq]
      refine (Real.log_le_log (norm_pos_iff.mpr (hf_ne z hz)) hLz).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
    have hH_bc : ∀ z ∈ Metric.closedBall c₀ r₃, ‖H z‖ ≤ C_bc * Real.log X := fun z hz ↦ by
      set u : ℂ := z - c₀
      have huR : u ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (by simpa [u, dist_eq_norm] using Metric.mem_closedBall.mp hz : ‖u‖ ≤ r₃).trans_lt
          hr_order.2.2
      have hbc := Complex.borelCaratheodory hM_pos
        (hH_diff.comp (differentiable_const c₀ |>.add differentiable_id).differentiableOn
          fun w hw ↦ by
            rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
            simpa [dist_zero_right] using hw)
        (fun w hw ↦ hH_re_bd (c₀ + w) (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          rw [Metric.mem_ball, dist_zero_right] at hw; exact hw)) hR_pos huR
      have hu_norm : ‖u‖ ≤ r₃ := by simpa [u, dist_eq_norm] using Metric.mem_closedBall.mp hz
      have hH0 : ‖H c₀‖ ≤ 6 := hH_on_ball2 c₀ (Metric.mem_ball_self two_pos)
      have hR_sub : 0 < R - r₃ := sub_pos.mpr hr_order.2.2
      have hM_le : M ≤ (Real.log C_env + E_env) * Real.log X := by
        have hlc : 0 ≤ Real.log C_env := Real.log_nonneg hCenv_ge1
        nlinarith [hlogX_ge1]
      have h1_le : 6 * (R + r₃) / (R - r₃) ≤ 6 * (R + r₃) / (R - r₃) * Real.log X :=
        le_mul_of_one_le_right (div_nonneg (by positivity) hR_sub.le) hlogX_ge1
      calc ‖H z‖ = ‖(H ∘ (fun w ↦ c₀ + w)) u‖ := by simp [u]
        _ ≤ 2 * M * ‖u‖ / (R - ‖u‖) +
              ‖(H ∘ (fun w ↦ c₀ + w)) 0‖ * (R + ‖u‖) / (R - ‖u‖) := hbc
        _ ≤ 2 * M * r₃ / (R - r₃) + 6 * (R + r₃) / (R - r₃) := by
            simp only [Function.comp_apply, add_zero]
            gcongr
        _ ≤ 2 * r₃ / (R - r₃) * ((Real.log C_env + E_env) * Real.log X) +
              6 * (R + r₃) / (R - r₃) * Real.log X := by
            refine add_le_add ?_ h1_le
            calc 2 * M * r₃ / (R - r₃) = (2 * r₃ / (R - r₃)) * M := by ring
              _ ≤ (2 * r₃ / (R - r₃)) * ((Real.log C_env + E_env) * Real.log X) := by gcongr
        _ = C_bc * Real.log X := by dsimp [C_bc]; ring
    have hsub_ann : Complex.closedAnnulusAt c₀ r₁ r₃ ⊆ Metric.ball c₀ R := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (Complex.mem_closedAnnulusAt.mp hz).2.trans_lt hr_order.2.2
    set r₂ : ℝ := ‖s - c₀‖
    have hr₂_eq : r₂ = 4 - s.re := by
      have : s - c₀ = ((s.re - 4 : ℝ) : ℂ) := Complex.ext (by simp [c₀]) (by simp [c₀, t₀])
      rw [show r₂ = ‖s - c₀‖ from rfl, this, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
    have hr₂_Icc : r₂ ∈ Set.Icc r₁ r₂_max := by
      dsimp [r₁, r₂_max]; exact ⟨by linarith, by linarith⟩
    have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₂_Icc.1
    have hH_had := Complex.norm_le_rpow_annulusExponent (f := H) (c := c₀) (r₁ := r₁) (r₂ := r₃)
      (A₁ := 6) (A₂ := C_bc * Real.log X) hr₁_pos (hr_order.1.trans hr_order.2.1)
      (hH_diff.continuousOn.mono hsub_ann)
      (hH_diff.mono ((Complex.openAnnulusAt_subset_closedAnnulusAt c₀ r₁ r₃).trans hsub_ann))
      (fun z hz ↦ hH_on_ball2 z (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (by simpa [Metric.mem_sphere, dist_eq_norm] using hz : ‖z - c₀‖ = r₁) ▸
          (by norm_num [r₁] : r₁ < 2)))
      (fun z hz ↦ hH_bc z (Metric.sphere_subset_closedBall hz))
      (Complex.mem_closedAnnulusAt.mpr ⟨hr₂_Icc.1, hr₂_Icc.2.trans hr_order.2.1.le⟩)
    set θ : ℝ := Complex.annulusExponent r₁ r₃ r₂
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
      Complex.annulusExponent_mem_Icc hr₁_pos (hr_order.1.trans hr_order.2.1)
        ⟨hr₂_Icc.1, hr₂_Icc.2.trans hr_order.2.1.le⟩
    have hθ_le : θ ≤ θ_max := by
      dsimp only [θ]
      rw [Complex.annulusExponent_eq_sub_div_sub hr₁_pos hr₃_pos hr₂_pos]
      have hnum : Real.log r₂ - Real.log r₁ ≤ Real.log r₂_max - Real.log r₁ := by
        gcongr; exact hr₂_Icc.2
      have hden_eq : Real.log r₃ - Real.log r₁ = Real.log (r₃ / r₁) :=
        (Real.log_div hr₃_pos.ne' hr₁_pos.ne').symm
      have hnum_eq : Real.log r₂_max - Real.log r₁ = Real.log (r₂_max / r₁) :=
        (Real.log_div (hr₁_pos.trans hr_order.1).ne' hr₁_pos.ne').symm
      rw [hden_eq]
      calc (Real.log r₂ - Real.log r₁) / Real.log (r₃ / r₁)
          ≤ (Real.log r₂_max - Real.log r₁) / Real.log (r₃ / r₁) :=
            div_le_div_of_nonneg_right hnum hlog_r₃_pos.le
        _ = θ_max := by rw [hnum_eq]
    have hs_ball : s ∈ Metric.ball c₀ R := hsub_ann (Complex.mem_closedAnnulusAt.mpr
      ⟨hr₂_Icc.1, hr₂_Icc.2.trans hr_order.2.1.le⟩)
    have hH_s_bd : ‖H s‖ ≤ K_y + ε * Real.log X := by
      have h6 : (6 : ℝ) ^ (1 - θ) ≤ 6 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hθ_mem.1])).trans_eq
          (Real.rpow_one 6)
      have hCbc_le : (C_bc * Real.log X) ^ θ ≤ max 1 C_bc * (Real.log X) ^ θ_max := by
        rw [Real.mul_rpow hCbc_pos.le (by linarith)]
        refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hθ_le)
          (Real.rpow_nonneg (by linarith) _) (le_trans zero_le_one (le_max_left _ _))
        calc C_bc ^ θ ≤ (max 1 C_bc) ^ θ :=
              Real.rpow_le_rpow hCbc_pos.le (le_max_right _ _) hθ_mem.1
          _ ≤ (max 1 C_bc) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hθ_mem.2
          _ = max 1 C_bc := Real.rpow_one _
      calc ‖H s‖ ≤ 6 ^ (1 - θ) * (C_bc * Real.log X) ^ θ := hH_had
        _ ≤ 6 * (max 1 C_bc * (Real.log X) ^ θ_max) :=
            mul_le_mul h6 hCbc_le (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = C_had * (Real.log X) ^ θ_max := by dsimp [C_had]; ring
        _ ≤ K_y + ε * Real.log X := hYoung (by linarith)
    have hexp_s : Complex.exp (H s) = χ.LFunction s := (hH_prop s hs_ball).1
    have hre_abs : |Real.log ‖χ.LFunction s‖| ≤ K_y + ε * Real.log X := by
      rw [← hexp_s, Complex.norm_exp, Real.log_exp]
      exact (Complex.abs_re_le_norm (H s)).trans hH_s_bd
    have hX_pow : Real.exp K_y * X ^ ε ≤ C_fin * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by
      have hX_le : X ≤ (q : ℝ) * (2 * (|s.im| + 8)) := by
        dsimp [X, t₀]; gcongr; linarith [abs_nonneg s.im]
      have hXr : X ^ ε ≤ (2 : ℝ) ^ ε * ((q : ℝ) ^ ε * (|s.im| + 8) ^ ε) :=
        calc X ^ ε ≤ ((q : ℝ) * (2 * (|s.im| + 8))) ^ ε :=
              Real.rpow_le_rpow (by positivity) hX_le hε.le
          _ = (2 : ℝ) ^ ε * ((q : ℝ) ^ ε * (|s.im| + 8) ^ ε) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]; ring
      calc Real.exp K_y * X ^ ε
          ≤ Real.exp K_y * ((2 : ℝ) ^ ε * ((q : ℝ) ^ ε * (|s.im| + 8) ^ ε)) := by gcongr
        _ = (Real.exp K_y * (2 : ℝ) ^ ε) * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by ring
        _ ≤ C_fin * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by gcongr; exact le_max_right _ _
    have hL_pos : 0 < ‖χ.LFunction s‖ := norm_pos_iff.mpr (hf_ne s hs_ball)
    have hlog_ub : Real.log ‖χ.LFunction s‖ ≤ Real.log (Real.exp K_y * X ^ ε) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_rpow (by positivity)]
      exact (abs_le.mp hre_abs).2
    have hlog_inv_ub : Real.log ‖χ.LFunction s‖⁻¹ ≤ Real.log (Real.exp K_y * X ^ ε) := by
      rw [Real.log_inv, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_rpow (by positivity)]
      linarith [(abs_le.mp hre_abs).1]
    exact ⟨((Real.log_le_log_iff hL_pos (by positivity)).mp hlog_ub).trans hX_pow,
      ((Real.log_le_log_iff (inv_pos.mpr hL_pos) (by positivity)).mp hlog_inv_ub).trans hX_pow⟩

/-- **GRH implies Lindelöf upper bound on vertical strips** (arbitrary level `q ≥ 1`):
for `0 < δ ≤ 1/2` and `ε > 0`, `‖χ.LFunction s‖ ≤ C * q ^ ε * (|s.im| + 8) ^ ε` whenever
`1/2 + δ ≤ s.re ≤ 2` (and `1/2 ≤ ‖s - 1‖` when `χ = 1`). -/
theorem exists_norm_LFunction_le_of_grh (hGRH : GeneralizedRiemannHypothesis)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → (χ ≠ 1 ∨ 1 / 2 ≤ ‖s - 1‖) →
        ‖χ.LFunction s‖ ≤ C * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by
  obtain ⟨C₁, hC₁, hprim⟩ := grh_lindelof_primitive_aux hGRH hδ0 hδ1 (half_pos hε)
  obtain ⟨A, hA, hcl⟩ := DirichletCharacter.exists_norm_LFunction_changeLevel_le_rpow
    (by linarith : (0 : ℝ) < 1 / 2 + δ) (half_pos hε)
  refine ⟨A * C₁, mul_pos hA hC₁, fun {q} _ χ s hs_lo hs_hi h1 ↦ ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hnot : χ.primitiveCharacter ≠ 1 ∨ 1 / 2 ≤ ‖s - 1‖ :=
    h1.imp_left fun hχ h_triv ↦ hχ (by
      rw [← χ.changeLevel_primitiveCharacter]
      exact (DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h_triv)
  have hnot' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 :=
    hnot.imp_right fun h h1' ↦ by rw [h1', sub_self, norm_zero] at h; norm_num at h
  have hchange := (hcl χ.conductor q χ.primitiveCharacter χ.conductor_dvd_level s hs_lo hnot').1
  rw [χ.changeLevel_primitiveCharacter] at hchange
  have hprim_bd :=
    (hprim χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs_lo hs_hi hnot).1
  have hcond_le : (χ.conductor : ℝ) ^ (ε / 2) ≤ (q : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)) (half_pos hε).le
  have hsplit : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ ε := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q)), add_halves]
  have him_le : (|s.im| + 8) ^ (ε / 2) ≤ (|s.im| + 8) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by linarith)
  calc ‖χ.LFunction s‖
      ≤ A * (q : ℝ) ^ (ε / 2) * ‖χ.primitiveCharacter.LFunction s‖ := hchange
    _ ≤ A * (q : ℝ) ^ (ε / 2) * (C₁ * (χ.conductor : ℝ) ^ (ε / 2) * (|s.im| + 8) ^ (ε / 2)) := by
        gcongr
    _ ≤ A * (q : ℝ) ^ (ε / 2) * (C₁ * (q : ℝ) ^ (ε / 2) * (|s.im| + 8) ^ ε) := by gcongr
    _ = (A * C₁) * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) * (|s.im| + 8) ^ ε := by ring
    _ = (A * C₁) * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by rw [hsplit]

/-- **GRH implies Lindelöf lower/reciprocal bound on vertical strips** (arbitrary level `q ≥ 1`):
for `0 < δ ≤ 1/2` and `ε > 0`, `‖χ.LFunction s‖⁻¹ ≤ C * q ^ ε * (|s.im| + 8) ^ ε` whenever
`1/2 + δ ≤ s.re ≤ 2` (and `1/2 ≤ ‖s - 1‖` when `χ = 1`). -/
theorem exists_inv_norm_LFunction_le_of_grh (hGRH : GeneralizedRiemannHypothesis)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → (χ ≠ 1 ∨ 1 / 2 ≤ ‖s - 1‖) →
        ‖χ.LFunction s‖⁻¹ ≤ C * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by
  obtain ⟨C₁, hC₁, hprim⟩ := grh_lindelof_primitive_aux hGRH hδ0 hδ1 (half_pos hε)
  obtain ⟨A, hA, hcl⟩ := DirichletCharacter.exists_norm_LFunction_changeLevel_le_rpow
    (by linarith : (0 : ℝ) < 1 / 2 + δ) (half_pos hε)
  refine ⟨A * C₁, mul_pos hA hC₁, fun {q} _ χ s hs_lo hs_hi h1 ↦ ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hnot : χ.primitiveCharacter ≠ 1 ∨ 1 / 2 ≤ ‖s - 1‖ :=
    h1.imp_left fun hχ h_triv ↦ hχ (by
      rw [← χ.changeLevel_primitiveCharacter]
      exact (DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h_triv)
  have hnot' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 :=
    hnot.imp_right fun h h1' ↦ by rw [h1', sub_self, norm_zero] at h; norm_num at h
  have hchange := (hcl χ.conductor q χ.primitiveCharacter χ.conductor_dvd_level s hs_lo hnot').2
  rw [χ.changeLevel_primitiveCharacter] at hchange
  have hL_ne : χ.LFunction s ≠ 0 := by
    rcases h1 with hχne | hdist
    · exact hGRH.LFunction_ne_zero_of_half_lt_re_of_ne_one hχne (by linarith)
    · exact hGRH.LFunction_ne_zero_of_half_lt_re χ (by linarith) fun h ↦ by
        rw [h, sub_self, norm_zero] at hdist; norm_num at hdist
  have hLp_ne : χ.primitiveCharacter.LFunction s ≠ 0 := by
    rcases hnot' with hχne | hs1
    · exact hGRH.LFunction_ne_zero_of_half_lt_re_of_ne_one hχne (by linarith)
    · exact hGRH.LFunction_ne_zero_of_half_lt_re χ.primitiveCharacter (by linarith) hs1
  have hinv_change : ‖χ.LFunction s‖⁻¹ ≤
      A * (q : ℝ) ^ (ε / 2) * ‖χ.primitiveCharacter.LFunction s‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hL_ne)]
    calc 1 = ‖χ.primitiveCharacter.LFunction s‖ * ‖χ.primitiveCharacter.LFunction s‖⁻¹ :=
          (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hLp_ne)).symm
      _ ≤ (A * (q : ℝ) ^ (ε / 2) * ‖χ.LFunction s‖) *
            ‖χ.primitiveCharacter.LFunction s‖⁻¹ := by gcongr
      _ = A * (q : ℝ) ^ (ε / 2) * ‖χ.primitiveCharacter.LFunction s‖⁻¹ * ‖χ.LFunction s‖ := by
          ring
  have hprim_bd :=
    (hprim χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs_lo hs_hi hnot).2
  have hcond_le : (χ.conductor : ℝ) ^ (ε / 2) ≤ (q : ℝ) ^ (ε / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)) (half_pos hε).le
  have hsplit : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ ε := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q)), add_halves]
  have him_le : (|s.im| + 8) ^ (ε / 2) ≤ (|s.im| + 8) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (by linarith)
  calc ‖χ.LFunction s‖⁻¹
      ≤ A * (q : ℝ) ^ (ε / 2) * ‖χ.primitiveCharacter.LFunction s‖⁻¹ := hinv_change
    _ ≤ A * (q : ℝ) ^ (ε / 2) * (C₁ * (χ.conductor : ℝ) ^ (ε / 2) * (|s.im| + 8) ^ (ε / 2)) := by
        gcongr
    _ ≤ A * (q : ℝ) ^ (ε / 2) * (C₁ * (q : ℝ) ^ (ε / 2) * (|s.im| + 8) ^ ε) := by gcongr
    _ = (A * C₁) * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) * (|s.im| + 8) ^ ε := by ring
    _ = (A * C₁) * (q : ℝ) ^ ε * (|s.im| + 8) ^ ε := by rw [hsplit]

private lemma norm_odd_chi_factor_le_on_unit {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gammaℂ s * Complex.sin (Real.pi * s / 2)‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := (hst s (by linarith) hs_hi).2
  have h2pi : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hsin : ‖Complex.sin (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
    rw [Complex.sin]
    have him1 : (-(Real.pi * s / 2) * Complex.I).re = Real.pi * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (Real.pi * s / 2 * Complex.I).re = -(Real.pi * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    calc ‖((Complex.exp (-(Real.pi * s / 2) * Complex.I) -
            Complex.exp (Real.pi * s / 2 * Complex.I)) * Complex.I) / 2‖
        = ‖Complex.exp (-(Real.pi * s / 2) * Complex.I) -
            Complex.exp (Real.pi * s / 2 * Complex.I)‖ / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (-(Real.pi * s / 2) * Complex.I)‖ +
            ‖Complex.exp (Real.pi * s / 2 * Complex.I)‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ = (Real.exp (Real.pi * s.im / 2) + Real.exp (-(Real.pi * s.im / 2))) / 2 := by
          rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
      _ ≤ (Real.exp (Real.pi * |s.im| / 2) + Real.exp (Real.pi * |s.im| / 2)) / 2 := by
          gcongr
          · have : s.im ≤ |s.im| := le_abs_self s.im; nlinarith [Real.pi_pos]
          · have : -s.im ≤ |s.im| := neg_le_abs s.im; nlinarith [Real.pi_pos]
      _ = Real.exp (Real.pi * |s.im| / 2) := by ring
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.sin (Real.pi * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2)) *
          Real.exp (Real.pi * |s.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
        have hexp : Real.exp (-Real.pi * |s.im| / 2) * Real.exp (Real.pi * |s.im| / 2) = 1 := by
          rw [← Real.exp_add, show -Real.pi * |s.im| / 2 + Real.pi * |s.im| / 2 = 0 by ring,
            Real.exp_zero]
        calc 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-Real.pi * |s.im| / 2)) *
              Real.exp (Real.pi * |s.im| / 2)
            = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
                (Real.exp (-Real.pi * |s.im| / 2) * Real.exp (Real.pi * |s.im| / 2)) := by ring
          _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by rw [hexp, mul_one]

/-- Reflected GRH bound on $\mathrm{Re}(s) = \frac{1}{4} + \delta$ ($0 < \delta < \frac{1}{4}$):
$\|L(\frac{1}{4} + \delta + it, \chi)\| \le C \cdot (q (|t| + 8))^{1/4 - \delta + \varepsilon}$. -/
theorem exists_norm_LFunction_quarter_add_le_of_grh (hGRH : GeneralizedRiemannHypothesis)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖χ.LFunction (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (q : ℝ) ^ (1 / 4 - δ + ε) * (|t| + 8) ^ (1 / 4 - δ + ε) := by
  classical
  obtain ⟨A_cl, hAcl, hcl⟩ := DirichletCharacter.exists_norm_LFunction_changeLevel_le_rpow
    (by linarith : (0 : ℝ) < 1 / 4 + δ) (half_pos hε)
  obtain ⟨C_L, hCL, hL_bd⟩ := exists_norm_LFunction_le_of_grh hGRH
    (by linarith : 0 < 1 / 4 - δ) (by linarith) (half_pos hε)
  obtain ⟨C_even, hCeven, hfe_even⟩ := RiemannZeta.exists_norm_chi_factor_le (B := 1) (by norm_num)
  obtain ⟨C_odd, hCodd, hfe_odd⟩ := norm_odd_chi_factor_le_on_unit (B := 1) (by norm_num)
  set C_arch : ℝ := max C_even C_odd
  have hCarch : 0 < C_arch := lt_max_of_lt_left hCeven
  let K_z : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hKz_cont : ContinuousOn (fun t : ℝ ↦
      ‖riemannZeta (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) K_z := by
    have hcont : Continuous fun u : ℝ ↦
        riemannZeta (((1 / 4 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hne1 : ((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, one_re] at this
        linarith
      exact ContinuousAt.comp (g := riemannZeta)
        (f := fun u : ℝ ↦ (((1 / 4 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I))
        (differentiableAt_riemannZeta hne1).continuousAt
        (by fun_prop : Continuous fun u : ℝ ↦
          (((1 / 4 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)).continuousAt
    exact hcont.norm.continuousOn
  obtain ⟨C_z0, hCz0⟩ := isCompact_Icc.bddAbove_image hKz_cont
  set C_cpt_z : ℝ := max 1 C_z0
  have hCcpt_ge : 1 ≤ C_cpt_z := le_max_left _ _
  have hCcpt_z : ∀ y ∈ (fun t : ℝ ↦
      ‖riemannZeta (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) '' K_z, y ≤ C_cpt_z :=
    fun y hy ↦ (hCz0 hy).trans (le_max_right _ _)
  set C_tot : ℝ := A_cl * max C_cpt_z (C_arch * C_L)
  refine ⟨C_tot, mul_pos hAcl (lt_of_lt_of_le zero_lt_one (le_max_of_le_left hCcpt_ge)),
    fun {q} _ χ t ↦ ?_⟩
  set s : ℂ := ((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set w : ℂ := 1 - s
  have hw_re : w.re = 3 / 4 - δ := by simp [w, s]; ring
  have hw_lo : 1 / 2 + (1 / 4 - δ) ≤ w.re := by linarith
  have hw_hi : w.re ≤ 1 := by linarith
  have hw_im : |w.im| = |t| := by simp [w, s]
  have hs_re : 1 / 4 + δ ≤ s.re := by simp [s]
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hq0_pos : (0 : ℝ) < χ.conductor := Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
  have hq0_le_q : (χ.conductor : ℝ) ≤ q :=
    Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
  have ht8 : (1 : ℝ) ≤ |t| + 8 := by linarith [abs_nonneg t]
  have h1t_le : 1 + |t| ≤ |t| + 8 := by linarith
  have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne_one : w ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hchange := (hcl χ.conductor q χ.primitiveCharacter χ.conductor_dvd_level s hs_re
    (Or.inr fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith)).1
  rw [χ.changeLevel_primitiveCharacter] at hchange
  have hprim_bound : ‖χ.primitiveCharacter.LFunction s‖ ≤
      max C_cpt_z (C_arch * C_L) * (q : ℝ) ^ (1 / 4 - δ + ε / 2) *
        (|t| + 8) ^ (1 / 4 - δ + ε / 2) := by
    by_cases hχ1 : χ.primitiveCharacter = 1
    · have hq0_eq : χ.conductor = 1 := by
        rw [← (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive,
          DirichletCharacter.eq_one_iff_conductor_eq_one.mp hχ1]
      have hL_eq : χ.primitiveCharacter.LFunction s = riemannZeta s := by
        have : ∀ (m : ℕ) [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
            ψ.LFunction s = riemannZeta s := fun m _ hm ψ ↦ by
          subst hm; exact congrFun (DirichletCharacter.LFunction_modOne_eq (χ := ψ)) s
        exact this χ.conductor hq0_eq χ.primitiveCharacter
      rw [hL_eq]
      by_cases ht1 : |t| ≤ 1
      · have hz_bd : ‖riemannZeta s‖ ≤ C_cpt_z :=
          hCcpt_z _ (Set.mem_image_of_mem _ (abs_le.mp ht1))
        have hq_fac : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 - δ + ε / 2) := Real.one_le_rpow hq1 (by linarith)
        have ht_fac : (1 : ℝ) ≤ (|t| + 8) ^ (1 / 4 - δ + ε / 2) :=
          Real.one_le_rpow ht8 (by linarith)
        calc ‖riemannZeta s‖ ≤ C_cpt_z := hz_bd
          _ ≤ max C_cpt_z (C_arch * C_L) := le_max_left _ _
          _ ≤ max C_cpt_z (C_arch * C_L) *
                ((q : ℝ) ^ (1 / 4 - δ + ε / 2) * (|t| + 8) ^ (1 / 4 - δ + ε / 2)) :=
              le_mul_of_one_le_right (le_trans (by linarith) (le_max_of_le_left hCcpt_ge))
                (one_le_mul_of_one_le_of_one_le hq_fac ht_fac)
          _ = max C_cpt_z (C_arch * C_L) * (q : ℝ) ^ (1 / 4 - δ + ε / 2) *
                (|t| + 8) ^ (1 / 4 - δ + ε / 2) := by ring
      · push Not at ht1
        have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
        rw [show 1 - w = s by simp [w]] at hfe
        have hfe_fac : ‖2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
            Complex.cos (Real.pi * w / 2)‖ ≤ C_arch * (|t| + 8) ^ (1 / 4 - δ) :=
          (hfe_even w (by linarith) hw_hi).trans <|
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans <| by
              rw [hw_im, hw_re, show 3 / 4 - δ - 1 / 2 = 1 / 4 - δ by ring]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) h1t_le (by linarith)) hCarch.le
        have hw_norm1 : 1 / 2 ≤ ‖w - 1‖ := by
          have : ‖w - 1‖ = ‖-s‖ := by congr 1; simp [w]
          rw [this, norm_neg]; linarith [show |t| ≤ ‖s‖ by simpa [s] using Complex.abs_im_le_norm s]
        have hLw_bd : ‖riemannZeta w‖ ≤ C_L * (1 : ℝ) ^ (ε / 2) * (|w.im| + 8) ^ (ε / 2) := by
          rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
          simpa only [Nat.cast_one] using
            hL_bd (1 : DirichletCharacter ℂ 1) w hw_lo (by linarith) (Or.inr hw_norm1)
        have hq_fac : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 - δ + ε / 2) := Real.one_le_rpow hq1 (by linarith)
        have hpow_t : (|t| + 8) ^ (1 / 4 - δ) * (|t| + 8) ^ (ε / 2) =
            (|t| + 8) ^ (1 / 4 - δ + ε / 2) := (Real.rpow_add (by positivity) _ _).symm
        rw [hfe, norm_mul]; rw [hw_im] at hLw_bd
        calc ‖2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
              Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖
            ≤ (C_arch * (|t| + 8) ^ (1 / 4 - δ)) *
                (C_L * (1 : ℝ) ^ (ε / 2) * (|t| + 8) ^ (ε / 2)) :=
              mul_le_mul hfe_fac hLw_bd (norm_nonneg _) (by positivity)
          _ = (C_arch * C_L) * ((|t| + 8) ^ (1 / 4 - δ) * (|t| + 8) ^ (ε / 2)) := by
              rw [Real.one_rpow, mul_one]; ring
          _ = (C_arch * C_L) * (|t| + 8) ^ (1 / 4 - δ + ε / 2) := by rw [hpow_t]
          _ ≤ max C_cpt_z (C_arch * C_L) * (|t| + 8) ^ (1 / 4 - δ + ε / 2) := by
              gcongr; exact le_max_right _ _
          _ ≤ max C_cpt_z (C_arch * C_L) * (q : ℝ) ^ (1 / 4 - δ + ε / 2) *
                (|t| + 8) ^ (1 / 4 - δ + ε / 2) := by
              rw [mul_assoc _ ((q : ℝ) ^ _)]
              exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hq_fac)
                (by positivity)
    · have hw_pos : 0 < w.re := by linarith
      have hL_inv_bd : ‖χ.primitiveCharacter⁻¹.LFunction w‖ ≤
          C_L * (χ.conductor : ℝ) ^ (ε / 2) * (|t| + 8) ^ (ε / 2) := by
        simpa [hw_im] using hL_bd χ.primitiveCharacter⁻¹ w hw_lo (by linarith)
          (Or.inl (inv_ne_one.mpr hχ1))
      have hroot : ‖χ.primitiveCharacter.rootNumber‖ = 1 :=
        DirichletCharacter.norm_rootNumber χ.primitiveCharacter_isPrimitive
      have hqpow : ‖(χ.conductor : ℂ) ^ (w - 1 / 2)‖ = (χ.conductor : ℝ) ^ (1 / 4 - δ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0_pos, sub_re,
          hw_re, show ((1 / 2 : ℂ)).re = 1 / 2 by simp, show 3 / 4 - δ - 1 / 2 = 1 / 4 - δ by ring]
      have harch : ‖if χ.primitiveCharacter.Even then
            Complex.Gammaℂ w * Complex.cos (Real.pi * w / 2)
          else Complex.Gammaℂ w * Complex.sin (Real.pi * w / 2)‖ ≤
          C_arch * (|t| + 8) ^ (1 / 4 - δ) := by
        split_ifs with he
        · have hfe : ‖2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
              Complex.cos (Real.pi * w / 2)‖ ≤ C_arch * (1 + |w.im|) ^ (w.re - 1 / 2) :=
            (hfe_even w (by linarith) hw_hi).trans
              (mul_le_mul_of_nonneg_right (le_max_left C_even C_odd) (by positivity))
          rw [Complex.Gammaℂ_def]
          calc ‖2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (Real.pi * w / 2)‖
              ≤ C_arch * (1 + |w.im|) ^ (w.re - 1 / 2) := hfe
            _ ≤ C_arch * (|t| + 8) ^ (1 / 4 - δ) := by
                rw [hw_im, hw_re, show 3 / 4 - δ - 1 / 2 = 1 / 4 - δ by ring]; gcongr
        · have hfe : ‖Complex.Gammaℂ w * Complex.sin (Real.pi * w / 2)‖ ≤
              C_arch * (1 + |w.im|) ^ (w.re - 1 / 2) :=
            (hfe_odd w (by linarith) hw_hi).trans
              (mul_le_mul_of_nonneg_right (le_max_right C_even C_odd) (by positivity))
          calc ‖Complex.Gammaℂ w * Complex.sin (Real.pi * w / 2)‖
              ≤ C_arch * (1 + |w.im|) ^ (w.re - 1 / 2) := hfe
            _ ≤ C_arch * (|t| + 8) ^ (1 / 4 - δ) := by
                rw [hw_im, hw_re, show 3 / 4 - δ - 1 / 2 = 1 / 4 - δ by ring]; gcongr
      have hfe_eq : χ.primitiveCharacter.LFunction s =
          χ.primitiveCharacter.rootNumber * (χ.conductor : ℂ) ^ (w - 1 / 2) *
            (if χ.primitiveCharacter.Even then
              Complex.Gammaℂ w * Complex.cos (Real.pi * w / 2)
            else Complex.Gammaℂ w * Complex.sin (Real.pi * w / 2)) *
            χ.primitiveCharacter⁻¹.LFunction w := by
        rw [show s = 1 - w by simp [w]]
        rcases χ.primitiveCharacter.even_or_odd with he | ho
        · rw [ite_eq_left he, DirichletCharacter.LFunction_one_sub_eq_of_even
            χ.primitiveCharacter_isPrimitive hχ1 he hw_pos]
          ring
        · rw [ite_eq_right ho.not_even, DirichletCharacter.LFunction_one_sub_eq_of_odd
            χ.primitiveCharacter_isPrimitive hχ1 ho hw_pos]
          ring
      rw [hfe_eq, norm_mul, norm_mul, norm_mul, hroot, one_mul, hqpow]
      have hq_exp : (χ.conductor : ℝ) ^ (1 / 4 - δ) * (χ.conductor : ℝ) ^ (ε / 2) =
          (χ.conductor : ℝ) ^ (1 / 4 - δ + ε / 2) := (Real.rpow_add hq0_pos _ _).symm
      have ht_exp : (|t| + 8) ^ (1 / 4 - δ) * (|t| + 8) ^ (ε / 2) =
          (|t| + 8) ^ (1 / 4 - δ + ε / 2) := (Real.rpow_add (by positivity) _ _).symm
      have hq_le : (χ.conductor : ℝ) ^ (1 / 4 - δ + ε / 2) ≤ (q : ℝ) ^ (1 / 4 - δ + ε / 2) :=
        Real.rpow_le_rpow hq0_pos.le hq0_le_q (by linarith)
      calc (χ.conductor : ℝ) ^ (1 / 4 - δ) * _ * ‖χ.primitiveCharacter⁻¹.LFunction w‖
          ≤ (χ.conductor : ℝ) ^ (1 / 4 - δ) * (C_arch * (|t| + 8) ^ (1 / 4 - δ)) *
              (C_L * (χ.conductor : ℝ) ^ (ε / 2) * (|t| + 8) ^ (ε / 2)) := by gcongr
        _ = (C_arch * C_L) *
              ((χ.conductor : ℝ) ^ (1 / 4 - δ) * (χ.conductor : ℝ) ^ (ε / 2)) *
              ((|t| + 8) ^ (1 / 4 - δ) * (|t| + 8) ^ (ε / 2)) := by ring
        _ = (C_arch * C_L) * (χ.conductor : ℝ) ^ (1 / 4 - δ + ε / 2) *
              (|t| + 8) ^ (1 / 4 - δ + ε / 2) := by rw [hq_exp, ht_exp]
        _ ≤ max C_cpt_z (C_arch * C_L) * (q : ℝ) ^ (1 / 4 - δ + ε / 2) *
              (|t| + 8) ^ (1 / 4 - δ + ε / 2) := by gcongr; exact le_max_right _ _
  have hq_split : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (1 / 4 - δ + ε / 2) =
      (q : ℝ) ^ (1 / 4 - δ + ε) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q))]; ring_nf
  have ht_le : (|t| + 8) ^ (1 / 4 - δ + ε / 2) ≤ (|t| + 8) ^ (1 / 4 - δ + ε) :=
    Real.rpow_le_rpow_of_exponent_le ht8 (by linarith)
  calc ‖χ.LFunction s‖
      ≤ A_cl * (q : ℝ) ^ (ε / 2) * ‖χ.primitiveCharacter.LFunction s‖ := hchange
    _ ≤ A_cl * (q : ℝ) ^ (ε / 2) * (max C_cpt_z (C_arch * C_L) *
          (q : ℝ) ^ (1 / 4 - δ + ε / 2) * (|t| + 8) ^ (1 / 4 - δ + ε / 2)) := by gcongr
    _ ≤ A_cl * (q : ℝ) ^ (ε / 2) * (max C_cpt_z (C_arch * C_L) *
          (q : ℝ) ^ (1 / 4 - δ + ε / 2) * (|t| + 8) ^ (1 / 4 - δ + ε)) := by gcongr
    _ = C_tot * ((q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (1 / 4 - δ + ε / 2)) *
          (|t| + 8) ^ (1 / 4 - δ + ε) := by dsimp [C_tot]; ring
    _ = C_tot * (q : ℝ) ^ (1 / 4 - δ + ε) * (|t| + 8) ^ (1 / 4 - δ + ε) := by rw [hq_split]

/-- GRH reciprocal bound on the vertical line $\mathrm{Re}(2s) = \frac{1}{2} + 2\delta$
($0 < \delta < \frac{1}{4}$): `‖(χ ^ 2).LFunction (2 * (1/4 + δ + it))‖⁻¹ ≤ C * (q(|t|+8))^ε`
for ALL `t : ℝ`, including `t = 0` because `1/2 + 2δ < 1`. -/
theorem exists_inv_norm_LFunction_two_mul_quarter_add_le_of_grh
    (hGRH : GeneralizedRiemannHypothesis) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖(χ ^ 2).LFunction (2 * (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖⁻¹ ≤
        C * (q : ℝ) ^ ε * (|t| + 8) ^ ε := by
  obtain ⟨C_L, hCL, hinv⟩ := exists_inv_norm_LFunction_le_of_grh hGRH
    (by linarith : 0 < 2 * δ) (by linarith) hε
  let K_i : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hKi_cont : ContinuousOn (fun t : ℝ ↦
      ‖riemannZeta (2 * (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖⁻¹) K_i := by
    have hcont : Continuous fun u : ℝ ↦
        ‖riemannZeta (2 * (((1 / 4 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖⁻¹ := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hne1 : 2 * (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hne0 : riemannZeta (2 * (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 :=
        riemannZeta_ne_zero_of_half_lt_re hGRH.riemannHypothesis (by simp; linarith) hne1
      have hc : ContinuousAt (fun u : ℝ ↦
          riemannZeta (2 * (((1 / 4 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I))) t :=
        ContinuousAt.comp (g := riemannZeta)
          (f := fun u : ℝ ↦ 2 * (((1 / 4 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I))
          (differentiableAt_riemannZeta hne1).continuousAt
          (by fun_prop : Continuous fun u : ℝ ↦
            2 * (((1 / 4 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)).continuousAt
      exact hc.norm.inv₀ (norm_ne_zero_iff.mpr hne0)
    exact hcont.continuousOn
  obtain ⟨C_i0, hCi0⟩ := isCompact_Icc.bddAbove_image hKi_cont
  set C_cpt_i : ℝ := max 1 C_i0
  have hCcpt_i : ∀ y ∈ (fun t : ℝ ↦
      ‖riemannZeta (2 * (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖⁻¹) '' K_i,
      y ≤ C_cpt_i := fun y hy ↦ (hCi0 hy).trans (le_max_right _ _)
  obtain ⟨A_cl, hAcl, hcl⟩ := DirichletCharacter.exists_norm_LFunction_changeLevel_le_rpow
    (by linarith : (0 : ℝ) < 1 / 2 + 2 * δ) (half_pos hε)
  set C_cpt_adj : ℝ := A_cl * C_cpt_i
  refine ⟨max C_cpt_adj (C_L * 2 ^ ε), by positivity, fun {q} _ χ t ↦ ?_⟩
  set w : ℂ := 2 * (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hw_re : 1 / 2 + 2 * δ ≤ w.re := by simp [w]; linarith
  have hw_hi : w.re ≤ 2 := by simp [w]; linarith
  have hw_im : |w.im| + 8 ≤ 2 * (|t| + 8) := by
    simp only [w, mul_add, add_im, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
      re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    rw [abs_mul, abs_of_pos two_pos]
    linarith [abs_nonneg t]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have ht8 : (1 : ℝ) ≤ |t| + 8 := by linarith [abs_nonneg t]
  by_cases hsmall : χ ^ 2 = 1 ∧ |t| ≤ 1
  · have hinv_z : ‖riemannZeta w‖⁻¹ ≤ C_cpt_i :=
      hCcpt_i _ (Set.mem_image_of_mem _ (abs_le.mp hsmall.2))
    have : NeZero (χ ^ 2).conductor := ⟨(χ ^ 2).conductor_ne_zero⟩
    have hq0_eq : (χ ^ 2).conductor = 1 :=
      DirichletCharacter.eq_one_iff_conductor_eq_one.mp hsmall.1
    have hL_eq : (χ ^ 2).primitiveCharacter.LFunction w = riemannZeta w := by
      have : ∀ (m : ℕ) [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
          ψ.LFunction w = riemannZeta w := fun m _ hm ψ ↦ by
        subst hm; exact congrFun (DirichletCharacter.LFunction_modOne_eq (χ := ψ)) w
      exact this (χ ^ 2).conductor hq0_eq (χ ^ 2).primitiveCharacter
    have hne1 : w ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this; linarith
    have hch := (hcl (χ ^ 2).conductor q (χ ^ 2).primitiveCharacter
      (χ ^ 2).conductor_dvd_level w hw_re (Or.inr hne1)).2
    rw [(χ ^ 2).changeLevel_primitiveCharacter, hL_eq] at hch
    have hL_ne : (χ ^ 2).LFunction w ≠ 0 :=
      hGRH.LFunction_ne_zero_of_half_lt_re (χ ^ 2) (by linarith) hne1
    have hz_ne : riemannZeta w ≠ 0 :=
      riemannZeta_ne_zero_of_half_lt_re hGRH.riemannHypothesis (by linarith) hne1
    have hinv_ch : ‖(χ ^ 2).LFunction w‖⁻¹ ≤ A_cl * (q : ℝ) ^ (ε / 2) * ‖riemannZeta w‖⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hL_ne)]
      calc 1 = ‖riemannZeta w‖ * ‖riemannZeta w‖⁻¹ :=
            (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz_ne)).symm
        _ ≤ (A_cl * (q : ℝ) ^ (ε / 2) * ‖(χ ^ 2).LFunction w‖) * ‖riemannZeta w‖⁻¹ := by gcongr
        _ = A_cl * (q : ℝ) ^ (ε / 2) * ‖riemannZeta w‖⁻¹ * ‖(χ ^ 2).LFunction w‖ := by ring
    have hq_le : (q : ℝ) ^ (ε / 2) ≤ (q : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have ht_fac : (1 : ℝ) ≤ (|t| + 8) ^ ε := Real.one_le_rpow ht8 hε.le
    calc ‖(χ ^ 2).LFunction w‖⁻¹
        ≤ A_cl * (q : ℝ) ^ (ε / 2) * ‖riemannZeta w‖⁻¹ := hinv_ch
      _ ≤ A_cl * (q : ℝ) ^ ε * C_cpt_i := by gcongr
      _ = C_cpt_adj * (q : ℝ) ^ ε := by dsimp [C_cpt_adj]; ring
      _ ≤ max C_cpt_adj (C_L * 2 ^ ε) * (q : ℝ) ^ ε * (|t| + 8) ^ ε := by
          rw [mul_assoc (max _ _)]
          refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
          exact le_mul_of_one_le_right (by positivity) ht_fac
  · push Not at hsmall
    have hnot : χ ^ 2 ≠ 1 ∨ 1 / 2 ≤ ‖w - 1‖ := by
      by_cases hχ2 : χ ^ 2 = 1
      · right
        have ht1 : 1 < |t| := hsmall hχ2
        have him : |w.im| = 2 * |t| := by
          simp only [w, mul_add, add_im, mul_im, ofReal_re, ofReal_im, Complex.I_re,
            Complex.I_im, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero, zero_add, mul_one]
          rw [abs_mul, abs_of_pos two_pos]
        have h1 : |w.im| ≤ ‖w - 1‖ := by simpa using Complex.abs_im_le_norm (w - 1)
        linarith
      · exact Or.inl hχ2
    have hbd := hinv (χ ^ 2) w hw_re hw_hi hnot
    have him_pow : (|w.im| + 8) ^ ε ≤ 2 ^ ε * (|t| + 8) ^ ε :=
      calc (|w.im| + 8) ^ ε ≤ (2 * (|t| + 8)) ^ ε :=
            Real.rpow_le_rpow (by positivity) hw_im hε.le
        _ = 2 ^ ε * (|t| + 8) ^ ε := Real.mul_rpow (by positivity) (by positivity)
    calc ‖(χ ^ 2).LFunction w‖⁻¹
        ≤ C_L * (q : ℝ) ^ ε * (|w.im| + 8) ^ ε := hbd
      _ ≤ C_L * (q : ℝ) ^ ε * (2 ^ ε * (|t| + 8) ^ ε) := by gcongr
      _ = (C_L * 2 ^ ε) * (q : ℝ) ^ ε * (|t| + 8) ^ ε := by ring
      _ ≤ max C_cpt_adj (C_L * 2 ^ ε) * (q : ℝ) ^ ε * (|t| + 8) ^ ε := by
          gcongr; exact le_max_right _ _

end GRHLindelof

/-! ### Part 2: Cahen–Mellin contour representation and shifted integral for
`majorArcDiscrepancy` -/

section CahenMellinShift

open scoped ArithmeticFunction.Moebius

/-- Summability of the squarefree-twisted Dirichlet $L$-series on $\mathrm{Re}(s) > 1$. -/
theorem lSeriesSummable_moebius_sq_mul_dirichlet {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (μ n : ℂ) ^ 2 * χ n) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  rw [norm_mul, norm_pow]
  have hmu : ‖(μ n : ℂ)‖ ≤ 1 := by
    simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hmu2 : ‖(μ n : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (μ n : ℂ)]
  exact (mul_le_mul hmu2 (χ.norm_le_one n) (norm_nonneg _) zero_le_one).trans (by norm_num)

private lemma lSeriesSummable_sq_ind_mul_dirichlet {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ if IsSquare n then χ n else 0) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
  split_ifs
  · exact χ.norm_le_one n
  · simp

private lemma moebius_sq_mul_dirichlet_convolution {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    LSeries.convolution (fun m ↦ (μ m : ℂ) ^ 2 * χ m)
        (fun d ↦ if IsSquare d then χ d else 0) n =
      if n = 0 then 0 else χ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.convolution_def, ite_eq_right hn]
  have hdiv : ∀ d ∈ n.divisorsAntidiagonal,
      ((μ d.1 : ℂ) ^ 2 * χ d.1) * (if IsSquare d.2 then χ d.2 else 0) =
        ((μ d.1 : ℂ) ^ 2 * (if IsSquare d.2 then (1 : ℂ) else 0)) * χ n := fun d hd ↦ by
    have hmul : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
    rw [← hmul, Nat.cast_mul, map_mul]
    split_ifs <;> ring
  dsimp only
  rw [Finset.sum_congr rfl hdiv, ← Finset.sum_mul]
  have hid : ∑ d ∈ n.divisorsAntidiagonal,
      (μ d.1 : ℂ) ^ 2 * (if IsSquare d.2 then (1 : ℂ) else 0) = 1 := by
    have h := congrArg (fun g : ArithmeticFunction ℤ ↦ (g n : ℂ))
      ArithmeticFunction.sqfree_mul_isSquareInd
    change (((ArithmeticFunction.sqfree * ArithmeticFunction.isSquareInd :
        ArithmeticFunction ℤ) n : ℂ)) = ((ArithmeticFunction.zeta n : ℤ) : ℂ) at h
    rw [ArithmeticFunction.zeta_apply, ite_eq_right hn, Nat.cast_one, Int.cast_one] at h
    rw [ArithmeticFunction.mul_apply] at h
    push_cast at h
    convert h using 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hd2_ne : d.2 ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hn)
    have hsq1 : ((ArithmeticFunction.sqfree d.1 : ℤ) : ℂ) = (μ d.1 : ℂ) ^ 2 := by
      have h1 := congrArg (Int.cast (R := ℂ)) (ArithmeticFunction.moebius_sq (n := d.1))
      push_cast at h1
      rw [h1, ArithmeticFunction.sqfree_apply]
      by_cases hsf : Squarefree d.1 <;> simp [hsf]
    have hsq2 : ((ArithmeticFunction.isSquareInd d.2 : ℤ) : ℂ) =
        if IsSquare d.2 then (1 : ℂ) else 0 := by
      rw [ArithmeticFunction.isSquareInd_apply]
      simp only [hd2_ne, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp
    exact congrArg₂ (· * ·) hsq1.symm hsq2.symm
  rw [hid, one_mul]

private lemma lSeries_sq_ind_mul_dirichlet_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if IsSquare n then χ n else 0) s = (χ ^ 2).LFunction (2 * s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  rw [(χ ^ 2).LFunction_eq_LSeries hs2]
  have hsum_sq : LSeriesSummable (fun m : ℕ ↦ (χ ^ 2 : DirichletCharacter ℂ q) m) (2 * s) :=
    (χ ^ 2).LSeriesSummable_of_one_lt_re hs2
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := fun a b h ↦ by nlinarith
  have hhas : HasSum (_root_.LSeries.term (fun n ↦ if IsSquare n then χ n else 0) s ∘
      fun m : ℕ ↦ m ^ 2) (LSeries (fun m : ℕ ↦ (χ ^ 2 : DirichletCharacter ℂ q) m) (2 * s)) := by
    refine hsum_sq.LSeriesHasSum.congr_fun fun m ↦ ?_
    simp only [Function.comp_apply]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    rw [_root_.LSeries.term_of_ne_zero (pow_ne_zero 2 hm0), _root_.LSeries.term_of_ne_zero hm0,
      ite_eq_left ⟨m, by ring⟩]
    have hpow : (((m ^ 2 : ℕ) : ℂ) ^ s) = (m : ℂ) ^ (2 * s) := by
      rw [show (m ^ 2 : ℕ) = m * m by ring, Nat.cast_mul,
        ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg m),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hm0)),
        two_mul]
    rw [hpow]
    congr 1
    rw [show (m ^ 2 : ℕ) = m * m by ring, Nat.cast_mul, map_mul]
    simp [pow_two]
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ m ^ 2) →
      _root_.LSeries.term (fun n ↦ if IsSquare n then χ n else 0) s n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [_root_.LSeries.term_of_ne_zero hn0, ite_eq_right (fun ⟨k, hk⟩ ↦ hn ⟨k, by linarith⟩),
      zero_div]
  exact ((hinj.hasSum_iff hsupp).mp hhas).tsum_eq

/-- **Dirichlet L-function identity for $\sum \mu(n)^2 \chi(n) n^{-s}$** (`\mathrm{Re}(s) > 1`):
$L(\mu^2 \chi, s) = L(s, \chi) / L(2s, \chi^2)$. -/
theorem lSeries_moebius_sq_mul_dirichlet_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (μ n : ℂ) ^ 2 * χ n) s =
      χ.LFunction s / (χ ^ 2).LFunction (2 * s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hne : (χ ^ 2).LFunction (2 * s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2)
      (Or.inr (fun h ↦ by simp [h] at hs2)) hs2.le
  rw [eq_div_iff hne, ← lSeries_sq_ind_mul_dirichlet_eq χ hs,
    ← LSeries_convolution' (lSeriesSummable_moebius_sq_mul_dirichlet χ hs)
      (lSeriesSummable_sq_ind_mul_dirichlet χ hs),
    LSeries_congr (fun {n} _ ↦ moebius_sq_mul_dirichlet_convolution χ n)]
  have hL : LSeries (fun n ↦ if n = 0 then 0 else χ n) s = LSeries (fun n ↦ χ n) s :=
    LSeries_congr (s := s) fun {n} hn ↦ ite_eq_right hn
  rw [hL, χ.LFunction_eq_LSeries hs]

private lemma dirichlet_eulerFactor_three_div_two (q : ℕ) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-1 : ℂ))) /
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ))) =
      ((∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) := by
  have hfac : ∀ p ∈ q.primeFactors,
      (1 - (p : ℂ) ^ (-1 : ℂ)) / (1 - (p : ℂ) ^ (-2 : ℂ)) =
        (((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < p).ne'
    have hpc : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < p + 1).ne'
    have hp_m1 : (p : ℂ) ^ (-1 : ℂ) = (p : ℂ)⁻¹ := Complex.cpow_neg_one (p : ℂ)
    have hp_m2 : (p : ℂ) ^ (-2 : ℂ) = ((p : ℂ) ^ 2)⁻¹ := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    have hden : (p : ℂ) ^ 2 - 1 ≠ 0 := by
      have : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      exact_mod_cast this
    rw [hp_m1, hp_m2]
    push_cast
    rw [show (1 : ℂ) - ((p : ℂ) ^ 2)⁻¹ = ((p : ℂ) ^ 2 - 1) / (p : ℂ) ^ 2 by field_simp [hp0],
      show (1 : ℂ) - (p : ℂ)⁻¹ = ((p : ℂ) - 1) / (p : ℂ) by field_simp [hp0]]
    field_simp [hp0, hpc, hden]
    ring
  rw [← Finset.prod_div_distrib, Finset.prod_congr rfl hfac]
  push_cast; rfl

/-- Simple-pole residue at $s = 1$ of the principal-character Cahen–Mellin integrand
$z_0^s \Gamma(s) L(s, 1_q) / L(2s, 1_q)$ for any nonzero $z_0 \in \mathbb{C}$. -/
theorem residue_abel_integrand_at_one {q d : ℕ} [NeZero q]
    (hdq : d ∣ q) {z₀ : ℂ} (hz₀_ne : z₀ ≠ 0)
    (ψ : DirichletCharacter ℂ d) (hψ : ψ = 1) :
    TauCeti.Contour.residue (fun s ↦
        z₀ ^ s * Complex.Gamma s *
          ((DirichletCharacter.changeLevel hdq ψ).LFunction s /
            ((DirichletCharacter.changeLevel hdq ψ) ^ 2).LFunction (2 * s))) 1 =
      z₀ * (6 / (Real.pi : ℂ) ^ 2) *
        ((∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℝ) : ℂ) := by
  subst hψ
  have hL_eq : ∀ s : ℂ, s ≠ 1 →
      (DirichletCharacter.changeLevel hdq (1 : DirichletCharacter ℂ d)).LFunction s /
        ((DirichletCharacter.changeLevel hdq (1 : DirichletCharacter ℂ d)) ^ 2).LFunction (2 * s) =
      riemannZeta s * ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) /
        (DirichletCharacter.LFunctionTrivChar q (2 * s))) := fun s hs ↦ by
    rw [DirichletCharacter.changeLevel_one, one_pow]
    change (DirichletCharacter.LFunctionTrivChar q s) /
        (DirichletCharacter.LFunctionTrivChar q (2 * s)) = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs]
    ring
  have h_pow_an : AnalyticAt ℂ (fun s : ℂ ↦ z₀ ^ s) 1 :=
    Differentiable.analyticAt (fun s ↦
      Differentiable.const_cpow differentiable_id (Or.inl hz₀_ne) s) 1
  have h_gam_an : AnalyticAt ℂ Complex.Gamma 1 :=
    DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
      (fun z hz ↦ (Complex.differentiableAt_Gamma z fun m h ↦ by
        have hre := congrArg Complex.re h
        simp only [neg_re, natCast_re] at hre
        linarith [show (0 : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt)
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  have h_zeta_an : AnalyticAt ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) 1 :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt 1
  have h_eul_an : AnalyticAt ℂ (fun s : ℂ ↦ ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) 1 := by
    classical
    have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, 0 < p) →
        AnalyticAt ℂ (fun s : ℂ ↦ ∏ p ∈ S, (1 - (p : ℂ) ^ (-s))) 1 := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | insert p S hpS ih =>
        have hp_ne : ((p : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S)).ne'
        have hfac : AnalyticAt ℂ (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) 1 :=
          Differentiable.analyticAt (fun s ↦ (differentiable_const 1).sub
            (Differentiable.const_cpow (differentiable_id.neg) (Or.inl hp_ne)) s) 1
        have hmul_an : AnalyticAt ℂ (fun s : ℂ ↦
            (1 - (p : ℂ) ^ (-s)) * ∏ r ∈ S, (1 - (r : ℂ) ^ (-s))) 1 :=
          hfac.mul (ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
        simpa [Finset.prod_insert hpS] using hmul_an
    exact hprod q.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have h_den_an : AnalyticAt ℂ (fun s : ℂ ↦ DirichletCharacter.LFunctionTrivChar q (2 * s)) 1 := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | 1 / 2 < z.re}) (fun z hz ↦ ?_)
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num))
    have hne : 2 * z ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [show 1 / 2 < z.re from hz]
    exact ((DirichletCharacter.differentiableAt_LFunction 1 (2 * z) (.inl hne)).comp z
      (differentiableAt_const 2 |>.mul differentiableAt_id)).differentiableWithinAt
  have h_den_ne : DirichletCharacter.LFunctionTrivChar q (2 * (1 : ℂ)) ≠ 0 := by
    change DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) (2 * (1 : ℂ)) ≠ 0
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1
      (Or.inr (fun h ↦ by
        have hre := congrArg Complex.re h; norm_num at hre)) (by simp)
  have h_full_an : AnalyticAt ℂ (fun s : ℂ ↦ z₀ ^ s * Complex.Gamma s *
      DirichletCharacter.LFunctionTrivChar₁ 1 s *
      ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) /
        DirichletCharacter.LFunctionTrivChar q (2 * s))) 1 :=
    ((h_pow_an.mul h_gam_an).mul h_zeta_an).mul (h_eul_an.div h_den_an h_den_ne)
  have hreg_eq : (fun s : ℂ ↦ z₀ ^ s * Complex.Gamma s *
        ((DirichletCharacter.changeLevel hdq (1 : DirichletCharacter ℂ d)).LFunction s /
          ((DirichletCharacter.changeLevel hdq (1 : DirichletCharacter ℂ d)) ^ 2).LFunction
            (2 * s))) =ᶠ[𝓝[≠] 1]
      fun s : ℂ ↦ (s - 1) ^ (-1 : ℤ) •
        (z₀ ^ s * Complex.Gamma s * DirichletCharacter.LFunctionTrivChar₁ 1 s *
          ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) /
            DirichletCharacter.LFunctionTrivChar q (2 * s))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := hs
    rw [hL_eq s hs1]
    have htriv : DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [htriv, smul_eq_mul, zpow_neg_one]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub]
  have hres := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (by norm_num : (-1 : ℤ) ≤ -1)
    h_full_an hreg_eq
  simp only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    iteratedDeriv_zero] at hres
  rw [hres]
  have hL2 : DirichletCharacter.LFunctionTrivChar q (2 * (1 : ℂ)) =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ))) * riemannZeta 2 := by
    rw [mul_one, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) (by norm_num)]
  have htriv1 : DirichletCharacter.LFunctionTrivChar₁ 1 1 = 1 := by
    simp [DirichletCharacter.LFunctionTrivChar₁]
  rw [Complex.cpow_one, Complex.Gamma_one, mul_one, htriv1, mul_one, hL2, riemannZeta_two]
  have h1p_rat : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-1 : ℂ))) /
      ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6)) =
      (6 / (Real.pi : ℂ) ^ 2) *
        ((∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℝ) : ℂ) := by
    rw [div_mul_eq_div_div, dirichlet_eulerFactor_three_div_two]
    have hpi : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
  calc z₀ * ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-1 : ℂ))) /
        ((∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-2 : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6)))
      = z₀ * ((6 / (Real.pi : ℂ) ^ 2) *
          ((∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℝ) : ℂ)) := by rw [h1p_rat]
    _ = z₀ * (6 / (Real.pi : ℂ) ^ 2) *
          ((∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℝ) : ℂ) := by ring

/-- Exact Farey-center divisor identity for `bpMultG`:
$\sum_{g \mid q} \frac{\mu(g)^2}{g} \frac{\mu(q/g)}{\varphi(q/g)}
\prod_{p \mid q} \frac{p}{p + 1} = G(q)$. -/
theorem sum_divisors_moebius_sq_mul_moebius_div_totient_mul_prod_primeFactors (q : ℕ) [NeZero q] :
    ∑ g ∈ q.divisors, ((μ g : ℝ) ^ 2 / (g : ℝ)) *
        ((μ (q / g) : ℝ) / ((q / g).totient : ℝ)) *
        (∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) + 1)) = bpMultG q := by
  rw [← Finset.sum_mul]
  let f : ArithmeticFunction ℝ := ⟨fun g ↦ (μ g : ℝ) ^ 2 / (g : ℝ), by simp⟩
  let h : ArithmeticFunction ℝ := ⟨fun d ↦ (μ d : ℝ) / (d.totient : ℝ), by simp⟩
  have hf_mul : f.IsMultiplicative := (ArithmeticFunction.IsMultiplicative.iff_ne_zero).mpr
    ⟨by simp [f], fun {m n} _ _ hcop ↦ by
      change (μ (m * n) : ℝ) ^ 2 / ((m * n : ℕ) : ℝ) =
        ((μ m : ℝ) ^ 2 / (m : ℝ)) * ((μ n : ℝ) ^ 2 / (n : ℝ))
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      push_cast; ring⟩
  have hh_mul : h.IsMultiplicative := (ArithmeticFunction.IsMultiplicative.iff_ne_zero).mpr
    ⟨by simp [h], fun {m n} _ _ hcop ↦ by
      change (μ (m * n) : ℝ) / ((m * n).totient : ℝ) =
        ((μ m : ℝ) / (m.totient : ℝ)) * ((μ n : ℝ) / (n.totient : ℝ))
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        Nat.totient_mul hcop]
      push_cast; ring⟩
  have hconv_mul : (f * h).IsMultiplicative := hf_mul.mul hh_mul
  let E : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1), rfl⟩
  have hE_mul : E.IsMultiplicative := (ArithmeticFunction.IsMultiplicative.iff_ne_zero).mpr
    ⟨by simp [E], fun {m n} hm hn hcop ↦ by
      change (if m * n = 0 then 0 else ∏ p ∈ (m * n).primeFactors, (p : ℝ) / ((p : ℝ) + 1)) =
        (if m = 0 then 0 else ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) + 1)) *
          (if n = 0 then 0 else ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1))
      simp only [mul_ne_zero hm hn, Nat.Coprime.primeFactors_mul hcop,
        Finset.prod_union hcop.disjoint_primeFactors, ↓reduceIte, hm, hn]⟩
  let G : ArithmeticFunction ℝ := ⟨bpMultG, bpMultG_zero⟩
  have hG_mul : G.IsMultiplicative := (ArithmeticFunction.IsMultiplicative.iff_ne_zero).mpr
    ⟨bpMultG_one, fun {m n} _ _ hcop ↦ bpMultG_mul_of_coprime hcop⟩
  let L : ArithmeticFunction ℝ := ⟨fun n ↦ (f * h) n * E n, by simp⟩
  have hL_mul : L.IsMultiplicative := (ArithmeticFunction.IsMultiplicative.iff_ne_zero).mpr
    ⟨by
      change (f * h) 1 * E 1 = 1
      rw [hconv_mul.map_one, hE_mul.map_one, one_mul],
    fun {m n} _ _ hcop ↦ by
      change (f * h) (m * n) * E (m * n) = ((f * h) m * E m) * ((f * h) n * E n)
      rw [hconv_mul.map_mul_of_coprime hcop, hE_mul.map_mul_of_coprime hcop]; ring⟩
  have hL_eq : L q = G q := by
    refine congrArg (fun u : ArithmeticFunction ℝ ↦ u q)
      ((ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers L hL_mul
        G hG_mul).mpr fun p k hp ↦ ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
    have hp_sub : (1 : ℝ) - (p : ℝ) ^ 2 ≠ 0 := by nlinarith
    have hp_m1 : (p : ℝ) - 1 ≠ 0 := by linarith
    rcases eq_or_ne k 0 with rfl | hk0
    · change L 1 = G 1
      rw [hL_mul.map_one, hG_mul.map_one]
    have hE_pk : E (p ^ k) = (p : ℝ) / ((p : ℝ) + 1) := by
      simp [E, hk0, hp.ne_zero, Nat.primeFactors_prime_pow hk0 hp]
    have hfh_pk : (f * h) (p ^ k) =
        ∑ i ∈ Finset.range (k + 1), f (p ^ i) * h (p ^ (k - i)) := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y ↦ f x * h y),
        Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.pow_div hi_le hp.pos]
    change (f * h) (p ^ k) * E (p ^ k) = bpMultG (p ^ k)
    rw [hE_pk, hfh_pk, bpMultG_prime_pow hp, ite_eq_right hk0]
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · rw [ite_eq_left (by omega : 1 ≤ 2), Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, pow_one, Nat.sub_zero, tsub_self, f, h, ArithmeticFunction.coe_mk,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        Nat.totient_one, Nat.totient_prime hp, Int.cast_one, Int.cast_neg, one_pow,
        Nat.cast_one, div_one, one_mul, mul_one]
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hp.pos
      rw [hp_cast]
      field_simp [hp_pos.ne', hp1_pos.ne', hp_m1, hp_sub]
      ring
    · rw [ite_eq_left (by omega : 2 ≤ 2), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      have hnsq : ¬ Squarefree (p ^ 2) := fun hs ↦
        hp.ne_one (Nat.isUnit_iff.mp (hs p (by rw [sq])))
      simp only [f, h, ArithmeticFunction.coe_mk, pow_zero, pow_one,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq,
        Int.cast_zero, Int.cast_one, Int.cast_neg,
        zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, zero_mul, add_zero, zero_add,
        show 2 - 1 = 1 by rfl, pow_one, Nat.totient_prime hp]
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hp.pos
      rw [hp_cast]
      field_simp [hp_pos.ne', hp1_pos.ne', hp_m1, hp_sub]
      ring
    · rw [ite_eq_right (by omega : ¬ k ≤ 2)]
      have hsum0 : ∑ i ∈ Finset.range (k + 1), f (p ^ i) * h (p ^ (k - i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hi2 : 2 ≤ i
        · have hnsq : ¬ Squarefree (p ^ i) := fun hs ↦ by
            have hd : p * p ∣ p ^ i := by rw [← sq]; exact Nat.pow_dvd_pow p hi2
            exact hp.ne_one (Nat.isUnit_iff.mp (hs p hd))
          simp [f, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        · have hki2 : 2 ≤ k - i := by omega
          have hnsq : ¬ Squarefree (p ^ (k - i)) := fun hs ↦ by
            have hd : p * p ∣ p ^ (k - i) := by rw [← sq]; exact Nat.pow_dvd_pow p hki2
            exact hp.ne_one (Nat.isUnit_iff.mp (hs p hd))
          simp [h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      rw [hsum0, zero_mul]
  have hL_eq' : (∑ x ∈ q.divisorsAntidiagonal, f x.1 * h x.2) * E q = bpMultG q := by
    simpa [L, G, ArithmeticFunction.mul_apply] using hL_eq
  rw [Nat.sum_divisorsAntidiagonal (fun g d ↦ f g * h d)] at hL_eq'
  simpa [E, NeZero.ne q, f, h] using hL_eq'

end CahenMellinShift

end Papers.arxiv_2609_03961
