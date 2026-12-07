module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DoetschTransfer
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2604_27951.OriginAsymptotics
public import Papers.arxiv_2604_27951.TailAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure

/-!
# Spatial Tail Asymptotics of Stationary Lateral Densities (Theorem 4.4)

This module completes Section 4.2 of Jules Flin, *Stationary Distribution of
Brownian Motion in the Half-Plane with Two-sided Reflections* (`arXiv:2604.27951v2`), proving
spatial exponential-polynomial tail asymptotics of both lateral stationary densities $\pi_+(u)$ as
$u \to +\infty$ and $\pi_-(u)$ as $u \to -\infty$ across all three phase-transition regimes via
`LaplaceTransform.doetsch_laplace_singularity_transfer_real` (Doetsch, 1974, Theorem 37.1) and
horizontal coordinate reflection $(u, v) \mapsto (-u, v)$.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Sectorial Algebraic Decay of the Complex Meromorphic Continuation -/

section SectorialDecay

private lemma norm_cpow_ofReal_ne_zero {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    ‖z ^ ((r : ℝ) : ℂ)‖ = ‖z‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma norm_complex_sqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have h : Complex.sqrt z = z ^ (((1 / 2 : ℝ) : ℂ)) := by
      rw [Complex.sqrt]; congr 1; norm_num
    rw [h, norm_cpow_ofReal_ne_zero hz, Real.sqrt_eq_rpow]

private lemma complex_sqrt_ofReal {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.ofReal_re, Complex.ofReal_im]
  simp [add_self_div_two]

private lemma lateralLaplace_large_norm_bounds {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    ∃ C_lat : ℝ, 0 ≤ C_lat ∧
      (∀ x : ℂ, x.re ≤ 0 → 2 ≤ ‖x‖ →
        ‖lateralLaplacePos πPos x‖ ≤ C_lat * ‖x‖ ^ (vwAlpha rPos rNeg - 1)) ∧
      (∀ x : ℂ, 0 < x.re → 2 ≤ ‖x‖ →
        ‖lateralLaplaceNeg πNeg x‖ ≤ C_lat * ‖x‖ ^ (vwAlpha rPos rNeg - 1)) := by
  obtain ⟨c, ⟨_, hpos_off, hneg_off⟩, _⟩ :=
    explicit_laplace_off_imag hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨c', ⟨_, hpos_im, _⟩, _⟩ :=
    explicit_laplace_on_imag hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨M, _, hF_bounds⟩ := canonicalBvpSolution_bounds hrec
  set α : ℝ := vwAlpha rPos rNeg
  have h1mα : 0 < 1 - α := sub_pos.mpr hrec.vwAlpha_mem_Ioo.2
  have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((1 - α : ℝ) : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 - α : ℝ) : ℂ) =
      ((2 * Real.pi * (1 - α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set K : ℝ := max ‖c‖ ‖c'‖
  have hK_nn : 0 ≤ K := le_trans (norm_nonneg c) (le_max_left _ _)
  set C_lat : ℝ := K * 2 ^ (1 - α) * Real.exp M
  refine ⟨C_lat, by positivity, fun x hx_re hx_norm ↦ ?_, fun x hx_re hx_norm ↦ ?_⟩
  · have hx_pos : 0 < ‖x‖ := by linarith
    rcases hx_re.lt_or_eq with hlt | heq0
    · rw [hpos_off x hlt]
      set w : ℂ := -Complex.I * (x - 1)
      have hw_norm : ‖w‖ = ‖x - 1‖ := by simp [w]
      have hw_low : (1 / 2 : ℝ) * ‖x‖ ≤ ‖w‖ := by
        rw [hw_norm]
        have htri := norm_sub_norm_le x 1
        rw [norm_one] at htri; linarith
      have hw_pos : 0 < ‖w‖ := by linarith
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
      have hpow_le : ‖(w ^ ((1 - α : ℝ) : ℂ))⁻¹‖ ≤ 2 ^ (1 - α) * ‖x‖ ^ (α - 1) := by
        rw [norm_inv, norm_cpow_ofReal_ne_zero hw_ne, ← Real.rpow_neg hw_pos.le]
        have h1 : ((1 / 2 : ℝ) * ‖x‖) ^ (-(1 - α)) ≤ 2 ^ (1 - α) * ‖x‖ ^ (α - 1) := by
          rw [Real.mul_rpow (by norm_num) hx_pos.le,
            show ((1 / 2 : ℝ) ^ (-(1 - α))) = 2 ^ (1 - α) by
              rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg],
            show -(1 - α) = α - 1 by ring]
        refine le_trans ?_ h1
        rw [Real.rpow_neg hw_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hw_low h1mα.le)
      have hzim : (-Complex.I * x).im ≠ 0 := by simp [hlt.ne]
      have hFb := (hF_bounds (-Complex.I * x) hzim).2
      have hcK : ‖c‖ ≤ K := le_max_left _ _
      rw [norm_mul, norm_mul]
      calc ‖c‖ * ‖((-Complex.I * (x - 1)) ^ ((1 - α : ℝ) : ℂ))⁻¹‖ *
            ‖canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * x)‖
        _ ≤ K * (2 ^ (1 - α) * ‖x‖ ^ (α - 1)) * Real.exp M := by
            refine mul_le_mul (mul_le_mul hcK hpow_le (by positivity) hK_nn)
              hFb (norm_nonneg _) (by positivity)
        _ = C_lat * ‖x‖ ^ (α - 1) := by dsimp [C_lat]; ring
    · set t : ℝ := x.im
      have hx_eq : x = Complex.I * (t : ℂ) := by apply Complex.ext <;> simp [t, heq0]
      have ht_norm : |t| = ‖x‖ := by rw [hx_eq]; simp
      conv_lhs => rw [hx_eq, hpos_im t]
      have hFpos : Complex.exp ((1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t) *
          Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
            cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
              (logGTildeLimit rPos rNeg) t) =
          canonicalBvpSolutionPos rPos rNeg mu1 mu2 t := by
        rw [canonicalBvpSolutionPos_def, canonicalLogCauchyPos_def, Complex.exp_add]
      rw [mul_assoc (c' * _), hFpos, norm_mul, norm_mul, norm_inv]
      have hw_ge : ‖x‖ ≤ ‖(t : ℂ) + Complex.I‖ := by
        calc ‖x‖ = |t| := ht_norm.symm
          _ = |((t : ℂ) + Complex.I).re| := by simp
          _ ≤ ‖(t : ℂ) + Complex.I‖ := Complex.abs_re_le_norm _
      have hw_pos : 0 < ‖(t : ℂ) + Complex.I‖ := lt_of_lt_of_le hx_pos hw_ge
      have hw_ne : (t : ℂ) + Complex.I ≠ 0 := norm_pos_iff.mp hw_pos
      have hpow_le : (‖(t : ℂ) + Complex.I‖ ^ (1 - α))⁻¹ ≤ 2 ^ (1 - α) * ‖x‖ ^ (α - 1) := by
        have h1 : (‖(t : ℂ) + Complex.I‖ ^ (1 - α))⁻¹ ≤ (‖x‖ ^ (1 - α))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_le_rpow hx_pos.le hw_ge h1mα.le)
        rw [← Real.rpow_neg hx_pos.le, show -(1 - α) = α - 1 by ring] at h1
        have h2 : (1 : ℝ) ≤ 2 ^ (1 - α) := Real.one_le_rpow (by norm_num) h1mα.le
        calc (‖(t : ℂ) + Complex.I‖ ^ (1 - α))⁻¹
          _ ≤ 1 * ‖x‖ ^ (α - 1) := by simpa using h1
          _ ≤ 2 ^ (1 - α) * ‖x‖ ^ (α - 1) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
      have hFb : ‖canonicalBvpSolutionPos rPos rNeg mu1 mu2 t‖ ≤ Real.exp M := by
        have htend := (tendsto_canonicalBvpSolution_above hrec t).norm
        let step : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
        have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ inv_pos.mpr (by positivity)
        let zn : ℕ → ℂ := fun n ↦ (t : ℂ) + Complex.I * (step n : ℂ)
        have hzn : Tendsto zn atTop (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zn ?_
            (Eventually.of_forall fun n ↦ by
              change 0 < (zn n).im; dsimp [zn]; simp [hstep_pos n])
          have hstep : Tendsto (fun n : ℕ ↦ (step n : ℂ)) atTop (𝓝 0) :=
            (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa [zn] using tendsto_const_nhds.add (tendsto_const_nhds.mul hstep)
        exact le_of_tendsto (htend.comp hzn) (Eventually.of_forall fun n ↦
          (hF_bounds (zn n) (by dsimp [zn]; simp [(hstep_pos n).ne'])).2)
      rw [norm_cpow_ofReal_ne_zero hw_ne]
      have hc'K : ‖c'‖ ≤ K := le_max_right _ _
      calc ‖c'‖ * (‖(t : ℂ) + Complex.I‖ ^ (1 - α))⁻¹ *
            ‖canonicalBvpSolutionPos rPos rNeg mu1 mu2 t‖
        _ ≤ K * (2 ^ (1 - α) * ‖x‖ ^ (α - 1)) * Real.exp M := by
            refine mul_le_mul (mul_le_mul hc'K hpow_le (by positivity) hK_nn)
              hFb (norm_nonneg _) (by positivity)
        _ = C_lat * ‖x‖ ^ (α - 1) := by dsimp [C_lat]; ring
  · have hx_pos : 0 < ‖x‖ := by linarith
    rw [hneg_off x hx_re]
    set w : ℂ := -Complex.I * (x + 1)
    have hw_norm : ‖w‖ = ‖x + 1‖ := by simp [w]
    have hw_low : (1 / 2 : ℝ) * ‖x‖ ≤ ‖w‖ := by
      rw [hw_norm]
      have htri := norm_sub_norm_le x (-1 : ℂ)
      simp only [sub_neg_eq_add, norm_neg, norm_one] at htri; linarith
    have hw_pos : 0 < ‖w‖ := by linarith
    have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hpow_le : ‖(Complex.exp (2 * Real.pi * Complex.I * ((1 - α : ℝ) : ℂ)) *
          w ^ ((1 - α : ℝ) : ℂ))⁻¹‖ ≤ 2 ^ (1 - α) * ‖x‖ ^ (α - 1) := by
      rw [norm_inv, norm_mul, hexp_norm, one_mul, norm_cpow_ofReal_ne_zero hw_ne,
        ← Real.rpow_neg hw_pos.le]
      have h1 : ((1 / 2 : ℝ) * ‖x‖) ^ (-(1 - α)) ≤ 2 ^ (1 - α) * ‖x‖ ^ (α - 1) := by
        rw [Real.mul_rpow (by norm_num) hx_pos.le,
          show ((1 / 2 : ℝ) ^ (-(1 - α))) = 2 ^ (1 - α) by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg],
          show -(1 - α) = α - 1 by ring]
      refine le_trans ?_ h1
      rw [Real.rpow_neg hw_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hw_low h1mα.le)
    have hzim : (-Complex.I * x).im ≠ 0 := by simp [hx_re.ne']
    have hFb := (hF_bounds (-Complex.I * x) hzim).2
    have hcK : ‖c‖ ≤ K := le_max_left _ _
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖(Complex.exp (2 * Real.pi * Complex.I * ((1 - α : ℝ) : ℂ)) *
            (-Complex.I * (x + 1)) ^ ((1 - α : ℝ) : ℂ))⁻¹‖ *
          ‖canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * x)‖
      _ ≤ K * (2 ^ (1 - α) * ‖x‖ ^ (α - 1)) * Real.exp M := by
          refine mul_le_mul (mul_le_mul hcK hpow_le (by positivity) hK_nn)
            hFb (norm_nonneg _) (by positivity)
      _ = C_lat * ‖x‖ ^ (α - 1) := by dsimp [C_lat]; ring

/-- Uniform boundedness of the continuation ratio $-k_-(x, Y^-(x))/k_+(x, Y^-(x))$ for large
$|x|$. -/
private lemma continuationRatio_large_norm_bound {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    ∃ R_rat B : ℝ, 2 ≤ R_rat ∧ 0 ≤ B ∧
      ∀ x : ℂ, R_rat ≤ ‖x‖ →
        ‖-(boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) /
          boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x))‖ ≤ B := by
  set p := continuationPolePos rPos mu1 mu2
  have hp_pos : 0 < p := (branchPoint_and_pole_ordering hrec).2.2.2.1
  set R_rat : ℝ := max 2 (2 * p + 2 * |mu1| + 2 * |mu2|)
  have hR2 : 2 ≤ R_rat := le_max_left _ _
  set B : ℝ := 2 * (|rNeg| + |mu2| + 2) * (|rPos| + |mu2| + 2) / (1 + rPos ^ 2)
  refine ⟨R_rat, B, hR2, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_two (hR2.trans hx)
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hx_ge : 2 * p + 2 * |mu1| + 2 * |mu2| ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hxp_low : (1 / 2 : ℝ) * ‖x‖ ≤ ‖x - (p : ℂ)‖ := by
    have htri := norm_sub_norm_le x (p : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hp_pos.le] at htri
    have hp_le : p ≤ (1 / 2 : ℝ) * ‖x‖ := by linarith [abs_nonneg mu1, abs_nonneg mu2]
    linarith
  have hxp_pos : 0 < ‖x - (p : ℂ)‖ := lt_of_lt_of_le (by positivity) hxp_low
  have hxp_ne : x - (p : ℂ) ≠ 0 := norm_pos_iff.mp hxp_pos
  have hconj := complex_denom_conjugate_identity rPos mu1 mu2 x
  set conjFactor : ℂ :=
    (rPos : ℂ) * x - (mu2 : ℂ) + Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2)
  have hrhs_ne : ((1 + rPos ^ 2 : ℝ) : ℂ) * x * (x - (p : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hx_ne) hxp_ne
  have hden_ne : boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hconj; exact hrhs_ne hconj.symm
  have hconj_ne : conjFactor ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hconj; exact hrhs_ne hconj.symm
  have hquot_eq : boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) /
      boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x) =
      (boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) * conjFactor) /
        (((1 + rPos ^ 2 : ℝ) : ℂ) * x * (x - (p : ℂ))) := by
    rw [← hconj, mul_div_mul_right _ _ hconj_ne]
  have hsqrt_le : ‖Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2)‖ ≤ 2 * ‖x‖ := by
    rw [norm_complex_sqrt]
    have hΔ_le : ‖(mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2‖ ≤ 4 * ‖x‖ ^ 2 := by
      have h1 := norm_sub_le ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x) (x ^ 2)
      have h2 := norm_sub_le ((mu2 : ℂ) ^ 2) (2 * (mu1 : ℂ) * x)
      simp only [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs] at h1 h2
      have hmu2_le : |mu2| ≤ ‖x‖ := by linarith [abs_nonneg mu1, abs_nonneg mu2]
      have hmu1_le : 2 * |mu1| ≤ ‖x‖ := by linarith [abs_nonneg mu1, abs_nonneg mu2]
      nlinarith [abs_nonneg mu2]
    calc Real.sqrt ‖(mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2‖
      _ ≤ Real.sqrt ((2 * ‖x‖) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * ‖x‖ := Real.sqrt_sq (by positivity)
  have hnum1 : ‖boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x)‖ ≤
      (|rNeg| + |mu2| + 2) * ‖x‖ := by
    rw [boundaryPolyNeg_def, kernelRootNeg_def,
      show (rNeg : ℂ) * x + (-(mu2 : ℂ) -
        Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2)) =
        (rNeg : ℂ) * x - (mu2 : ℂ) -
          Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2) by ring]
    have h1 := norm_sub_le ((rNeg : ℂ) * x - (mu2 : ℂ))
      (Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2))
    have h2 := norm_sub_le ((rNeg : ℂ) * x) (mu2 : ℂ)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    have hx1 : 1 ≤ ‖x‖ := by linarith
    nlinarith [abs_nonneg mu2]
  have hnum2 : ‖conjFactor‖ ≤ (|rPos| + |mu2| + 2) * ‖x‖ := by
    dsimp [conjFactor]
    have h1 := norm_add_le ((rPos : ℂ) * x - (mu2 : ℂ))
      (Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2))
    have h2 := norm_sub_le ((rPos : ℂ) * x) (mu2 : ℂ)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    have hx1 : 1 ≤ ‖x‖ := by linarith
    nlinarith [abs_nonneg mu2]
  have hden_low : ((1 + rPos ^ 2) / 2) * ‖x‖ ^ 2 ≤
      ‖((1 + rPos ^ 2 : ℝ) : ℂ) * x * (x - (p : ℂ))‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ((1 + rPos ^ 2) / 2) * ‖x‖ ^ 2
      _ = (1 + rPos ^ 2) * ‖x‖ * ((1 / 2 : ℝ) * ‖x‖) := by ring
      _ ≤ (1 + rPos ^ 2) * ‖x‖ * ‖x - (p : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hxp_low (by positivity)
  rw [norm_neg, hquot_eq, norm_div, norm_mul]
  calc ‖boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x)‖ * ‖conjFactor‖ /
        ‖((1 + rPos ^ 2 : ℝ) : ℂ) * x * (x - (p : ℂ))‖
    _ ≤ ((|rNeg| + |mu2| + 2) * ‖x‖ * ((|rPos| + |mu2| + 2) * ‖x‖)) /
          (((1 + rPos ^ 2) / 2) * ‖x‖ ^ 2) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity))
          (by positivity) hden_low
    _ = B := by
        dsimp [B]
        have h1 : 1 + rPos ^ 2 ≠ 0 := by positivity
        field_simp [hx_pos.ne', h1]

/-- Sectorial algebraic decay of $s \mapsto \Phi_+^{\mathrm{cont}}(-s)$ on any obtuse sector around
$-\gamma$: $|F(s)| \le M |s + \gamma|^{\alpha - 1}$ for $|s + \gamma| \ge R$, with
$\delta = 1 - \alpha \in (0, 1)$. -/
theorem complexMeromorphicContinuationPos_sectorial_decay {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg)
    (ψ : ℝ) :
    let γ := tailDecayRatePos rPos mu1 mu2
    let F : ℂ → ℂ := fun s ↦ complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg (-s)
    ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ LaplaceTransform.obtuseSector (-γ) ψ,
        R ≤ ‖s - ((-γ : ℝ) : ℂ)‖ → ‖F s‖ ≤ M * ‖s - ((-γ : ℝ) : ℂ)‖ ^ (-δ) := by
  intro γ F
  obtain ⟨hγ_pos, _⟩ := tailDecayRatePos_pos_and_le_branchPoint hrec
  obtain ⟨C_lat, hC_nn, hlat_pos, hlat_neg⟩ :=
    lateralLaplace_large_norm_bounds hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨R_rat, B, hR_rat2, hB_nn, hrat_bd⟩ := continuationRatio_large_norm_bound hrec
  set δ : ℝ := 1 - vwAlpha rPos rNeg
  have hδ_pos : 0 < δ := sub_pos.mpr hrec.vwAlpha_mem_Ioo.2
  set R : ℝ := 2 * (R_rat + γ)
  have hR_pos : 0 < R := by positivity
  set M : ℝ := max 1 B * C_lat * 2 ^ δ
  refine ⟨R, hR_pos, M, by positivity, δ, hδ_pos, fun s _ hsR ↦ ?_⟩
  set w : ℂ := s - ((-γ : ℝ) : ℂ)
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR_pos hsR
  have hx_low : (1 / 2 : ℝ) * ‖w‖ ≤ ‖-s‖ := by
    have heq : -s = -w + (γ : ℂ) := by dsimp [w]; push_cast; ring
    rw [heq]
    have htri := norm_sub_norm_le (-w) (-(γ : ℂ))
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_real] at htri
    rw [Real.norm_of_nonneg hγ_pos.le] at htri
    have hγ_le : γ ≤ (1 / 2 : ℝ) * ‖w‖ := by
      have : 2 * γ ≤ R := by dsimp [R]; linarith
      linarith
    linarith
  have hx_ge_rat : R_rat ≤ ‖-s‖ := by linarith
  have hx_pos : 0 < ‖-s‖ := by linarith
  have hpow_le : ‖-s‖ ^ (vwAlpha rPos rNeg - 1) ≤ 2 ^ δ * ‖w‖ ^ (-δ) := by
    have hexp : vwAlpha rPos rNeg - 1 = -δ := by dsimp [δ]; ring
    rw [hexp, Real.rpow_neg hx_pos.le, Real.rpow_neg hw_pos.le]
    have h1 : (‖-s‖ ^ δ)⁻¹ ≤ (((1 / 2 : ℝ) * ‖w‖) ^ δ)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hx_low hδ_pos.le)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hw_pos.le, mul_inv,
      one_div, Real.inv_rpow zero_le_two, inv_inv]
  by_cases hre : (-s).re ≤ 0
  · dsimp only [F]
    rw [complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ hre]
    calc ‖lateralLaplacePos πPos (-s)‖
      _ ≤ C_lat * ‖-s‖ ^ (vwAlpha rPos rNeg - 1) := hlat_pos (-s) hre (hR_rat2.trans hx_ge_rat)
      _ ≤ 1 * C_lat * (2 ^ δ * ‖w‖ ^ (-δ)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow_le hC_nn
      _ ≤ max 1 B * C_lat * (2 ^ δ * ‖w‖ ^ (-δ)) := by
          gcongr; exact le_max_left 1 B
      _ = M * ‖w‖ ^ (-δ) := by dsimp [M]; ring
  · have hre_pos : 0 < (-s).re := not_le.mp hre
    dsimp only [F]
    rw [complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hre_pos, norm_mul]
    calc ‖-(boundaryPolyNeg rNeg (-s) (kernelRootNeg mu1 mu2 (-s)) /
            boundaryPolyPos rPos (-s) (kernelRootNeg mu1 mu2 (-s)))‖ *
          ‖lateralLaplaceNeg πNeg (-s)‖
      _ ≤ B * (C_lat * ‖-s‖ ^ (vwAlpha rPos rNeg - 1)) :=
          mul_le_mul (hrat_bd (-s) hx_ge_rat) (hlat_neg (-s) hre_pos (hR_rat2.trans hx_ge_rat))
            (norm_nonneg _) hB_nn
      _ ≤ max 1 B * C_lat * (2 ^ δ * ‖w‖ ^ (-δ)) := by
          have hB : B ≤ max 1 B := le_max_right 1 B
          calc B * (C_lat * ‖-s‖ ^ (vwAlpha rPos rNeg - 1))
            _ = (B * C_lat) * ‖-s‖ ^ (vwAlpha rPos rNeg - 1) := by ring
            _ ≤ (max 1 B * C_lat) * (2 ^ δ * ‖w‖ ^ (-δ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hB hC_nn) hpow_le
                  (Real.rpow_nonneg hx_pos.le _) (by positivity)
            _ = max 1 B * C_lat * (2 ^ δ * ‖w‖ ^ (-δ)) := by ring
      _ = M * ‖w‖ ^ (-δ) := by dsimp [M]; ring

end SectorialDecay

/-! ### 2. Complex Sectorial Singular Expansions on `obtuseSector (-γ) (3 * π / 4)` -/

section SectorialSingularLimits

private lemma complex_discriminant_factor {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) (x : ℂ) :
    (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2 =
      ((discriminantBranchPointPos mu1 mu2 : ℂ) - x) *
        (x + (discriminantBranchPointNeg mu1 mu2 : ℂ)) := by
  obtain ⟨hdisc, _, _, _, _, _, _, _, _, _⟩ := branchPoint_and_pole_ordering hrec
  have h0 := hdisc 0
  have h1 := hdisc 1
  set xPos := discriminantBranchPointPos mu1 mu2
  set xNeg := discriminantBranchPointNeg mu1 mu2
  have hprod : mu2 ^ 2 = xPos * xNeg := by linarith
  have hlin : -2 * mu1 = xPos - xNeg := by linarith
  have hc1 : (mu2 : ℂ) ^ 2 = (xPos : ℂ) * (xNeg : ℂ) := by exact_mod_cast hprod
  have hc2 : -2 * (mu1 : ℂ) = (xPos : ℂ) - (xNeg : ℂ) := by exact_mod_cast hlin
  calc (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2
    _ = (mu2 : ℂ) ^ 2 + (-2 * (mu1 : ℂ)) * x - x ^ 2 := by ring
    _ = (xPos : ℂ) * (xNeg : ℂ) + ((xPos : ℂ) - (xNeg : ℂ)) * x - x ^ 2 := by rw [hc1, hc2]
    _ = ((xPos : ℂ) - x) * (x + (xNeg : ℂ)) := by ring

private lemma complex_sqrt_discriminant_eventually {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    let xPos := discriminantBranchPointPos mu1 mu2
    let xNeg := discriminantBranchPointNeg mu1 mu2
    ∀ᶠ s : ℂ in 𝓝[LaplaceTransform.obtuseSector (-xPos) (3 * Real.pi / 4)] ((-xPos : ℝ) : ℂ),
      0 < (-s).re ∧
      ((xPos : ℂ) - (-s)) ≠ 0 ∧
      Complex.sqrt ((xPos : ℂ) - (-s)) ≠ 0 ∧
      Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2) =
        Complex.sqrt ((xPos : ℂ) - (-s)) * Complex.sqrt ((-s) + (xNeg : ℂ)) := by
  intro xPos xNeg
  obtain ⟨_, hxPos_pos, hxNeg_pos, _, _, _, _, _, _, _⟩ := branchPoint_and_pole_ordering hrec
  change 0 < xPos at hxPos_pos
  change 0 < xNeg at hxNeg_pos
  have hsum_pos : 0 < xPos + xNeg := add_pos hxPos_pos hxNeg_pos
  have hsum_slit : (((xPos + xNeg : ℝ) : ℂ)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hsum_pos]))
  have hsum_arg0 : (((xPos + xNeg : ℝ) : ℂ)).arg = 0 :=
    Complex.arg_ofReal_of_nonneg hsum_pos.le
  have hcont_w2 : Continuous (fun s : ℂ ↦ (-s) + (xNeg : ℂ)) :=
    continuous_neg.add continuous_const
  have hw2_at : (-((-xPos : ℝ) : ℂ)) + (xNeg : ℂ) = ((xPos + xNeg : ℝ) : ℂ) := by push_cast; ring
  have harg_cont : ContinuousAt (fun s : ℂ ↦ ((-s) + (xNeg : ℂ)).arg) ((-xPos : ℝ) : ℂ) :=
    (Complex.continuousAt_arg (hw2_at ▸ hsum_slit)).comp hcont_w2.continuousAt
  have harg_lt : ∀ᶠ s : ℂ in 𝓝 ((-xPos : ℝ) : ℂ),
      |((-s) + (xNeg : ℂ)).arg| < Real.pi / 4 := by
    have h0 : |(((-((-xPos : ℝ) : ℂ)) + (xNeg : ℂ))).arg| < Real.pi / 4 := by
      rw [hw2_at, hsum_arg0, abs_zero]; positivity
    exact (continuous_abs.continuousAt.comp harg_cont).preimage_mem_nhds (Iio_mem_nhds h0)
  have hw2_ne : ∀ᶠ s : ℂ in 𝓝 ((-xPos : ℝ) : ℂ), (-s) + (xNeg : ℂ) ≠ 0 :=
    hcont_w2.continuousAt.eventually_ne (by rw [hw2_at]; exact_mod_cast hsum_pos.ne')
  have hre_pos : ∀ᶠ s : ℂ in 𝓝 ((-xPos : ℝ) : ℂ), 0 < (-s).re := by
    have hc : Continuous (fun s : ℂ ↦ (-s).re) := Complex.continuous_re.comp continuous_neg
    exact hc.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simp [Complex.ofReal_neg, hxPos_pos]))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds harg_lt,
    nhdsWithin_le_nhds hw2_ne, nhdsWithin_le_nhds hre_pos] with
    s ⟨hs_ne, hs_arg⟩ hw2_arg hw2_ne_s hs_re
  have hw1_eq : (xPos : ℂ) - (-s) = s - ((-xPos : ℝ) : ℂ) := by push_cast; ring
  have hw1_ne : (xPos : ℂ) - (-s) ≠ 0 := by rw [hw1_eq]; exact sub_ne_zero.mpr hs_ne
  have hsqrt_w1_ne : Complex.sqrt ((xPos : ℂ) - (-s)) ≠ 0 := by
    rw [Complex.sqrt]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hw1_ne)
  refine ⟨hs_re, hw1_ne, hsqrt_w1_ne, ?_⟩
  rw [complex_discriminant_factor hrec (-s)]
  set w₁ : ℂ := (xPos : ℂ) - (-s)
  set w₂ : ℂ := (-s) + (xNeg : ℂ)
  have hw1_arg : |w₁.arg| < 3 * Real.pi / 4 := by rwa [hw1_eq]
  have hsum_gt : -Real.pi < w₁.arg + w₂.arg := by
    linarith [(abs_lt.mp hw1_arg).1, (abs_lt.mp hw2_arg).1]
  have hsum_le : w₁.arg + w₂.arg ≤ Real.pi := by
    linarith [(abs_lt.mp hw1_arg).2, (abs_lt.mp hw2_arg).2]
  have hlog := Complex.log_mul hw1_ne hw2_ne_s ⟨hsum_gt, hsum_le⟩
  rw [Complex.sqrt, Complex.sqrt, Complex.sqrt,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hw1_ne hw2_ne_s),
    Complex.cpow_def_of_ne_zero hw1_ne, Complex.cpow_def_of_ne_zero hw2_ne_s,
    hlog, add_mul, Complex.exp_add]

/-- Complex sectorial singular expansions of $s \mapsto \Phi_+^{\mathrm{cont}}(-s)$ on
`obtuseSector (-γ) (3 * π / 4)` across all three regimes. -/
theorem complexMeromorphicContinuationPos_sectorial_singular {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    let F : ℂ → ℂ := fun s ↦ complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg (-s)
    let xPos := discriminantBranchPointPos mu1 mu2
    let p := continuationPolePos rPos mu1 mu2
    (rPos < critReflPos mu1 mu2 →
      ∃ C_sub c₀ : ℝ, 0 < C_sub ∧
        C_sub = (rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) *
          (lateralLaplaceNeg πNeg (xPos : ℂ)).re / (rPos * xPos - mu2) ^ 2 ∧
        Tendsto (fun s : ℂ ↦
          (s - ((-xPos : ℝ) : ℂ)) ^ (((-1 / 2 : ℝ) : ℂ)) * (F s - (c₀ : ℂ)))
          (𝓝[LaplaceTransform.obtuseSector (-xPos) (3 * Real.pi / 4)] ((-xPos : ℝ) : ℂ))
          (𝓝 ((-C_sub : ℝ) : ℂ))) ∧
    (rPos = critReflPos mu1 mu2 →
      ∃ C_crit : ℝ, 0 < C_crit ∧
        C_crit = (rNeg - rPos) * xPos * (lateralLaplaceNeg πNeg (xPos : ℂ)).re /
          Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) ∧
        Tendsto (fun s : ℂ ↦
          (s - ((-xPos : ℝ) : ℂ)) ^ (((1 / 2 : ℝ) : ℂ)) * (F s - (0 : ℂ)))
          (𝓝[LaplaceTransform.obtuseSector (-xPos) (3 * Real.pi / 4)] ((-xPos : ℝ) : ℂ))
          (𝓝 (C_crit : ℂ))) ∧
    (critReflPos mu1 mu2 < rPos →
      ∃ C_sup : ℝ, 0 < C_sup ∧
        C_sup = 2 * (rNeg - rPos) * (rPos * p - mu2) *
          (lateralLaplaceNeg πNeg (p : ℂ)).re / (1 + rPos ^ 2) ∧
        Tendsto (fun s : ℂ ↦
          (s - ((-p : ℝ) : ℂ)) ^ (((1 : ℝ) : ℂ)) * (F s - (0 : ℂ)))
          (𝓝[LaplaceTransform.obtuseSector (-p) (3 * Real.pi / 4)] ((-p : ℝ) : ℂ))
          (𝓝 (C_sup : ℂ))) := by
  intro F xPos p
  obtain ⟨hdisc, hxPos_pos, hxNeg_pos, hp_pos, _, _, hp_le_xPos, hp_eq_iff, hdenom_xPos,
    hdenom_p⟩ := branchPoint_and_pole_ordering hrec
  change 0 < xPos at hxPos_pos
  change 0 < p at hp_pos
  set xNeg := discriminantBranchPointNeg mu1 mu2
  obtain ⟨hdiff_neg_c, hneg_props⟩ :=
    lateralLaplaceNeg_real_pos_and_differentiable hrec hsupp hsuppPos hsuppNeg hbar
  have hdiff_r := sub_pos.mpr hrec.rPos_lt_rNeg
  have hnorm_pos : 0 < Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) :=
    Real.sqrt_pos.mpr
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_neg hrec.1])))
  have hsum_eq : xPos + xNeg = 2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2) := by
    dsimp [xPos, xNeg]; rw [discriminantBranchPointPos_def, discriminantBranchPointNeg_def]; ring
  have hw2_sqrt_lim : Tendsto (fun s : ℂ ↦ Complex.sqrt ((-s) + (xNeg : ℂ)))
      (𝓝 ((-xPos : ℝ) : ℂ))
      (𝓝 ((Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) : ℝ) : ℂ)) := by
    have hw2_at : (-((-xPos : ℝ) : ℂ)) + (xNeg : ℂ) = ((xPos + xNeg : ℝ) : ℂ) := by
      push_cast; ring
    have hslit : (-((-xPos : ℝ) : ℂ)) + (xNeg : ℂ) ∈ Complex.slitPlane := by
      rw [hw2_at, Complex.mem_slitPlane_iff]
      exact Or.inl (by rw [Complex.ofReal_re]; positivity)
    have hda : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.sqrt ((-s) + (xNeg : ℂ)))
        ((-xPos : ℝ) : ℂ) :=
      ((differentiableAt_fun_id.neg.add (differentiableAt_const _)).cpow_const
        (c := (2⁻¹ : ℂ)) hslit)
    have hval : Complex.sqrt ((-((-xPos : ℝ) : ℂ)) + (xNeg : ℂ)) =
        ((Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) : ℝ) : ℂ) := by
      rw [hw2_at, hsum_eq, complex_sqrt_ofReal (by positivity)]
    exact hval ▸ hda.continuousAt.tendsto
  have hw1_sqrt_lim : Tendsto (fun s : ℂ ↦ Complex.sqrt ((xPos : ℂ) - (-s)))
      (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s : ℂ ↦ Real.sqrt ‖(xPos : ℂ) - (-s)‖)
      (fun s ↦ (norm_complex_sqrt _).le) ?_
    have hc : Continuous (fun s : ℂ ↦ Real.sqrt ‖(xPos : ℂ) - (-s)‖) := by fun_prop
    have h0 : Real.sqrt ‖(xPos : ℂ) - (-((-xPos : ℝ) : ℂ))‖ = 0 := by
      rw [show (xPos : ℂ) - (-((-xPos : ℝ) : ℂ)) = 0 by push_cast; ring, norm_zero, Real.sqrt_zero]
    exact h0 ▸ hc.continuousAt.tendsto
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Subcritical regime (rPos < critReflPos)
    intro hsub
    obtain ⟨hφ_real, _, hφ_pos, _⟩ := hneg_props xPos hxPos_pos
    have hden_xPos_neg : rPos * xPos - mu2 < 0 := by
      rw [hdenom_xPos]; exact mul_neg_of_pos_of_neg hxPos_pos (sub_neg.mpr hsub)
    set c₀ : ℝ := -((rNeg * xPos - mu2) / (rPos * xPos - mu2)) *
      (lateralLaplaceNeg πNeg (xPos : ℂ)).re
    set C_sub : ℝ := (rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) *
      (lateralLaplaceNeg πNeg (xPos : ℂ)).re / (rPos * xPos - mu2) ^ 2
    have hC_pos : 0 < C_sub :=
      div_pos (mul_pos (mul_pos (mul_pos hdiff_r hxPos_pos) hnorm_pos) hφ_pos)
        (sq_pos_of_neg hden_xPos_neg)
    refine ⟨C_sub, c₀, hC_pos, rfl, ?_⟩
    have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hφ_da_c : DifferentiableAt ℂ (lateralLaplaceNeg πNeg) (xPos : ℂ) :=
      (hdiff_neg_c (xPos : ℂ) (by simp [hxPos_pos])).differentiableAt
        (hopen_pos.mem_nhds (by simp [hxPos_pos]))
    let denFn : ℂ → ℂ := fun s ↦ ((rPos : ℂ) * (-s) - (mu2 : ℂ)) *
      ((rPos : ℂ) * (-s) - (mu2 : ℂ) -
        Complex.sqrt ((xPos : ℂ) - (-s)) * Complex.sqrt ((-s) + (xNeg : ℂ)))
    have hden_lim : Tendsto denFn (𝓝 ((-xPos : ℝ) : ℂ))
        (𝓝 (((rPos * xPos - mu2) ^ 2 : ℝ) : ℂ)) := by
      have hc1 : Tendsto (fun s : ℂ ↦ (rPos : ℂ) * (-s) - (mu2 : ℂ))
          (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 ((rPos * xPos - mu2 : ℝ) : ℂ)) := by
        have hc : Continuous (fun s : ℂ ↦ (rPos : ℂ) * (-s) - (mu2 : ℂ)) := by fun_prop
        have hv : (rPos : ℂ) * (-((-xPos : ℝ) : ℂ)) - (mu2 : ℂ) =
            ((rPos * xPos - mu2 : ℝ) : ℂ) := by push_cast; ring
        exact hv ▸ hc.continuousAt.tendsto
      have hc2 := hc1.sub (hw1_sqrt_lim.mul hw2_sqrt_lim)
      have hprod := hc1.mul hc2
      have hv2 : ((rPos * xPos - mu2 : ℝ) : ℂ) *
          (((rPos * xPos - mu2 : ℝ) : ℂ) -
            0 * ((Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) : ℝ) : ℂ)) =
          (((rPos * xPos - mu2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      exact hv2 ▸ hprod
    have hden_ne_ev : ∀ᶠ s : ℂ in 𝓝 ((-xPos : ℝ) : ℂ),
        (rPos : ℂ) * (-s) - (mu2 : ℂ) ≠ 0 ∧ denFn s ≠ 0 := by
      have hc1 : Continuous (fun s : ℂ ↦ (rPos : ℂ) * (-s) - (mu2 : ℂ)) := by fun_prop
      have hv1 : (rPos : ℂ) * (-((-xPos : ℝ) : ℂ)) - (mu2 : ℂ) ≠ 0 := by
        rw [show (rPos : ℂ) * (-((-xPos : ℝ) : ℂ)) - (mu2 : ℂ) =
          ((rPos * xPos - mu2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr hden_xPos_neg.ne
      have hv2 : (((rPos * xPos - mu2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sq_pos_of_neg hden_xPos_neg).ne'
      exact (hc1.continuousAt.eventually_ne hv1).and (hden_lim.eventually_ne hv2)
    let rhsFn : ℂ → ℂ := fun s ↦
      -(((rNeg - rPos : ℝ) : ℂ) * (-s) * Complex.sqrt ((-s) + (xNeg : ℂ)) *
          lateralLaplaceNeg πNeg (-s) / denFn s) -
      Complex.sqrt ((xPos : ℂ) - (-s)) *
        (((rNeg - rPos : ℝ) : ℂ) * (mu2 : ℂ) /
          (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos * xPos - mu2 : ℝ) : ℂ))) *
        lateralLaplaceNeg πNeg (-s) +
      (((rNeg * xPos - mu2) / (rPos * xPos - mu2) : ℝ) : ℂ) *
        Complex.sqrt ((xPos : ℂ) - (-s)) *
        slope (lateralLaplaceNeg πNeg) (xPos : ℂ) (-s)
    have hev : (fun s : ℂ ↦
        (s - ((-xPos : ℝ) : ℂ)) ^ (((-1 / 2 : ℝ) : ℂ)) * (F s - (c₀ : ℂ))) =ᶠ[
          𝓝[LaplaceTransform.obtuseSector (-xPos) (3 * Real.pi / 4)] ((-xPos : ℝ) : ℂ)] rhsFn := by
      filter_upwards [complex_sqrt_discriminant_eventually hrec,
        nhdsWithin_le_nhds hden_ne_ev] with s ⟨hs_re, hw1_ne, hsqrt_w1_ne, hsqrt_fac⟩
        ⟨hden1_ne, hden_s_ne⟩
      have hw1_eq : s - ((-xPos : ℝ) : ℂ) = (xPos : ℂ) - (-s) := by push_cast; ring
      have hcpow_inv : (s - ((-xPos : ℝ) : ℂ)) ^ (((-1 / 2 : ℝ) : ℂ)) =
          (Complex.sqrt ((xPos : ℂ) - (-s)))⁻¹ := by
        rw [hw1_eq, Complex.sqrt,
          show ((-1 / 2 : ℝ) : ℂ) = -(2⁻¹ : ℂ) by push_cast; ring,
          Complex.cpow_neg]
      dsimp only [F, rhsFn, denFn, c₀]
      set S₁ : ℂ := Complex.sqrt ((xPos : ℂ) - (-s))
      set S₂ : ℂ := Complex.sqrt ((-s) + (xNeg : ℂ))
      change (xPos : ℂ) - (-s) ≠ 0 at hw1_ne
      change S₁ ≠ 0 at hsqrt_w1_ne
      change Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2) = S₁ * S₂ at hsqrt_fac
      rw [hcpow_inv, complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hs_re,
        boundaryPolyNeg_def, boundaryPolyPos_def, kernelRootNeg_def, hsqrt_fac]
      have hS₁_sq : S₁ * S₁ = (xPos : ℂ) - (-s) := by
        have hsq : S₁ ^ 2 = (xPos : ℂ) - (-s) := by
          dsimp [S₁]
          rw [sq, Complex.sqrt, ← Complex.cpow_add _ _ hw1_ne,
            show (2⁻¹ : ℂ) + 2⁻¹ = 1 by ring, Complex.cpow_one]
        simpa [sq] using hsq
      have hden2_ne : (rPos : ℂ) * (-s) - (mu2 : ℂ) - S₁ * S₂ ≠ 0 :=
        right_ne_zero_of_mul hden_s_ne
      have hden0_ne : (rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ) ≠ 0 := by
        exact_mod_cast hden_xPos_neg.ne
      have hdiff_ne : (-s) - (xPos : ℂ) ≠ 0 := fun h0 ↦ hw1_ne (by linear_combination -h0)
      push_cast
      rw [← hφ_real]
      have hsplit_k : -(((rNeg : ℂ) * (-s) + (-(mu2 : ℂ) - S₁ * S₂)) /
            ((rPos : ℂ) * (-s) + (-(mu2 : ℂ) - S₁ * S₂))) =
          -(((rNeg : ℂ) * (-s) - (mu2 : ℂ)) / ((rPos : ℂ) * (-s) - (mu2 : ℂ))) -
          (((rNeg : ℂ) - (rPos : ℂ)) * (-s) * S₁ * S₂) /
            (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos : ℂ) * (-s) - (mu2 : ℂ) - S₁ * S₂)) := by
        rw [show (rPos : ℂ) * (-s) + (-(mu2 : ℂ) - S₁ * S₂) =
            (rPos : ℂ) * (-s) - (mu2 : ℂ) - S₁ * S₂ by ring,
          ← neg_div, ← neg_div, div_sub_div _ _ hden1_ne (mul_ne_zero hden1_ne hden2_ne),
          div_eq_div_iff hden2_ne (mul_ne_zero hden1_ne (mul_ne_zero hden1_ne hden2_ne))]
        ring
      have hdiff_k : -(((rNeg : ℂ) * (-s) - (mu2 : ℂ)) / ((rPos : ℂ) * (-s) - (mu2 : ℂ))) +
            ((rNeg : ℂ) * (xPos : ℂ) - (mu2 : ℂ)) / ((rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ)) =
          (-(S₁ * S₁) * ((rNeg : ℂ) - (rPos : ℂ)) * (mu2 : ℂ)) /
            (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ))) := by
        rw [← neg_div, div_add_div _ _ hden1_ne hden0_ne]
        congr 1
        linear_combination ((rNeg : ℂ) - (rPos : ℂ)) * (mu2 : ℂ) * hS₁_sq
      have hsl_k : S₁⁻¹ * -(lateralLaplaceNeg πNeg (-s) - lateralLaplaceNeg πNeg (xPos : ℂ)) =
          S₁ * slope (lateralLaplaceNeg πNeg) (xPos : ℂ) (-s) := by
        rw [slope_def_field, inv_mul_eq_div, mul_div_assoc', div_eq_div_iff hsqrt_w1_ne hdiff_ne]
        linear_combination
          -(lateralLaplaceNeg πNeg (-s) - lateralLaplaceNeg πNeg (xPos : ℂ)) * hS₁_sq
      rw [hsplit_k]
      have hdecomp : S₁⁻¹ *
            (((-(((rNeg : ℂ) * (-s) - (mu2 : ℂ)) / ((rPos : ℂ) * (-s) - (mu2 : ℂ))) -
                (((rNeg : ℂ) - (rPos : ℂ)) * (-s) * S₁ * S₂) /
                  (((rPos : ℂ) * (-s) - (mu2 : ℂ)) *
                    ((rPos : ℂ) * (-s) - (mu2 : ℂ) - S₁ * S₂))) *
                lateralLaplaceNeg πNeg (-s)) -
              -(((rNeg : ℂ) * (xPos : ℂ) - (mu2 : ℂ)) /
                  ((rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ))) *
                lateralLaplaceNeg πNeg (xPos : ℂ)) =
          -(S₁ * S₁⁻¹) * ((((rNeg : ℂ) - (rPos : ℂ)) * (-s) * S₂ *
              lateralLaplaceNeg πNeg (-s)) /
            (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos : ℂ) * (-s) - (mu2 : ℂ) - S₁ * S₂))) +
          S₁⁻¹ * (-(((rNeg : ℂ) * (-s) - (mu2 : ℂ)) / ((rPos : ℂ) * (-s) - (mu2 : ℂ))) +
              ((rNeg : ℂ) * (xPos : ℂ) - (mu2 : ℂ)) /
                ((rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ))) *
            lateralLaplaceNeg πNeg (-s) +
          (((rNeg : ℂ) * (xPos : ℂ) - (mu2 : ℂ)) / ((rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ))) *
            (S₁⁻¹ * -(lateralLaplaceNeg πNeg (-s) - lateralLaplaceNeg πNeg (xPos : ℂ))) := by ring
      rw [hdecomp, hdiff_k, hsl_k,
        show S₁⁻¹ * ((-(S₁ * S₁) * ((rNeg : ℂ) - (rPos : ℂ)) * (mu2 : ℂ)) /
            (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ)))) =
          -(S₁ * S₁⁻¹) * S₁ * (((rNeg : ℂ) - (rPos : ℂ)) * (mu2 : ℂ) /
            (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos : ℂ) * (xPos : ℂ) - (mu2 : ℂ)))) by ring,
        mul_inv_cancel₀ hsqrt_w1_ne]
      ring
    rw [tendsto_congr' hev]
    have hφ_lim : Tendsto (fun s : ℂ ↦ lateralLaplaceNeg πNeg (-s))
        (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 (((lateralLaplaceNeg πNeg (xPos : ℂ)).re : ℝ) : ℂ)) := by
      have hneg_t : Tendsto (fun s : ℂ ↦ -s) (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 (xPos : ℂ)) := by
        simpa [Complex.ofReal_neg] using
          (continuous_neg.continuousAt (x := ((-xPos : ℝ) : ℂ))).tendsto
      exact hφ_real ▸ (hφ_da_c.continuousAt.tendsto.comp hneg_t)
    have ht1 : Tendsto (fun s : ℂ ↦
        ((rNeg - rPos : ℝ) : ℂ) * (-s) * Complex.sqrt ((-s) + (xNeg : ℂ)) *
          lateralLaplaceNeg πNeg (-s) / denFn s)
        (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 (C_sub : ℂ)) := by
      have hnum_c : Tendsto (fun s : ℂ ↦
          ((rNeg - rPos : ℝ) : ℂ) * (-s) * Complex.sqrt ((-s) + (xNeg : ℂ)) *
            lateralLaplaceNeg πNeg (-s))
          (𝓝 ((-xPos : ℝ) : ℂ))
          (𝓝 ((((rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) *
            (lateralLaplaceNeg πNeg (xPos : ℂ)).re : ℝ) : ℂ))) := by
        have hc1 : Tendsto (fun s : ℂ ↦ ((rNeg - rPos : ℝ) : ℂ) * (-s))
            (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 (((rNeg - rPos) * xPos : ℝ) : ℂ)) := by
          have hc : Continuous (fun s : ℂ ↦ ((rNeg - rPos : ℝ) : ℂ) * (-s)) := by fun_prop
          have hv : ((rNeg - rPos : ℝ) : ℂ) * (-((-xPos : ℝ) : ℂ)) =
              (((rNeg - rPos) * xPos : ℝ) : ℂ) := by push_cast; ring
          exact hv ▸ hc.continuousAt.tendsto
        simpa [mul_assoc] using (hc1.mul hw2_sqrt_lim).mul hφ_lim
      have hq := hnum_c.div hden_lim
        (Complex.ofReal_ne_zero.mpr (sq_pos_of_neg hden_xPos_neg).ne')
      have hlim_eq : (((rNeg - rPos) * xPos * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) *
          (lateralLaplaceNeg πNeg (xPos : ℂ)).re : ℝ) : ℂ) /
          (((rPos * xPos - mu2) ^ 2 : ℝ) : ℂ) = (C_sub : ℂ) := by
        dsimp [C_sub]; push_cast; rfl
      rwa [hlim_eq] at hq
    have ht2 : Tendsto (fun s : ℂ ↦
        Complex.sqrt ((xPos : ℂ) - (-s)) *
          (((rNeg - rPos : ℝ) : ℂ) * (mu2 : ℂ) /
            (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos * xPos - mu2 : ℝ) : ℂ))) *
          lateralLaplaceNeg πNeg (-s))
        (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 0) := by
      have hcat : ContinuousAt (fun s : ℂ ↦
          ((rNeg - rPos : ℝ) : ℂ) * (mu2 : ℂ) /
            (((rPos : ℂ) * (-s) - (mu2 : ℂ)) * ((rPos * xPos - mu2 : ℝ) : ℂ)))
          ((-xPos : ℝ) : ℂ) := by
        refine ContinuousAt.div continuousAt_const
          ((((continuousAt_const.mul continuousAt_id.neg).sub continuousAt_const)).mul
            continuousAt_const) ?_
        rw [show ((rPos : ℂ) * -((-xPos : ℝ) : ℂ) - (mu2 : ℂ)) * ((rPos * xPos - mu2 : ℝ) : ℂ) =
          (((rPos * xPos - mu2) ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (sq_pos_of_neg hden_xPos_neg).ne'
      simpa using (hw1_sqrt_lim.mul hcat.tendsto).mul hφ_lim
    have ht3 : Tendsto (fun s : ℂ ↦
        (((rNeg * xPos - mu2) / (rPos * xPos - mu2) : ℝ) : ℂ) *
          Complex.sqrt ((xPos : ℂ) - (-s)) *
          slope (lateralLaplaceNeg πNeg) (xPos : ℂ) (-s))
        (𝓝[LaplaceTransform.obtuseSector (-xPos) (3 * Real.pi / 4)] ((-xPos : ℝ) : ℂ))
        (𝓝 0) := by
      have hsl_base := hasDerivAt_iff_tendsto_slope.mp hφ_da_c.hasDerivAt
      have hneg_map : Tendsto (fun s : ℂ ↦ -s)
          (𝓝[LaplaceTransform.obtuseSector (-xPos) (3 * Real.pi / 4)] ((-xPos : ℝ) : ℂ))
          (𝓝[≠] (xPos : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hv : -((-xPos : ℝ) : ℂ) = (xPos : ℂ) := by push_cast; ring
            exact hv ▸ continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s ⟨hs_ne, _⟩ ↦
            Set.mem_compl_singleton_iff.mpr fun h0 ↦ by
              rw [Complex.ofReal_neg] at hs_ne
              exact hs_ne (by linear_combination -h0))
      simpa using ((tendsto_const_nhds.mul
        (hw1_sqrt_lim.mono_left nhdsWithin_le_nhds)).mul (hsl_base.comp hneg_map))
    simpa [rhsFn] using
      (((ht1.neg.sub ht2).mono_left nhdsWithin_le_nhds).add ht3)
  · -- 2. Critical regime (rPos = critReflPos)
    intro hcrit
    obtain ⟨hφ_real, _, hφ_pos, _⟩ := hneg_props xPos hxPos_pos
    have hden_zero : rPos * xPos - mu2 = 0 := by
      rw [hdenom_xPos, hcrit, sub_self, mul_zero]
    set C_crit : ℝ := (rNeg - rPos) * xPos * (lateralLaplaceNeg πNeg (xPos : ℂ)).re /
      Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2))
    have hC_pos : 0 < C_crit := div_pos (mul_pos (mul_pos hdiff_r hxPos_pos) hφ_pos) hnorm_pos
    refine ⟨C_crit, hC_pos, rfl, ?_⟩
    let denFn : ℂ → ℂ := fun s ↦
      Complex.sqrt ((-s) + (xNeg : ℂ)) + (rPos : ℂ) * Complex.sqrt ((xPos : ℂ) - (-s))
    have hden_lim : Tendsto denFn (𝓝 ((-xPos : ℝ) : ℂ))
        (𝓝 ((Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) : ℝ) : ℂ)) := by
      simpa [denFn] using hw2_sqrt_lim.add (tendsto_const_nhds.mul hw1_sqrt_lim)
    have hden_ne_ev : ∀ᶠ s : ℂ in 𝓝 ((-xPos : ℝ) : ℂ), denFn s ≠ 0 :=
      hden_lim.eventually_ne (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
    let rhsFn : ℂ → ℂ := fun s ↦
      ((rNeg : ℂ) * (-s) - (mu2 : ℂ) -
        Complex.sqrt ((xPos : ℂ) - (-s)) * Complex.sqrt ((-s) + (xNeg : ℂ))) *
        lateralLaplaceNeg πNeg (-s) / denFn s
    have hev : (fun s : ℂ ↦
        (s - ((-xPos : ℝ) : ℂ)) ^ (((1 / 2 : ℝ) : ℂ)) * (F s - (0 : ℂ))) =ᶠ[
          𝓝[LaplaceTransform.obtuseSector (-xPos) (3 * Real.pi / 4)] ((-xPos : ℝ) : ℂ)] rhsFn := by
      filter_upwards [complex_sqrt_discriminant_eventually hrec,
        nhdsWithin_le_nhds hden_ne_ev] with s ⟨hs_re, hw1_ne, hsqrt_w1_ne, hsqrt_fac⟩ hden_s_ne
      have hw1_eq : s - ((-xPos : ℝ) : ℂ) = (xPos : ℂ) - (-s) := by push_cast; ring
      have hcpow_sqrt : (s - ((-xPos : ℝ) : ℂ)) ^ (((1 / 2 : ℝ) : ℂ)) =
          Complex.sqrt ((xPos : ℂ) - (-s)) := by
        rw [hw1_eq, Complex.sqrt]; congr 1; norm_num
      dsimp only [F, rhsFn, denFn]
      rw [sub_zero, hcpow_sqrt, complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hs_re,
        boundaryPolyNeg_def, boundaryPolyPos_def, kernelRootNeg_def, hsqrt_fac]
      set S₁ : ℂ := Complex.sqrt ((xPos : ℂ) - (-s))
      set S₂ : ℂ := Complex.sqrt ((-s) + (xNeg : ℂ))
      have hS₁_sq : S₁ * S₁ = (xPos : ℂ) - (-s) := by
        have hsq : Complex.sqrt ((xPos : ℂ) - (-s)) ^ 2 = (xPos : ℂ) - (-s) := by
          rw [sq, Complex.sqrt, ← Complex.cpow_add _ _ hw1_ne,
            show (2⁻¹ : ℂ) + 2⁻¹ = 1 by ring, Complex.cpow_one]
        simpa [S₁, sq] using hsq
      have hmu2_c : (mu2 : ℂ) = (rPos : ℂ) * (xPos : ℂ) := by
        exact_mod_cast (by linarith : mu2 = rPos * xPos)
      have hden_factor :
          (rPos : ℂ) * (-s) + (-(mu2 : ℂ) - S₁ * S₂) = -S₁ * (S₂ + (rPos : ℂ) * S₁) := by
        rw [hmu2_c]; linear_combination (rPos : ℂ) * hS₁_sq
      rw [hden_factor]
      have hden2_ne : -S₁ * (S₂ + (rPos : ℂ) * S₁) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hsqrt_w1_ne) hden_s_ne
      field_simp [hsqrt_w1_ne, hden_s_ne, hden2_ne]
      ring
    rw [tendsto_congr' hev]
    have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hφ_da_c : DifferentiableAt ℂ (lateralLaplaceNeg πNeg) (xPos : ℂ) :=
      (hdiff_neg_c (xPos : ℂ) (by simp [hxPos_pos])).differentiableAt
        (hopen_pos.mem_nhds (by simp [hxPos_pos]))
    have hφ_lim : Tendsto (fun s : ℂ ↦ lateralLaplaceNeg πNeg (-s))
        (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 (((lateralLaplaceNeg πNeg (xPos : ℂ)).re : ℝ) : ℂ)) := by
      have hneg_t : Tendsto (fun s : ℂ ↦ -s) (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 (xPos : ℂ)) := by
        simpa [Complex.ofReal_neg] using
          (continuous_neg.continuousAt (x := ((-xPos : ℝ) : ℂ))).tendsto
      exact hφ_real ▸ (hφ_da_c.continuousAt.tendsto.comp hneg_t)
    have hnum_lim : Tendsto (fun s : ℂ ↦
        ((rNeg : ℂ) * (-s) - (mu2 : ℂ) -
          Complex.sqrt ((xPos : ℂ) - (-s)) * Complex.sqrt ((-s) + (xNeg : ℂ))) *
          lateralLaplaceNeg πNeg (-s))
        (𝓝 ((-xPos : ℝ) : ℂ))
        (𝓝 ((((rNeg - rPos) * xPos * (lateralLaplaceNeg πNeg (xPos : ℂ)).re : ℝ) : ℂ))) := by
      have hc1 : Tendsto (fun s : ℂ ↦ (rNeg : ℂ) * (-s) - (mu2 : ℂ))
          (𝓝 ((-xPos : ℝ) : ℂ)) (𝓝 (((rNeg - rPos) * xPos : ℝ) : ℂ)) := by
        have hc : Continuous (fun s : ℂ ↦ (rNeg : ℂ) * (-s) - (mu2 : ℂ)) := by fun_prop
        have hv : (rNeg : ℂ) * (-((-xPos : ℝ) : ℂ)) - (mu2 : ℂ) =
            (((rNeg - rPos) * xPos : ℝ) : ℂ) := by
          have hm : (mu2 : ℂ) = (rPos : ℂ) * (xPos : ℂ) :=
            by exact_mod_cast (by linarith : mu2 = rPos * xPos)
          rw [hm]; push_cast; ring
        exact hv ▸ hc.continuousAt.tendsto
      simpa using ((hc1.sub (hw1_sqrt_lim.mul hw2_sqrt_lim)).mul hφ_lim)
    have hq := hnum_lim.div hden_lim (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
    have hlim_eq : (((rNeg - rPos) * xPos * (lateralLaplaceNeg πNeg (xPos : ℂ)).re : ℝ) : ℂ) /
        ((Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) : ℝ) : ℂ) = (C_crit : ℂ) := by
      dsimp [C_crit]; push_cast; rfl
    rw [hlim_eq] at hq
    exact hq.mono_left nhdsWithin_le_nhds
  · -- 3. Supercritical regime (critReflPos < rPos)
    intro hsup
    obtain ⟨hφ_real, _, hφ_pos, _⟩ := hneg_props p hp_pos
    have hp_lt_xPos : p < xPos := lt_of_le_of_ne hp_le_xPos (mt hp_eq_iff.mp hsup.ne')
    have hrPos_lt_critNeg : rPos < critReflNeg mu1 mu2 :=
      lt_trans hrec.2.1 (critRefl_props mu1 mu2).2.2.2.2
    have hden_p_pos : 0 < rPos * p - mu2 := by
      rw [hdenom_p]
      exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hrec.1 (sub_pos.mpr hsup))
        (sub_neg.mpr hrPos_lt_critNeg)) (by positivity)
    set C_sup : ℝ := 2 * (rNeg - rPos) * (rPos * p - mu2) *
      (lateralLaplaceNeg πNeg (p : ℂ)).re / (1 + rPos ^ 2)
    have hC_pos : 0 < C_sup :=
      div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hdiff_r) hden_p_pos) hφ_pos) (by positivity)
    refine ⟨C_sup, hC_pos, rfl, ?_⟩
    have hdisc_p_pos : 0 < mu2 ^ 2 - 2 * mu1 * p - p ^ 2 := by
      rw [hdisc p]; exact mul_pos (sub_pos.mpr hp_lt_xPos) (by linarith)
    have hsqrt_p_real : Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2) = rPos * p - mu2 := by
      set S := Real.sqrt (mu2 ^ 2 - 2 * mu1 * p - p ^ 2)
      have hsq : S ^ 2 = mu2 ^ 2 - 2 * mu1 * p - p ^ 2 := Real.sq_sqrt hdisc_p_pos.le
      have h0 : (rPos * p - mu2 - S) * (rPos * p - mu2 + S) = 0 := by
        dsimp [p] at hsq ⊢; rw [continuationPolePos_def] at hsq ⊢
        have h1 : 1 + rPos ^ 2 ≠ 0 := by positivity
        apply mul_right_cancel₀ h1
        rw [zero_mul]; field_simp [h1] at hsq ⊢; linear_combination -hsq
      rcases mul_eq_zero.mp h0 with h1 | h2
      · linarith
      · linarith [Real.sqrt_pos.mpr hdisc_p_pos]
    let rhsFn : ℂ → ℂ := fun s ↦
      ((rNeg : ℂ) * (-s) - (mu2 : ℂ) -
          Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2)) *
        ((rPos : ℂ) * (-s) - (mu2 : ℂ) +
          Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2)) *
        lateralLaplaceNeg πNeg (-s) / (((1 + rPos ^ 2 : ℝ) : ℂ) * (-s))
    have hev : (fun s : ℂ ↦
        (s - ((-p : ℝ) : ℂ)) ^ (((1 : ℝ) : ℂ)) * (F s - (0 : ℂ))) =ᶠ[
          𝓝[LaplaceTransform.obtuseSector (-p) (3 * Real.pi / 4)] ((-p : ℝ) : ℂ)] rhsFn := by
      have hre_ev : ∀ᶠ s : ℂ in 𝓝 ((-p : ℝ) : ℂ), 0 < (-s).re :=
        (Complex.continuous_re.comp continuous_neg).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (by simp [Complex.ofReal_neg, hp_pos]))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hre_ev] with s ⟨hs_ne, _⟩ hs_re
      have hs0 : -s ≠ 0 := fun h0 ↦ by simp [h0] at hs_re
      have hsp_ne : (-s) - (p : ℂ) ≠ 0 := fun h0 ↦ by
        rw [Complex.ofReal_neg] at hs_ne
        exact hs_ne (by linear_combination -h0)
      have hconj := complex_denom_conjugate_identity rPos mu1 mu2 (-s)
      have h1_ne : ((1 + rPos ^ 2 : ℝ) : ℂ) * (-s) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hs0
      have hden_ne : boundaryPolyPos rPos (-s) (kernelRootNeg mu1 mu2 (-s)) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hconj
        exact mul_ne_zero h1_ne hsp_ne hconj.symm
      dsimp only [F, rhsFn]
      rw [Complex.ofReal_one, Complex.cpow_one, sub_zero,
        complexMeromorphicContinuationPos_eq_of_re_pos _ _ _ _ _ _ hs_re,
        show s - ((-p : ℝ) : ℂ) = -((-s) - (p : ℂ)) by push_cast; ring]
      apply mul_right_cancel₀ h1_ne
      rw [div_mul_cancel₀ _ h1_ne]
      calc -((-s) - (p : ℂ)) *
            (-(boundaryPolyNeg rNeg (-s) (kernelRootNeg mu1 mu2 (-s)) /
                boundaryPolyPos rPos (-s) (kernelRootNeg mu1 mu2 (-s))) *
              lateralLaplaceNeg πNeg (-s)) *
            (((1 + rPos ^ 2 : ℝ) : ℂ) * (-s))
        _ = (boundaryPolyNeg rNeg (-s) (kernelRootNeg mu1 mu2 (-s)) /
              boundaryPolyPos rPos (-s) (kernelRootNeg mu1 mu2 (-s))) *
            (((1 + rPos ^ 2 : ℝ) : ℂ) * (-s) * ((-s) - (p : ℂ))) *
            lateralLaplaceNeg πNeg (-s) := by ring
        _ = (boundaryPolyNeg rNeg (-s) (kernelRootNeg mu1 mu2 (-s)) /
              boundaryPolyPos rPos (-s) (kernelRootNeg mu1 mu2 (-s))) *
            (boundaryPolyPos rPos (-s) (kernelRootNeg mu1 mu2 (-s)) *
              ((rPos : ℂ) * (-s) - (mu2 : ℂ) +
                Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2))) *
            lateralLaplaceNeg πNeg (-s) := by rw [← hconj]
        _ = ((rNeg : ℂ) * (-s) - (mu2 : ℂ) -
              Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2)) *
            ((rPos : ℂ) * (-s) - (mu2 : ℂ) +
              Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2)) *
            lateralLaplaceNeg πNeg (-s) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hden_ne, boundaryPolyNeg_def, kernelRootNeg_def]
            ring
    rw [tendsto_congr' hev]
    have hΔp_eq : (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-((-p : ℝ) : ℂ)) - (-((-p : ℝ) : ℂ)) ^ 2 =
        ((mu2 ^ 2 - 2 * mu1 * p - p ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hΔp_slit : (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-((-p : ℝ) : ℂ)) - (-((-p : ℝ) : ℂ)) ^ 2 ∈
        Complex.slitPlane := by
      rw [hΔp_eq, Complex.mem_slitPlane_iff]
      exact Or.inl (by rw [Complex.ofReal_re]; exact hdisc_p_pos)
    have hsqrt_p_da : DifferentiableAt ℂ
        (fun s : ℂ ↦ Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-s) - (-s) ^ 2))
        ((-p : ℝ) : ℂ) :=
      ((((differentiableAt_const _).sub
        ((differentiableAt_const _).mul differentiableAt_fun_id.neg)).sub
        (differentiableAt_fun_id.neg.pow 2)).cpow_const (c := (2⁻¹ : ℂ)) hΔp_slit)
    have hsqrt_p_val : Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (-((-p : ℝ) : ℂ)) -
        (-((-p : ℝ) : ℂ)) ^ 2) = ((rPos * p - mu2 : ℝ) : ℂ) := by
      rw [hΔp_eq, complex_sqrt_ofReal hdisc_p_pos.le, hsqrt_p_real]
    have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hφ_da_c : DifferentiableAt ℂ (lateralLaplaceNeg πNeg) (p : ℂ) :=
      (hdiff_neg_c (p : ℂ) (by simp [hp_pos])).differentiableAt
        (hopen_pos.mem_nhds (by simp [hp_pos]))
    have hrhs_ca : ContinuousAt rhsFn ((-p : ℝ) : ℂ) := by
      dsimp [rhsFn]
      refine ContinuousAt.div
        ((((continuousAt_const.mul continuousAt_id.neg).sub continuousAt_const).sub
          hsqrt_p_da.continuousAt).mul
          (((continuousAt_const.mul continuousAt_id.neg).sub continuousAt_const).add
            hsqrt_p_da.continuousAt) |>.mul
          (by
            have hv : -((-p : ℝ) : ℂ) = (p : ℂ) := by push_cast; ring
            exact (hv ▸ hφ_da_c.continuousAt).comp continuous_neg.continuousAt))
        (continuousAt_const.mul continuousAt_id.neg) ?_
      rw [show ((1 + rPos ^ 2 : ℝ) : ℂ) * -((-p : ℝ) : ℂ) =
        (((1 + rPos ^ 2) * p : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hrhs_val : rhsFn ((-p : ℝ) : ℂ) = (C_sup : ℂ) := by
      dsimp only [rhsFn]
      rw [hsqrt_p_val]
      simp only [Complex.ofReal_neg, neg_neg]
      rw [hφ_real]
      dsimp only [C_sup]
      have h1 : ((1 + rPos ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
      push_cast at h1 ⊢
      field_simp [h1, hp_ne]
      ring
    exact (hrhs_val ▸ hrhs_ca.tendsto).mono_left nhdsWithin_le_nhds

end SectorialSingularLimits

/-! ### 3. Headline Theorem 4.4: Positive- and Negative-Axis Spatial Tail Asymptotics -/

section SpatialTailAsymptotics

private lemma isTheta_atTop_of_tendsto_mul_pos {f : ℝ → ℝ} {κ γ C : ℝ} (hC : 0 < C)
    (htend : Tendsto (fun u : ℝ ↦ u ^ κ * Real.exp (γ * u) * f u) atTop (𝓝 C)) :
    f =Θ[atTop] fun u : ℝ ↦ u ^ (-κ) * Real.exp (-γ * u) := by
  have hev_bds : ∀ᶠ u : ℝ in atTop,
      0 < u ∧ C / 2 ≤ u ^ κ * Real.exp (γ * u) * f u ∧
        u ^ κ * Real.exp (γ * u) * f u ≤ 2 * C := by
    have hIoo : Ioo (C / 2) (2 * C) ∈ 𝓝 C := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [eventually_gt_atTop (0 : ℝ), htend.eventually hIoo] with u hu ⟨h1, h2⟩
    exact ⟨hu, h1.le, h2.le⟩
  refine ⟨isBigO_iff.mpr ⟨2 * C, ?_⟩, isBigO_iff.mpr ⟨(C / 2)⁻¹, ?_⟩⟩
  · filter_upwards [hev_bds] with u ⟨hu, hlow, hhigh⟩
    have hw_pos : 0 < u ^ κ * Real.exp (γ * u) :=
      mul_pos (Real.rpow_pos_of_pos hu κ) (Real.exp_pos _)
    have hf_pos : 0 < f u := pos_of_mul_pos_right (lt_of_lt_of_le (half_pos hC) hlow) hw_pos.le
    have hw_inv : u ^ (-κ) * Real.exp (-γ * u) = (u ^ κ * Real.exp (γ * u))⁻¹ := by
      rw [Real.rpow_neg hu.le, show -γ * u = -(γ * u) by ring, Real.exp_neg, mul_inv]
    rw [Real.norm_of_nonneg hf_pos.le, hw_inv, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      ← div_eq_mul_inv, le_div_iff₀ hw_pos]
    linarith
  · filter_upwards [hev_bds] with u ⟨hu, hlow, _⟩
    have hw_pos : 0 < u ^ κ * Real.exp (γ * u) :=
      mul_pos (Real.rpow_pos_of_pos hu κ) (Real.exp_pos _)
    have hf_pos : 0 < f u := pos_of_mul_pos_right (lt_of_lt_of_le (half_pos hC) hlow) hw_pos.le
    have hw_inv : u ^ (-κ) * Real.exp (-γ * u) = (u ^ κ * Real.exp (γ * u))⁻¹ := by
      rw [Real.rpow_neg hu.le, show -γ * u = -(γ * u) by ring, Real.exp_neg, mul_inv]
    have h1 : (C / 2) * (u ^ κ * Real.exp (γ * u))⁻¹ ≤ f u := by
      rw [← div_eq_mul_inv]; exact (div_le_iff₀ hw_pos).mpr (by linarith)
    rw [hw_inv, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), Real.norm_of_nonneg hf_pos.le]
    calc (u ^ κ * Real.exp (γ * u))⁻¹
      _ = (C / 2)⁻¹ * ((C / 2) * (u ^ κ * Real.exp (γ * u))⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ (half_pos hC).ne', one_mul]
      _ ≤ (C / 2)⁻¹ * f u :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (half_pos hC).le)

/-- **Theorem 4.4 (Positive-axis spatial lateral density tail asymptotics,
`main.tex`, lines 555--571)**: spatial asymptotic $\pi_+(u) \asymp u^{-\kappa} e^{-\gamma u}$ as
$u \to +\infty$ across all three regimes $r_+ < r_+^\star$, $r_+ = r_+^\star$, $r_+ > r_+^\star$. -/
theorem stationary_lateral_density_tail_pos {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {piPos : ℝ → ℝ} {πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D) (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hpiPos_meas : Measurable piPos) (hpiPos_nonneg : ∀ u : ℝ, 0 ≤ piPos u)
    (hpiPos_supp : ∀ u < 0, piPos u = 0) (hpiPos_int : Integrable piPos volume)
    (hpiPos_smooth : ContDiffOn ℝ 1 piPos (Ioi 0))
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u))) πNeg) :
    let γ := tailDecayRatePos rPos mu1 mu2
    let κ := tailPolyExponentPos rPos mu1 mu2
    ∃ C_pos : ℝ, 0 < C_pos ∧
      Tendsto (fun u : ℝ ↦ u ^ κ * Real.exp (γ * u) * piPos u) atTop (𝓝 C_pos) ∧
      (piPos =Θ[atTop] fun u : ℝ ↦ u ^ (-κ) * Real.exp (-γ * u)) := by
  intro γ κ
  let πPos : Measure ℝ := volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u))
  have : IsFiniteMeasure πPos := isFiniteMeasure_withDensity_ofReal hpiPos_int.2
  have hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis :=
    (ae_withDensity_iff hpiPos_meas.ennreal_ofReal).mpr (Eventually.of_forall fun u hu ↦
      by_contra fun hnot ↦ hu (by simp [hpiPos_supp u (not_le.mp hnot)]))
  let F : ℂ → ℂ := fun s ↦ complexMeromorphicContinuationPos rPos rNeg mu1 mu2 πPos πNeg (-s)
  obtain ⟨hγ_pos, _⟩ := tailDecayRatePos_pos_and_le_branchPoint hrec
  have hψ_gt : Real.pi / 2 < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hψ_le : 3 * Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_holo : DifferentiableOn ℂ F (LaplaceTransform.obtuseSector (-γ) (3 * Real.pi / 4)) := by
    refine (differentiableOn_complexMeromorphicContinuationPos hrec hsupp hsuppPos hsuppNeg
      hbar).comp differentiable_neg.differentiableOn fun s hs ↦ ?_
    have hslit := (LaplaceTransform.obtuseSector_properties (-γ) hψ_gt hψ_le).2.1 s hs
    change (γ : ℂ) - (-s) ∈ Complex.slitPlane
    rwa [show (γ : ℂ) - (-s) = s - ((-γ : ℝ) : ℂ) by push_cast; ring]
  have hF_lap : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (piPos t : ℂ) := by
    intro s hs; dsimp only [F, πPos]
    rw [complexMeromorphicContinuationPos_eq_of_re_nonpos _ _ _ _ _ _ (by simp [hs.le]),
      lateralLaplacePos_def, integral_withDensity_eq_integral_toReal_smul hpiPos_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu : u ≠ 0)
    by_cases hpos : 0 < u
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hpos),
        ENNReal.toReal_ofReal (hpiPos_nonneg u), Complex.real_smul, mul_comm]
    · rw [Set.indicator_of_notMem (by simpa using hpos)]
      simp [hpiPos_supp u (lt_of_le_of_ne (not_lt.mp hpos) hu)]
  have hf_int0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(0 : ℝ) * t) * piPos t) (Ioi 0) := by
    simpa using hpiPos_int.integrableOn
  have hF_decay := complexMeromorphicContinuationPos_sectorial_decay
    hrec hsupp hsuppPos hsuppNeg hbar (3 * Real.pi / 4)
  obtain ⟨hsub_s, hcrit_s, hsup_s⟩ :=
    complexMeromorphicContinuationPos_sectorial_singular hrec hsupp hsuppPos hsuppNeg hbar
  rcases lt_trichotomy rPos (critReflPos mu1 mu2) with hsub | hcrit | hsup
  · have hγ_eq : γ = discriminantBranchPointPos mu1 mu2 := by simp [γ, tailDecayRatePos_def, hsub]
    have hκ_eq : κ = 3 / 2 := by simp [κ, tailPolyExponentPos_def, hsub]
    obtain ⟨C_sub, c₀, hC_sub_pos, _, hsing⟩ := hsub_s hsub
    rw [← hγ_eq] at hsing
    have hβ_ne : ∀ n : ℕ, (-1 / 2 : ℝ) ≠ -(n : ℝ) := fun n h ↦ by
      have hz : (2 : ℤ) * (n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
      omega
    have hlim := LaplaceTransform.doetsch_laplace_singularity_transfer_real
      (s₀ := -γ) (a := 0) (ψ := 3 * Real.pi / 4) (β := -1 / 2) (A := -C_sub) (c₀ := c₀)
      (by linarith) hψ_gt hψ_le hβ_ne hpiPos_smooth hf_int0 hF_holo hF_lap hF_decay hsing
    have hC_pos : 0 < (-C_sub) / Real.Gamma (-1 / 2) := by
      have h1 := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h1
      have hpos_half : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hC_sub_pos) (by linarith)
    have hlim' : Tendsto (fun u : ℝ ↦ u ^ κ * Real.exp (γ * u) * piPos u)
        atTop (𝓝 ((-C_sub) / Real.Gamma (-1 / 2))) :=
      hlim.congr fun u ↦ by rw [hκ_eq, show (1 - (-1 / 2 : ℝ)) = 3 / 2 by ring, neg_neg]
    exact ⟨_, hC_pos, hlim', isTheta_atTop_of_tendsto_mul_pos hC_pos hlim'⟩
  · have hxPos_eq := (branchPoint_and_pole_ordering hrec).2.2.2.2.1
    have hγ_eq : γ = discriminantBranchPointPos mu1 mu2 := by
      simp [γ, tailDecayRatePos_def, hcrit, hxPos_eq]
    have hκ_eq : κ = 1 / 2 := by simp [κ, tailPolyExponentPos_def, hcrit]
    obtain ⟨C_crit, hC_crit_pos, _, hsing⟩ := hcrit_s hcrit
    rw [← hγ_eq] at hsing
    have hβ_ne : ∀ n : ℕ, (1 / 2 : ℝ) ≠ -(n : ℝ) := fun n h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlim := LaplaceTransform.doetsch_laplace_singularity_transfer_real
      (s₀ := -γ) (a := 0) (ψ := 3 * Real.pi / 4) (β := 1 / 2) (A := C_crit) (c₀ := 0)
      (by linarith) hψ_gt hψ_le hβ_ne hpiPos_smooth hf_int0 hF_holo hF_lap hF_decay hsing
    have hC_pos : 0 < C_crit / Real.Gamma (1 / 2) :=
      div_pos hC_crit_pos (Real.Gamma_pos_of_pos (by norm_num))
    have hlim' : Tendsto (fun u : ℝ ↦ u ^ κ * Real.exp (γ * u) * piPos u)
        atTop (𝓝 (C_crit / Real.Gamma (1 / 2))) :=
      hlim.congr fun u ↦ by rw [hκ_eq, show (1 - (1 / 2 : ℝ)) = 1 / 2 by ring, neg_neg]
    exact ⟨_, hC_pos, hlim', isTheta_atTop_of_tendsto_mul_pos hC_pos hlim'⟩
  · have hγ_eq : γ = continuationPolePos rPos mu1 mu2 := by
      simp [γ, tailDecayRatePos_def, not_lt.mpr hsup.le, hsup.ne']
    have hκ_eq : κ = 0 := by simp [κ, tailPolyExponentPos_def, not_lt.mpr hsup.le, hsup.ne']
    obtain ⟨C_sup, hC_sup_pos, _, hsing⟩ := hsup_s hsup
    rw [← hγ_eq] at hsing
    have hβ_ne : ∀ n : ℕ, (1 : ℝ) ≠ -(n : ℝ) := fun n h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlim := LaplaceTransform.doetsch_laplace_singularity_transfer_real
      (s₀ := -γ) (a := 0) (ψ := 3 * Real.pi / 4) (β := 1) (A := C_sup) (c₀ := 0)
      (by linarith) hψ_gt hψ_le hβ_ne hpiPos_smooth hf_int0 hF_holo hF_lap hF_decay hsing
    have hC_pos : 0 < C_sup / Real.Gamma 1 := by rw [Real.Gamma_one, div_one]; exact hC_sup_pos
    have hlim' : Tendsto (fun u : ℝ ↦ u ^ κ * Real.exp (γ * u) * piPos u)
        atTop (𝓝 (C_sup / Real.Gamma 1)) :=
      hlim.congr fun u ↦ by rw [hκ_eq, sub_self, neg_neg]
    exact ⟨_, hC_pos, hlim', isTheta_atTop_of_tendsto_mul_pos hC_pos hlim'⟩

/-! ### 4. Negative-Axis Reflection Symmetry, Continuation, and Spatial Tail Theorem -/

/-- Magnitude $p_- := 2\frac{\mu_1 - r_- \mu_2}{1 + r_-^2} > 0$ of the negative-half-plane pole. -/
@[expose] def continuationPoleNeg (rNeg mu1 mu2 : ℝ) : ℝ :=
  2 * (mu1 - rNeg * mu2) / (1 + rNeg ^ 2)

/-- Exponential tail decay rate $\gamma_-$ of $\pi_-(u)$ as $u \to -\infty$ (Theorem 4.4). -/
@[expose] def tailDecayRateNeg (rNeg mu1 mu2 : ℝ) : ℝ :=
  if critReflNeg mu1 mu2 < rNeg then discriminantBranchPointNeg mu1 mu2
  else if rNeg = critReflNeg mu1 mu2 then -mu2 / rNeg
  else continuationPoleNeg rNeg mu1 mu2

/-- Polynomial tail exponent $\kappa_-$ of $\pi_-(u)$ as $u \to -\infty$. -/
@[expose] def tailPolyExponentNeg (rNeg mu1 mu2 : ℝ) : ℝ :=
  if critReflNeg mu1 mu2 < rNeg then 3 / 2 else if rNeg = critReflNeg mu1 mu2 then 1 / 2 else 0

/-- Real meromorphic continuation formula for $\phi_-(x)$ on $x \in (-x_-, 0)$. -/
@[expose] def meromorphicContinuationNeg (rPos rNeg mu1 mu2 : ℝ) (φPos : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((rPos * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2)) /
      (rNeg * x - mu2 - Real.sqrt (mu2 ^ 2 - 2 * mu1 * x - x ^ 2))) * φPos x

/-- Complex meromorphic continuation of $\phi_-(x)$ across $\mathrm{Re}(x) = 0$. -/
@[expose] def complexMeromorphicContinuationNeg (rPos rNeg mu1 mu2 : ℝ)
    (πPos πNeg : Measure ℝ) (x : ℂ) : ℂ :=
  if 0 ≤ x.re then lateralLaplaceNeg πNeg x
  else -(boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x) /
    boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x)) * lateralLaplacePos πPos x

/-- Exact reflection identities relating negative-axis parameters for $(r_+, r_-, \mu_1, \mu_2)$
to positive-axis parameters for $(-r_-, -r_+, -\mu_1, \mu_2)$. -/
theorem reflect_horiz_tail_params (rPos rNeg mu1 mu2 : ℝ) :
    critReflPos (-mu1) mu2 = -critReflNeg mu1 mu2 ∧
    critReflNeg (-mu1) mu2 = -critReflPos mu1 mu2 ∧
    discriminantBranchPointPos (-mu1) mu2 = discriminantBranchPointNeg mu1 mu2 ∧
    discriminantBranchPointNeg (-mu1) mu2 = discriminantBranchPointPos mu1 mu2 ∧
    continuationPolePos (-rNeg) (-mu1) mu2 = continuationPoleNeg rNeg mu1 mu2 ∧
    tailDecayRatePos (-rNeg) (-mu1) mu2 = tailDecayRateNeg rNeg mu1 mu2 ∧
    tailPolyExponentPos (-rNeg) (-mu1) mu2 = tailPolyExponentNeg rNeg mu1 mu2 ∧
    vwAlpha (-rNeg) (-rPos) = vwAlpha rPos rNeg := by
  have hsq : ((-mu1) / mu2) ^ 2 = (mu1 / mu2) ^ 2 := by ring
  have hsq2 : (-mu1) ^ 2 = mu1 ^ 2 := by ring
  have hc1 : critReflPos (-mu1) mu2 = -critReflNeg mu1 mu2 := by
    rw [critReflPos_def, critReflNeg_def, hsq]; ring
  have hc2 : critReflNeg (-mu1) mu2 = -critReflPos mu1 mu2 := by
    rw [critReflNeg_def, critReflPos_def, hsq]; ring
  have hd1 : discriminantBranchPointPos (-mu1) mu2 = discriminantBranchPointNeg mu1 mu2 := by
    rw [discriminantBranchPointPos_def, discriminantBranchPointNeg_def, hsq2]; ring
  have hd2 : discriminantBranchPointNeg (-mu1) mu2 = discriminantBranchPointPos mu1 mu2 := by
    rw [discriminantBranchPointNeg_def, discriminantBranchPointPos_def, hsq2]; ring
  have hp : continuationPolePos (-rNeg) (-mu1) mu2 = continuationPoleNeg rNeg mu1 mu2 := by
    rw [continuationPolePos_def]; dsimp [continuationPoleNeg]; ring
  have hlt_iff : (-rNeg < critReflPos (-mu1) mu2) ↔ critReflNeg mu1 mu2 < rNeg := by
    rw [hc1]; constructor <;> intro h <;> linarith
  have heq_iff : (-rNeg = critReflPos (-mu1) mu2) ↔ rNeg = critReflNeg mu1 mu2 := by
    rw [hc1]; constructor <;> intro h <;> linarith
  refine ⟨hc1, hc2, hd1, hd2, hp, ?_, ?_, by
    rw [vwAlpha_def, vwAlpha_def, Real.arctan_neg, Real.arctan_neg]; ring⟩
  · rw [tailDecayRatePos_def]; dsimp only [tailDecayRateNeg]
    rw [if_congr hlt_iff rfl rfl, if_congr heq_iff rfl rfl, hd1, hp, div_neg, neg_div]
  · rw [tailPolyExponentPos_def]; dsimp only [tailPolyExponentNeg]
    rw [if_congr hlt_iff rfl rfl, if_congr heq_iff rfl rfl]

/-- Horizontal reflection preserves positive recurrence `IsRecurrent`. -/
theorem isRecurrent_reflect_horiz {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    IsRecurrent (-rNeg) (-rPos) (-mu1) mu2 := by
  refine ⟨hrec.1, ?_, ?_⟩
  · rw [neg_div, neg_lt_neg_iff]; exact hrec.2.2
  · rw [neg_div, neg_lt_neg_iff]; exact hrec.2.1

private lemma deriv_neg_fn_c (h : ℝ → ℂ) (x : ℝ) :
    deriv (fun s : ℝ ↦ -h s) x = -deriv h x := by
  by_cases hd : DifferentiableAt ℝ h x
  · exact hd.hasDerivAt.neg.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ -h s) x :=
      fun h1 ↦ hd (by simpa using h1.neg)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', neg_zero]

private lemma deriv_comp_neg_c (g : ℝ → ℂ) (x : ℝ) :
    deriv (fun r : ℝ ↦ g (-r)) x = -deriv g (-x) := by
  by_cases hd : DifferentiableAt ℝ g (-x)
  · simpa [Function.comp_def] using (hd.hasDerivAt.scomp x (hasDerivAt_id x).neg).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun r : ℝ ↦ g (-r)) x := fun h ↦ hd <| by
      have hx : x = -(-x) := (neg_neg x).symm
      have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ (fun r : ℝ ↦ g (-r)) (-y)) (-x) :=
        (hx ▸ h).comp (-x) differentiableAt_fun_id.neg
      simpa only [neg_neg] using h1
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', neg_zero]

private lemma deriv2_comp_neg_c (g : ℝ → ℂ) (x : ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ g (-r)) s) x =
      deriv (fun s : ℝ ↦ deriv g s) (-x) := by
  have h1 : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ g (-r)) s) =
      fun s : ℝ ↦ -deriv g (-s) := funext (deriv_comp_neg_c g)
  rw [h1, deriv_neg_fn_c, deriv_comp_neg_c (deriv g) x, neg_neg]

/-- Horizontal coordinate reflection $(u, v) \mapsto (-u, v)$ maps any stationary BAR measure
triple for $(r_+, r_-, \mu_1, \mu_2)$ to a stationary BAR measure triple for
$(-r_-, -r_+, -\mu_1, \mu_2)$. -/
theorem isBasicAdjointMeasureTriple_reflect_horiz {rPos rNeg mu1 mu2 : ℝ}
    {πMeasure : Measure (ℝ × ℝ)} {πPos πNeg : Measure ℝ}
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    IsBasicAdjointMeasureTriple (-rNeg) (-rPos) (-mu1) mu2
      (πMeasure.map (fun p : ℝ × ℝ ↦ (-p.1, p.2)))
      (πNeg.map Neg.neg) (πPos.map Neg.neg) := by
  let e2 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  let e1 : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have he2_eq : (fun p : ℝ × ℝ ↦ (-p.1, p.2)) = ⇑e2 := rfl
  have he1_eq : (Neg.neg : ℝ → ℝ) = ⇑e1 := rfl
  intro f Lf bPos bNeg hf_cb2 hLf hbPos hbNeg hintLf hintPos hintNeg
  let f' : ℝ × ℝ → ℂ := fun p ↦ f (-p.1, p.2)
  let Lf' : ℝ × ℝ → ℂ := fun p ↦ Lf (-p.1, p.2)
  let bPos' : ℝ → ℂ := fun u ↦ bNeg (-u)
  let bNeg' : ℝ → ℂ := fun u ↦ bPos (-u)
  have hLf' : ∀ u v : ℝ, Lf' (u, v) =
      (1 / 2 : ℂ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f' (r, v)) s) u +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f' (u, r)) s) v) +
      (mu1 : ℂ) * deriv (fun r : ℝ ↦ f' (r, v)) u +
      (mu2 : ℂ) * deriv (fun r : ℝ ↦ f' (u, r)) v := by
    intro u v
    dsimp only [Lf', f']
    rw [hLf (-u) v, deriv2_comp_neg_c (fun r ↦ f (r, v)) u,
      deriv_comp_neg_c (fun r ↦ f (r, v)) u]
    push_cast; ring
  have hbPos' : ∀ u : ℝ, bPos' u =
      (rPos : ℂ) * deriv (fun r : ℝ ↦ f' (r, 0)) u + deriv (fun r : ℝ ↦ f' (u, r)) 0 := by
    intro u
    dsimp only [bPos', f']
    rw [hbNeg (-u), deriv_comp_neg_c (fun r ↦ f (r, 0)) u]
    push_cast; ring
  have hbNeg' : ∀ u : ℝ, bNeg' u =
      (rNeg : ℂ) * deriv (fun r : ℝ ↦ f' (r, 0)) u + deriv (fun r : ℝ ↦ f' (u, r)) 0 := by
    intro u
    dsimp only [bNeg', f']
    rw [hbPos (-u), deriv_comp_neg_c (fun r ↦ f (r, 0)) u]
    push_cast; ring
  rw [he2_eq] at hintLf
  rw [he1_eq] at hintPos hintNeg
  rw [he2_eq, he1_eq]
  have h1 := hbar f' Lf' bPos' bNeg' (isCb2TestFun_reflect_horiz hf_cb2) hLf' hbPos' hbNeg'
    (e2.measurableEmbedding.integrable_map_iff.mp hintLf)
    (e1.measurableEmbedding.integrable_map_iff.mp hintNeg)
    (e1.measurableEmbedding.integrable_map_iff.mp hintPos)
  rw [e2.measurableEmbedding.integral_map, e1.measurableEmbedding.integral_map,
    e1.measurableEmbedding.integral_map, ← he2_eq, ← he1_eq]
  dsimp only [Lf', bPos', bNeg'] at h1 ⊢
  linear_combination h1

lemma lateralLaplacePos_map_neg (μ : Measure ℝ) (x : ℂ) :
    lateralLaplacePos (μ.map Neg.neg) x = lateralLaplaceNeg μ (-x) := by
  let e1 : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  change lateralLaplacePos (μ.map e1) x = lateralLaplaceNeg μ (-x)
  rw [lateralLaplacePos_def, lateralLaplaceNeg_def, e1.measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [e1, MeasurableEquiv.neg_apply, Complex.ofReal_neg]; ring_nf

lemma lateralLaplaceNeg_map_neg (μ : Measure ℝ) (x : ℂ) :
    lateralLaplaceNeg (μ.map Neg.neg) x = lateralLaplacePos μ (-x) := by
  let e1 : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  change lateralLaplaceNeg (μ.map e1) x = lateralLaplacePos μ (-x)
  rw [lateralLaplaceNeg_def, lateralLaplacePos_def, e1.measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [e1, MeasurableEquiv.neg_apply, Complex.ofReal_neg]; ring_nf

lemma complexMeromorphicContinuationNeg_eq_pos_reflect (rPos rNeg mu1 mu2 : ℝ)
    (πPos πNeg : Measure ℝ) (x : ℂ) :
    complexMeromorphicContinuationNeg rPos rNeg mu1 mu2 πPos πNeg x =
      complexMeromorphicContinuationPos (-rNeg) (-rPos) (-mu1) mu2
        (πNeg.map Neg.neg) (πPos.map Neg.neg) (-x) := by
  have hroot : kernelRootNeg (-mu1) mu2 (-x) = kernelRootNeg mu1 mu2 x := by
    rw [kernelRootNeg_def, kernelRootNeg_def]; congr 2; push_cast; ring
  have hk1 : boundaryPolyNeg (-rPos) (-x) (kernelRootNeg (-mu1) mu2 (-x)) =
      boundaryPolyPos rPos x (kernelRootNeg mu1 mu2 x) := by
    rw [hroot, boundaryPolyNeg_def, boundaryPolyPos_def]; push_cast; ring
  have hk2 : boundaryPolyPos (-rNeg) (-x) (kernelRootNeg (-mu1) mu2 (-x)) =
      boundaryPolyNeg rNeg x (kernelRootNeg mu1 mu2 x) := by
    rw [hroot, boundaryPolyPos_def, boundaryPolyNeg_def]; push_cast; ring
  by_cases hx : 0 ≤ x.re
  · simp [complexMeromorphicContinuationNeg, complexMeromorphicContinuationPos_def, hx,
      lateralLaplacePos_map_neg]
  · simp [complexMeromorphicContinuationNeg, complexMeromorphicContinuationPos_def, hx, hk1, hk2,
      lateralLaplaceNeg_map_neg]

/-- BAR-grounded meromorphic continuation, positivity $\phi_+(-\gamma_-) > 0$, and local singular
expansions of $\phi_-(x)$ as $x \to (-\gamma_-)^+$ across all three negative-axis regimes
$r_- > r_-^\star$, $r_- = r_-^\star$, and $r_- < r_-^\star$ (Theorem 4.4, line 572). -/
theorem bar_lateralLaplaceNeg_singular_asymptotics {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    let F := complexMeromorphicContinuationNeg rPos rNeg mu1 mu2 πPos πNeg
    let γ := tailDecayRateNeg rNeg mu1 mu2
    let xNeg := discriminantBranchPointNeg mu1 mu2
    let pNeg := continuationPoleNeg rNeg mu1 mu2
    DifferentiableOn ℂ F {x : ℂ | (γ : ℂ) + x ∈ Complex.slitPlane} ∧
    (∀ x : ℂ, 0 ≤ x.re → F x = lateralLaplaceNeg πNeg x) ∧
    0 < (lateralLaplacePos πPos (-(γ : ℂ))).re ∧
    (critReflNeg mu1 mu2 < rNeg →
      ∃ C_sub : ℝ, 0 < C_sub ∧
        C_sub = (rNeg - rPos) * xNeg * Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) *
          (lateralLaplacePos πPos (-(xNeg : ℂ))).re / (-rNeg * xNeg - mu2) ^ 2 ∧
        Tendsto (fun x : ℝ ↦ ((F (x : ℂ) - F (-(xNeg : ℂ))).re) / Real.sqrt (x + xNeg))
          (𝓝[>] (-xNeg)) (𝓝 (-C_sub))) ∧
    (rNeg = critReflNeg mu1 mu2 →
      ∃ C_crit : ℝ, 0 < C_crit ∧
        C_crit = (rNeg - rPos) * xNeg * (lateralLaplacePos πPos (-(xNeg : ℂ))).re /
          Real.sqrt (2 * Real.sqrt (mu1 ^ 2 + mu2 ^ 2)) ∧
        Tendsto (fun x : ℝ ↦ Real.sqrt (x + xNeg) * (F (x : ℂ)).re)
          (𝓝[>] (-xNeg)) (𝓝 C_crit)) ∧
    (rNeg < critReflNeg mu1 mu2 →
      ∃ C_sup : ℝ, 0 < C_sup ∧
        C_sup = 2 * (rNeg - rPos) * (-rNeg * pNeg - mu2) *
          (lateralLaplacePos πPos (-(pNeg : ℂ))).re / (1 + rNeg ^ 2) ∧
        Tendsto (fun x : ℝ ↦ (x + pNeg) * (F (x : ℂ)).re)
          (𝓝[>] (-pNeg)) (𝓝 C_sup)) := by
  intro F γ xNeg pNeg
  let πMeasure' := πMeasure.map (fun p : ℝ × ℝ ↦ (-p.1, p.2))
  let πPos' := πNeg.map Neg.neg
  let πNeg' := πPos.map Neg.neg
  have hmeas_refl : Measurable (fun p : ℝ × ℝ ↦ (-p.1, p.2)) := by fun_prop
  have : IsProbabilityMeasure πMeasure' :=
    ⟨by rw [Measure.map_apply hmeas_refl MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp' : ∀ᵐ p ∂πMeasure', p ∈ upperHalfPlane2D :=
    (ae_map_iff hmeas_refl.aemeasurable
      (p := fun p : ℝ × ℝ ↦ p ∈ upperHalfPlane2D)
      (isClosed_le continuous_const continuous_snd).measurableSet).mpr hsupp
  have hsuppPos' : ∀ᵐ u ∂πPos', u ∈ posAxis :=
    (ae_map_iff measurable_neg.aemeasurable (p := fun u : ℝ ↦ u ∈ posAxis) measurableSet_Ici).mpr
      (hsuppNeg.mono fun u (hu : u ≤ 0) ↦ neg_nonneg.mpr hu)
  have hsuppNeg' : ∀ᵐ u ∂πNeg', u ∈ negAxis :=
    (ae_map_iff measurable_neg.aemeasurable (p := fun u : ℝ ↦ u ∈ negAxis) measurableSet_Iic).mpr
      (hsuppPos.mono fun u (hu : 0 ≤ u) ↦ neg_nonpos.mpr hu)
  have hrec' := isRecurrent_reflect_horiz hrec
  have hbar' := isBasicAdjointMeasureTriple_reflect_horiz hbar
  obtain ⟨hc1, _, hd1, _, hp1, hγ1, _, _⟩ := reflect_horiz_tail_params rPos rNeg mu1 mu2
  obtain ⟨hholo', _, hpos', hsub', hcrit', hsup'⟩ :=
    bar_lateralLaplacePos_singular_asymptotics hrec' hsupp' hsuppPos' hsuppNeg' hbar'
  have hF_eq : ∀ z : ℂ, F z =
      complexMeromorphicContinuationPos (-rNeg) (-rPos) (-mu1) mu2 πPos' πNeg' (-z) :=
    complexMeromorphicContinuationNeg_eq_pos_reflect rPos rNeg mu1 mu2 πPos πNeg
  have hholo : DifferentiableOn ℂ F {x : ℂ | (γ : ℂ) + x ∈ Complex.slitPlane} := by
    rw [funext hF_eq]
    refine hholo'.comp differentiable_neg.differentiableOn fun x hx ↦ ?_
    change (tailDecayRatePos (-rNeg) (-mu1) mu2 : ℂ) - (-x) ∈ Complex.slitPlane
    rwa [hγ1, sub_neg_eq_add]
  have hpos_γ : 0 < (lateralLaplacePos πPos (-(γ : ℂ))).re := by
    rw [hγ1, lateralLaplaceNeg_map_neg] at hpos'
    exact hpos'
  have hneg_nhds : ∀ a : ℝ, Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-a)) (𝓝[<] a) := fun a ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have h : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-a)) (𝓝 (-(-a))) :=
          continuous_neg.continuousWithinAt
        rwa [neg_neg] at h)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : -a < x) ↦ by
        change -x < a; linarith)
  have hmu1_sq : (-mu1) ^ 2 = mu1 ^ 2 := by ring
  have hr_diff : -rPos - -rNeg = rNeg - rPos := by ring
  refine ⟨hholo, fun x hx ↦ by simp [F, complexMeromorphicContinuationNeg, hx], hpos_γ,
    ?_, ?_, ?_⟩
  · intro hgt
    obtain ⟨C_sub, hC_pos, hC_eq, htend⟩ := hsub' (by rw [hc1]; linarith)
    rw [hd1, hmu1_sq, hr_diff, lateralLaplaceNeg_map_neg] at hC_eq
    rw [hd1] at htend
    refine ⟨C_sub, hC_pos, hC_eq, (htend.comp (hneg_nhds xNeg)).congr fun x ↦ ?_⟩
    dsimp only [Function.comp_apply, F, xNeg, πPos', πNeg']
    rw [complexMeromorphicContinuationNeg_eq_pos_reflect,
      complexMeromorphicContinuationNeg_eq_pos_reflect]
    simp only [Complex.ofReal_neg, neg_neg]
    rw [show discriminantBranchPointNeg mu1 mu2 - -x =
      x + discriminantBranchPointNeg mu1 mu2 by ring]
  · intro heq
    obtain ⟨C_crit, hC_pos, hC_eq, htend⟩ := hcrit' (by rw [hc1]; linarith)
    rw [hd1, hmu1_sq, hr_diff, lateralLaplaceNeg_map_neg] at hC_eq
    rw [hd1] at htend
    refine ⟨C_crit, hC_pos, hC_eq, (htend.comp (hneg_nhds xNeg)).congr fun x ↦ ?_⟩
    dsimp only [Function.comp_apply, F, xNeg, πPos', πNeg']
    rw [complexMeromorphicContinuationNeg_eq_pos_reflect]
    simp only [Complex.ofReal_neg]
    rw [show discriminantBranchPointNeg mu1 mu2 - -x =
      x + discriminantBranchPointNeg mu1 mu2 by ring]
  · intro hlt
    obtain ⟨C_sup, hC_pos, hC_eq, htend⟩ := hsup' (by rw [hc1]; linarith)
    rw [hp1, hr_diff, show (-rNeg) ^ 2 = rNeg ^ 2 by ring,
      lateralLaplaceNeg_map_neg] at hC_eq
    rw [hp1] at htend
    refine ⟨C_sup, hC_pos, hC_eq, (htend.comp (hneg_nhds pNeg)).congr fun x ↦ ?_⟩
    dsimp only [Function.comp_apply, F, pNeg, πPos', πNeg']
    rw [complexMeromorphicContinuationNeg_eq_pos_reflect]
    simp only [Complex.ofReal_neg]
    rw [show continuationPoleNeg rNeg mu1 mu2 - -x =
      x + continuationPoleNeg rNeg mu1 mu2 by ring]

private lemma volume_withDensity_map_neg {g : ℝ → ℝ} (_hg : Measurable g) :
    (volume.withDensity (fun u ↦ ENNReal.ofReal (g u))).map Neg.neg =
      volume.withDensity (fun u ↦ ENNReal.ofReal (g (-u))) := by
  let e1 : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have he1 : (Neg.neg : ℝ → ℝ) = ⇑e1 := rfl
  rw [he1]
  ext s hs
  rw [Measure.map_apply e1.measurable hs, withDensity_apply _ (e1.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e1.measurable hs), ← lintegral_indicator hs]
  conv_rhs => rw [← (Measure.measurePreserving_neg volume).map_eq, he1,
    e1.measurableEmbedding.lintegral_map]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : e1 u ∈ s
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (by exact hu)]
    simp only [e1, MeasurableEquiv.neg_apply, neg_neg]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (by exact hu)]

/-- **Theorem 4.4 (Negative-axis spatial lateral density tail asymptotics,
`main.tex`, line 572)**: spatial asymptotic $\pi_-(u) \asymp (-u)^{-\kappa_-} e^{\gamma_- u}$ as
$u \to -\infty$ across all three negative-axis regimes $r_- > r_-^\star$, $r_- = r_-^\star$, and
$r_- < r_-^\star$. -/
theorem stationary_lateral_density_tail_neg {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos : Measure ℝ} [IsFiniteMeasure πPos] {piNeg : ℝ → ℝ}
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hpiNeg_meas : Measurable piNeg)
    (hpiNeg_nonneg : ∀ u : ℝ, 0 ≤ piNeg u)
    (hpiNeg_supp : ∀ u > 0, piNeg u = 0)
    (hpiNeg_int : Integrable piNeg volume)
    (hpiNeg_smooth : ContDiffOn ℝ 1 piNeg (Iio 0))
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u)))) :
    let γ := tailDecayRateNeg rNeg mu1 mu2
    let κ := tailPolyExponentNeg rNeg mu1 mu2
    ∃ C_neg : ℝ, 0 < C_neg ∧
      Tendsto (fun u : ℝ ↦ (-u) ^ κ * Real.exp (-γ * u) * piNeg u) atBot (𝓝 C_neg) ∧
      (piNeg =Θ[atBot] fun u : ℝ ↦ (-u) ^ (-κ) * Real.exp (γ * u)) := by
  intro γ κ
  let πMeasure' := πMeasure.map (fun p : ℝ × ℝ ↦ (-p.1, p.2))
  let πNeg' := πPos.map Neg.neg
  have hmeas_refl : Measurable (fun p : ℝ × ℝ ↦ (-p.1, p.2)) := by fun_prop
  have : IsProbabilityMeasure πMeasure' :=
    ⟨by rw [Measure.map_apply hmeas_refl MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp' : ∀ᵐ p ∂πMeasure', p ∈ upperHalfPlane2D :=
    (ae_map_iff hmeas_refl.aemeasurable
      (p := fun p : ℝ × ℝ ↦ p ∈ upperHalfPlane2D)
      (isClosed_le continuous_const continuous_snd).measurableSet).mpr hsupp
  have hsuppNeg' : ∀ᵐ u ∂πNeg', u ∈ negAxis :=
    (ae_map_iff measurable_neg.aemeasurable (p := fun u : ℝ ↦ u ∈ negAxis) measurableSet_Iic).mpr
      (hsuppPos.mono fun u (hu : 0 ≤ u) ↦ neg_nonpos.mpr hu)
  have hbar' := isBasicAdjointMeasureTriple_reflect_horiz hbar
  rw [volume_withDensity_map_neg hpiNeg_meas] at hbar'
  obtain ⟨_, _, _, _, _, hγ1, hκ1, _⟩ := reflect_horiz_tail_params rPos rNeg mu1 mu2
  obtain ⟨C_neg, hC_pos, htend, htheta⟩ := stationary_lateral_density_tail_pos
    (piPos := fun u ↦ piNeg (-u))
    (isRecurrent_reflect_horiz hrec) hsupp' hsuppNeg'
    (hpiNeg_meas.comp measurable_neg)
    (fun u ↦ hpiNeg_nonneg (-u))
    (fun u hu ↦ hpiNeg_supp (-u) (neg_pos.mpr hu))
    (hpiNeg_int.comp_neg)
    (hpiNeg_smooth.comp contDiff_neg.contDiffOn fun u (hu : 0 < u) ↦ neg_neg_of_pos hu)
    hbar'
  rw [hγ1, hκ1] at htend htheta
  have htend_bot : Tendsto (fun u : ℝ ↦ (-u) ^ κ * Real.exp (-γ * u) * piNeg u)
      atBot (𝓝 C_neg) :=
    (htend.comp Filter.tendsto_neg_atBot_atTop).congr fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [neg_neg, show γ * -u = -γ * u by ring]
  have htheta_bot : piNeg =Θ[atBot] fun u : ℝ ↦ (-u) ^ (-κ) * Real.exp (γ * u) := by
    have hcomp := htheta.comp_tendsto Filter.tendsto_neg_atBot_atTop
    refine ⟨hcomp.1.congr' (Eventually.of_forall fun u ↦ by dsimp; rw [neg_neg])
        (Eventually.of_forall fun u ↦ by dsimp; rw [show -γ * -u = γ * u by ring]),
      hcomp.2.congr' (Eventually.of_forall fun u ↦ by dsimp; rw [show -γ * -u = γ * u by ring])
        (Eventually.of_forall fun u ↦ by dsimp; rw [neg_neg])⟩
  exact ⟨C_neg, hC_pos, htend_bot, htheta_bot⟩

/-- Doubly critical symmetric model on BOTH positive and negative axes (`main.tex`, line 603). -/
theorem symmetric_is_doubly_critical_both_axes :
    tailDecayRatePos (-1) 0 (-1) = 1 ∧
    tailPolyExponentPos (-1) 0 (-1) = 1 / 2 ∧
    tailDecayRateNeg 1 0 (-1) = 1 ∧
    tailPolyExponentNeg 1 0 (-1) = 1 / 2 := by
  obtain ⟨_, hneg, hdPos, hePos⟩ := symmetric_is_doubly_critical
  refine ⟨hdPos, hePos, ?_, ?_⟩
  · simp [tailDecayRateNeg, hneg]
  · simp [tailPolyExponentNeg, hneg]

end SpatialTailAsymptotics

end Papers.arxiv_2604_27951
