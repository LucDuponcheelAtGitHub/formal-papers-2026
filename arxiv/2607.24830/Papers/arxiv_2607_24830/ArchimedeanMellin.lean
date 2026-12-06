module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24830.WeilForm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Archimedean Mellin Transform and Double-Pole Universality

Formalizes the improper Mellin cosine transform, the emergence of `γ` from `Γ'(2) = 1 - γ` in
the archimedean pseudodifferential symbol, the Mellin identity
`M[Λ_L^(ν)](s) = -Γ(s) 2^{-s} ζ(s + 2, ν)` on `-1 < Re s < 0`, and the double-pole residue theorem
at `s = -1` (`arXiv:2607.24830v3`, Section 3.1 Steps 2–3 and Section 3.2 Result R2 / Theorem 2).
-/

public section

namespace Papers.arxiv_2607_24830

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Topology

/-! ### Improper Mellin cosine transform and birth of Euler–Mascheroni `γ` -/

section MellinCosine

/-- Analytic continuation `Γ(s) cos(π s / 2) ξ^{-s}` of `∫₀^∞ t^{s - 1} cos(ξ t) dt`. -/
noncomputable def mellinCosineIntegral (s ξ : ℝ) : ℝ :=
  Real.Gamma s * Real.cos (Real.pi * s / 2) * ξ ^ (-s)

/-- Definitional unfolding of `mellinCosineIntegral`. -/
theorem mellinCosineIntegral_def (s ξ : ℝ) :
    mellinCosineIntegral s ξ = Real.Gamma s * Real.cos (Real.pi * s / 2) * ξ ^ (-s) := by rfl

/-- Pointwise evaluation of `mellinCosineIntegral`. -/
@[simp, grind =]
theorem mellinCosineIntegral_apply (s ξ : ℝ) :
    mellinCosineIntegral s ξ = Real.Gamma s * Real.cos (Real.pi * s / 2) * ξ ^ (-s) := by rfl

/-- Improper Mellin cosine integral: for `0 < s < 1` and `ξ > 0`,
`∫_{0}^{R} t^{s - 1} cos(ξ t) dt → Γ(s) cos(π s / 2) ξ^{-s}` as `R → ∞`. -/
theorem tendsto_integral_rpow_mul_cos_Ioc {s ξ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hξ : 0 < ξ) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc 0 R, t ^ (s - 1) * Real.cos (ξ * t))
      Filter.atTop (𝓝 (mellinCosineIntegral s ξ)) := by
  have h := Real.tendsto_integral_rpow_mul_cos_sub_Ioc (p := -s) (x := ξ) (θ := 0)
    (by linarith) (by linarith) hξ.ne'
  rw [show |ξ| ^ (-s) * Real.Gamma (-(-s)) * Real.cos (Real.pi * (-s) / 2 + Real.sign ξ * 0) =
      mellinCosineIntegral s ξ by
    rw [abs_of_pos hξ, neg_neg, mul_zero, add_zero,
      show Real.pi * (-s) / 2 = -(Real.pi * s / 2) by ring, Real.cos_neg,
      mellinCosineIntegral_apply]; ring] at h
  exact h.congr' (Eventually.of_forall fun R ↦ setIntegral_congr_fun measurableSet_Ioc
    fun u _ ↦ by rw [show -(-s) - 1 = s - 1 by ring, show u * ξ - 0 = ξ * u by ring])

/-- Differentiating `s ↦ Γ(s) cos(π s / 2) ξ^{-s}` at `s = 2` yields `(log ξ + γ - 1) / ξ ^ 2`. -/
theorem hasDerivAt_mellinCosineIntegral_two {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun s : ℝ ↦ mellinCosineIntegral s ξ)
      ((Real.log ξ + Real.eulerMascheroniConstant - 1) / ξ ^ 2) 2 := by
  have hΓ : HasDerivAt Real.Gamma (1 - Real.eulerMascheroniConstant) 2 := by
    simpa [harmonic, show (1 : ℝ) + 1 = 2 by norm_num, sub_eq_add_neg, add_comm] using
      Real.hasDerivAt_Gamma_nat 1
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s / 2)) 0 2 := by
    have hc := ((hasDerivAt_id' (2 : ℝ)).const_mul (Real.pi / 2)).cos
    rw [show Real.pi / 2 * 2 = Real.pi by ring, Real.sin_pi, neg_zero, zero_mul] at hc
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ congrArg Real.cos (by ring))
  have hrpow : HasDerivAt (fun s : ℝ ↦ ξ ^ (-s)) (-(Real.log ξ) / ξ ^ 2) 2 := by
    have he := ((hasDerivAt_id' (2 : ℝ)).const_mul (-Real.log ξ)).exp
    rw [show -Real.log ξ * 2 = -(2 : ℝ) * Real.log ξ by ring, ← Real.log_rpow hξ,
      Real.exp_log (Real.rpow_pos_of_pos hξ _), Real.rpow_neg hξ.le,
      show ξ ^ (2 : ℝ) = ξ ^ 2 by norm_num] at he
    exact (he.congr_deriv (by rw [inv_eq_one_div]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        change ξ ^ (-s) = Real.exp (-Real.log ξ * s)
        rw [Real.rpow_def_of_pos hξ, neg_mul, mul_neg])
  refine (((hΓ.mul hcos).mul hrpow).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [mellinCosineIntegral_apply, mul_assoc])
  change ((1 - Real.eulerMascheroniConstant) * Real.cos (Real.pi * 2 / 2) + Real.Gamma 2 * 0) *
      ξ ^ (-(2 : ℝ)) + (Real.Gamma 2 * Real.cos (Real.pi * 2 / 2)) * (-Real.log ξ / ξ ^ 2) =
    (Real.log ξ + Real.eulerMascheroniConstant - 1) / ξ ^ 2
  rw [Real.Gamma_two, show Real.pi * 2 / 2 = Real.pi by ring, Real.cos_pi,
    Real.rpow_neg hξ.le, show ξ ^ (2 : ℝ) = ξ ^ 2 by norm_num, inv_eq_one_div]; ring

/-- Archimedean pseudodifferential symbol `σ(ξ) = log |ξ| + (γ - 1)`. -/
noncomputable def archSymbol (ξ : ℝ) : ℝ :=
  Real.log |ξ| + (Real.eulerMascheroniConstant - 1)

/-- Definitional unfolding of `archSymbol`. -/
theorem archSymbol_def (ξ : ℝ) :
    archSymbol ξ = Real.log |ξ| + (Real.eulerMascheroniConstant - 1) := by rfl

/-- Pointwise evaluation of `archSymbol`. -/
@[simp, grind =]
theorem archSymbol_apply (ξ : ℝ) :
    archSymbol ξ = Real.log |ξ| + (Real.eulerMascheroniConstant - 1) := by rfl

/-- Evaluation of `archSymbol` for `0 < ξ`. -/
theorem archSymbol_of_pos {ξ : ℝ} (hξ : 0 < ξ) :
    archSymbol ξ = Real.log ξ + (Real.eulerMascheroniConstant - 1) := by
  rw [archSymbol_apply, abs_of_pos hξ]

/-- Multiplying the differentiated Mellin cosine symbol by `ξ ^ 2` yields `archSymbol ξ`. -/
theorem mul_sq_deriv_mellinCosineIntegral_two {ξ : ℝ} (hξ : 0 < ξ) :
    ξ ^ 2 * ((Real.log ξ + Real.eulerMascheroniConstant - 1) / ξ ^ 2) = archSymbol ξ := by
  rw [archSymbol_of_pos hξ, mul_div_cancel₀ _ (sq_pos_of_pos hξ).ne']; ring

end MellinCosine

/-! ### Hurwitz zeta function for arbitrary positive real shifts -/

section HurwitzZetaReal

/-- Analytic continuation of `ζ(s, ν)` for real shift `ν`, defined by shifting `ν` into `(0, 1]`
via `m = ⌈ν⌉₊ - 1` and `ν₀ = ν - m`. -/
noncomputable def hurwitzZetaReal (ν : ℝ) (s : ℂ) : ℂ :=
  let m : ℕ := Nat.ceil ν - 1; let ν₀ : ℝ := ν - (m : ℝ)
  HurwitzZeta.hurwitzZeta (ν₀ : UnitAddCircle) s -
    ∑ k ∈ Finset.range m, ((k : ℂ) + (ν₀ : ℂ)) ^ (-s)

/-- Definitional unfolding of `hurwitzZetaReal`. -/
theorem hurwitzZetaReal_def (ν : ℝ) (s : ℂ) :
    hurwitzZetaReal ν s =
      let m : ℕ := Nat.ceil ν - 1; let ν₀ : ℝ := ν - (m : ℝ)
      HurwitzZeta.hurwitzZeta (ν₀ : UnitAddCircle) s -
        ∑ k ∈ Finset.range m, ((k : ℂ) + (ν₀ : ℂ)) ^ (-s) := by rfl

/-- Pointwise evaluation of `hurwitzZetaReal`. -/
theorem hurwitzZetaReal_apply (ν : ℝ) (s : ℂ) :
    hurwitzZetaReal ν s =
      HurwitzZeta.hurwitzZeta ((ν - ((Nat.ceil ν - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) s -
        ∑ k ∈ Finset.range (Nat.ceil ν - 1),
          ((k : ℂ) + (ν : ℂ) - ((Nat.ceil ν - 1 : ℕ) : ℂ)) ^ (-s) := by
  rw [hurwitzZetaReal_def]; dsimp only; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rw [← add_sub_assoc]

private lemma shift_pos_le_one {ν : ℝ} (hν : 0 < ν) :
    0 < ν - ((Nat.ceil ν - 1 : ℕ) : ℝ) ∧ ν - ((Nat.ceil ν - 1 : ℕ) : ℝ) ≤ 1 := by
  rw [Nat.cast_sub (Nat.ceil_pos.mpr hν), Nat.cast_one]
  exact ⟨by linarith [Nat.ceil_lt_add_one hν.le], by linarith [Nat.le_ceil ν]⟩

/-- Dirichlet series representation of `hurwitzZetaReal ν s` for `ν > 0` and `1 < s.re`. -/
theorem hasSum_hurwitzZetaReal {ν : ℝ} (hν : 0 < ν) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (ν : ℂ)) ^ s) (hurwitzZetaReal ν s) := by
  set m : ℕ := Nat.ceil ν - 1; set ν₀ : ℝ := ν - (m : ℝ)
  obtain ⟨hν₀_pos, hν₀_le⟩ := shift_pos_le_one hν
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / ((n : ℂ) + (ν₀ : ℂ)) ^ s) m).mpr
    (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hν₀_pos.le, hν₀_le⟩ hs)
  rw [show HurwitzZeta.hurwitzZeta (ν₀ : UnitAddCircle) s -
      ∑ k ∈ Finset.range m, 1 / ((k : ℂ) + (ν₀ : ℂ)) ^ s = hurwitzZetaReal ν s by
    rw [hurwitzZetaReal_apply]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Complex.cpow_neg, one_div]; congr 2; dsimp [ν₀, m]; push_cast; ring] at hshift
  exact hshift.congr_fun fun n ↦ by
    rw [show ((n + m : ℕ) : ℂ) + (ν₀ : ℂ) = (n : ℂ) + (ν : ℂ) by dsimp [ν₀]; push_cast; ring]

/-- For `ν > 0`, `hurwitzZetaReal ν` is complex-differentiable away from `s = 1`. -/
theorem differentiableAt_hurwitzZetaReal {ν : ℝ} (hν : 0 < ν) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (hurwitzZetaReal ν) s := by
  set m : ℕ := Nat.ceil ν - 1; set ν₀ : ℝ := ν - (m : ℝ)
  obtain ⟨hν₀_pos, _⟩ := shift_pos_le_one hν
  have hd2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑ k ∈ Finset.range m, ((k : ℂ) + (ν : ℂ) - (m : ℂ)) ^ (-w)) s :=
    DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_cpow differentiableAt_id.neg
      (Or.inl (by
        rw [show (k : ℂ) + (ν : ℂ) - (m : ℂ) = (((k : ℝ) + ν₀ : ℝ) : ℂ) by
          dsimp [ν₀]; push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by positivity)))
  exact ((HurwitzZeta.differentiableAt_hurwitzZeta (ν₀ : UnitAddCircle) hs).sub
    hd2).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ hurwitzZetaReal_apply ν w)

private lemma real_gauss_digamma_hasSum {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + a) - 1 / ((n : ℝ) + 1))
      (-(Real.digamma a + Real.eulerMascheroniConstant)) := by
  have hnonpole : ∀ m : ℕ, (a : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs := Complex.hasSum_re (Complex.summable_gaussSeries (a : ℂ)).hasSum
  have heq := congrArg Complex.re (Complex.digamma_eq_gaussSeries hnonpole)
  simp only [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re] at heq
  rw [show (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((a : ℂ) + n))).re =
    Real.digamma a + Real.eulerMascheroniConstant by linarith] at hs
  exact hs.neg.congr_fun fun n ↦ by
    rw [show 1 / ((n : ℂ) + 1) - 1 / ((a : ℂ) + n) =
      (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + a) : ℝ)) : ℂ) by push_cast; ring,
      Complex.ofReal_re, neg_sub]

private lemma tendsto_hurwitzZeta_sub_one_div_of_pos_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Filter.Tendsto (fun s : ℂ ↦ HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1))
      (𝓝[≠] 1) (𝓝 (-Real.digamma a : ℂ)) := by
  have hL : Filter.Tendsto
      (fun s : ℂ ↦ HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - 1 / (s - 1)) (𝓝[≠] 1)
      (𝓝 (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 1 - HurwitzZeta.hurwitzZeta 0 1 +
        Real.eulerMascheroniConstant)) :=
    (((HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta (a : UnitAddCircle) 0 1
      ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))).add
      tendsto_riemannZeta_sub_one_div).congr'
      (Eventually.of_forall fun s ↦ by rw [HurwitzZeta.hurwitzZeta_zero]; ring)
  have h_ofReal : Filter.Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
          exact mt (by simp [← Complex.ofReal_one] : _ → _) hσ.ne')
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 1 / a ^ 2 + 1 else 2 / (n : ℝ) ^ 2
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2).congr
      fun k ↦ by simp [u, div_eq_mul_inv]
  have h_tsum_lim : Filter.Tendsto
      (fun σ : ℝ ↦ ∑' n : ℕ, (1 / ((n : ℝ) + a) ^ σ - 1 / ((n : ℝ) + 1) ^ σ))
      (𝓝[>] (1 : ℝ)) (𝓝 (-(Real.digamma a + Real.eulerMascheroniConstant))) := by
    refine Tendsto.mono_left ?_ (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT one_lt_two))
    rw [← (real_gauss_digamma_hasSum ha0).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hu (fun n ↦ ?_) ?_
    · have ht : ∀ b : ℝ, 0 < b → Tendsto (fun σ : ℝ ↦ 1 / b ^ σ) (𝓝[Ioo 1 2] 1) (𝓝 (1 / b)) :=
        fun b hb ↦ by
          have hc : Continuous fun σ : ℝ ↦ 1 / b ^ σ := continuous_const.div
            (continuous_const.rpow continuous_id fun _ ↦ Or.inl hb.ne')
            fun σ ↦ (Real.rpow_pos_of_pos hb σ).ne'
          simpa only [Real.rpow_one] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      exact (ht _ (by positivity)).sub (ht _ (by positivity))
    · filter_upwards [self_mem_nhdsWithin] with σ ⟨hσ1, hσ2⟩ n
      rw [Real.norm_eq_abs]
      rcases n with _ | n
      · simp only [CharP.cast_eq_zero, zero_add, Real.one_rpow, div_one, ↓reduceIte, u]
        have hdiv := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ha0)
          (by simpa using Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hσ2.le : a ^ 2 ≤ a ^ σ)
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg ha0.le σ)), abs_one]
          linarith)
      · set m : ℕ := n + 1; have hm : (0 : ℝ) < m := by positivity
        have hmvt := (convex_Icc ((m : ℝ) + a) ((m : ℝ) + 1)
          ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ ↦ x ^ (-σ))
          (f' := fun x ↦ -σ * x ^ (-σ - 1)) (C := 2 / (m : ℝ) ^ 2)
          (fun x hx ↦ (Real.hasDerivAt_rpow_const
            (Or.inl (by linarith [hx.1] : x ≠ 0))).hasDerivWithinAt)
          (fun x hx ↦ by
            have hx1 : (1 : ℝ) ≤ x := by
              linarith [hx.1, show (1 : ℝ) ≤ m from by exact_mod_cast Nat.succ_pos n]
            have hp : x ^ (-σ - 1) ≤ 1 / (m : ℝ) ^ 2 :=
              ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -σ - 1 ≤ (-2 : ℝ))).trans
                (Real.rpow_le_rpow_of_nonpos hm (by linarith [hx.1] : (m : ℝ) ≤ x)
                  (by norm_num : (-2 : ℝ) ≤ 0))).trans_eq (by
                rw [Real.rpow_neg hm.le, show (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 by norm_num,
                  one_div])
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith),
              abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
            exact (mul_le_mul hσ2.le hp (Real.rpow_nonneg (by linarith) _) zero_le_two).trans_eq
              (by ring))
          (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
        rw [show u m = 2 / (m : ℝ) ^ 2 by simp [u],
          show 1 / ((m : ℝ) + a) ^ σ - 1 / ((m : ℝ) + 1) ^ σ =
            ((m : ℝ) + a) ^ (-σ) - ((m : ℝ) + 1) ^ (-σ) by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), one_div, one_div],
          ← Real.norm_eq_abs, norm_sub_rev]
        exact hmvt.trans ((mul_le_mul_of_nonneg_left (by
          rw [Real.norm_eq_abs, show ((m : ℝ) + 1) - ((m : ℝ) + a) = 1 - a by ring,
            abs_of_nonneg (by linarith)]; linarith) (by positivity)).trans_eq (mul_one _))
  have h_real_lim : Filter.Tendsto
      (fun σ : ℝ ↦ HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (σ : ℂ) - 1 / ((σ : ℂ) - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (-Real.digamma a : ℂ)) := by
    have hsum := ((Complex.continuous_ofReal.tendsto _).comp h_tsum_lim).add
      (tendsto_riemannZeta_sub_one_div.comp h_ofReal)
    rw [show ((-(Real.digamma a + Real.eulerMascheroniConstant) : ℝ) : ℂ) +
        (Real.eulerMascheroniConstant : ℂ) = (-Real.digamma a : ℂ) by push_cast; ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
    have h1_sum := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hσ_re
    rw [AddCircle.coe_period 1, HurwitzZeta.hurwitzZeta_zero] at h1_sum
    have hsub := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha0.le, ha1⟩ hσ_re).sub h1_sum
    have htsum : ((∑' n : ℕ, (1 / ((n : ℝ) + a) ^ σ - 1 / ((n : ℝ) + 1) ^ σ) : ℝ) : ℂ) =
        HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (σ : ℂ) - riemannZeta (σ : ℂ) := by
      rw [← hsub.tsum_eq, Complex.ofReal_tsum]
      exact tsum_congr fun n ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_add, ← Complex.ofReal_cpow (by positivity),
          ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div, ← Complex.ofReal_div,
          ← Complex.ofReal_sub]
    simp only [Function.comp_apply]; rw [htsum]; ring
  rwa [tendsto_nhds_unique (hL.comp h_ofReal) h_real_lim] at hL

/-- Laurent constant term of `hurwitzZetaReal ν` at `s = 1`:
`lim_{s → 1} (ζ(s, ν) - 1 / (s - 1)) = -ψ(ν)` for every `ν > 0`. -/
theorem tendsto_hurwitzZetaReal_sub_one_div {ν : ℝ} (hν : 0 < ν) :
    Filter.Tendsto (fun s : ℂ ↦ hurwitzZetaReal ν s - 1 / (s - 1)) (𝓝[≠] 1)
      (𝓝 (-Real.digamma ν : ℂ)) := by
  set m : ℕ := Nat.ceil ν - 1; set ν₀ : ℝ := ν - (m : ℝ)
  obtain ⟨hν₀_pos, hν₀_le⟩ := shift_pos_le_one hν
  have hsum_tendsto : Filter.Tendsto
      (fun s : ℂ ↦ ∑ k ∈ Finset.range m, ((k : ℂ) + (ν : ℂ) - (m : ℂ)) ^ (-s))
      (𝓝[≠] 1) (𝓝 (∑ k ∈ Finset.range m, ((k : ℂ) + (ν : ℂ) - (m : ℂ)) ^ (-(1 : ℂ)))) := by
    refine tendsto_finsetSum (Finset.range m) fun k _ ↦ ?_
    have heq : (k : ℂ) + (ν : ℂ) - (m : ℂ) = (((k : ℝ) + ν₀ : ℝ) : ℂ) := by
      dsimp [ν₀]; push_cast; ring
    have hcont : Continuous fun s : ℂ ↦ (((k : ℝ) + ν₀ : ℝ) : ℂ) ^ (-s) :=
      Continuous.const_cpow continuous_neg (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
    simpa [heq] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hcomb := (tendsto_hurwitzZeta_sub_one_div_of_pos_le_one hν₀_pos hν₀_le).sub hsum_tendsto
  have hdig : Real.digamma ν = Real.digamma ν₀ + ∑ k ∈ Finset.range m, (ν₀ + k)⁻¹ := by
    simpa [ν₀, sub_add_cancel] using Real.digamma_apply_add_nat (x := ν₀)
      (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) m
  rw [show (-Real.digamma ν₀ : ℂ) -
      ∑ k ∈ Finset.range m, ((k : ℂ) + (ν : ℂ) - (m : ℂ)) ^ (-(1 : ℂ)) =
      (-Real.digamma ν : ℂ) by
    rw [hdig, show ∑ k ∈ Finset.range m, ((k : ℂ) + (ν : ℂ) - (m : ℂ)) ^ (-(1 : ℂ)) =
        ((∑ k ∈ Finset.range m, (ν₀ + k)⁻¹ : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.cpow_neg, Complex.cpow_one,
          show (k : ℂ) + (ν : ℂ) - (m : ℂ) = ((ν₀ + k : ℝ) : ℂ) by dsimp [ν₀]; push_cast; ring,
          ← Complex.ofReal_inv]]
    push_cast; ring] at hcomb
  exact hcomb.congr' (Eventually.of_forall fun s ↦ by
    dsimp only; rw [hurwitzZetaReal_apply]; ring)

end HurwitzZetaReal

/-! ### Mellin transform of `lambdaL ν` and double-pole universality at `s = -1` -/

section MellinDoublePole

/-- The Mellin transform `M[Λ_L^(ν)](s) = -Γ(s) 2^{-s} ζ(s + 2, ν)` of `lambdaL ν`. -/
noncomputable def mellinArchPiece (ν : ℝ) (s : ℂ) : ℂ :=
  -Complex.Gamma s * (2 : ℂ) ^ (-s) * hurwitzZetaReal ν (s + 2)

/-- Definitional unfolding of `mellinArchPiece`. -/
theorem mellinArchPiece_def (ν : ℝ) (s : ℂ) :
    mellinArchPiece ν s = -Complex.Gamma s * (2 : ℂ) ^ (-s) * hurwitzZetaReal ν (s + 2) := by rfl

/-- Pointwise evaluation of `mellinArchPiece`. -/
@[simp, grind =]
theorem mellinArchPiece_apply (ν : ℝ) (s : ℂ) :
    mellinArchPiece ν s = -Complex.Gamma s * (2 : ℂ) ^ (-s) * hurwitzZetaReal ν (s + 2) := by rfl

private lemma one_sub_cexp_neg_ofReal (a t : ℝ) :
    1 - Complex.exp (-(a : ℂ) * (t : ℂ)) = ((1 - Real.exp (-a * t) : ℝ) : ℂ) := by
  rw [show -(a : ℂ) * (t : ℂ) = ((-a * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  push_cast; rfl

private lemma integrableOn_cpow_mul_one_sub_exp_Ioi {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (1 - Complex.exp (-(a : ℂ) * (t : ℂ))))
      (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ),
        ‖(t : ℂ) ^ (s - 1) * (1 - Complex.exp (-(a : ℂ) * (t : ℂ)))‖ ≤
          a ^ ((1 - s.re) / 2) * (∫ t in Set.Ioc (0 : ℝ) 1, t ^ ((s.re - 1) / 2)) +
            a ^ ((-s.re) / 2) * (∫ t in Set.Ioi (1 : ℝ), t ^ (s.re / 2 - 1)) := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * (1 - Complex.exp (-(a : ℂ) * (t : ℂ)))
  let θ₁ : ℝ := (1 - s.re) / 2; let θ₂ : ℝ := (-s.re) / 2
  have hbd : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ t : ℝ, 0 < t → ‖g t‖ ≤ a ^ θ * t ^ (s.re - 1 + θ) := by
    intro θ hθ0 hθ1 t ht
    have h1e : 0 ≤ 1 - Real.exp (-a * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [show ‖g t‖ = t ^ (s.re - 1) * (1 - Real.exp (-a * t)) by
      dsimp [g]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
        Complex.one_re, one_sub_cexp_neg_ofReal, Complex.norm_real, Real.norm_of_nonneg h1e]]
    have h1 : 1 - Real.exp (-a * t) ≤ a ^ θ * t ^ θ := by
      rw [← Real.mul_rpow ha.le ht.le, show -a * t = -(a * t) by ring]
      rcases le_total (a * t) 1 with h | h
      · exact (by linarith [Real.add_one_le_exp (-(a * t))] :
          1 - Real.exp (-(a * t)) ≤ a * t).trans
          (Real.self_le_rpow_of_le_one (by positivity) h hθ1)
      · exact (by linarith [Real.exp_nonneg (-(a * t))] :
          1 - Real.exp (-(a * t)) ≤ 1).trans (Real.one_le_rpow h hθ0)
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add ht])
  have hcont : ContinuousOn g (Set.Ioi 0) := fun t (ht : 0 < t) ↦
    ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.ne')).mul
      (Continuous.continuousAt (by fun_prop))).continuousWithinAt
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint1 : IntegrableOn (fun t : ℝ ↦ a ^ θ₁ * t ^ ((s.re - 1) / 2)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (a ^ θ₁))
  have hint2 : IntegrableOn (fun t : ℝ ↦ a ^ θ₂ * t ^ (s.re / 2 - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (a ^ θ₂)
  have hb1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ a ^ θ₁ * t ^ ((s.re - 1) / 2) := fun t ⟨ht, _⟩ ↦
    by simpa [show s.re - 1 + θ₁ = (s.re - 1) / 2 by dsimp [θ₁]; ring] using
      hbd θ₁ (by dsimp [θ₁]; linarith) (by dsimp [θ₁]; linarith) t ht
  have hb2 : ∀ t ∈ Set.Ioi (1 : ℝ), ‖g t‖ ≤ a ^ θ₂ * t ^ (s.re / 2 - 1) := fun t (ht : 1 < t) ↦
    by simpa [show s.re - 1 + θ₂ = s.re / 2 - 1 by dsimp [θ₂]; ring] using
      hbd θ₂ (by dsimp [θ₂]; linarith) (by dsimp [θ₂]; linarith) t (zero_lt_one.trans ht)
  have hg1 : IntegrableOn g (Set.Ioc 0 1) := hint1.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hb1 t ht)
  have hg2 : IntegrableOn g (Set.Ioi 1) := hint2.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi h01))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hb2 t ht)
  refine ⟨Set.Ioc_union_Ioi_eq_Ioi h01 ▸ hg1.union hg2, ?_⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi h01,
    setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl 1)) measurableSet_Ioi hg1.norm hg2.norm]
  exact add_le_add
    (by rw [← integral_const_mul]; exact setIntegral_mono_on hg1.norm hint1 measurableSet_Ioc hb1)
    (by rw [← integral_const_mul]; exact setIntegral_mono_on hg2.norm hint2 measurableSet_Ioi hb2)

private lemma integral_cpow_mul_one_sub_exp_Ioi {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (1 - Complex.exp (-(c : ℂ) * (t : ℂ))) =
      -Complex.Gamma s * (c : ℂ) ^ (-s) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs1
  let u : ℝ → ℂ := fun t ↦ 1 - Complex.exp (-(c : ℂ) * (t : ℂ))
  let u' : ℝ → ℂ := fun t ↦ (c : ℂ) * Complex.exp (-(c : ℂ) * (t : ℂ))
  let v : ℝ → ℂ := fun t ↦ (t : ℂ) ^ s / s; let v' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1)
  have hu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t _ ↦
    ((hasDerivAt_const t (1 : ℂ)).sub (HasDerivAt.cexp (by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-(c : ℂ))))).congr_deriv
      (by dsimp [u']; ring)
  have hv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' t) t := fun t (ht : 0 < t) ↦
    (((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr ht)).hasDerivAt.comp_ofReal).div_const s).congr_deriv
      (by dsimp [v']; field_simp [hs_ne])
  have huv' : IntegrableOn (u * v') (Set.Ioi 0) :=
    (integrableOn_cpow_mul_one_sub_exp_Ioi hc hs0 hs1).1.congr_fun
      (fun t _ ↦ by simp only [Pi.mul_apply, u, v']; ring) measurableSet_Ioi
  have hs1_re : 0 < (s + 1).re := by simp; linarith
  have hu'v_base : IntegrableOn (fun t : ℝ ↦ ((c : ℂ) / s) * ((t : ℂ) ^ (s + 1 - 1) *
      Complex.exp (-((t : ℂ) ^ ((1 : ℝ) : ℂ)) * (c : ℂ)))) (Set.Ioi 0) :=
    (Complex.integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi zero_lt_one hs1_re
      (by simpa using hc : 0 < (c : ℂ).re)).const_mul ((c : ℂ) / s)
  have hu'v : IntegrableOn (u' * v) (Set.Ioi 0) := hu'v_base.congr_fun (fun t _ ↦ by
    simp only [Pi.mul_apply, u', v]
    rw [show (s + 1 : ℂ) - 1 = s by ring, Complex.ofReal_one, Complex.cpow_one,
      show -(t : ℂ) * (c : ℂ) = -(c : ℂ) * (t : ℂ) by ring]; ring) measurableSet_Ioi
  have hnorm_uv : ∀ t : ℝ, 0 < t →
      ‖(u * v) t‖ = (1 - Real.exp (-c * t)) * (t ^ s.re / ‖s‖) := fun t ht ↦ by
    have h1e : 0 ≤ 1 - Real.exp (-c * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    simp only [Pi.mul_apply, u, v, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      one_sub_cexp_neg_ofReal, Complex.norm_real, Real.norm_of_nonneg h1e]
  have h_zero : Filter.Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 (s.re + 1)
      (Or.inr (by linarith : 0 ≤ s.re + 1))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [Real.zero_rpow (by linarith : s.re + 1 ≠ 0)] at hp
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using hp.const_mul (c / ‖s‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hnorm_uv t ht]
    exact (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-c * t)] : 1 - Real.exp (-c * t) ≤ c * t)
      (by positivity)).trans_eq (by
      rw [show (c * t) * (t ^ s.re / ‖s‖) = (c / ‖s‖) * (t ^ s.re * t ^ (1 : ℝ)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add ht])
  have h_infty : Filter.Tendsto (u * v) Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (by simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -s.re)).const_mul (2 / ‖s‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [hnorm_uv t ht]
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-c * t)] :
      1 - Real.exp (-c * t) ≤ 2) (by positivity)).trans_eq (by ring)
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have hint_u'v : ∫ t in Set.Ioi (0 : ℝ), u' t * v t =
      ((c : ℂ) / s) * (Complex.Gamma (s + 1) * (c : ℂ) ^ (-s - 1)) := by
    have hcalc := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi zero_lt_one
      hs1_re (by simpa using hc : 0 < (c : ℂ).re)
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), u' t * v t = ((c : ℂ) / s) * ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((s + 1) - 1) * Complex.exp (-((t : ℂ) ^ ((1 : ℝ) : ℂ)) * (c : ℂ)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp [u', v]; rw [show (s + 1 : ℂ) - 1 = s by ring, Complex.cpow_one,
          show -(t : ℂ) * (c : ℂ) = -(c : ℂ) * (t : ℂ) by ring]; ring
    rw [hcongr, hcalc, Complex.ofReal_one, inv_one, one_mul, div_one, div_one,
      show -(s + 1) = -s - 1 by ring]
  have hcpow : (c : ℂ) * (c : ℂ) ^ (-s - 1) = (c : ℂ) ^ (-s) := by
    simpa using (Complex.cpow_add (1 : ℂ) (-s - 1) (Complex.ofReal_ne_zero.mpr hc.ne')).symm
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by dsimp [u, v']; ring :
      ∀ t ∈ Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (1 - Complex.exp (-(c : ℂ) * (t : ℂ))) =
        u t * v' t), hibp, sub_self, zero_sub, hint_u'v, Complex.Gamma_add_one s hs_ne,
    show -(((c : ℂ) / s) * (s * Complex.Gamma s * (c : ℂ) ^ (-s - 1))) =
      -Complex.Gamma s * ((c : ℂ) * (c : ℂ) ^ (-s - 1)) by field_simp [hs_ne], hcpow]

private lemma summable_inv_add_rpow {ν p : ℝ} (hν : 0 < ν) (hp : 1 < p) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + ν) ^ p := by
  have h1 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  rw [← summable_nat_add_iff 1]
  refine h1.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos p)
    (Real.rpow_le_rpow hn_pos.le (by linarith) (by positivity))

/-- Archimedean Mellin transform identity: for `ν > 0` and `-1 < Re s < 0`, `t ↦ (lambdaL ν t : ℂ)`
is Mellin-convergent at `s` with Mellin transform `-Γ(s) 2^{-s} ζ(s + 2, ν)`. -/
theorem hasMellin_lambdaL {ν : ℝ} (hν : 0 < ν) {s : ℂ} (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    HasMellin (fun t : ℝ ↦ (lambdaL ν t : ℂ)) s (mellinArchPiece ν s) := by
  let f : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (s - 1) * (((1 - Real.exp (-2 * ((n : ℝ) + ν) * t)) / ((n : ℝ) + ν) ^ 2 : ℝ) : ℂ)
  have hf_eq : ∀ n t, f n t = (((((n : ℝ) + ν) ^ 2)⁻¹ : ℝ) : ℂ) *
      ((t : ℂ) ^ (s - 1) * (1 - Complex.exp (-((2 * ((n : ℝ) + ν) : ℝ) : ℂ) * (t : ℂ)))) :=
    fun n t ↦ by
      dsimp [f]; rw [show -2 * ((n : ℝ) + ν) * t = -(2 * ((n : ℝ) + ν)) * t by ring,
        Complex.ofReal_div, ← one_sub_cexp_neg_ofReal]; push_cast; ring
  have hf_int : ∀ n : ℕ, IntegrableOn (f n) (Set.Ioi 0) := fun n ↦ by
    have hbase : IntegrableOn (fun t : ℝ ↦ (((((n : ℝ) + ν) ^ 2)⁻¹ : ℝ) : ℂ) *
        ((t : ℂ) ^ (s - 1) * (1 - Complex.exp (-((2 * ((n : ℝ) + ν) : ℝ) : ℂ) * (t : ℂ)))))
        (Set.Ioi 0) :=
      (integrableOn_cpow_mul_one_sub_exp_Ioi (by positivity : 0 < 2 * ((n : ℝ) + ν))
        hs0 hs1).1.const_mul _
    exact hbase.congr_fun (fun t _ ↦ (hf_eq n t).symm) measurableSet_Ioi
  have hf_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖f n t‖ := by
    let θ₁ : ℝ := (1 - s.re) / 2; let θ₂ : ℝ := (-s.re) / 2
    have hlt1 : 1 < 2 - θ₁ := by dsimp [θ₁]; linarith
    have hlt2 : 1 < 2 - θ₂ := by dsimp [θ₂]; linarith
    refine (((summable_inv_add_rpow hν hlt1).mul_left
        (2 ^ θ₁ * ∫ t in Set.Ioc (0 : ℝ) 1, t ^ ((s.re - 1) / 2))).add
      ((summable_inv_add_rpow hν hlt2).mul_left
        (2 ^ θ₂ * ∫ t in Set.Ioi (1 : ℝ), t ^ (s.re / 2 - 1)))).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hnv : 0 < (n : ℝ) + ν := by positivity
    have hbound := (integrableOn_cpow_mul_one_sub_exp_Ioi (by positivity : 0 < 2 * ((n : ℝ) + ν))
      hs0 hs1).2
    simp_rw [fun t : ℝ ↦ show ‖f n t‖ = (((n : ℝ) + ν) ^ 2)⁻¹ *
        ‖(t : ℂ) ^ (s - 1) * (1 - Complex.exp (-((2 * ((n : ℝ) + ν) : ℝ) : ℂ) * (t : ℂ)))‖ by
      rw [hf_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
    have hsplit : ∀ θ I : ℝ, (((n : ℝ) + ν) ^ 2)⁻¹ * ((2 * ((n : ℝ) + ν)) ^ θ * I) =
        2 ^ θ * I * (1 / ((n : ℝ) + ν) ^ (2 - θ)) := fun θ I ↦ by
      rw [Real.mul_rpow zero_le_two hnv.le, inv_eq_one_div,
        ← Real.rpow_natCast ((n : ℝ) + ν) 2,
        show (1 / ((n : ℝ) + ν) ^ ((2 : ℕ) : ℝ)) * (2 ^ θ * ((n : ℝ) + ν) ^ θ * I) =
          2 ^ θ * I * (((n : ℝ) + ν) ^ θ / ((n : ℝ) + ν) ^ ((2 : ℕ) : ℝ)) by ring,
        ← Real.rpow_sub hnv, show θ - (2 : ℕ) = -(2 - θ) by push_cast; ring,
        Real.rpow_neg hnv.le, one_div]
    rw [mul_add, hsplit θ₁ _, hsplit θ₂ _]
  have htsum_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) • (lambdaL ν t : ℂ) = ∑' n : ℕ, f n t := fun t (ht : 0 < t) ↦ by
    rw [smul_eq_mul, lambdaL_apply, Complex.ofReal_tsum, tsum_mul_left]
    exact congrArg _ (tsum_congr fun n ↦ by simp only [abs_of_pos ht])
  have hmellin_conv : MellinConvergent (fun t : ℝ ↦ (lambdaL ν t : ℂ)) s := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (lambdaL ν t : ℂ)) (Set.Ioi 0) :=
      fun t (ht : 0 < t) ↦ ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.ne')).smul
        ((Complex.continuous_ofReal.comp (continuous_lambdaL hν)).continuousAt)).continuousWithinAt
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have hle : (∫⁻ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • (lambdaL ν t : ℂ)‖ₑ) ≤
        ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ := by
      rw [← lintegral_tsum (fun n ↦ (hf_int n).1.eNorm)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [htsum_eq t ht]
      exact eNorm_tsum_le_tsum_eNorm
    refine hle.trans_lt ?_
    have hterm_enorm : (fun n : ℕ ↦ ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ) =
        fun n : ℕ ↦ ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ‖f n t‖) := funext fun n ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_int n)]
    rw [hterm_enorm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hf_sum]
    exact ENNReal.ofReal_lt_top
  refine ⟨hmellin_conv, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi htsum_eq]
  have hterm_int : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), f n t =
      (-Complex.Gamma s * (2 : ℂ) ^ (-s)) * (1 / ((n : ℂ) + (ν : ℂ)) ^ (s + 2)) := fun n ↦ by
    have hnv : 0 < (n : ℝ) + ν := by positivity
    rw [show ∫ t in Set.Ioi (0 : ℝ), f n t = (((((n : ℝ) + ν) ^ 2)⁻¹ : ℝ) : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * (1 - Complex.exp (-((2 * ((n : ℝ) + ν) : ℝ) : ℂ) * (t : ℂ))) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hf_eq n t,
      integral_cpow_mul_one_sub_exp_Ioi (by positivity : 0 < 2 * ((n : ℝ) + ν)) hs0 hs1]
    have hnv_ne : (n : ℂ) + (ν : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hnv.ne'
    rw [show ((2 * ((n : ℝ) + ν) : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * ((n : ℂ) + (ν : ℂ)) ^ (-s) by
        rw [show ((2 * ((n : ℝ) + ν) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * (((n : ℝ) + ν : ℝ) : ℂ) by
          push_cast; rfl, Complex.mul_cpow_ofReal_nonneg zero_le_two hnv.le]; push_cast; rfl,
      show (((((n : ℝ) + ν) ^ 2)⁻¹ : ℝ) : ℂ) *
          (-Complex.Gamma s * ((2 : ℂ) ^ (-s) * ((n : ℂ) + (ν : ℂ)) ^ (-s))) =
        (-Complex.Gamma s * (2 : ℂ) ^ (-s)) *
          (((n : ℂ) + (ν : ℂ)) ^ (-s) / ((n : ℂ) + (ν : ℂ)) ^ 2) by push_cast; ring,
      ← Complex.cpow_natCast ((n : ℂ) + (ν : ℂ)) 2, ← Complex.cpow_sub _ _ hnv_ne,
      show (-s - (2 : ℕ) : ℂ) = -(s + 2) by push_cast; ring,
      Complex.cpow_neg ((n : ℂ) + (ν : ℂ)) (s + 2), one_div]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi 0)) hf_int hf_sum]
  simp_rw [hterm_int, tsum_mul_left]
  rw [(hasSum_hurwitzZetaReal hν (by simpa using by linarith : 1 < (s + 2).re)).tsum_eq,
    mellinArchPiece_apply]

/-- Evaluation of the Mellin transform `mellin (fun t ↦ (lambdaL ν t : ℂ)) s` on `-1 < Re s < 0`. -/
theorem mellin_lambdaL {ν : ℝ} (hν : 0 < ν) {s : ℂ} (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    mellin (fun t : ℝ ↦ (lambdaL ν t : ℂ)) s = mellinArchPiece ν s :=
  (hasMellin_lambdaL hν hs0 hs1).2

private lemma hasDerivAt_mellinArchPrefactor :
    HasDerivAt (fun s : ℂ ↦ -Complex.Gamma (s + 2) / s * (2 : ℂ) ^ (-s))
      (2 - 2 * Real.eulerMascheroniConstant - 2 * Complex.log 2) (-1) := by
  have h1 : HasDerivAt (fun s : ℂ ↦ -Complex.Gamma (s + 2))
      (Real.eulerMascheroniConstant : ℂ) (-1) :=
    ((Complex.hasDerivAt_Gamma_one.comp_of_eq (-1 : ℂ) ((hasDerivAt_id (-1 : ℂ)).add_const 2)
      (by norm_num)).neg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℂ ↦ s⁻¹) (-1 : ℂ) (-1) :=
    ((hasDerivAt_id (-1 : ℂ)).inv (by norm_num : (-1 : ℂ) ≠ 0)).congr_deriv (by norm_num)
  have h12 : HasDerivAt (fun s : ℂ ↦ -Complex.Gamma (s + 2) / s)
      (1 - Real.eulerMascheroniConstant : ℂ) (-1) := by
    have hm := h1.mul h2
    rw [show (-1 + 2 : ℂ) = 1 by norm_num, Complex.Gamma_one] at hm
    exact (hm.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ div_eq_mul_inv _ _)
  have h3 : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) (-2 * Complex.log 2) (-1) := by
    have hc := (hasDerivAt_neg (-1 : ℂ)).const_cpow (Or.inl two_ne_zero)
    rw [neg_neg, Complex.cpow_one] at hc; exact hc.congr_deriv (by ring)
  have hprod := h12.mul h3
  rw [show -Complex.Gamma (-1 + 2) / (-1 : ℂ) = 1 by
      rw [show (-1 + 2 : ℂ) = 1 by norm_num, Complex.Gamma_one]; norm_num,
    show (2 : ℂ) ^ (-(-1 : ℂ)) = 2 by simp] at hprod
  exact hprod.congr_deriv (by ring)

private lemma tendsto_hurwitzZetaReal_add_two {ν : ℝ} (hν : 0 < ν) :
    Filter.Tendsto (fun s : ℂ ↦ hurwitzZetaReal ν (s + 2) - 1 / (s + 1))
      (𝓝[≠] (-1)) (𝓝 (-Real.digamma ν : ℂ)) := by
  have ht : Filter.Tendsto (fun s : ℂ ↦ s + 2) (𝓝[≠] (-1)) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun s : ℂ ↦ s + 2) := by fun_prop
      have ht0 := (hc.tendsto (-1)).mono_left (nhdsWithin_le_nhds (s := ({-1} : Set ℂ)ᶜ))
      rwa [show (-1 : ℂ) + 2 = 1 by norm_num] at ht0
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ -1) h
      exact hs (by rw [mem_singleton_iff] at h; linear_combination h)
  exact ((tendsto_hurwitzZetaReal_sub_one_div hν).comp ht).congr'
    (Eventually.of_forall fun s ↦ by simp only [Function.comp_apply, add_sub_assoc]; norm_num)

/-- Double-pole linear residue theorem at `s = -1`: for every `ν > 0`,
`(s + 1) * M[Λ_L^(ν)](s) - 2 / (s + 1) → B(ν) = 2 - 2γ - 2ψ(ν) - 2 log 2` as `s → -1`. -/
theorem tendsto_mellinArchPiece_doublePole_residue {ν : ℝ} (hν : 0 < ν) :
    Filter.Tendsto (fun s : ℂ ↦ (s + 1) * mellinArchPiece ν s - 2 / (s + 1)) (𝓝[≠] (-1))
      (𝓝 (headLinearCoeff ν : ℂ)) := by
  have hpre : Filter.Tendsto (fun s : ℂ ↦ -Complex.Gamma (s + 2) / s * (2 : ℂ) ^ (-s))
      (𝓝[≠] (-1)) (𝓝 2) := by
    have ht := hasDerivAt_mellinArchPrefactor.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({-1} : Set ℂ)ᶜ))
    rwa [show -Complex.Gamma ((-1 : ℂ) + 2) / (-1 : ℂ) * (2 : ℂ) ^ (-(-1 : ℂ)) = 2 by
      rw [show (-1 + 2 : ℂ) = 1 by norm_num, Complex.Gamma_one]; norm_num] at ht
  have hslope : Filter.Tendsto
      (fun s : ℂ ↦ (-Complex.Gamma (s + 2) / s * (2 : ℂ) ^ (-s) - 2) / (s + 1))
      (𝓝[≠] (-1)) (𝓝 (2 - 2 * Real.eulerMascheroniConstant - 2 * Complex.log 2)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hasDerivAt_mellinArchPrefactor).congr'
      (Eventually.of_forall fun s ↦ ?_)
    rw [slope_def_field, show -Complex.Gamma (-1 + 2) / (-1 : ℂ) * (2 : ℂ) ^ (-(-1 : ℂ)) = 2 by
      rw [show (-1 + 2 : ℂ) = 1 by norm_num, Complex.Gamma_one]; simp]
    ring
  have hcomb := (hpre.mul (tendsto_hurwitzZetaReal_add_two hν)).add hslope
  rw [show 2 * (-Real.digamma ν : ℂ) +
      (2 - 2 * Real.eulerMascheroniConstant - 2 * Complex.log 2) = (headLinearCoeff ν : ℂ) by
    rw [headLinearCoeff_apply]; push_cast
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]; ring] at hcomb
  refine hcomb.congr' ?_
  have hmem : Metric.ball (-1 : ℂ) (1 / 2) \ {-1} ∈ 𝓝[≠] (-1 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (-1 : ℂ) (by norm_num)) {-1}
  filter_upwards [hmem] with s ⟨hs_ball, hs_ne1⟩
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ hs_ne1 (eq_neg_of_add_eq_zero_left h)
  have hs0_ne : s ≠ 0 := fun h ↦ by
    rw [h, Metric.mem_ball, dist_zero_left, norm_neg, norm_one] at hs_ball; norm_num at hs_ball
  rw [mellinArchPiece_apply, show Complex.Gamma (s + 2) = (s + 1) * (s * Complex.Gamma s) by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1_ne,
      Complex.Gamma_add_one s hs0_ne]]
  field_simp [hs0_ne, hs1_ne]; ring

/-- Double-pole coefficient at `s = -1`: for every `ν > 0`,
`(s + 1) ^ 2 * M[Λ_L^(ν)](s) → 2` as `s → -1`. -/
theorem tendsto_add_one_sq_mul_mellinArchPiece {ν : ℝ} (hν : 0 < ν) :
    Filter.Tendsto (fun s : ℂ ↦ (s + 1) ^ 2 * mellinArchPiece ν s) (𝓝[≠] (-1)) (𝓝 2) := by
  have hs1 : Filter.Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] (-1)) (𝓝 0) := by
    have hc : Continuous (fun s : ℂ ↦ s + 1) := by fun_prop
    have ht := (hc.tendsto (-1)).mono_left (nhdsWithin_le_nhds (s := ({-1} : Set ℂ)ᶜ))
    rwa [show (-1 : ℂ) + 1 = 0 by norm_num] at ht
  have h0 : Filter.Tendsto
      (fun s : ℂ ↦ (s + 1) * ((s + 1) * mellinArchPiece ν s - 2 / (s + 1)) + 2)
      (𝓝[≠] (-1)) (𝓝 2) := by
    simpa [zero_mul, zero_add] using
      (hs1.mul (tendsto_mellinArchPiece_doublePole_residue hν)).add
        (tendsto_const_nhds (x := (2 : ℂ)))
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ -1)
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ hs (eq_neg_of_add_eq_zero_left h)
  field_simp [hs1_ne]; ring

end MellinDoublePole

end Papers.arxiv_2607_24830
