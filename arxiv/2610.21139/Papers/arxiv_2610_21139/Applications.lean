module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Gupta, Tianjiao Li, "When is a better
   LLM worth paying for? Stochastic Optimization with Switching Mixed-Fidelity Oracles",
   arXiv:2610.21139v1, https://arxiv.org/abs/2610.21139. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2610_21139.MixedFidelityOracle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# LLM-Assisted Data Pipelines as Mixed-Fidelity Stochastic Oracles

Formalizes Section 2 of Gupta–Li (`arXiv:2610.21139v1`):
- **Population GLM** (`Eq. (2.1)`, `Eq. (2.2)`): scalar Bregman bounds,
  `glmObjective`, `covQuad`, `covOp`, quadratic lower bound, `HasGradientAt`, stationarity,
  `isMinOn_glmObjective`, `optVal_glmObjective`, and `optPoint_glmObjective`.
- **Section 2.1 (`Eq. (2.3)`, `Eq. (2.8)`)**: `noisyLabelOracle`,
  exact bias identity, state-dependent variance bound, and `IsMixedFidelityOracle`.
- **Section 2.2 (`Eq. (2.10)`–`Eq. (2.14)`)**:
  `secantSlope`, `curvatureOp`, `curvatureMismatchSup`, `missingCovOracle`, GLM and linear
  regression bias/variance bounds, `outerProdFluctuation`, `fluctuationSecondMomentOp` (with
  symmetry, positive semidefiniteness, and spectral/Rayleigh norm characterization), and
  `IsMixedFidelityOracle`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_21139

open Filter MeasureTheory Set
open scoped Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ### Shared helpers -/

private lemma sq_inner_le (v w : EuclideanSpace ℝ (Fin d)) :
    (inner ℝ v w) ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have h := abs_real_inner_le_norm v w
  nlinarith [sq_abs (inner ℝ v w), abs_nonneg (inner ℝ v w), norm_nonneg v, norm_nonneg w]
private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]
private lemma rBar_nonneg {u : ℝ → ℝ} {rBar : ℝ} (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|) :
    0 ≤ rBar := by
  have h := hl 1 0; simp only [sub_zero, abs_one, mul_one] at h; exact le_trans (abs_nonneg _) h
private lemma lip_sq_le {u : ℝ → ℝ} {rBar : ℝ} (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|)
    (a b : ℝ) : (u a - u b) ^ 2 ≤ rBar ^ 2 * (a - b) ^ 2 := by
  have hr := rBar_nonneg hl; have h := hl a b
  nlinarith [sq_abs (u a - u b), sq_abs (a - b), abs_nonneg (u a - u b), abs_nonneg (a - b),
    mul_nonneg hr (abs_nonneg (a - b))]
private lemma continuous_of_lip {u : ℝ → ℝ} {rBar : ℝ}
    (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|) : Continuous u := by
  have hr := rBar_nonneg hl; rw [Metric.continuous_iff]; intro a ε hε
  refine ⟨ε / (rBar + 1), by positivity, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have h1 := hl x a; have h2 := mul_lt_mul_of_pos_left hx (show 0 < rBar + 1 by positivity)
  rw [mul_div_cancel₀ ε (by positivity)] at h2; nlinarith [abs_nonneg (x - a)]
private lemma aesm_inner {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : AEStronglyMeasurable θ ν) (z : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ω ↦ inner ℝ (θ ω) z) ν :=
  ((innerSL ℝ z).continuous.comp_aestronglyMeasurable hθ).congr
    (Eventually.of_forall fun ω ↦ by simp [real_inner_comm])
private lemma measurable_inner_snd {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : Measurable θ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ inner ℝ (θ p.2) p.1 :=
  continuous_inner.measurable.comp ((hθ.comp measurable_snd).prodMk measurable_fst)
private lemma integrable_sub_smul {ν : Measure Ω} {a b : Ω → ℝ} {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : Integrable (fun ω ↦ a ω • θ ω) ν) (hb : Integrable (fun ω ↦ b ω • θ ω) ν) :
    Integrable (fun ω ↦ (a ω - b ω) • θ ω) ν := by
  rw [show (fun ω ↦ (a ω - b ω) • θ ω) = (fun ω ↦ a ω • θ ω) - fun ω ↦ b ω • θ ω by
    funext ω; exact sub_smul _ _ _]; exact ha.sub hb
private lemma memLp_sub_smul {ν : Measure Ω} {a b : Ω → ℝ} {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : MemLp (fun ω ↦ a ω • θ ω) 2 ν) (hb : MemLp (fun ω ↦ b ω • θ ω) 2 ν) :
    MemLp (fun ω ↦ (a ω - b ω) • θ ω) 2 ν := by
  rw [show (fun ω ↦ (a ω - b ω) • θ ω) = (fun ω ↦ a ω • θ ω) - fun ω ↦ b ω • θ ω by
    funext ω; exact sub_smul _ _ _]; exact ha.sub hb
private lemma integral_norm_add_sq_le {ν : Measure Ω} {A B : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : MemLp A 2 ν) (hB : MemLp B 2 ν) :
    ∫ ω, ‖A ω + B ω‖ ^ 2 ∂ν ≤ 2 * ∫ ω, ‖A ω‖ ^ 2 ∂ν + 2 * ∫ ω, ‖B ω‖ ^ 2 ∂ν := by
  have hA2 := (hA.integrable_norm_pow (by decide)).const_mul 2
  have hB2 := (hB.integrable_norm_pow (by decide)).const_mul 2
  have hle := integral_mono ((hA.add hB).integrable_norm_pow (by decide))
    (show Integrable (fun ω ↦ 2 * ‖A ω‖ ^ 2 + 2 * ‖B ω‖ ^ 2) ν from hA2.add hB2)
    fun ω ↦ norm_add_sq_le_two (A ω) (B ω)
  rwa [integral_add hA2 hB2, integral_const_mul, integral_const_mul] at hle
private lemma variance_add_centered_le {ν : Measure Ω} [IsProbabilityMeasure ν]
    {A C : Ω → EuclideanSpace ℝ (Fin d)} (hA : MemLp A 2 ν) (hC : MemLp C 2 ν)
    (hC0 : ∫ ω, C ω ∂ν = 0) :
    ∫ ω, ‖(A ω + C ω) - ∫ s, A s ∂ν‖ ^ 2 ∂ν ≤
      2 * ∫ ω, ‖A ω‖ ^ 2 ∂ν + 2 * ∫ ω, ‖C ω‖ ^ 2 ∂ν := by
  set W := fun ω ↦ A ω + C ω; set m := ∫ s, A s ∂ν; have hW : MemLp W 2 ν := hA.add hC
  have hWm : ∫ s, W s ∂ν = m := by
    rw [integral_add (hA.integrable one_le_two) (hC.integrable one_le_two), hC0, add_zero]
  have hW2 := hW.integrable_norm_pow (by decide)
  have hinn : Integrable (fun ω ↦ 2 * inner ℝ (W ω) m) ν :=
    (((innerSL ℝ m).integrable_comp (hW.integrable one_le_two)).const_mul 2).congr
      (Eventually.of_forall fun ω ↦ by simp [real_inner_comm])
  have hc := (innerSL ℝ m).integral_comp_comm (hW.integrable one_le_two)
  simp only [innerSL_apply_apply, hWm] at hc
  have heq : ∫ ω, 2 * inner ℝ (W ω) m ∂ν = 2 * ‖m‖ ^ 2 := by
    rw [integral_const_mul]; simp_rw [real_inner_comm m]; rw [hc, real_inner_self_eq_norm_sq]
  refine le_trans ?_ (integral_norm_add_sq_le hA hC)
  rw [show (fun ω ↦ ‖W ω - m‖ ^ 2) = fun ω ↦ (‖W ω‖ ^ 2 - 2 * inner ℝ (W ω) m) + ‖m‖ ^ 2 by
    funext ω; exact norm_sub_sq_real (W ω) m,
    integral_add (show Integrable (fun ω ↦ ‖W ω‖ ^ 2 - 2 * inner ℝ (W ω) m) ν from hW2.sub hinn)
      (integrable_const _), integral_sub hW2 hinn, heq, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  linarith [sq_nonneg ‖m‖]
private lemma integrable_norm4_sq_inner {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ4 : MemLp θ 4 ν) (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖θ ω‖ ^ 2 * (inner ℝ (θ ω) w) ^ 2) ν :=
  ((hθ4.integrable_norm_pow (by decide)).const_mul (‖w‖ ^ 2)).mono'
    ((hθ4.aestronglyMeasurable.norm.pow 2).mul ((aesm_inner hθ4.aestronglyMeasurable w).pow 2))
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have := mul_le_mul_of_nonneg_left (sq_inner_le (θ ω) w) (sq_nonneg ‖θ ω‖); linarith)
private lemma memLp_u_sub_smul {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ}
    {rBar : ℝ} (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ4 : MemLp θ 4 ν)
    (x xStar : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω ↦ (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω) 2 ν := by
  have hc := continuous_of_lip hl
  have hm : AEStronglyMeasurable
      (fun ω ↦ (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω) ν :=
    ((hc.comp_aestronglyMeasurable (aesm_inner hθ4.aestronglyMeasurable x)).sub
      (hc.comp_aestronglyMeasurable (aesm_inner hθ4.aestronglyMeasurable xStar))).smul
        hθ4.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((integrable_norm4_sq_inner hθ4 (x - xStar)).const_mul (rBar ^ 2)).mono' (hm.norm.pow 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq := lip_sq_le hl (inner ℝ (θ ω) x) (inner ℝ (θ ω) xStar)
      rw [← inner_sub_right] at hsq
      have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖θ ω‖); linarith)
private lemma memLp_u_smul {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θ : Ω → EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ} {rBar : ℝ}
    (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ4 : MemLp θ 4 ν)
    (x : EuclideanSpace ℝ (Fin d)) : MemLp (fun ω ↦ u (inner ℝ (θ ω) x) • θ ω) 2 ν := by
  have hθ2 : MemLp θ 2 ν := hθ4.mono_exponent (by norm_num)
  rw [show (fun ω ↦ u (inner ℝ (θ ω) x) • θ ω) =
      (fun ω ↦ (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) 0)) • θ ω) + fun ω ↦ u 0 • θ ω by
    funext ω; simp [inner_zero_right, sub_smul]]
  exact (memLp_u_sub_smul hl hθ4 x 0).add (hθ2.const_smul (u 0))

/-! ### 1. Scalar Bregman bounds, GLM objective, covariance, and population gradient -/

/-- Scalar strong-monotonicity integral inequality: if `v' = u` on `ℝ` and `u` is
`rUnder`-strongly monotone, then `rUnder / 2 * (a - b) ^ 2 ≤ v a - v b - u b * (a - b)`. -/
theorem scalar_bregman_lower_of_stronglyMonotone {v u : ℝ → ℝ} {rUnder : ℝ}
    (hv : ∀ t, HasDerivAt v (u t) t)
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b)) (a b : ℝ) :
    rUnder / 2 * (a - b) ^ 2 ≤ v a - v b - u b * (a - b) := by
  let φ : ℝ → ℝ := fun t ↦
    v (b + t * (a - b)) - v b - t * (u b * (a - b)) - rUnder / 2 * t ^ 2 * (a - b) ^ 2
  have hd : ∀ t, HasDerivAt φ
      ((u (b + t * (a - b)) - u b) * (a - b) - rUnder * t * (a - b) ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ b + s * (a - b)) (a - b) t := by
      simpa using ((hasDerivAt_id t).mul_const (a - b)).const_add b
    have h3 : HasDerivAt (fun s : ℝ ↦ s * (u b * (a - b))) (u b * (a - b)) t := by
      simpa using (hasDerivAt_id t).mul_const (u b * (a - b))
    have h4 := (((hasDerivAt_pow 2 t).const_mul (rUnder / 2)).mul_const ((a - b) ^ 2)).congr_deriv
      (show rUnder / 2 * (↑2 * t ^ (2 - 1)) * (a - b) ^ 2 = rUnder * t * (a - b) ^ 2 by ring)
    exact (((((hv _).comp t h1).sub_const (v b)).sub h3).sub h4).congr_deriv (by ring)
  have h01 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hd t).deriv]; have hm := hu_mono (b + t * (a - b)) b
      rw [show b + t * (a - b) - b = t * (a - b) by ring] at hm
      exact nonneg_of_mul_nonneg_right (by nlinarith) ht.1)
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num) zero_le_one
  simp only [φ, zero_mul, add_zero, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
    one_mul, one_pow, add_sub_cancel] at h01
  linarith

/-- Scalar Lipschitz smoothness bound: `|v a - v b - u b * (a - b)| ≤ rBar / 2 * (a - b) ^ 2`. -/
theorem abs_scalar_bregman_le_of_lipschitz {v u : ℝ → ℝ} {rBar : ℝ}
    (hv : ∀ t, HasDerivAt v (u t) t)
    (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (a b : ℝ) :
    |v a - v b - u b * (a - b)| ≤ rBar / 2 * (a - b) ^ 2 := by
  have hbd : ∀ x y : ℝ, |(u x - u y) * (x - y)| ≤ rBar * (x - y) ^ 2 := fun x y ↦ by
    rw [abs_mul, ← sq_abs (x - y), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu_lip x y) (abs_nonneg _)
  have hlo := scalar_bregman_lower_of_stronglyMonotone (rUnder := -rBar) hv
    (fun x y ↦ by linarith [(abs_le.mp (hbd x y)).1]) a b
  have hhi := scalar_bregman_lower_of_stronglyMonotone (v := fun t ↦ -v t) (u := fun t ↦ -u t)
    (rUnder := -rBar) (fun t ↦ (hv t).neg)
    (fun x y ↦ by have := (abs_le.mp (hbd x y)).2; nlinarith) a b
  rw [abs_le]; constructor <;> linarith

/-- Clean population GLM objective `f(x) = E[v(⟨θ, x⟩) - y ⟨θ, x⟩]` (`Eq. (2.2)`).
-/
noncomputable def glmObjective (ν : Measure Ω) (θ : Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → ℝ) (y : Ω → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, (v (inner ℝ (θ ω) x) - y ω * inner ℝ (θ ω) x) ∂ν

/-- Population feature covariance quadratic form `uᵀ Σ u = E[⟨θ, u⟩²]`. -/
@[expose]
noncomputable def covQuad (ν : Measure Ω) (θ : Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ ω, (inner ℝ (θ ω) u) ^ 2 ∂ν

/-- Feature covariance operator `Σ = E[θ θᵀ]` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def covOp (ν : Measure Ω) (θ : Ω → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ ω, InnerProductSpace.rankOne ℝ (θ ω) (θ ω) ∂ν

private lemma continuous_rankOne_self :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ InnerProductSpace.rankOne ℝ u u) := by
  rw [Metric.continuous_iff]
  intro u₂ ε hε
  refine ⟨min 1 (ε / (2 * ‖u₂‖ + 2)), lt_min one_pos (by positivity), fun u₁ hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u₁ - u₂‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u₁ - u₂‖ < ε / (2 * ‖u₂‖ + 2) := lt_of_lt_of_le hu (min_le_right _ _)
  have hnorm1 : ‖u₁‖ ≤ ‖u₂‖ + 1 := by
    have := norm_add_le (u₁ - u₂) u₂
    rw [sub_add_cancel] at this
    linarith
  have hop : ‖InnerProductSpace.rankOne ℝ u₁ u₁ - InnerProductSpace.rankOne ℝ u₂ u₂‖ ≤
      (2 * ‖u₂‖ + 1) * ‖u₁ - u₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    rw [sub_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply]
    have hdecomp : inner ℝ u₁ z • u₁ - inner ℝ u₂ z • u₂ =
        inner ℝ (u₁ - u₂) z • u₁ + inner ℝ u₂ z • (u₁ - u₂) := by
      rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [hdecomp]
    calc ‖inner ℝ (u₁ - u₂) z • u₁ + inner ℝ u₂ z • (u₁ - u₂)‖
        ≤ ‖inner ℝ (u₁ - u₂) z • u₁‖ + ‖inner ℝ u₂ z • (u₁ - u₂)‖ := norm_add_le _ _
      _ = |inner ℝ (u₁ - u₂) z| * ‖u₁‖ + |inner ℝ u₂ z| * ‖u₁ - u₂‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖u₁ - u₂‖ * ‖z‖) * ‖u₁‖ + (‖u₂‖ * ‖z‖) * ‖u₁ - u₂‖ := by
          gcongr
          · exact abs_real_inner_le_norm _ _
          · exact abs_real_inner_le_norm _ _
      _ = (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ * ‖z‖ := by ring
      _ ≤ (2 * ‖u₂‖ + 1) * ‖u₁ - u₂‖ * ‖z‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _)
  have hlt : (2 * ‖u₂‖ + 1) * ‖u₁ - u₂‖ < ε := by
    have hpos : 0 < 2 * ‖u₂‖ + 2 := by positivity
    have h1 := mul_lt_mul_of_pos_left hu2 (show 0 < 2 * ‖u₂‖ + 1 by positivity)
    rw [mul_div_assoc'] at h1
    have h2 : (2 * ‖u₂‖ + 1) * ε / (2 * ‖u₂‖ + 2) ≤ ε := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith
  exact lt_of_le_of_lt hop hlt

private lemma integrable_rankOne_self {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 ν) : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (θ ω) (θ ω)) ν :=
  (hθ.integrable_norm_pow (by decide)).mono'
    (continuous_rankOne_self.comp_aestronglyMeasurable hθ.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [InnerProductSpace.norm_rankOne, sq])

/-- Action of `covOp ν θ` on `w`: `(covOp ν θ) w = ∫ ω, ⟨θ ω, w⟩ • θ ω ∂ν`. -/
theorem covOp_apply {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : MemLp θ 2 ν)
    (w : EuclideanSpace ℝ (Fin d)) : covOp ν θ w = ∫ ω, (inner ℝ (θ ω) w) • θ ω ∂ν := by
  have h := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).integral_comp_comm
    (integrable_rankOne_self hθ)
  simpa [covOp, InnerProductSpace.rankOne_apply] using h.symm

/-- Quadratic form identity `⟨w, covOp ν θ w⟩ = covQuad ν θ w`. -/
theorem inner_covOp_eq_covQuad {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : MemLp θ 2 ν) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (covOp ν θ w) = covQuad ν θ w := by
  have hint : Integrable (fun ω ↦ (inner ℝ (θ ω) w) • θ ω) ν :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).integrable_comp
      (integrable_rankOne_self hθ)).congr
        (Eventually.of_forall fun ω ↦ by simp [InnerProductSpace.rankOne_apply])
  rw [covOp_apply hθ w, covQuad]; have hc := (innerSL ℝ w).integral_comp_comm hint
  simp only [innerSL_apply_apply, real_inner_smul_right] at hc
  rw [← hc]; congr 1; funext ω; rw [real_inner_comm w, sq]

private lemma integrable_glmIntegrand {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θ : Ω → EuclideanSpace ℝ (Fin d)} {v u : ℝ → ℝ} {y : Ω → ℝ} {rBar : ℝ}
    (hv : ∀ t, HasDerivAt v (u t) t) (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|)
    (hθ : MemLp θ 2 ν) (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ v (inner ℝ (θ ω) x) - y ω * inner ℝ (θ ω) x) ν := by
  have hr := rBar_nonneg hl
  have hv_int : Integrable (fun ω ↦ v (inner ℝ (θ ω) x)) ν :=
    (show Integrable (fun ω ↦
        |v 0| + |u 0| * ‖x‖ * ‖θ ω‖ + rBar / 2 * ‖x‖ ^ 2 * ‖θ ω‖ ^ 2) ν from
      ((integrable_const _).add ((hθ.integrable one_le_two).norm.const_mul _)).add
        ((hθ.integrable_norm_pow (by decide)).const_mul _)).mono'
      ((continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt).comp_aestronglyMeasurable
        (aesm_inner hθ.aestronglyMeasurable x)) (Eventually.of_forall fun ω ↦ by
        set t := inner ℝ (θ ω) x
        have hb := abs_scalar_bregman_le_of_lipschitz hv hl t 0; simp only [sub_zero] at hb
        have h1 := abs_add_le (v t - v 0 - u 0 * t) (v 0 + u 0 * t)
        rw [show v t - v 0 - u 0 * t + (v 0 + u 0 * t) = v t by ring] at h1
        have h2 := abs_add_le (v 0) (u 0 * t); rw [abs_mul] at h2
        have hcs := abs_real_inner_le_norm (θ ω) x
        have hq := mul_le_mul_of_nonneg_left (sq_inner_le (θ ω) x) (show 0 ≤ rBar / 2 by positivity)
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (u 0)])
  exact hv_int.sub (((innerSL ℝ x).integrable_comp hyθ).congr
    (Eventually.of_forall fun ω ↦ by simp [innerSL_apply_apply, real_inner_comm x]))
private lemma integrable_u_smul {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θ : Ω → EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ} {rBar : ℝ}
    (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ : MemLp θ 2 ν)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω ↦ u (inner ℝ (θ ω) x) • θ ω) ν := by
  have hr := rBar_nonneg hl
  refine (show Integrable (fun ω ↦ |u 0| * ‖θ ω‖ + rBar * ‖x‖ * ‖θ ω‖ ^ 2) ν from
    ((hθ.integrable one_le_two).norm.const_mul _).add
      ((hθ.integrable_norm_pow (by decide)).const_mul _)).mono'
    (((continuous_of_lip hl).comp_aestronglyMeasurable
      (aesm_inner hθ.aestronglyMeasurable x)).smul hθ.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hl (inner ℝ (θ ω) x) 0; simp only [sub_zero] at h1
      have hub : |u (inner ℝ (θ ω) x)| ≤ |u 0| + rBar * (‖θ ω‖ * ‖x‖) := by
        nlinarith [abs_sub_abs_le_abs_sub (u (inner ℝ (θ ω) x)) (u 0),
          abs_real_inner_le_norm (θ ω) x]
      nlinarith [norm_nonneg (θ ω)])
private lemma scalar_mean_of_vec_mean {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θ : Ω → EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ} {y : Ω → ℝ} {rBar : ℝ}
    (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ : MemLp θ 2 ν)
    (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν) {xStar : EuclideanSpace ℝ (Fin d)}
    (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) * inner ℝ (θ ω) w ∂ν = 0 := by
  have hc := (innerSL ℝ w).integral_comp_comm
    (integrable_sub_smul hyθ (integrable_u_smul hl hθ xStar))
  simp only [innerSL_apply_apply, real_inner_smul_right, hglm, map_zero] at hc
  simpa only [real_inner_comm w] using hc

section PopTheorems
variable {ν : Measure Ω} [IsProbabilityMeasure ν] {θ : Ω → EuclideanSpace ℝ (Fin d)}
  {v u : ℝ → ℝ} {y : Ω → ℝ} {rUnder rBar : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  (hv : ∀ t, HasDerivAt v (u t) t) (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|)
  (hθ : MemLp θ 2 ν) (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν)
include hv hu_lip hθ hyθ

/-- Population GLM quadratic lower bound:
`rUnder / 2 * covQuad ν θ (x - xStar) ≤ glmObjective ν θ v y x - glmObjective ν θ v y xStar`. -/
theorem glmObjective_sub_ge_covQuad
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b)) {x : EuclideanSpace ℝ (Fin d)}
    (hmean : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) * inner ℝ (θ ω) (x - xStar) ∂ν = 0) :
    rUnder / 2 * covQuad ν θ (x - xStar) ≤
      glmObjective ν θ v y x - glmObjective ν θ v y xStar := by
  set fI := fun z ω ↦ v (inner ℝ (θ ω) z) - y ω * inner ℝ (θ ω) z
  have hx := integrable_glmIntegrand hv hu_lip hθ hyθ x
  have hxS := integrable_glmIntegrand hv hu_lip hθ hyθ xStar
  have hcorr : Integrable
      (fun ω ↦ (y ω - u (inner ℝ (θ ω) xStar)) * inner ℝ (θ ω) (x - xStar)) ν :=
    ((innerSL ℝ (x - xStar)).integrable_comp
      (integrable_sub_smul hyθ (integrable_u_smul hu_lip hθ xStar))).congr
        (Eventually.of_forall fun ω ↦ by
          simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x - xStar)])
  have hsub : Integrable (fun ω ↦ fI x ω - fI xStar ω) ν := hx.sub hxS
  have heq : (fun ω ↦ fI x ω - fI xStar ω +
      (y ω - u (inner ℝ (θ ω) xStar)) * inner ℝ (θ ω) (x - xStar)) =
      fun ω ↦ v (inner ℝ (θ ω) x) - v (inner ℝ (θ ω) xStar) -
        u (inner ℝ (θ ω) xStar) * inner ℝ (θ ω) (x - xStar) := by
    funext ω; simp only [fI]; rw [inner_sub_right]; ring
  have hsq : Integrable (fun ω ↦ (inner ℝ (θ ω) (x - xStar)) ^ 2) ν :=
    ((hθ.integrable_norm_pow (by decide)).const_mul (‖x - xStar‖ ^ 2)).mono'
      ((aesm_inner hθ.aestronglyMeasurable _).pow 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]; exact sq_inner_le _ _)
  have hdiff : glmObjective ν θ v y x - glmObjective ν θ v y xStar =
      ∫ ω, (v (inner ℝ (θ ω) x) - v (inner ℝ (θ ω) xStar) -
        u (inner ℝ (θ ω) xStar) * inner ℝ (θ ω) (x - xStar)) ∂ν := by
    rw [glmObjective, glmObjective, ← integral_sub hx hxS, ← heq, integral_add hsub hcorr,
      hmean, add_zero]
  rw [hdiff, covQuad, ← integral_const_mul]
  refine integral_mono (hsq.const_mul (rUnder / 2)) (by rw [← heq]; exact hsub.add hcorr) fun ω ↦ ?_
  have hb := scalar_bregman_lower_of_stronglyMonotone hv hu_mono
    (inner ℝ (θ ω) x) (inner ℝ (θ ω) xStar)
  rwa [← inner_sub_right] at hb

/-- Population GLM gradient formula under `∫ ω, (y ω - u ⟨θ ω, x^*⟩) • θ ω ∂ν = 0`. -/
theorem hasGradientAt_glmObjective (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (glmObjective ν θ v y)
      (∫ ω, (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν) x := by
  have hr := rBar_nonneg hu_lip
  have hg := integrable_sub_smul (integrable_u_smul hu_lip hθ x) hyθ
  set g := ∫ ω, (u (inner ℝ (θ ω) x) - y ω) • θ ω ∂ν
  rw [show ∫ ω, (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = g by
      have hs := integral_sub
        (integrable_sub_smul (integrable_u_smul hu_lip hθ x) (integrable_u_smul hu_lip hθ xStar))
        (integrable_sub_smul hyθ (integrable_u_smul hu_lip hθ xStar))
      rw [hglm, sub_zero] at hs; rw [← hs]; congr 1; funext ω; module,
    hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; set C := rBar / 2 * ∫ ω, ‖θ ω‖ ^ 2 ∂ν
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
    (show 0 < c / (C + 1) by positivity)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hx := integrable_glmIntegrand hv hu_lip hθ hyθ x
  have hxh := integrable_glmIntegrand hv hu_lip hθ hyθ (x + h)
  have hlin : Integrable (fun ω ↦ inner ℝ ((u (inner ℝ (θ ω) x) - y ω) • θ ω) h) ν :=
    ((innerSL ℝ h).integrable_comp hg).congr
      (Eventually.of_forall fun ω ↦ by simp only [innerSL_apply_apply, real_inner_comm h])
  have hrem : glmObjective ν θ v y (x + h) - glmObjective ν θ v y x - innerSL ℝ g h =
      ∫ ω, (v (inner ℝ (θ ω) (x + h)) - v (inner ℝ (θ ω) x) -
        u (inner ℝ (θ ω) x) * inner ℝ (θ ω) h) ∂ν := by
    have h1 := (innerSL ℝ h).integral_comp_comm hg; simp only [innerSL_apply_apply] at h1
    have hle : innerSL ℝ g h = ∫ ω, inner ℝ ((u (inner ℝ (θ ω) x) - y ω) • θ ω) h ∂ν := by
      rw [innerSL_apply_apply, real_inner_comm h, ← h1]
      congr 1; funext ω; exact real_inner_comm _ h
    rw [glmObjective, glmObjective, hle, ← integral_sub hxh hx,
      ← integral_sub (show Integrable (fun ω ↦
        (v (inner ℝ (θ ω) (x + h)) - y ω * inner ℝ (θ ω) (x + h)) -
          (v (inner ℝ (θ ω) x) - y ω * inner ℝ (θ ω) x)) ν from hxh.sub hx) hlin]
    congr 1; funext ω; rw [real_inner_smul_left, inner_add_right]; ring
  have hbd : ‖glmObjective ν θ v y (x + h) - glmObjective ν θ v y x - innerSL ℝ g h‖ ≤
      C * ‖h‖ ^ 2 := by
    rw [hrem]
    calc _ ≤ ∫ ω, ‖v (inner ℝ (θ ω) (x + h)) - v (inner ℝ (θ ω) x) -
            u (inner ℝ (θ ω) x) * inner ℝ (θ ω) h‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (rBar / 2 * ‖h‖ ^ 2) * ‖θ ω‖ ^ 2 ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hθ.integrable_norm_pow (by decide)).const_mul _) (Eventually.of_forall fun ω ↦ by
              dsimp only; rw [Real.norm_eq_abs]
              have hb := abs_scalar_bregman_le_of_lipschitz hv hu_lip
                (inner ℝ (θ ω) (x + h)) (inner ℝ (θ ω) x)
              rw [show inner ℝ (θ ω) (x + h) - inner ℝ (θ ω) x = inner ℝ (θ ω) h by
                rw [inner_add_right]; ring] at hb
              have := mul_le_mul_of_nonneg_left (sq_inner_le (θ ω) h)
                (show 0 ≤ rBar / 2 by positivity); linarith)
      _ = _ := by rw [integral_const_mul]; ring
  have hmul : C * ‖h‖ ≤ c := by
    have h1 := mul_lt_mul_of_pos_left hh (show 0 < C + 1 by positivity)
    rw [mul_div_cancel₀ c (by positivity)] at h1; nlinarith [norm_nonneg h]
  calc _ ≤ (C * ‖h‖) * ‖h‖ := hbd.trans_eq (by ring)
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg h)

/-- Stationarity at the true parameter: `gradient (glmObjective ν θ v y) xStar = 0`. -/
theorem gradient_glmObjective_eq_zero (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0) :
    gradient (glmObjective ν θ v y) xStar = 0 := by
  rw [(hasGradientAt_glmObjective hv hu_lip hθ hyθ hglm xStar).gradient]; simp

/-- Optimality of `xStar`: under the GLM first-order condition and `rUnder ≥ 0`, `xStar`
minimizes `glmObjective ν θ v y` on any constraint set `X`. -/
theorem isMinOn_glmObjective (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
    (hrUnder : 0 ≤ rUnder) (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsMinOn (glmObjective ν θ v y) X xStar := by
  intro x _
  have hmean : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) * inner ℝ (θ ω) (x - xStar) ∂ν = 0 := by
    have hL := (innerSL ℝ (x - xStar)).integral_comp_comm
      (integrable_sub_smul hyθ (integrable_u_smul hu_lip hθ xStar))
    rw [hglm, map_zero] at hL
    have hEq : (fun ω ↦ (y ω - u (inner ℝ (θ ω) xStar)) * inner ℝ (θ ω) (x - xStar)) =
        fun ω ↦ innerSL ℝ (x - xStar) ((y ω - u (inner ℝ (θ ω) xStar)) • θ ω) := by
      funext ω; simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x - xStar)]
    rw [hEq, hL]
  have hlb := glmObjective_sub_ge_covQuad hv hu_lip hθ hyθ hu_mono hmean
  have hcov : 0 ≤ covQuad ν θ (x - xStar) := integral_nonneg fun _ ↦ sq_nonneg _
  change glmObjective ν θ v y xStar ≤ glmObjective ν θ v y x
  linarith [mul_nonneg (div_nonneg hrUnder zero_le_two) hcov]

/-- Optimal objective value bridge: when `xStar ∈ X`, `optVal X (glmObjective ν θ v y)` equals
`glmObjective ν θ v y xStar`. -/
theorem optVal_glmObjective (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
    (hrUnder : 0 ≤ rUnder) (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hxStar : xStar ∈ X) :
    optVal X (glmObjective ν θ v y) = glmObjective ν θ v y xStar :=
  optVal_eq_of_isMinOn hxStar (isMinOn_glmObjective hv hu_lip hθ hyθ hu_mono hrUnder hglm X)

/-- Unique constrained minimizer bridge: if `glmObjective ν θ v y` is `μ`-strongly convex and
`L`-smooth and `xStar ∈ X`, then `optPoint X ... = xStar`. -/
theorem optPoint_glmObjective {μ L : ℝ}
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
    (hrUnder : 0 ≤ rUnder) (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hXconv : Convex ℝ X) (hf : IsSmoothStronglyConvex μ L (glmObjective ν θ v y))
    (hxStar : xStar ∈ X) :
    optPoint X hXne hXclosed hXconv hf = xStar :=
  (eq_optPoint_of_isMinOn hXne hXclosed hXconv hf hxStar
    (isMinOn_glmObjective hv hu_lip hθ hyθ hu_mono hrUnder hglm X)).symm

private lemma glm_variance_from_decomp {θ' : Ω → EuclideanSpace ℝ (Fin d)} {ς : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {C : Ω → EuclideanSpace ℝ (Fin d)}
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b)) (hrUnder : 0 < rUnder)
    (hς : 0 ≤ ς) (hθ'4 : MemLp θ' 4 ν) (hC : MemLp C 2 ν) (hC0 : ∫ ω, C ω ∂ν = 0)
    (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
    (h4m : ∫ ω, ‖θ' ω‖ ^ 2 * (inner ℝ (θ' ω) (x - xStar)) ^ 2 ∂ν ≤ ς * covQuad ν θ (x - xStar)) :
    ∫ ω, ‖((u (inner ℝ (θ' ω) x) - u (inner ℝ (θ' ω) xStar)) • θ' ω + C ω) -
        ∫ s, (u (inner ℝ (θ' s) x) - u (inner ℝ (θ' s) xStar)) • θ' s ∂ν‖ ^ 2 ∂ν ≤
      (4 * rBar ^ 2 * ς / rUnder) * (glmObjective ν θ v y x - glmObjective ν θ v y xStar) +
        2 * ∫ ω, ‖C ω‖ ^ 2 ∂ν := by
  have hA := memLp_u_sub_smul hu_lip hθ'4 x xStar
  have hvar := variance_add_centered_le hA hC hC0
  have hA1 : ∫ ω, ‖(u (inner ℝ (θ' ω) x) - u (inner ℝ (θ' ω) xStar)) • θ' ω‖ ^ 2 ∂ν ≤
      rBar ^ 2 * ∫ ω, ‖θ' ω‖ ^ 2 * (inner ℝ (θ' ω) (x - xStar)) ^ 2 ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono (hA.integrable_norm_pow (by decide))
      ((integrable_norm4_sq_inner hθ'4 (x - xStar)).const_mul _) fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsq := lip_sq_le hu_lip (inner ℝ (θ' ω) x) (inner ℝ (θ' ω) xStar)
        rw [← inner_sub_right] at hsq
        have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖θ' ω‖); linarith
  have hA_bd := hA1.trans (mul_le_mul_of_nonneg_left h4m (sq_nonneg rBar))
  have hgap := glmObjective_sub_ge_covQuad hv hu_lip hθ hyθ hu_mono
    (scalar_mean_of_vec_mean hu_lip hθ hyθ hglm (x - xStar))
  have hcov : covQuad ν θ (x - xStar) ≤
      2 / rUnder * (glmObjective ν θ v y x - glmObjective ν θ v y xStar) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hrUnder]; linarith
  have hnn : 0 ≤ 2 * (rBar ^ 2 * ς) := by positivity
  calc _ ≤ 2 * (rBar ^ 2 * ς * covQuad ν θ (x - xStar)) + 2 * ∫ ω, ‖C ω‖ ^ 2 ∂ν := by linarith
    _ ≤ 2 * (rBar ^ 2 * ς * (2 / rUnder * (glmObjective ν θ v y x - glmObjective ν θ v y xStar))) +
          2 * ∫ ω, ‖C ω‖ ^ 2 ∂ν := by nlinarith
    _ = _ := by ring

end PopTheorems

/-! ### 2. Section 2.1: LLM-generated noisy labels -/

/-- Residual variance `σ_{λ,*}² = 2 E‖(b_λ + ε^λ) θ - E[b_λ θ]‖²` (`Section 2.1`). -/
@[expose]
noncomputable def noisyLabelResidualVarSq (ν : Measure Ω) (θ : Ω → EuclideanSpace ℝ (Fin d))
    (bLam epsLam : Ω → ℝ) : ℝ :=
  2 * ∫ ω, ‖(bLam ω + epsLam ω) • θ ω - ∫ s, bLam s • θ s ∂ν‖ ^ 2 ∂ν

/-- Stochastic oracle induced by LLM-generated noisy labels `y^λ = u(⟨θ, x^*⟩) + b_λ + ε^λ`
(`Section 2.1`, `Eq. (2.3)`). -/
@[expose]
noncomputable def noisyLabelOracle (ν : Measure Ω) (θ : Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (bLam epsLam : Ω → ℝ)
    (rUnder rBar ς cost : ℝ) : StochasticOracle d Ω where
  query := fun x ω ↦
    (u (inner ℝ (θ ω) x) - (u (inner ℝ (θ ω) xStar) + bLam ω + epsLam ω)) • θ ω
  cost := cost
  bias := ‖∫ ω, bLam ω • θ ω ∂ν‖
  stateModulus := 4 * rBar ^ 2 * ς / rUnder
  residualVarSq := noisyLabelResidualVarSq ν θ bLam epsLam

section NoisyLabelTheorems
variable {ν : Measure Ω} [IsProbabilityMeasure ν] {θ : Ω → EuclideanSpace ℝ (Fin d)}
  {v u : ℝ → ℝ} {y bLam epsLam : Ω → ℝ} {rUnder rBar ς cost : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)}
  (hv : ∀ t, HasDerivAt v (u t) t) (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|)
  (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν)
  (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
  (heps0 : ∫ ω, epsLam ω • θ ω ∂ν = 0)
include hv hu_lip hyθ hglm heps0

/-- Exact systematic bias identity `g_λ(x) - ∇f(x) = -E[b_λ θ]` (`Section 2.1`). -/
theorem noisyLabelOracle_meanGrad_sub_gradient (hθ : MemLp θ 2 ν)
    (hbθ : Integrable (fun ω ↦ bLam ω • θ ω) ν) (hepsθ : Integrable (fun ω ↦ epsLam ω • θ ω) ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    (noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost).meanGrad ν x -
        gradient (glmObjective ν θ v y) x = -(∫ ω, bLam ω • θ ω ∂ν) := by
  have hA := integrable_sub_smul (integrable_u_smul hu_lip hθ x) (integrable_u_smul hu_lip hθ xStar)
  rw [StochasticOracle.meanGrad_def,
    show (noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost).query x = fun ω ↦
      (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω -
        (bLam ω • θ ω + epsLam ω • θ ω) by funext ω; dsimp only [noisyLabelOracle]; module,
    integral_sub hA (show Integrable (fun ω ↦ bLam ω • θ ω + epsLam ω • θ ω) ν from hbθ.add hepsθ),
    integral_add hbθ hepsθ, heps0, add_zero,
    (hasGradientAt_glmObjective hv hu_lip hθ hyθ hglm x).gradient, sub_sub_cancel_left]

/-- Uniform systematic bias norm `‖g_λ(x) - ∇f(x)‖ = ‖E[b_λ θ]‖` (`Section 2.1`). -/
theorem noisyLabelOracle_norm_bias (hθ : MemLp θ 2 ν)
    (hbθ : Integrable (fun ω ↦ bLam ω • θ ω) ν) (hepsθ : Integrable (fun ω ↦ epsLam ω • θ ω) ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost).meanGrad ν x -
        gradient (glmObjective ν θ v y) x‖ = ‖∫ ω, bLam ω • θ ω ∂ν‖ := by
  rw [noisyLabelOracle_meanGrad_sub_gradient hv hu_lip hyθ hglm heps0 hθ hbθ hepsθ x, norm_neg]

/-- State-dependent variance bound (`Eq. (2.8)`) for `noisyLabelOracle`. -/
theorem noisyLabelOracle_variance_le
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b)) (hrUnder : 0 < rUnder)
    (hς : 0 ≤ ς) (hθ4 : MemLp θ 4 ν) (hbθ : MemLp (fun ω ↦ bLam ω • θ ω) 2 ν)
    (hepsθ : MemLp (fun ω ↦ epsLam ω • θ ω) 2 ν)
    (h4m : ∀ w, ∫ ω, ‖θ ω‖ ^ 2 * (inner ℝ (θ ω) w) ^ 2 ∂ν ≤ ς * covQuad ν θ w)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost).query x ω -
        (noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost).meanGrad ν x‖ ^ 2 ∂ν ≤
      (4 * rBar ^ 2 * ς / rUnder) * (glmObjective ν θ v y x - glmObjective ν θ v y xStar) +
        noisyLabelResidualVarSq ν θ bLam epsLam := by
  set so := noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost
  set mB := ∫ s, bLam s • θ s ∂ν
  set C : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -((bLam ω + epsLam ω) • θ ω - mB)
  have hBe : (fun ω ↦ (bLam ω + epsLam ω) • θ ω) = fun ω ↦ bLam ω • θ ω + epsLam ω • θ ω := by
    funext ω; exact add_smul _ _ _
  have hB : MemLp (fun ω ↦ (bLam ω + epsLam ω) • θ ω) 2 ν := by rw [hBe]; exact hbθ.add hepsθ
  have hC0 : ∫ ω, C ω ∂ν = 0 := by
    rw [integral_neg, integral_sub (hB.integrable one_le_two) (integrable_const mB), integral_const,
      probReal_univ, one_smul, hBe, integral_add (hbθ.integrable one_le_two)
      (hepsθ.integrable one_le_two), heps0, add_zero, sub_self, neg_zero]
  have hmg : so.meanGrad ν x =
      (∫ s, (u (inner ℝ (θ s) x) - u (inner ℝ (θ s) xStar)) • θ s ∂ν) - mB := by
    rw [StochasticOracle.meanGrad_def,
      show so.query x = fun ω ↦ (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω -
        (bLam ω + epsLam ω) • θ ω by funext ω; dsimp only [so, noisyLabelOracle]; module,
      integral_sub ((memLp_u_sub_smul hu_lip hθ4 x xStar).integrable one_le_two)
        (hB.integrable one_le_two), hBe,
      integral_add (hbθ.integrable one_le_two) (hepsθ.integrable one_le_two), heps0, add_zero]
  simp_rw [show ∀ ω, so.query x ω - so.meanGrad ν x =
      ((u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω + C ω) -
        ∫ s, (u (inner ℝ (θ s) x) - u (inner ℝ (θ s) xStar)) • θ s ∂ν from
      fun ω ↦ by rw [hmg]; dsimp only [so, noisyLabelOracle, C]; module]
  have hstep := glm_variance_from_decomp hv hu_lip (hθ4.mono_exponent (by norm_num)) hyθ hu_mono
    hrUnder hς hθ4 (show MemLp C 2 ν from (hB.sub (memLp_const mB)).neg) hC0 hglm (h4m (x - xStar))
  rwa [show 2 * ∫ ω, ‖C ω‖ ^ 2 ∂ν = noisyLabelResidualVarSq ν θ bLam epsLam by
    simp only [C, norm_neg, noisyLabelResidualVarSq, mB]] at hstep

/-- Full mixed-fidelity oracle verification (`Section 2.1`) for `noisyLabelOracle`. -/
theorem isMixedFidelityOracle_noisyLabelOracle (X : Set (EuclideanSpace ℝ (Fin d)))
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b)) (hrUnder : 0 < rUnder)
    (hς : 0 ≤ ς) (hcost : 0 ≤ cost) (hθ_meas : Measurable θ) (hb_meas : Measurable bLam)
    (heps_meas : Measurable epsLam) (hθ4 : MemLp θ 4 ν) (hbθ : MemLp (fun ω ↦ bLam ω • θ ω) 2 ν)
    (hepsθ : MemLp (fun ω ↦ epsLam ω • θ ω) 2 ν)
    (h4m : ∀ w, ∫ ω, ‖θ ω‖ ^ 2 * (inner ℝ (θ ω) w) ^ 2 ∂ν ≤ ς * covQuad ν θ w) :
    IsMixedFidelityOracle ν X (glmObjective ν θ v y) (glmObjective ν θ v y xStar)
      (noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost) := by
  have hc := (continuous_of_lip hu_lip).measurable
  refine ⟨hcost, norm_nonneg _, div_nonneg (by positivity) hrUnder.le,
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _),
    ((hc.comp (measurable_inner_snd hθ_meas)).sub (((hc.comp (continuous_inner.measurable.comp
      ((hθ_meas.comp measurable_snd).prodMk measurable_const))).add
      (hb_meas.comp measurable_snd)).add (heps_meas.comp measurable_snd))).smul
        (hθ_meas.comp measurable_snd), fun x _ ↦ ?_,
    fun x _ ↦ le_of_eq (noisyLabelOracle_norm_bias hv hu_lip hyθ hglm heps0
      (hθ4.mono_exponent (by norm_num)) (hbθ.integrable one_le_two)
      (hepsθ.integrable one_le_two) x),
    fun x _ ↦ noisyLabelOracle_variance_le hv hu_lip hyθ hglm heps0 hu_mono hrUnder hς hθ4 hbθ
      hepsθ h4m x⟩
  rw [show (noisyLabelOracle ν θ u xStar bLam epsLam rUnder rBar ς cost).query x = fun ω ↦
      (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω - (bLam ω • θ ω + epsLam ω • θ ω) by
    funext ω; dsimp only [noisyLabelOracle]; module]
  exact (memLp_u_sub_smul hu_lip hθ4 x xStar).sub (hbθ.add hepsθ)

end NoisyLabelTheorems

/-! ### 3. Section 2.2: LLM completion of missing covariates (GLM) -/

/-- Secant slope `q(a, b) = (u(a) - u(b)) / (a - b)` for `a ≠ b`, and `rUnder` for `a = b`. -/
noncomputable def secantSlope (u : ℝ → ℝ) (rUnder a b : ℝ) : ℝ :=
  if a = b then rUnder else (u a - u b) / (a - b)

/-- Strong-monotonicity lower bound `rUnder ≤ secantSlope u rUnder a b`. -/
theorem le_secantSlope {u : ℝ → ℝ} {rUnder : ℝ}
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b)) (a b : ℝ) :
    rUnder ≤ secantSlope u rUnder a b := by
  rw [secantSlope]; split_ifs with hab
  · exact le_rfl
  · rw [show (u a - u b) / (a - b) = ((u a - u b) * (a - b)) / (a - b) ^ 2 by
      field_simp [sub_ne_zero.mpr hab], le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))]
    exact hu_mono a b

/-- Lipschitz upper bound `secantSlope u rUnder a b ≤ rBar` when `rUnder ≤ rBar`. -/
theorem secantSlope_le {u : ℝ → ℝ} {rUnder rBar : ℝ}
    (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hr : rUnder ≤ rBar) (a b : ℝ) :
    secantSlope u rUnder a b ≤ rBar := by
  rw [secantSlope]; split_ifs with hab
  · exact hr
  · have hp : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    calc _ ≤ |(u a - u b) / (a - b)| := le_abs_self _
      _ = |u a - u b| / |a - b| := abs_div _ _
      _ ≤ (rBar * |a - b|) / |a - b| := div_le_div_of_nonneg_right (hu_lip a b) hp.le
      _ = rBar := mul_div_cancel_right₀ rBar hp.ne'

/-- Exact secant slope identity `u a - u b = secantSlope u rUnder a b * (a - b)`. -/
theorem sub_eq_secantSlope_mul (u : ℝ → ℝ) (rUnder a b : ℝ) :
    u a - u b = secantSlope u rUnder a b * (a - b) := by
  rw [secantSlope]; split_ifs with hab
  · simp [hab]
  · exact (div_mul_cancel₀ (u a - u b) (sub_ne_zero.mpr hab)).symm

/-- For linear regression `u = id`, `secantSlope id 1 a b = 1` identically. -/
@[simp]
theorem secantSlope_id (a b : ℝ) : secantSlope id 1 a b = 1 := by
  rw [secantSlope]; split_ifs with hab
  · rfl
  · exact div_self (sub_ne_zero.mpr hab)

/-- Secant curvature operator `Q(x) = E[q(⟨θ, x⟩, ⟨θ, x^*⟩) θ θᵀ]` (`Section 2.2`). -/
noncomputable def curvatureOp (ν : Measure Ω) (θ : Ω → EuclideanSpace ℝ (Fin d)) (u : ℝ → ℝ)
    (rUnder : ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ ω, secantSlope u rUnder (inner ℝ (θ ω) x) (inner ℝ (θ ω) xStar) •
    InnerProductSpace.rankOne ℝ (θ ω) (θ ω) ∂ν

private lemma abs_secantSlope_le {u : ℝ → ℝ} {rUnder rBar : ℝ}
    (hm : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
    (hl : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (a b : ℝ) :
    |secantSlope u rUnder a b| ≤ max |rUnder| rBar := by
  have hr : rUnder ≤ rBar := by
    have h1 := hm 1 0; have h2 := hl 1 0; simp only [sub_zero, one_pow, mul_one, abs_one] at h1 h2
    exact le_trans h1 (le_trans (le_abs_self _) h2)
  exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _))
    (by linarith [neg_abs_le rUnder, le_secantSlope hm a b]),
    le_trans (secantSlope_le hl hr a b) (le_max_right _ _)⟩

/-- Evaluation of `curvatureOp` on a vector `w`. -/
theorem curvatureOp_apply {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ}
    {rUnder rBar : ℝ} (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
    (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ : MemLp θ 2 ν)
    (xStar x w : EuclideanSpace ℝ (Fin d)) :
    curvatureOp ν θ u rUnder xStar x w =
      ∫ ω, (secantSlope u rUnder (inner ℝ (θ ω) x) (inner ℝ (θ ω) xStar) *
        inner ℝ (θ ω) w) • θ ω ∂ν := by
  have hqm : Measurable (fun p : ℝ × ℝ ↦ secantSlope u rUnder p.1 p.2) :=
    Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet measurable_const
      ((((continuous_of_lip hu_lip).measurable.comp measurable_fst).sub
        ((continuous_of_lip hu_lip).measurable.comp measurable_snd)).div
          (measurable_fst.sub measurable_snd))
  have hint : Integrable (fun ω ↦ secantSlope u rUnder (inner ℝ (θ ω) x) (inner ℝ (θ ω) xStar) •
      InnerProductSpace.rankOne ℝ (θ ω) (θ ω)) ν :=
    ((hθ.integrable_norm_pow (by decide)).const_mul (max |rUnder| rBar)).mono'
      ((hqm.comp_aemeasurable ((aesm_inner hθ.aestronglyMeasurable x).aemeasurable.prodMk
        (aesm_inner hθ.aestronglyMeasurable xStar).aemeasurable)).aestronglyMeasurable.smul
        (continuous_rankOne_self.comp_aestronglyMeasurable hθ.aestronglyMeasurable))
      (Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs, InnerProductSpace.norm_rankOne, ← sq]
        exact mul_le_mul_of_nonneg_right (abs_secantSlope_le hu_mono hu_lip _ _) (sq_nonneg _))
  have h := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).integral_comp_comm hint
  simpa [curvatureOp, InnerProductSpace.rankOne_apply, smul_smul] using h.symm

/-- Action of `curvatureOp` on `x - xStar` recovers `E[(u(⟨θ, x⟩) - u(⟨θ, x^*⟩)) θ]`. -/
theorem curvatureOp_apply_sub {ν : Measure Ω} {θ : Ω → EuclideanSpace ℝ (Fin d)} {u : ℝ → ℝ}
    {rUnder rBar : ℝ} (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
    (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ : MemLp θ 2 ν)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    curvatureOp ν θ u rUnder xStar x (x - xStar) =
      ∫ ω, (u (inner ℝ (θ ω) x) - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν := by
  rw [curvatureOp_apply hu_mono hu_lip hθ xStar x (x - xStar)]
  congr 1; funext ω; rw [inner_sub_right, ← sub_eq_secantSlope_mul]

/-- For linear regression `u = id`, `curvatureOp ν θ id 1 xStar x = covOp ν θ`. -/
@[simp]
theorem curvatureOp_id_eq_covOp (ν : Measure Ω) (θ : Ω → EuclideanSpace ℝ (Fin d))
    (xStar x : EuclideanSpace ℝ (Fin d)) : curvatureOp ν θ id 1 xStar x = covOp ν θ := by
  simp [curvatureOp, covOp]

/-- Curvature mismatch supremum `Δ_λ(D) = sup_{‖x - x^*‖ ≤ D} ‖Q_λ(x) - Q(x)‖` (`Section 2.2`). -/
noncomputable def curvatureMismatchSup (ν : Measure Ω) (θ θTilde : Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ → ℝ) (rUnder : ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (D : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin d), ‖x - xStar‖ ≤ D ∧
    r = ‖curvatureOp ν θTilde u rUnder xStar x - curvatureOp ν θ u rUnder xStar x‖}

/-- Pointwise operator-norm domination by `curvatureMismatchSup` on `‖x - xStar‖ ≤ D`. -/
theorem opNorm_curvatureOp_sub_le {ν : Measure Ω} {θ θTilde : Ω → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → ℝ} {rUnder rBar D : ℝ}
    (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
    (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ : MemLp θ 2 ν)
    (hθTilde : MemLp θTilde 2 ν) {xStar x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - xStar‖ ≤ D) :
    ‖curvatureOp ν θTilde u rUnder xStar x - curvatureOp ν θ u rUnder xStar x‖ ≤
      curvatureMismatchSup ν θ θTilde u rUnder xStar D := by
  set M := max |rUnder| rBar
  have hbd : ∀ (ψ : Ω → EuclideanSpace ℝ (Fin d)), MemLp ψ 2 ν →
      ∀ z, ‖curvatureOp ν ψ u rUnder xStar z‖ ≤ M * ∫ ω, ‖ψ ω‖ ^ 2 ∂ν := fun ψ hψ z ↦ by
    rw [curvatureOp, ← integral_const_mul]
    exact le_trans (norm_integral_le_integral_norm _)
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hψ.integrable_norm_pow (by decide)).const_mul M) (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [norm_smul, Real.norm_eq_abs, InnerProductSpace.norm_rankOne, ← sq]
          exact mul_le_mul_of_nonneg_right (abs_secantSlope_le hu_mono hu_lip _ _) (sq_nonneg _)))
  refine le_csSup ⟨M * ∫ ω, ‖θTilde ω‖ ^ 2 ∂ν + M * ∫ ω, ‖θ ω‖ ^ 2 ∂ν, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨z, _, rfl⟩
  exact le_trans (norm_sub_le _ _) (add_le_add (hbd θTilde hθTilde z) (hbd θ hθ z))

/-- Bias at the optimum `b_λ = g_λ(x^*) = E[(u(⟨θ̃_λ, x^*⟩) - y) θ̃_λ]` (`Section 2.2`). -/
@[expose]
noncomputable def missingCovBiasAtOpt (ν : Measure Ω) (θTilde : Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ → ℝ) (y : Ω → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, (u (inner ℝ (θTilde ω) xStar) - y ω) • θTilde ω ∂ν

/-- Residual variance at the optimum `σ̄_{λ,*}² = E‖G_λ(x^*; θ̃_λ, y) - g_λ(x^*)‖²` (`Section 2.2`).
-/
@[expose]
noncomputable def missingCovResidualVarSq (ν : Measure Ω) (θTilde : Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ → ℝ) (y : Ω → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ‖(u (inner ℝ (θTilde ω) xStar) - y ω) • θTilde ω -
    missingCovBiasAtOpt ν θTilde u y xStar‖ ^ 2 ∂ν

/-- Stochastic oracle induced by LLM completion `θ̃_λ` of missing covariates (`Section 2.2`). -/
noncomputable def missingCovOracle (ν : Measure Ω) (θTilde : Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ → ℝ) (y : Ω → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (bias stateModulus cost : ℝ) : StochasticOracle d Ω where
  query := fun x ω ↦ (u (inner ℝ (θTilde ω) x) - y ω) • θTilde ω
  cost := cost
  bias := bias
  stateModulus := stateModulus
  residualVarSq := 2 * missingCovResidualVarSq ν θTilde u y xStar

section MissingCovGLMTheorems
variable {ν : Measure Ω} [IsProbabilityMeasure ν] {θ θTilde : Ω → EuclideanSpace ℝ (Fin d)}
  {v u : ℝ → ℝ} {y : Ω → ℝ} {rUnder rBar ςLam bias stateModulus cost D : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)}
  (hv : ∀ t, HasDerivAt v (u t) t)
  (hu_mono : ∀ a b, rUnder * (a - b) ^ 2 ≤ (u a - u b) * (a - b))
  (hu_lip : ∀ a b, |u a - u b| ≤ rBar * |a - b|) (hθ : MemLp θ 2 ν)
  (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν)
  (hglm : ∫ ω, (y ω - u (inner ℝ (θ ω) xStar)) • θ ω ∂ν = 0)
include hv hu_mono hu_lip hθ hyθ hglm

/-- Exact GLM bias decomposition (`Eq. (2.10)`):
`g_λ(x) - ∇f(x) = g_λ(x^*) + (Q_λ(x) - Q(x))(x - x^*)`. -/
theorem missingCovOracle_bias_decomp (hθTilde : MemLp θTilde 2 ν)
    (hyθTilde : Integrable (fun ω ↦ y ω • θTilde ω) ν) (x : EuclideanSpace ℝ (Fin d)) :
    (missingCovOracle ν θTilde u y xStar bias stateModulus cost).meanGrad ν x -
        gradient (glmObjective ν θ v y) x =
      missingCovBiasAtOpt ν θTilde u y xStar +
        (curvatureOp ν θTilde u rUnder xStar x - curvatureOp ν θ u rUnder xStar x) (x - xStar) := by
  have h1 := integrable_sub_smul (integrable_u_smul hu_lip hθTilde xStar) hyθTilde
  have h2 := integrable_sub_smul (integrable_u_smul hu_lip hθTilde x)
    (integrable_u_smul hu_lip hθTilde xStar)
  have hmg : (missingCovOracle ν θTilde u y xStar bias stateModulus cost).meanGrad ν x =
      missingCovBiasAtOpt ν θTilde u y xStar +
        curvatureOp ν θTilde u rUnder xStar x (x - xStar) := by
    rw [StochasticOracle.meanGrad_def, missingCovBiasAtOpt,
      curvatureOp_apply_sub hu_mono hu_lip hθTilde xStar x, ← integral_add h1 h2]
    congr 1; funext ω; dsimp only [missingCovOracle]; module
  rw [hmg, (hasGradientAt_glmObjective hv hu_lip hθ hyθ hglm x).gradient,
    ← curvatureOp_apply_sub hu_mono hu_lip hθ xStar x, sub_apply]; abel

/-- Uniform GLM bias bound (`Eq. (2.11)`): for `‖x - x^*‖ ≤ D`,
`‖g_λ(x) - ∇f(x)‖ ≤ ‖g_λ(x^*)‖ + Δ_λ(D) D`. -/
theorem missingCovOracle_norm_bias_le (hθTilde : MemLp θTilde 2 ν)
    (hyθTilde : Integrable (fun ω ↦ y ω • θTilde ω) ν) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - xStar‖ ≤ D) :
    ‖(missingCovOracle ν θTilde u y xStar bias stateModulus cost).meanGrad ν x -
        gradient (glmObjective ν θ v y) x‖ ≤
      ‖missingCovBiasAtOpt ν θTilde u y xStar‖ +
        curvatureMismatchSup ν θ θTilde u rUnder xStar D * D := by
  rw [missingCovOracle_bias_decomp hv hu_mono hu_lip hθ hyθ hglm hθTilde hyθTilde x]
  have hs := opNorm_curvatureOp_sub_le hu_mono hu_lip hθ hθTilde hx
  exact le_trans (norm_add_le _ _) (add_le_add le_rfl (le_trans (ContinuousLinearMap.le_opNorm _ _)
    (mul_le_mul hs hx (norm_nonneg _) (le_trans (norm_nonneg _) hs))))

/-- GLM state-dependent variance bound (`Eq. (2.12)`). -/
theorem missingCovOracle_variance_le (hrUnder : 0 < rUnder) (hς : 0 ≤ ςLam)
    (hθTilde4 : MemLp θTilde 4 ν) (hyθTilde : MemLp (fun ω ↦ y ω • θTilde ω) 2 ν)
    (h4m : ∀ w, ∫ ω, ‖θTilde ω‖ ^ 2 * (inner ℝ (θTilde ω) w) ^ 2 ∂ν ≤ ςLam * covQuad ν θ w)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖(missingCovOracle ν θTilde u y xStar bias stateModulus cost).query x ω -
        (missingCovOracle ν θTilde u y xStar bias stateModulus cost).meanGrad ν x‖ ^ 2 ∂ν ≤
      (4 * rBar ^ 2 * ςLam / rUnder) * (glmObjective ν θ v y x - glmObjective ν θ v y xStar) +
        2 * missingCovResidualVarSq ν θTilde u y xStar := by
  set so := missingCovOracle ν θTilde u y xStar bias stateModulus cost
  have hA := memLp_u_sub_smul hu_lip hθTilde4 x xStar
  have hqS := memLp_sub_smul (memLp_u_smul hu_lip hθTilde4 xStar) hyθTilde
  set C : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (u (inner ℝ (θTilde ω) xStar) - y ω) • θTilde ω - missingCovBiasAtOpt ν θTilde u y xStar
  have hC0 : ∫ ω, C ω ∂ν = 0 := by
    rw [integral_sub (hqS.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul]; exact sub_self _
  have hmg : so.meanGrad ν x =
      (∫ s, (u (inner ℝ (θTilde s) x) - u (inner ℝ (θTilde s) xStar)) • θTilde s ∂ν) +
        missingCovBiasAtOpt ν θTilde u y xStar := by
    rw [StochasticOracle.meanGrad_def, missingCovBiasAtOpt,
      ← integral_add (hA.integrable one_le_two) (hqS.integrable one_le_two)]
    congr 1; funext ω; dsimp only [so, missingCovOracle]; module
  simp_rw [show ∀ ω, so.query x ω - so.meanGrad ν x =
      ((u (inner ℝ (θTilde ω) x) - u (inner ℝ (θTilde ω) xStar)) • θTilde ω + C ω) -
        ∫ s, (u (inner ℝ (θTilde s) x) - u (inner ℝ (θTilde s) xStar)) • θTilde s ∂ν from
      fun ω ↦ by rw [hmg]; dsimp only [so, missingCovOracle, C]; module]
  exact glm_variance_from_decomp hv hu_lip hθ hyθ hu_mono hrUnder hς hθTilde4
    (hqS.sub (memLp_const _)) hC0 hglm (h4m (x - xStar))

/-- Full GLM mixed-fidelity oracle verification (`Section 2.2`) for `missingCovOracle`. -/
theorem isMixedFidelityOracle_missingCovOracle (X : Set (EuclideanSpace ℝ (Fin d)))
    (hrUnder : 0 < rUnder) (hς : 0 ≤ ςLam) (hD : 0 ≤ D) (hcost : 0 ≤ cost)
    (hθTilde_meas : Measurable θTilde) (hy_meas : Measurable y) (hθTilde4 : MemLp θTilde 4 ν)
    (hyθTilde : MemLp (fun ω ↦ y ω • θTilde ω) 2 ν) (hX_diam : ∀ x ∈ X, ‖x - xStar‖ ≤ D)
    (h4m : ∀ w, ∫ ω, ‖θTilde ω‖ ^ 2 * (inner ℝ (θTilde ω) w) ^ 2 ∂ν ≤ ςLam * covQuad ν θ w) :
    IsMixedFidelityOracle ν X (glmObjective ν θ v y) (glmObjective ν θ v y xStar)
      (missingCovOracle ν θTilde u y xStar
        (‖missingCovBiasAtOpt ν θTilde u y xStar‖ +
          curvatureMismatchSup ν θ θTilde u rUnder xStar D * D)
        (4 * rBar ^ 2 * ςLam / rUnder) cost) := by
  have hθTilde2 : MemLp θTilde 2 ν := hθTilde4.mono_exponent (by norm_num)
  have hΔ : 0 ≤ curvatureMismatchSup ν θ θTilde u rUnder xStar D :=
    le_trans (norm_nonneg _) (opNorm_curvatureOp_sub_le hu_mono hu_lip hθ hθTilde2 (x := xStar)
      (by simpa [sub_self, norm_zero] using hD))
  refine ⟨hcost, add_nonneg (norm_nonneg _) (mul_nonneg hΔ hD),
    div_nonneg (by positivity) hrUnder.le,
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _),
    (((continuous_of_lip hu_lip).measurable.comp (measurable_inner_snd hθTilde_meas)).sub
      (hy_meas.comp measurable_snd)).smul (hθTilde_meas.comp measurable_snd),
    fun x _ ↦ memLp_sub_smul (memLp_u_smul hu_lip hθTilde4 x) hyθTilde,
    fun x hx ↦ missingCovOracle_norm_bias_le hv hu_mono hu_lip hθ hyθ hglm hθTilde2
      (hyθTilde.integrable one_le_two) (hX_diam x hx),
    fun x _ ↦ missingCovOracle_variance_le hv hu_mono hu_lip hθ hyθ hglm hrUnder hς hθTilde4
      hyθTilde h4m x⟩

end MissingCovGLMTheorems

/-! ### 4. Section 2.2: Linear regression specialization -/

private lemma hasDerivAt_half_sq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (id t) t :=
  ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp)
private lemma id_mono (a b : ℝ) : (1 : ℝ) * (a - b) ^ 2 ≤ (id a - id b) * (a - b) := by simp [sq]
private lemma id_lip (a b : ℝ) : |id a - id b| ≤ (1 : ℝ) * |a - b| := by simp

/-- Centered outer-product fluctuation `M_{λ,ξ} = θ̃_λ θ̃_λᵀ - Σ_λ` (`Section 2.2`). -/
@[expose]
noncomputable def outerProdFluctuation (ν : Measure Ω) (θTilde : Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  InnerProductSpace.rankOne ℝ (θTilde ω) (θTilde ω) - covOp ν θTilde

/-- Expected squared outer-product fluctuation `E[M_{λ,ξ}ᵀ M_{λ,ξ}]` (`Section 2.2`). Being
symmetric positive semidefinite, its operator norm coincides with `λ_max(E[M_{λ,ξ}ᵀ M_{λ,ξ}])`. -/
noncomputable def fluctuationSecondMomentOp (ν : Measure Ω)
    (θTilde : Ω → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ ω, (outerProdFluctuation ν θTilde ω).comp (outerProdFluctuation ν θTilde ω) ∂ν

private lemma outerProdFluctuation_symm {ν : Measure Ω} {θTilde : Ω → EuclideanSpace ℝ (Fin d)}
    (hθTilde : MemLp θTilde 2 ν) (ω : Ω) (u w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (outerProdFluctuation ν θTilde ω u) w =
      inner ℝ u (outerProdFluctuation ν θTilde ω w) := by
  have hint : ∀ z, Integrable (fun s ↦ (inner ℝ (θTilde s) z) • θTilde s) ν := fun z ↦
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) z).integrable_comp
      (integrable_rankOne_self hθTilde)).congr
        (Eventually.of_forall fun s ↦ by simp [InnerProductSpace.rankOne_apply])
  have hcov : inner ℝ (covOp ν θTilde u) w = inner ℝ u (covOp ν θTilde w) := by
    rw [covOp_apply hθTilde u, covOp_apply hθTilde w]
    have hL := (innerSL ℝ w).integral_comp_comm (hint u)
    have hR := (innerSL ℝ u).integral_comp_comm (hint w)
    simp only [innerSL_apply_apply, real_inner_smul_right] at hL hR
    rw [real_inner_comm, ← hL, ← hR]; congr 1; funext s
    rw [real_inner_comm w (θTilde s), real_inner_comm u (θTilde s)]; ring
  simp only [outerProdFluctuation, sub_apply, inner_sub_left, inner_sub_right,
    InnerProductSpace.rankOne_apply, real_inner_smul_left, real_inner_smul_right]
  rw [hcov, real_inner_comm u (θTilde ω)]; ring
private lemma integrable_outerProdFluctuation_sq {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θTilde : Ω → EuclideanSpace ℝ (Fin d)} (hθTilde4 : MemLp θTilde 4 ν) :
    Integrable
      (fun ω ↦ (outerProdFluctuation ν θTilde ω).comp (outerProdFluctuation ν θTilde ω)) ν := by
  set M := outerProdFluctuation ν θTilde
  have hM : AEStronglyMeasurable M ν :=
    (continuous_rankOne_self.comp_aestronglyMeasurable hθTilde4.aestronglyMeasurable).sub
      aestronglyMeasurable_const
  refine (show Integrable (fun ω ↦ 2 * ‖θTilde ω‖ ^ 4 + 2 * ‖covOp ν θTilde‖ ^ 2) ν from
    ((hθTilde4.integrable_norm_pow (by decide)).const_mul 2).add (integrable_const _)).mono'
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hM.prodMk hM)) (Eventually.of_forall fun ω ↦ by
      have h1 := ContinuousLinearMap.opNorm_comp_le (M ω) (M ω); rw [← sq] at h1
      have h2 : ‖M ω‖ ^ 2 ≤ 2 * (‖θTilde ω‖ * ‖θTilde ω‖) ^ 2 + 2 * ‖covOp ν θTilde‖ ^ 2 := by
        simpa [M, outerProdFluctuation, sub_eq_add_neg, norm_neg, InnerProductSpace.norm_rankOne]
          using norm_add_sq_le_two (InnerProductSpace.rankOne ℝ (θTilde ω) (θTilde ω))
            (-covOp ν θTilde)
      linarith)

/-- Symmetry of `fluctuationSecondMomentOp ν θTilde` (`E[M_{λ,ξ}ᵀ M_{λ,ξ}]`). -/
theorem fluctuationSecondMomentOp_isSymmetric {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θTilde : Ω → EuclideanSpace ℝ (Fin d)} (hθTilde4 : MemLp θTilde 4 ν)
    (u w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (fluctuationSecondMomentOp ν θTilde u) w =
      inner ℝ u (fluctuationSecondMomentOp ν θTilde w) := by
  have hint := integrable_outerProdFluctuation_sq hθTilde4
  have hθ2 : MemLp θTilde 2 ν := hθTilde4.mono_exponent (by norm_num)
  have happ : ∀ z, fluctuationSecondMomentOp ν θTilde z =
      ∫ ω, outerProdFluctuation ν θTilde ω (outerProdFluctuation ν θTilde ω z) ∂ν := fun z ↦ by
    simpa [fluctuationSecondMomentOp] using
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) z).integral_comp_comm hint).symm
  have hzu : Integrable
      (fun ω ↦ outerProdFluctuation ν θTilde ω (outerProdFluctuation ν θTilde ω u)) ν := by
    simpa using (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) u).integrable_comp hint
  have hzw : Integrable
      (fun ω ↦ outerProdFluctuation ν θTilde ω (outerProdFluctuation ν θTilde ω w)) ν := by
    simpa using (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).integrable_comp hint
  rw [happ u, happ w, real_inner_comm w _]
  change innerSL ℝ w _ = innerSL ℝ u _
  rw [← (innerSL ℝ w).integral_comp_comm hzu, ← (innerSL ℝ u).integral_comp_comm hzw]
  congr 1; funext ω
  simp only [innerSL_apply_apply]
  rw [← outerProdFluctuation_symm hθ2 ω, ← outerProdFluctuation_symm hθ2 ω, real_inner_comm]

/-- Positive semidefiniteness of `fluctuationSecondMomentOp ν θTilde`. -/
theorem inner_fluctuationSecondMomentOp_nonneg {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θTilde : Ω → EuclideanSpace ℝ (Fin d)} (hθTilde4 : MemLp θTilde 4 ν)
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ (fluctuationSecondMomentOp ν θTilde u) u := by
  have hint := integrable_outerProdFluctuation_sq hθTilde4
  have hθ2 : MemLp θTilde 2 ν := hθTilde4.mono_exponent (by norm_num)
  have hzu : Integrable
      (fun ω ↦ outerProdFluctuation ν θTilde ω (outerProdFluctuation ν θTilde ω u)) ν := by
    simpa using (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) u).integrable_comp hint
  have happ : fluctuationSecondMomentOp ν θTilde u =
      ∫ ω, outerProdFluctuation ν θTilde ω (outerProdFluctuation ν θTilde ω u) ∂ν := by
    simpa [fluctuationSecondMomentOp] using
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) u).integral_comp_comm hint).symm
  rw [happ, real_inner_comm]
  change 0 ≤ innerSL ℝ u _
  rw [← (innerSL ℝ u).integral_comp_comm hzu]
  refine integral_nonneg fun ω ↦ ?_
  simp only [innerSL_apply_apply]
  rw [← outerProdFluctuation_symm hθ2 ω]
  exact real_inner_self_nonneg

/-- Rayleigh-quotient upper bound: for any unit vector `u`, `⟪S u, u⟫ ≤ ‖S‖`. -/
theorem inner_fluctuationSecondMomentOp_le_norm {ν : Measure Ω}
    {θTilde : Ω → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    inner ℝ (fluctuationSecondMomentOp ν θTilde u) u ≤ ‖fluctuationSecondMomentOp ν θTilde‖ := by
  calc inner ℝ (fluctuationSecondMomentOp ν θTilde u) u
      ≤ ‖fluctuationSecondMomentOp ν θTilde u‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (‖fluctuationSecondMomentOp ν θTilde‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right ((fluctuationSecondMomentOp ν θTilde).le_opNorm u)
          (norm_nonneg u)
    _ = ‖fluctuationSecondMomentOp ν θTilde‖ := by rw [hu, mul_one, mul_one]

/-- Spectral attainment (`Section 2.2`, `λ_max(E[M_{λ,ξ}ᵀ M_{λ,ξ}]) = ‖E[M_{λ,ξ}ᵀ M_{λ,ξ}]‖`):
for `0 < d`, `fluctuationSecondMomentOp ν θTilde` attains its operator norm as the maximal
Rayleigh quotient / largest eigenvalue on the unit sphere. -/
theorem exists_unit_inner_fluctuationSecondMomentOp_eq_norm {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θTilde : Ω → EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hθTilde4 : MemLp θTilde 4 ν) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      inner ℝ (fluctuationSecondMomentOp ν θTilde u) u = ‖fluctuationSecondMomentOp ν θTilde‖ := by
  set S := fluctuationSecondMomentOp ν θTilde
  have hsymm : S.toLinearMap.IsSymmetric := fluctuationSecondMomentOp_isSymmetric hθTilde4
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set b := hsymm.eigenvectorBasis hfin
  set ev := hsymm.eigenvalues hfin
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) ev hne
  have hev_nn : ∀ i, 0 ≤ ev i := fun i ↦ by
    have h1 := inner_fluctuationSecondMomentOp_nonneg hθTilde4 (b i)
    have h2 : S (b i) = ev i • b i := hsymm.apply_eigenvectorBasis hfin i
    rw [h2, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at h1
    exact h1
  have hnorm_le : ‖S‖ ≤ ev i₀ := by
    refine ContinuousLinearMap.opNorm_le_bound S (hev_nn i₀) fun x ↦ ?_
    have hsq : ‖S x‖ ^ 2 ≤ (ev i₀ * ‖x‖) ^ 2 := by
      rw [← b.repr.norm_map (S x), ← b.repr.norm_map x, mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [b.repr_apply_apply, b.repr_apply_apply]
      have hcoord : inner ℝ (b i) (S x) = ev i * inner ℝ (b i) x := by
        rw [← fluctuationSecondMomentOp_isSymmetric hθTilde4 (b i) x,
          show S (b i) = ev i • b i from hsymm.apply_eigenvectorBasis hfin i, real_inner_smul_left]
      rw [hcoord, Real.norm_eq_abs, abs_mul, mul_pow, abs_of_nonneg (hev_nn i), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hev_nn i) (hi₀ i (Finset.mem_univ i)) 2) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg (hev_nn i₀) (norm_nonneg x))
  refine ⟨b i₀, b.orthonormal.1 i₀, ?_⟩
  have hval : inner ℝ (S (b i₀)) (b i₀) = ev i₀ := by
    rw [show S (b i₀) = ev i₀ • b i₀ from hsymm.apply_eigenvectorBasis hfin i₀,
      real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow, mul_one]
  exact le_antisymm (inner_fluctuationSecondMomentOp_le_norm (b.orthonormal.1 i₀)) (hval ▸ hnorm_le)

/-- Operator norm equals the supremum of the Rayleigh quotient on the unit sphere (`0 < d`). -/
theorem norm_fluctuationSecondMomentOp_eq_sSup_rayleigh {ν : Measure Ω} [IsProbabilityMeasure ν]
    {θTilde : Ω → EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hθTilde4 : MemLp θTilde 4 ν) :
    ‖fluctuationSecondMomentOp ν θTilde‖ =
      sSup {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d),
        ‖u‖ = 1 ∧ inner ℝ (fluctuationSecondMomentOp ν θTilde u) u = r} := by
  obtain ⟨u₀, hu₀, hEq⟩ := exists_unit_inner_fluctuationSecondMomentOp_eq_norm hd hθTilde4
  have hG : IsGreatest {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ = 1 ∧ inner ℝ (fluctuationSecondMomentOp ν θTilde u) u = r}
      ‖fluctuationSecondMomentOp ν θTilde‖ := by
    refine ⟨⟨u₀, hu₀, hEq⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact inner_fluctuationSecondMomentOp_le_norm hu
  exact hG.csSup_eq.symm

section LinRegTheorems
variable {ν : Measure Ω} [IsProbabilityMeasure ν] {θ θTilde : Ω → EuclideanSpace ℝ (Fin d)}
  {y : Ω → ℝ} {bias stateModulus cost D μ : ℝ}

/-- Hessian-mismatch bias decomposition for linear regression (`Eq. (2.13)`):
`g_λ(x) - ∇f(x) = b_λ + (Σ_λ - Σ)(x - x^*)`. -/
theorem linReg_missingCovOracle_bias_decomp (hθ : MemLp θ 2 ν) (hθTilde : MemLp θTilde 2 ν)
    (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν) (hyθTilde : Integrable (fun ω ↦ y ω • θTilde ω) ν)
    {xStar : EuclideanSpace ℝ (Fin d)} (hglm : ∫ ω, (y ω - inner ℝ (θ ω) xStar) • θ ω ∂ν = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (missingCovOracle ν θTilde id y xStar bias stateModulus cost).meanGrad ν x -
        gradient (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y) x =
      missingCovBiasAtOpt ν θTilde id y xStar + (covOp ν θTilde - covOp ν θ) (x - xStar) := by
  simpa using missingCovOracle_bias_decomp (rUnder := 1) (rBar := 1)
    hasDerivAt_half_sq id_mono id_lip hθ hyθ hglm hθTilde hyθTilde x

/-- Linear regression uniform bias bound `‖g_λ(x) - ∇f(x)‖ ≤ ‖b_λ‖ + ‖Σ_λ - Σ‖ D`. -/
theorem linReg_missingCovOracle_norm_bias_le (hθ : MemLp θ 2 ν) (hθTilde : MemLp θTilde 2 ν)
    (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν) (hyθTilde : Integrable (fun ω ↦ y ω • θTilde ω) ν)
    {xStar x : EuclideanSpace ℝ (Fin d)} (hglm : ∫ ω, (y ω - inner ℝ (θ ω) xStar) • θ ω ∂ν = 0)
    (hx : ‖x - xStar‖ ≤ D) :
    ‖(missingCovOracle ν θTilde id y xStar bias stateModulus cost).meanGrad ν x -
        gradient (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y) x‖ ≤
      ‖missingCovBiasAtOpt ν θTilde id y xStar‖ + ‖covOp ν θTilde - covOp ν θ‖ * D := by
  rw [linReg_missingCovOracle_bias_decomp hθ hθTilde hyθ hyθTilde hglm x]
  exact le_trans (norm_add_le _ _) (add_le_add le_rfl (le_trans
    ((covOp ν θTilde - covOp ν θ).le_opNorm _) (mul_le_mul_of_nonneg_left hx (norm_nonneg _))))

/-- Centered gradient fluctuation decomposition for linear regression (`Section 2.2`):
`G_λ(x; θ̃_λ, y) - g_λ(x) = M_{λ,ξ}(x - x^*) + G_λ(x^*; θ̃_λ, y) - g_λ(x^*)`. -/
theorem linReg_missingCovOracle_centered_decomp (hθTilde : MemLp θTilde 2 ν)
    (hyθTilde : Integrable (fun ω ↦ y ω • θTilde ω) ν)
    (xStar x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (missingCovOracle ν θTilde id y xStar bias stateModulus cost).query x ω -
        (missingCovOracle ν θTilde id y xStar bias stateModulus cost).meanGrad ν x =
      outerProdFluctuation ν θTilde ω (x - xStar) +
        ((missingCovOracle ν θTilde id y xStar bias stateModulus cost).query xStar ω -
          missingCovBiasAtOpt ν θTilde id y xStar) := by
  set so := missingCovOracle ν θTilde id y xStar bias stateModulus cost
  have h1 := integrable_sub_smul (integrable_u_smul id_lip hθTilde xStar) hyθTilde
  have h2 : Integrable (fun s ↦ (inner ℝ (θTilde s) (x - xStar)) • θTilde s) ν :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (x - xStar)).integrable_comp
      (integrable_rankOne_self hθTilde)).congr (Eventually.of_forall fun s ↦ by
        simp only [ContinuousLinearMap.apply_apply, InnerProductSpace.rankOne_apply])
  have hmg : so.meanGrad ν x =
      covOp ν θTilde (x - xStar) + missingCovBiasAtOpt ν θTilde id y xStar := by
    rw [StochasticOracle.meanGrad_def, covOp_apply hθTilde (x - xStar), missingCovBiasAtOpt,
      ← integral_add h2 h1]
    congr 1; funext s; dsimp only [so, missingCovOracle, id]; rw [inner_sub_right]; module
  rw [hmg, outerProdFluctuation, sub_apply, InnerProductSpace.rankOne_apply]
  dsimp only [so, missingCovOracle, id]; rw [inner_sub_right]; module

/-- Exact quadratic identity `E‖M_{λ,ξ} v‖² = ⟨v, E[M_{λ,ξ}ᵀ M_{λ,ξ}] v⟩`. -/
theorem integral_norm_outerProdFluctuation_sq_eq (hθTilde4 : MemLp θTilde 4 ν)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖outerProdFluctuation ν θTilde ω v‖ ^ 2 ∂ν =
      inner ℝ v (fluctuationSecondMomentOp ν θTilde v) := by
  have hint := integrable_outerProdFluctuation_sq hθTilde4
  set app := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v
  rw [fluctuationSecondMomentOp]; change _ = (innerSL ℝ v) (app _)
  rw [← app.integral_comp_comm hint, ← (innerSL ℝ v).integral_comp_comm (app.integrable_comp hint)]
  congr 1; funext ω
  simp only [app, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply]
  rw [← outerProdFluctuation_symm (hθTilde4.mono_exponent (by norm_num)) ω v,
    real_inner_self_eq_norm_sq]

/-- Fine-grained state-dependent variance bound (`Eq. (2.14)`) for linear
regression: `E‖G_λ(x) - g_λ(x)‖² ≤ (4 ν_λ² / μ)(f(x) - f^*) + 2 σ̄_{λ,*}²`. -/
theorem linReg_missingCovOracle_variance_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ}
    (hμ : 0 < μ) (hθTilde4 : MemLp θTilde 4 ν) (hyθTilde : MemLp (fun ω ↦ y ω • θTilde ω) 2 ν)
    {xStar x : EuclideanSpace ℝ (Fin d)} (hquad : μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - fStar) :
    ∫ ω, ‖(missingCovOracle ν θTilde id y xStar bias stateModulus cost).query x ω -
        (missingCovOracle ν θTilde id y xStar bias stateModulus cost).meanGrad ν x‖ ^ 2 ∂ν ≤
      (4 * ‖fluctuationSecondMomentOp ν θTilde‖ / μ) * (f x - fStar) +
        2 * missingCovResidualVarSq ν θTilde id y xStar := by
  set so := missingCovOracle ν θTilde id y xStar bias stateModulus cost
  set S := fluctuationSecondMomentOp ν θTilde
  have hC : MemLp (fun ω ↦ so.query xStar ω - missingCovBiasAtOpt ν θTilde id y xStar) 2 ν :=
    (memLp_sub_smul (memLp_u_smul id_lip hθTilde4 xStar) hyθTilde).sub (memLp_const _)
  have hM : MemLp (fun ω ↦ outerProdFluctuation ν θTilde ω (x - xStar)) 2 ν := by
    rw [show (fun ω ↦ outerProdFluctuation ν θTilde ω (x - xStar)) =
        (fun ω ↦ (inner ℝ (θTilde ω) (x - xStar)) • θTilde ω) -
          fun _ ↦ covOp ν θTilde (x - xStar) by
      funext ω; simp [outerProdFluctuation, sub_apply, InnerProductSpace.rankOne_apply]]
    exact ((memLp_u_sub_smul id_lip hθTilde4 x xStar).ae_eq
      (Eventually.of_forall fun ω ↦ by simp [inner_sub_right])).sub (memLp_const _)
  have hcent : ∀ ω, so.query x ω - so.meanGrad ν x =
      outerProdFluctuation ν θTilde ω (x - xStar) +
        (so.query xStar ω - missingCovBiasAtOpt ν θTilde id y xStar) :=
    fun ω ↦ linReg_missingCovOracle_centered_decomp (bias := bias)
      (stateModulus := stateModulus) (cost := cost)
      (hθTilde4.mono_exponent (by norm_num)) (hyθTilde.integrable one_le_two) xStar x ω
  have hle : ∫ ω, ‖so.query x ω - so.meanGrad ν x‖ ^ 2 ∂ν ≤
      2 * ∫ ω, ‖outerProdFluctuation ν θTilde ω (x - xStar)‖ ^ 2 ∂ν +
        2 * missingCovResidualVarSq ν θTilde id y xStar := by
    simp_rw [hcent]
    exact integral_norm_add_sq_le hM hC
  have hspec :
      ∫ ω, ‖outerProdFluctuation ν θTilde ω (x - xStar)‖ ^ 2 ∂ν ≤ ‖S‖ * ‖x - xStar‖ ^ 2 := by
    rw [integral_norm_outerProdFluctuation_sq_eq hθTilde4]
    have h1 := real_inner_le_norm (x - xStar) (S (x - xStar))
    have h2 := mul_le_mul_of_nonneg_left (S.le_opNorm (x - xStar)) (norm_nonneg (x - xStar))
    linarith
  have hnorm_le : ‖x - xStar‖ ^ 2 ≤ 2 / μ * (f x - fStar) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  have hnn : 0 ≤ 2 * ‖S‖ := by positivity
  calc _ ≤ 2 * (‖S‖ * ‖x - xStar‖ ^ 2) + 2 * missingCovResidualVarSq ν θTilde id y xStar := by
          linarith
    _ ≤ 2 * (‖S‖ * (2 / μ * (f x - fStar))) +
          2 * missingCovResidualVarSq ν θTilde id y xStar := by nlinarith
    _ = _ := by ring

/-- Full mixed-fidelity oracle verification for linear regression with LLM-completed covariates
(`Section 2.2`, `Eq. (2.13)`, `Eq. (2.14)`). -/
theorem isMixedFidelityOracle_linReg_missingCovOracle (X : Set (EuclideanSpace ℝ (Fin d)))
    (hμ : 0 < μ) (hD : 0 ≤ D) (hcost : 0 ≤ cost) (hθTilde_meas : Measurable θTilde)
    (hy_meas : Measurable y) (hθ : MemLp θ 2 ν) (hθTilde4 : MemLp θTilde 4 ν)
    (hyθ : Integrable (fun ω ↦ y ω • θ ω) ν) (hyθTilde : MemLp (fun ω ↦ y ω • θTilde ω) 2 ν)
    {xStar : EuclideanSpace ℝ (Fin d)} (hX_diam : ∀ x ∈ X, ‖x - xStar‖ ≤ D)
    (hglm : ∫ ω, (y ω - inner ℝ (θ ω) xStar) • θ ω ∂ν = 0)
    (hμ_cov : ∀ v, μ * ‖v‖ ^ 2 ≤ covQuad ν θ v) :
    IsMixedFidelityOracle ν X (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y)
      (glmObjective ν θ (fun t ↦ t ^ 2 / 2) y xStar)
      (missingCovOracle ν θTilde id y xStar
        (‖missingCovBiasAtOpt ν θTilde id y xStar‖ + ‖covOp ν θTilde - covOp ν θ‖ * D)
        (4 * ‖fluctuationSecondMomentOp ν θTilde‖ / μ) cost) := by
  refine ⟨hcost, add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hD),
    div_nonneg (by positivity) hμ.le,
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ sq_nonneg _),
    ((measurable_inner_snd hθTilde_meas).sub (hy_meas.comp measurable_snd)).smul
      (hθTilde_meas.comp measurable_snd),
    fun x _ ↦ memLp_sub_smul (memLp_u_smul id_lip hθTilde4 x) hyθTilde,
    fun x hx ↦ linReg_missingCovOracle_norm_bias_le hθ (hθTilde4.mono_exponent (by norm_num)) hyθ
      (hyθTilde.integrable one_le_two) hglm (hX_diam x hx), fun x _ ↦ ?_⟩
  have hgap := glmObjective_sub_ge_covQuad hasDerivAt_half_sq id_lip hθ hyθ id_mono
    (scalar_mean_of_vec_mean id_lip hθ hyθ hglm (x - xStar))
  exact linReg_missingCovOracle_variance_le hμ hθTilde4 hyθTilde (by linarith [hμ_cov (x - xStar)])

end LinRegTheorems

end Papers.arxiv_2610_21139
