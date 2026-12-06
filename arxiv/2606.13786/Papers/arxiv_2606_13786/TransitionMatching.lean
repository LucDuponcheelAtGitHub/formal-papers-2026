module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariadna Ribes Metidieri, Béatrice Bonga,
   Badri Krishnan, José Luis Jaramillo, "Universality in the Transition from Inspiral to Plunge
   for Extreme-Mass-Ratio-Inspirals: High-Accuracy Analytic Solutions and Catastrophe Theory",
   arXiv:2606.13786 (v2), https://arxiv.org/abs/2606.13786. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13786.KerrGeodesics
public import Papers.arxiv_2606_13786.PainleveTritronquee
public import PaperLib.Dynamics.Flow.QuasiHomogeneous.Kovalevskaya
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Transition-to-Plunge Asymptotic Matching and Painlevé Test

Standard Lean axioms formalization of Sec. IV and Sec. V.A of `arXiv:2606.13786v2`: matched
transition-to-plunge trajectories and the Kowalevski–Gambier Painlevé test under analytic forcing.

## Main declarations

- **Matching**: `rTrans`, `xPlunge`, `rPlunge`, `rTransRight`, `rPlungeLeft`, `rMatched`,
  `xPlunge_bounds`, `rPlunge_bounds`, `hasDerivAt_xPlunge`, `xPlunge_solves_ode`,
  `rPlunge_solves_ode`, `rPlunge_solves_kerrRadialPot_at_ISSO`, `rTrans_sub_rTransRight_tendsto`,
  `rPlunge_sub_rPlungeLeft_isBigO`, `rTransRight_eq_rPlungeLeft_at_ISSO`,
  `rMatched_sub_rPlunge_tendsto`, `rMatched_sub_rTrans_isBigO_at_ISSO`.
- **Painlevé test & witnesses**: `painleveTest_dominantBalance`, `fuchsIndicial`,
  `fuchsIndicial_eq_mul`, `fuchsIndicial_eq_zero_iff`, `linearized_dominant_balance`,
  `fuchsIndicial_eq_eval_charpoly_kovalevskayaMatrix`,
  `fuchsIndicial_eq_zero_iff_isRoot_kovalevskayaMatrix`, `perturbedLaurentCoeff`,
  `laurentODEResidualCoeff`, `laurentODEResidualCoeff_eq_zero_le_five`,
  `laurentODEResidualCoeff_six`, `laurentODEResidualCoeff_six_eq_zero_iff`,
  `perturbedLaurentCoeff_solves_all`, `perturbedLaurentCoeff_unique`,
  `iteratedDeriv_div_factorial_of_hasFPowerSeriesOnBall`, `analyticForcing_laurent_bridge`,
  `affineForcing_passes_painleveTest`, `schwarzschild_matching_painleve_witness`,
  `kerr_equatorial_matching_witness`.

## Source correspondence

Formalizes `main.tex` Sec. IV (Eqs. (43)–(54), lines 682–779)
and Sec. V.A (Eqs. (55)–(67), lines 794–877). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2606_13786

open Asymptotics Filter Set
open scoped Topology ENNReal NNReal

/-! ### 1. Transition-to-Plunge Asymptotic Matching -/

section AsymptoticMatching

/-- Radial transition trajectory using the Adali–Tanveer tritronquée approximation. -/
noncomputable def rTrans (r₀ η A B lam₀ : ℝ) (b : Fin 23 → ℝ) (lam : ℝ) : ℝ :=
  r₀ + η ^ (2 / 5 : ℝ) * A ^ (-3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) *
    approxTritronquee b (-(η * A * B) ^ (1 / 5 : ℝ) * (lam - lam₀))
theorem rTrans_def (r₀ η A B lam₀ : ℝ) (b : Fin 23 → ℝ) : rTrans r₀ η A B lam₀ b = fun lam ↦
    r₀ + η ^ (2 / 5 : ℝ) * A ^ (-3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) *
      approxTritronquee b (-(η * A * B) ^ (1 / 5 : ℝ) * (lam - lam₀)) := by rfl
@[simp, grind =] theorem rTrans_apply (r₀ η A B lam₀ : ℝ) (b : Fin 23 → ℝ) (lam : ℝ) :
    rTrans r₀ η A B lam₀ b lam = r₀ + η ^ (2 / 5 : ℝ) * A ^ (-3 / 5 : ℝ) * B ^ (2 / 5 : ℝ) *
      approxTritronquee b (-(η * A * B) ^ (1 / 5 : ℝ) * (lam - lam₀)) := by rfl

/-- Exact plunge radial deviation $x_{\mathrm{plunge}}(\lambda) = r_0 - r(\lambda)$. -/
noncomputable def xPlunge (r₀ r₄ E₀ k lam : ℝ) : ℝ :=
  4 * (r₀ - r₄) / (4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2)
theorem xPlunge_def (r₀ r₄ E₀ k : ℝ) : xPlunge r₀ r₄ E₀ k = fun lam ↦
    4 * (r₀ - r₄) / (4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2) := by rfl
@[simp, grind =] theorem xPlunge_apply (r₀ r₄ E₀ k lam : ℝ) : xPlunge r₀ r₄ E₀ k lam =
    4 * (r₀ - r₄) / (4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2) := by rfl

/-- Geodesic plunge trajectory $r_{\mathrm{plunge}}(\lambda) = r_0 - x_{\mathrm{plunge}}$. -/
noncomputable def rPlunge (r₀ r₄ E₀ k lam : ℝ) : ℝ := r₀ - xPlunge r₀ r₄ E₀ k lam
theorem rPlunge_def (r₀ r₄ E₀ k : ℝ) :
    rPlunge r₀ r₄ E₀ k = fun lam ↦ r₀ - xPlunge r₀ r₄ E₀ k lam := by rfl
@[simp, grind =] theorem rPlunge_apply (r₀ r₄ E₀ k lam : ℝ) :
    rPlunge r₀ r₄ E₀ k lam = r₀ - xPlunge r₀ r₄ E₀ k lam := by rfl

/-- Leading late-time pole asymptote of the transition trajectory. -/
noncomputable def rTransRight (r₀ η A B lam₀ T₀ lam : ℝ) : ℝ :=
  r₀ - 6 / (A * (lam - lam₀ + T₀ / (η * A * B) ^ (1 / 5 : ℝ)) ^ 2)
theorem rTransRight_def (r₀ η A B lam₀ T₀ : ℝ) : rTransRight r₀ η A B lam₀ T₀ = fun lam ↦
    r₀ - 6 / (A * (lam - lam₀ + T₀ / (η * A * B) ^ (1 / 5 : ℝ)) ^ 2) := by rfl
@[simp, grind =] theorem rTransRight_apply (r₀ η A B lam₀ T₀ lam : ℝ) :
    rTransRight r₀ η A B lam₀ T₀ lam =
      r₀ - 6 / (A * (lam - lam₀ + T₀ / (η * A * B) ^ (1 / 5 : ℝ)) ^ 2) := by rfl

/-- Leading early-time asymptote of the geodesic plunge trajectory. -/
noncomputable def rPlungeLeft (r₀ r₄ E₀ k lam : ℝ) : ℝ :=
  r₀ - 4 / ((1 - E₀ ^ 2) * (r₀ - r₄) * (lam - k) ^ 2)
theorem rPlungeLeft_def (r₀ r₄ E₀ k : ℝ) : rPlungeLeft r₀ r₄ E₀ k = fun lam ↦
    r₀ - 4 / ((1 - E₀ ^ 2) * (r₀ - r₄) * (lam - k) ^ 2) := by rfl
@[simp, grind =] theorem rPlungeLeft_apply (r₀ r₄ E₀ k lam : ℝ) : rPlungeLeft r₀ r₄ E₀ k lam =
    r₀ - 4 / ((1 - E₀ ^ 2) * (r₀ - r₄) * (lam - k) ^ 2) := by rfl

/-- Composite matched transition-to-plunge trajectory. -/
noncomputable def rMatched (r₀ r₄ E₀ η A B lam₀ k : ℝ) (b : Fin 23 → ℝ) (lam : ℝ) : ℝ :=
  rTrans r₀ η A B lam₀ b lam + rPlunge r₀ r₄ E₀ k lam -
    rTransRight r₀ η A B lam₀ approxPoleT0 lam
theorem rMatched_def (r₀ r₄ E₀ η A B lam₀ k : ℝ) (b : Fin 23 → ℝ) :
    rMatched r₀ r₄ E₀ η A B lam₀ k b = fun lam ↦ rTrans r₀ η A B lam₀ b lam +
      rPlunge r₀ r₄ E₀ k lam - rTransRight r₀ η A B lam₀ approxPoleT0 lam := by rfl
@[simp, grind =] theorem rMatched_apply (r₀ r₄ E₀ η A B lam₀ k : ℝ) (b : Fin 23 → ℝ)
    (lam : ℝ) : rMatched r₀ r₄ E₀ η A B lam₀ k b lam = rTrans r₀ η A B lam₀ b lam +
      rPlunge r₀ r₄ E₀ k lam - rTransRight r₀ η A B lam₀ approxPoleT0 lam := by rfl

private lemma xPlunge_denom_pos {r₀ r₄ E₀ : ℝ} (hE : E₀ ^ 2 < 1) (k lam : ℝ) :
    4 ≤ 4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2 :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_pos.mpr hE).le (sq_nonneg _)) (sq_nonneg _))

/-- Under $r_4 < r_0$ and $E_0^2 < 1$, `xPlunge` stays in `(0, r₀ - r₄]`. -/
theorem xPlunge_bounds {r₀ r₄ E₀ : ℝ} (hr : r₄ < r₀) (hE : E₀ ^ 2 < 1) (k lam : ℝ) :
    0 < xPlunge r₀ r₄ E₀ k lam ∧ xPlunge r₀ r₄ E₀ k lam ≤ r₀ - r₄ := by
  have hc := sub_pos.mpr hr; have h4 := xPlunge_denom_pos (r₀ := r₀) (r₄ := r₄) hE k lam
  rw [xPlunge_apply]
  exact ⟨div_pos (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩

/-- Under $r_4 < r_0$ and $E_0^2 < 1$, `rPlunge` stays in `[r₄, r₀)`. -/
theorem rPlunge_bounds {r₀ r₄ E₀ : ℝ} (hr : r₄ < r₀) (hE : E₀ ^ 2 < 1) (k lam : ℝ) :
    r₄ ≤ rPlunge r₀ r₄ E₀ k lam ∧ rPlunge r₀ r₄ E₀ k lam < r₀ := by
  obtain ⟨hpos, hle⟩ := xPlunge_bounds hr hE k lam
  rw [rPlunge_apply]; exact ⟨by linarith, by linarith⟩

/-- Exact `HasDerivAt` formula for `xPlunge` when $E_0^2 < 1$. -/
theorem hasDerivAt_xPlunge {r₀ r₄ E₀ : ℝ} (hE : E₀ ^ 2 < 1) (k lam : ℝ) :
    HasDerivAt (xPlunge r₀ r₄ E₀ k) (-8 * (1 - E₀ ^ 2) * (r₀ - r₄) ^ 3 * (lam - k) /
      (4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2) ^ 2) lam := by
  set c := r₀ - r₄; set d := (1 - E₀ ^ 2) * c ^ 2
  have hden : 4 + d * (lam - k) ^ 2 ≠ 0 := by
    have := xPlunge_denom_pos (r₀ := r₀) (r₄ := r₄) hE k lam; dsimp [d, c]; linarith
  have hd_den : HasDerivAt (fun t : ℝ ↦ 4 + d * (t - k) ^ 2) (2 * d * (lam - k)) lam := by
    convert ((((hasDerivAt_id' lam).sub_const k).pow 2).const_mul d).const_add 4 using 1; ring
  rw [show xPlunge r₀ r₄ E₀ k = fun t ↦ 4 * c * (4 + d * (t - k) ^ 2)⁻¹ from
    funext fun t ↦ by simp [xPlunge_apply, div_eq_mul_inv, c, d]]
  refine ((hd_den.inv hden).const_mul (4 * c)).congr_deriv ?_; dsimp [d, c]; field_simp; ring

/-- `xPlunge` satisfies the radial plunge differential equation everywhere on `ℝ`. -/
theorem xPlunge_solves_ode {r₀ r₄ E₀ : ℝ} (hE : E₀ ^ 2 < 1) (k lam : ℝ) :
    (deriv (xPlunge r₀ r₄ E₀ k) lam) ^ 2 =
      (1 - E₀ ^ 2) * (xPlunge r₀ r₄ E₀ k lam) ^ 3 * (r₀ - r₄ - xPlunge r₀ r₄ E₀ k lam) := by
  have hden : 4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2 ≠ 0 := by
    linarith [xPlunge_denom_pos (r₀ := r₀) (r₄ := r₄) hE k lam]
  rw [(hasDerivAt_xPlunge hE k lam).deriv, xPlunge_apply]; field_simp; ring

/-- `rPlunge` satisfies the triple-root plunge ODE everywhere on `ℝ`. -/
theorem rPlunge_solves_ode {r₀ r₄ E₀ : ℝ} (hE : E₀ ^ 2 < 1) (k lam : ℝ) :
    (deriv (rPlunge r₀ r₄ E₀ k) lam) ^ 2 =
      (1 - E₀ ^ 2) * (r₀ - rPlunge r₀ r₄ E₀ k lam) ^ 3 * (rPlunge r₀ r₄ E₀ k lam - r₄) := by
  have hd : deriv (rPlunge r₀ r₄ E₀ k) lam = -deriv (xPlunge r₀ r₄ E₀ k) lam := by
    rw [rPlunge_def]
    exact (((hasDerivAt_const lam r₀).sub (hasDerivAt_xPlunge hE k lam)).deriv).trans
      (by rw [(hasDerivAt_xPlunge hE k lam).deriv]; ring)
  rw [hd, neg_sq, xPlunge_solves_ode hE k lam, rPlunge_apply]; ring

/-- At a bound ISSO, `rPlunge` satisfies `(dr/dλ)² = R(r)` for the exact Kerr radial potential. -/
theorem rPlunge_solves_kerrRadialPot_at_ISSO {M a E₀ L₀ Q₀ r₀ : ℝ} (hE : E₀ ^ 2 < 1)
    (hr₀ : r₀ ≠ 0) (hisso : IsISSO M a E₀ L₀ Q₀ r₀) (k lam : ℝ) :
    let r₄ := a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3)
    (deriv (rPlunge r₀ r₄ E₀ k) lam) ^ 2 =
      kerrRadialPot M a E₀ L₀ Q₀ (rPlunge r₀ r₄ E₀ k lam) := by
  intro r₄; rw [rPlunge_solves_ode hE k lam, kerrRadialPot_eq_tripleRoot_of_isISSO hE hr₀ hisso]

/-- Asymptotic convergence `rTrans - rTransRight → 0` at the pole of `approxTritronquee`. -/
theorem rTrans_sub_rTransRight_tendsto (r₀ : ℝ) {η A B : ℝ}
    (hη : 0 < η) (hA : 0 < A) (hB : 0 < B) (lam₀ : ℝ) (b : Fin 23 → ℝ) :
    Tendsto (fun lam ↦ rTrans r₀ η A B lam₀ b lam - rTransRight r₀ η A B lam₀ approxPoleT0 lam)
      (𝓝[≠] (lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ))) (𝓝 0) := by
  set s := (η * A * B) ^ (1 / 5 : ℝ); have hs_pos : 0 < s := by positivity
  set lam_p := lam₀ - approxPoleT0 / s; let T : ℝ → ℝ := fun lam ↦ -s * (lam - lam₀)
  let α := η ^ (2 / 5 : ℝ) * A ^ (-3 / 5 : ℝ) * B ^ (2 / 5 : ℝ)
  have hT_tend : Tendsto T (𝓝[≠] lam_p) (𝓝[≠] approxPoleT0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [show approxPoleT0 = T lam_p by dsimp [T, lam_p]; have := hs_pos.ne'; field_simp; ring]
      exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
        |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam heq
      apply hlam; dsimp only [T, lam_p] at heq ⊢; rw [Set.mem_singleton_iff] at heq ⊢
      have := hs_pos.ne'; field_simp; linarith
  have h_pref : α * 6 / s ^ 2 = 6 / A := by
    have hs2 : s ^ 2 = η ^ (2 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * B ^ (2 / 5 : ℝ) := by
      dsimp only [s]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (1 / 5 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 5 by norm_num,
        Real.mul_rpow (mul_pos hη hA).le hB.le, Real.mul_rpow hη.le hA.le]
    have hA1 : A ^ (-(3 / 5 : ℝ)) * A = A ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add_one hA.ne']; norm_num
    dsimp [α]; rw [hs2]; field_simp; exact hA1
  rw [show (fun lam ↦ rTrans r₀ η A B lam₀ b lam -
      rTransRight r₀ η A B lam₀ approxPoleT0 lam) =
      fun lam ↦ α * (approxTritronquee b (T lam) + 6 / (T lam - approxPoleT0) ^ 2) from
    funext fun lam ↦ by
      have hT_sq : (T lam - approxPoleT0) ^ 2 = s ^ 2 * (lam - lam₀ + approxPoleT0 / s) ^ 2 := by
        rw [show T lam - approxPoleT0 = -s * (lam - lam₀ + approxPoleT0 / s) by
          dsimp [T]; have := hs_pos.ne'; field_simp; ring, mul_pow, neg_sq]
      rw [rTrans_apply, rTransRight_apply, show r₀ + α * approxTritronquee b (T lam) - (r₀ - 6 /
        (A * (lam - lam₀ + approxPoleT0 / s) ^ 2)) = α * approxTritronquee b (T lam) + 6 /
        (A * (lam - lam₀ + approxPoleT0 / s) ^ 2) by ring, hT_sq, mul_add, ← mul_div_assoc,
        ← div_div, ← div_div, h_pref]]
  simpa only [Function.comp_def, mul_zero] using
    (((tendsto_approxTritronquee_add_pole b).comp hT_tend).const_mul α)

private lemma norm_rPlunge_sub_rPlungeLeft_le {r₀ r₄ E₀ : ℝ} (hr : r₄ < r₀) (hE : E₀ ^ 2 < 1)
    {k lam : ℝ} (hlam : lam ≠ k) :
    ‖rPlunge r₀ r₄ E₀ k lam - rPlungeLeft r₀ r₄ E₀ k lam‖ ≤
      (16 / ((1 - E₀ ^ 2) ^ 2 * (r₀ - r₄) ^ 3)) * ‖(lam - k) ^ (-4 : ℤ)‖ := by
  have hc := sub_pos.mpr hr; have h1E := sub_pos.mpr hE; have hu := sub_ne_zero.mpr hlam
  have hden : 0 < 4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2 := by
    linarith [xPlunge_denom_pos (r₀ := r₀) (r₄ := r₄) hE k lam]
  have hdiff : rPlunge r₀ r₄ E₀ k lam - rPlungeLeft r₀ r₄ E₀ k lam = 16 / ((1 - E₀ ^ 2) *
      (r₀ - r₄) * (lam - k) ^ 2 * (4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2)) := by
    rw [rPlunge_apply, xPlunge_apply, rPlungeLeft_apply]; field_simp; ring
  have hle : 16 / ((1 - E₀ ^ 2) * (r₀ - r₄) * (lam - k) ^ 2 *
      (4 + (1 - E₀ ^ 2) * (r₀ - r₄) ^ 2 * (lam - k) ^ 2)) ≤
      16 / ((1 - E₀ ^ 2) ^ 2 * (r₀ - r₄) ^ 3 * (lam - k) ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by have : 0 ≤ 4 * (1 - E₀ ^ 2) * (r₀ - r₄) * (lam - k) ^ 2 := (by positivity); nlinarith)
  rw [hdiff, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
  exact hle.trans_eq (by field_simp)

/-- Decay $r_{\mathrm{plunge}}(\lambda) - \underleftarrow{r_{\mathrm{plunge}}}(\lambda) =
O((\lambda - k)^{-4})$ as $\lambda \to \pm\infty$. -/
theorem rPlunge_sub_rPlungeLeft_isBigO {r₀ r₄ E₀ : ℝ} (hr : r₄ < r₀) (hE : E₀ ^ 2 < 1)
    (k : ℝ) :
    IsBigO atTop (fun lam ↦ rPlunge r₀ r₄ E₀ k lam - rPlungeLeft r₀ r₄ E₀ k lam)
        (fun lam ↦ (lam - k) ^ (-4 : ℤ)) ∧
      IsBigO atBot (fun lam ↦ rPlunge r₀ r₄ E₀ k lam - rPlungeLeft r₀ r₄ E₀ k lam)
        (fun lam ↦ (lam - k) ^ (-4 : ℤ)) :=
  ⟨IsBigO.of_bound _ ((eventually_gt_atTop k).mono fun _ h ↦
      norm_rPlunge_sub_rPlungeLeft_le hr hE h.ne'),
   IsBigO.of_bound _ ((eventually_lt_atBot k).mono fun _ h ↦
      norm_rPlunge_sub_rPlungeLeft_le hr hE h.ne)⟩

/-- **Exact matching at any bound ISSO**: `A = (3/2)(1 - E₀²)(r₀ - r₄) > 0`, and with
`k = lam₀ - T₀ / (η A B)^(1/5)`, `rTransRight` equals `rPlungeLeft` identically on `lam ≠ k`,
so `rMatched` cancels `rTransRight` against `rPlungeLeft`. -/
theorem rTransRight_eq_rPlungeLeft_at_ISSO {M a E₀ L₀ Q₀ r₀ η B lam₀ T₀ : ℝ}
    (hE : E₀ ^ 2 < 1) (hr₀ : r₀ ≠ 0) (hisso : IsISSO M a E₀ L₀ Q₀ r₀)
    (hr₄ : a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3) < r₀) :
    let r₄ := a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3)
    let A := transitionCoeffA M a E₀ L₀ Q₀ r₀
    let k := lam₀ - T₀ / (η * A * B) ^ (1 / 5 : ℝ)
    A = (3 / 2 : ℝ) * (1 - E₀ ^ 2) * (r₀ - r₄) ∧ 0 < A ∧
      (∀ lam : ℝ, lam ≠ k →
        rTransRight r₀ η A B lam₀ T₀ lam = rPlungeLeft r₀ r₄ E₀ k lam) ∧
      (∀ (b : Fin 23 → ℝ) (lam : ℝ),
        lam ≠ lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ) →
        rMatched r₀ r₄ E₀ η A B lam₀ (lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ)) b lam =
          rTrans r₀ η A B lam₀ b lam +
            (rPlunge r₀ r₄ E₀ (lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ)) lam -
              rPlungeLeft r₀ r₄ E₀ (lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ)) lam)) := by
  intro r₄ A k
  have hA_eq : A = (3 / 2 : ℝ) * (1 - E₀ ^ 2) * (r₀ - r₄) :=
    transitionCoeffA_eq_tripleRoot hE hr₀ hisso
  have h1E := (sub_pos.mpr hE).ne'; have hr04 := (sub_pos.mpr hr₄).ne'
  have h_match : ∀ T₁ lam, rTransRight r₀ η A B lam₀ T₁ lam =
      rPlungeLeft r₀ r₄ E₀ (lam₀ - T₁ / (η * A * B) ^ (1 / 5 : ℝ)) lam := fun T₁ lam ↦ by
    rw [rTransRight_apply, rPlungeLeft_apply, hA_eq,
      show lam - lam₀ + T₁ / (η * ((3 / 2 : ℝ) * (1 - E₀ ^ 2) * (r₀ - r₄)) * B) ^ (1 / 5 : ℝ) =
        lam - (lam₀ - T₁ / (η * ((3 / 2 : ℝ) * (1 - E₀ ^ 2) * (r₀ - r₄)) * B) ^ (1 / 5 : ℝ)) by
        ring]; field_simp; ring
  refine ⟨hA_eq, by rw [hA_eq]; have := sub_pos.mpr hE; have := sub_pos.mpr hr₄; positivity,
    fun lam _ ↦ h_match T₀ lam,
    fun b lam _ ↦ by rw [rMatched_apply, h_match approxPoleT0 lam]; ring⟩

/-- Near the matching pole, `rMatched - rPlunge → 0`. -/
theorem rMatched_sub_rPlunge_tendsto (r₀ r₄ E₀ : ℝ) {η A B : ℝ}
    (hη : 0 < η) (hA : 0 < A) (hB : 0 < B) (lam₀ k : ℝ) (b : Fin 23 → ℝ) :
    Tendsto (fun lam ↦ rMatched r₀ r₄ E₀ η A B lam₀ k b lam - rPlunge r₀ r₄ E₀ k lam)
      (𝓝[≠] (lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ))) (𝓝 0) := by
  rw [show (fun lam ↦ rMatched r₀ r₄ E₀ η A B lam₀ k b lam - rPlunge r₀ r₄ E₀ k lam) =
      fun lam ↦ rTrans r₀ η A B lam₀ b lam - rTransRight r₀ η A B lam₀ approxPoleT0 lam from
    funext fun lam ↦ by rw [rMatched_apply]; ring]
  exact rTrans_sub_rTransRight_tendsto r₀ hη hA hB lam₀ b

/-- Away from the matching pole at a bound ISSO, `rMatched - rTrans = O((lam - k)^(-4))`. -/
theorem rMatched_sub_rTrans_isBigO_at_ISSO {M a E₀ L₀ Q₀ r₀ η B lam₀ : ℝ}
    (hE : E₀ ^ 2 < 1) (hr₀ : r₀ ≠ 0) (hisso : IsISSO M a E₀ L₀ Q₀ r₀)
    (hr₄ : a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3) < r₀) (b : Fin 23 → ℝ) :
    let r₄ := a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3)
    let A := transitionCoeffA M a E₀ L₀ Q₀ r₀
    let k := lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ)
    IsBigO atTop (fun lam ↦ rMatched r₀ r₄ E₀ η A B lam₀ k b lam - rTrans r₀ η A B lam₀ b lam)
        (fun lam ↦ (lam - k) ^ (-4 : ℤ)) ∧
      IsBigO atBot (fun lam ↦ rMatched r₀ r₄ E₀ η A B lam₀ k b lam - rTrans r₀ η A B lam₀ b lam)
        (fun lam ↦ (lam - k) ^ (-4 : ℤ)) := by
  intro r₄ A k
  obtain ⟨_, _, _, hcancel⟩ :=
    rTransRight_eq_rPlungeLeft_at_ISSO (T₀ := approxPoleT0) (η := η) (B := B) hE hr₀ hisso hr₄
  have hbig := rPlunge_sub_rPlungeLeft_isBigO hr₄ hE k
  refine ⟨hbig.1.congr' ?_ EventuallyEq.rfl, hbig.2.congr' ?_ EventuallyEq.rfl⟩
  · filter_upwards [eventually_gt_atTop k] with lam hlam; rw [hcancel b lam hlam.ne']; ring
  · filter_upwards [eventually_lt_atBot k] with lam hlam; rw [hcancel b lam hlam.ne]; ring

end AsymptoticMatching

/-! ### 2. Painlevé Test and Structural Stability -/

section PainleveTest

/-- Step 1 (Dominant balance): for `A ≠ 0` and `x₀ ≠ 0`, balancing `x''` and `A x²` gives
`p = -2` and `x₀ = -6 / A`. -/
theorem painleveTest_dominantBalance {A x₀ : ℝ} {p : ℤ} (hA : A ≠ 0) (hx₀ : x₀ ≠ 0) :
    (p - 2 = 2 * p ∧ (p : ℝ) * ((p : ℝ) - 1) * x₀ + A * x₀ ^ 2 = 0) ↔
      p = -2 ∧ x₀ = -6 / A := by
  refine ⟨fun ⟨hp, hx⟩ ↦ ?_, ?_⟩
  · obtain rfl : p = -2 := by omega
    have h6 :=
      (mul_eq_zero.mp (by linear_combination hx : x₀ * (6 + A * x₀) = 0)).resolve_left hx₀
    exact ⟨rfl, by field_simp; linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨by omega, by field_simp; ring⟩

/-- Indicial polynomial $I(j) = (j - 2)(j - 3) - 12$ of the linearized dominant balance. -/
def fuchsIndicial (j : ℝ) : ℝ := (j - 2) * (j - 3) - 12
theorem fuchsIndicial_def : fuchsIndicial = fun j ↦ (j - 2) * (j - 3) - 12 := by rfl
@[simp, grind =] theorem fuchsIndicial_apply (j : ℝ) :
    fuchsIndicial j = (j - 2) * (j - 3) - 12 := by rfl

/-- Factorization of `fuchsIndicial` into `(j + 1) * (j - 6)`. -/
theorem fuchsIndicial_eq_mul (j : ℝ) : fuchsIndicial j = (j + 1) * (j - 6) := by
  rw [fuchsIndicial_apply]; ring

/-- Fuchs resonances are exactly `j = -1` and `j = 6`. -/
theorem fuchsIndicial_eq_zero_iff (j : ℝ) : fuchsIndicial j = 0 ↔ j = -1 ∨ j = 6 := by
  rw [fuchsIndicial_eq_mul, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- Step 2 (Linearized dominant balance): for any `χ ≠ 0`, substituting `X(χ) = xⱼ χ^(j-2)`
into `χ² (X'' + 2 A (-6/A χ⁻²) X)` yields `fuchsIndicial j * xⱼ χ^(j-2)`. -/
theorem linearized_dominant_balance {A : ℝ} (hA : A ≠ 0) (xj : ℝ) (j : ℤ) {χ : ℝ}
    (hχ : χ ≠ 0) :
    χ ^ 2 * deriv (deriv (fun t : ℝ ↦ xj * t ^ (j - 2 : ℤ))) χ +
      2 * A * ((-6 / A) * χ ^ (-2 : ℤ)) * χ ^ 2 * (xj * χ ^ (j - 2 : ℤ)) =
        fuchsIndicial (j : ℝ) * xj * χ ^ (j - 2 : ℤ) := by
  have hev : deriv (fun s : ℝ ↦ xj * s ^ (j - 2 : ℤ)) =ᶠ[𝓝 χ]
      fun t : ℝ ↦ xj * ((j : ℝ) - 2) * t ^ (j - 3 : ℤ) :=
    eventuallyEq_iff_exists_mem.mpr ⟨{t | t ≠ 0}, isOpen_ne.mem_nhds hχ, fun t ht ↦ by
      rw [((hasDerivAt_zpow (j - 2) t (Or.inl ht)).const_mul xj).deriv,
        show (j - 2 - 1 : ℤ) = j - 3 by ring]; push_cast; ring⟩
  have hd2 : deriv (deriv (fun s : ℝ ↦ xj * s ^ (j - 2 : ℤ))) χ =
      xj * ((j : ℝ) - 2) * ((j : ℝ) - 3) * χ ^ (j - 4 : ℤ) := by
    rw [(((hasDerivAt_zpow (j - 3) χ (Or.inl hχ)).const_mul
      (xj * ((j : ℝ) - 2))).congr_of_eventuallyEq hev).deriv,
      show (j - 3 - 1 : ℤ) = j - 4 by ring]; push_cast; ring
  have hz1 : χ ^ 2 * χ ^ (j - 4 : ℤ) = χ ^ (j - 2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hχ, show ((2 : ℕ) : ℤ) + (j - 4) = j - 2 by ring]
  have hz2 : χ ^ (-2 : ℤ) * χ ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hχ, show (-2 : ℤ) + (2 : ℕ) = 0 by ring, zpow_zero]
  rw [hd2, fuchsIndicial_apply,
    show 2 * A * (-6 / A * χ ^ (-2 : ℤ)) * χ ^ 2 * (xj * χ ^ (j - 2 : ℤ)) =
      (2 * A * (-6 / A)) * (χ ^ (-2 : ℤ) * χ ^ 2) * xj * χ ^ (j - 2 : ℤ) by ring,
    hz2, (by field_simp; ring : 2 * A * (-6 / A) = -12)]
  linear_combination xj * ((j : ℝ) - 2) * ((j : ℝ) - 3) * hz1

/-- Bridge to `PaperLib`: `fuchsIndicial` equals the evaluation of the characteristic
polynomial of the Painlevé I Kovalevskaya matrix at `(1, -2)`. -/
theorem fuchsIndicial_eq_eval_charpoly_kovalevskayaMatrix (j : ℝ) :
    fuchsIndicial j = (PaperLib.Dynamics.kovalevskayaMatrix PaperLib.Dynamics.painleveOneWeights
      (PaperLib.Dynamics.painleveOneAut (K := ℝ))
      PaperLib.Dynamics.painleveOneIndicial).charpoly.eval j := by
  rw [PaperLib.Dynamics.charpoly_kovalevskayaMatrix_painleveOne, fuchsIndicial_eq_mul]; simp

/-- The roots of `fuchsIndicial` coincide with eigenvalues of the Painlevé I Kovalevskaya
matrix. -/
theorem fuchsIndicial_eq_zero_iff_isRoot_kovalevskayaMatrix (j : ℝ) :
    fuchsIndicial j = 0 ↔
      (PaperLib.Dynamics.kovalevskayaMatrix PaperLib.Dynamics.painleveOneWeights
        (PaperLib.Dynamics.painleveOneAut (K := ℝ))
        PaperLib.Dynamics.painleveOneIndicial).charpoly.IsRoot j := by
  rw [Polynomial.IsRoot, ← fuchsIndicial_eq_eval_charpoly_kovalevskayaMatrix]

/-- Recursive Laurent series coefficients $x_j$ around a movable pole with free parameter
`x₆` and forcing Taylor coefficients `fCoeff` at the pole. -/
noncomputable def perturbedLaurentCoeff (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) : ℕ → ℝ
  | 0 => -(6 : ℝ) / A | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => B * η * fCoeff 0 / 10 | 5 => B * η * fCoeff 1 / 6 | 6 => x₆
  | m + 7 => -(A * ∑ k ∈ (Finset.Icc 1 (m + 6)).attach,
        perturbedLaurentCoeff A B η x₆ fCoeff k.1 *
          perturbedLaurentCoeff A B η x₆ fCoeff (m + 7 - k.1) +
      B * η * fCoeff (m + 3)) / (((m : ℝ) + 8) * ((m : ℝ) + 1))
decreasing_by all_goals (have := Finset.mem_Icc.mp k.2; omega)

@[simp, grind =] lemma perturbedLaurentCoeff_zero (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) :
    perturbedLaurentCoeff A B η x₆ fCoeff 0 = -(6 : ℝ) / A := by rw [perturbedLaurentCoeff]
@[simp, grind =] lemma perturbedLaurentCoeff_one (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) :
    perturbedLaurentCoeff A B η x₆ fCoeff 1 = 0 := by rw [perturbedLaurentCoeff]
@[simp, grind =] lemma perturbedLaurentCoeff_two (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) :
    perturbedLaurentCoeff A B η x₆ fCoeff 2 = 0 := by rw [perturbedLaurentCoeff]
@[simp, grind =] lemma perturbedLaurentCoeff_three (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) :
    perturbedLaurentCoeff A B η x₆ fCoeff 3 = 0 := by rw [perturbedLaurentCoeff]
@[simp, grind =] lemma perturbedLaurentCoeff_four (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) :
    perturbedLaurentCoeff A B η x₆ fCoeff 4 = B * η * fCoeff 0 / 10 := by
  rw [perturbedLaurentCoeff]
@[simp, grind =] lemma perturbedLaurentCoeff_five (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) :
    perturbedLaurentCoeff A B η x₆ fCoeff 5 = B * η * fCoeff 1 / 6 := by
  rw [perturbedLaurentCoeff]
@[simp, grind =] lemma perturbedLaurentCoeff_six (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) :
    perturbedLaurentCoeff A B η x₆ fCoeff 6 = x₆ := by rw [perturbedLaurentCoeff]

theorem perturbedLaurentCoeff_add_seven (A B η x₆ : ℝ) (fCoeff : ℕ → ℝ) (m : ℕ) :
    perturbedLaurentCoeff A B η x₆ fCoeff (m + 7) =
      -(A * ∑ k ∈ Finset.Icc 1 (m + 6), perturbedLaurentCoeff A B η x₆ fCoeff k *
          perturbedLaurentCoeff A B η x₆ fCoeff (m + 7 - k) + B * η * fCoeff (m + 3)) /
        (((m : ℝ) + 8) * ((m : ℝ) + 1)) := by
  rw [perturbedLaurentCoeff]; congr 4
  exact Finset.sum_attach (Finset.Icc 1 (m + 6)) fun k ↦
    perturbedLaurentCoeff A B η x₆ fCoeff k * perturbedLaurentCoeff A B η x₆ fCoeff (m + 7 - k)

/-- Laurent series ODE residual coefficient $E_j$ of $x'' + A x^2 + B \eta F(\lambda)$ at
order $\chi^{j-4}$. -/
noncomputable def laurentODEResidualCoeff (A B η : ℝ) (xCoeff fCoeff : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) - 2) * ((j : ℝ) - 3) * xCoeff j +
    A * ∑ k ∈ Finset.range (j + 1), xCoeff k * xCoeff (j - k) +
    if 4 ≤ j then B * η * fCoeff (j - 4) else 0
theorem laurentODEResidualCoeff_def (A B η : ℝ) (xCoeff fCoeff : ℕ → ℝ) :
    laurentODEResidualCoeff A B η xCoeff fCoeff = fun j : ℕ ↦ ((j : ℝ) - 2) * ((j : ℝ) - 3) *
      xCoeff j + A * ∑ k ∈ Finset.range (j + 1), xCoeff k * xCoeff (j - k) +
      if 4 ≤ j then B * η * fCoeff (j - 4) else 0 := by rfl
@[simp, grind =] theorem laurentODEResidualCoeff_apply (A B η : ℝ) (xCoeff fCoeff : ℕ → ℝ)
    (j : ℕ) : laurentODEResidualCoeff A B η xCoeff fCoeff j = ((j : ℝ) - 2) * ((j : ℝ) - 3) *
      xCoeff j + A * ∑ k ∈ Finset.range (j + 1), xCoeff k * xCoeff (j - k) +
      if 4 ≤ j then B * η * fCoeff (j - 4) else 0 := by rfl

private lemma laurentODEResidualCoeff_succ {A B η : ℝ} {xCoeff fCoeff : ℕ → ℝ}
    (hA : A ≠ 0) (hx₀ : xCoeff 0 = -6 / A) {j : ℕ} (hj : 1 ≤ j) :
    laurentODEResidualCoeff A B η xCoeff fCoeff j = ((j : ℝ) + 1) * ((j : ℝ) - 6) * xCoeff j +
      A * ∑ k ∈ Finset.Icc 1 (j - 1), xCoeff k * xCoeff (j - k) +
      (if 4 ≤ j then B * η * fCoeff (j - 4) else 0) := by
  have hsplit : ∑ k ∈ Finset.range (j + 1), xCoeff k * xCoeff (j - k) =
      2 * xCoeff 0 * xCoeff j + ∑ k ∈ Finset.Icc 1 (j - 1), xCoeff k * xCoeff (j - k) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot
      hj, Nat.sub_zero, show Finset.Ico 1 j = Finset.Icc 1 (j - 1) from by ext; simp; omega]; ring
  rw [laurentODEResidualCoeff_apply, hsplit, hx₀]
  linear_combination (by field_simp; ring : A * (2 * (-6 / A) * xCoeff j) = -12 * xCoeff j)

private lemma laurentODEResidualCoeff_small {A B η : ℝ} {xCoeff fCoeff : ℕ → ℝ}
    (hA : A ≠ 0) (hx0 : xCoeff 0 = -6 / A) :
    laurentODEResidualCoeff A B η xCoeff fCoeff 1 = -10 * xCoeff 1 ∧
    laurentODEResidualCoeff A B η xCoeff fCoeff 2 = -12 * xCoeff 2 + A * xCoeff 1 ^ 2 ∧
    laurentODEResidualCoeff A B η xCoeff fCoeff 3 = -12 * xCoeff 3 + 2 * A * xCoeff 1 * xCoeff 2 ∧
    (xCoeff 1 = 0 → xCoeff 2 = 0 → xCoeff 3 = 0 →
      laurentODEResidualCoeff A B η xCoeff fCoeff 4 = -10 * xCoeff 4 + B * η * fCoeff 0 ∧
      laurentODEResidualCoeff A B η xCoeff fCoeff 5 = -6 * xCoeff 5 + B * η * fCoeff 1 ∧
      laurentODEResidualCoeff A B η xCoeff fCoeff 6 = B * η * fCoeff 2) := by
  refine ⟨by rw [laurentODEResidualCoeff_succ hA hx0 (by omega)]; simp; ring,
    by rw [laurentODEResidualCoeff_succ hA hx0 (by omega)]; simp [Finset.Icc_self]; ring,
    by rw [laurentODEResidualCoeff_succ hA hx0 (by omega),
        show Finset.Icc 1 (3 - 1) = {1, 2} from by decide, Finset.sum_pair (by omega)]
       norm_num; ring, fun hx1 hx2 hx3 ↦ ?_⟩
  have hz : ∀ m ≤ 6, ∑ k ∈ Finset.Icc 1 (m - 1), xCoeff k * xCoeff (m - k) = 0 :=
    fun m hm ↦ Finset.sum_eq_zero fun k hk ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
      interval_cases m <;> interval_cases k <;> simp [hx1, hx2, hx3]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [laurentODEResidualCoeff_succ hA hx0 (by omega), hz _ (by omega)]; norm_num)

/-- Matching Laurent ODE residuals `E₀ = ⋯ = E₅ = 0` uniquely determines `x₀, ..., x₅`
when `A ≠ 0` and `x₀ ≠ 0`. -/
theorem laurentODEResidualCoeff_eq_zero_le_five {A B η : ℝ} {xCoeff fCoeff : ℕ → ℝ}
    (hA : A ≠ 0) (hx₀ : xCoeff 0 ≠ 0) :
    (∀ j ≤ 5, laurentODEResidualCoeff A B η xCoeff fCoeff j = 0) ↔
      xCoeff 0 = -6 / A ∧ xCoeff 1 = 0 ∧ xCoeff 2 = 0 ∧ xCoeff 3 = 0 ∧
        xCoeff 4 = B * η * fCoeff 0 / 10 ∧ xCoeff 5 = B * η * fCoeff 1 / 6 := by
  constructor
  · intro h; have h0 := h 0 (by omega)
    rw [laurentODEResidualCoeff_apply, Finset.range_one, Finset.sum_singleton] at h0
    norm_num at h0
    have hx0 : xCoeff 0 = -6 / A := by
      have h6 := mul_eq_zero.mp (by linear_combination h0 : xCoeff 0 * (6 + A * xCoeff 0) = 0)
      field_simp; linarith [h6.resolve_left hx₀]
    obtain ⟨e1, e2, e3, h456⟩ := laurentODEResidualCoeff_small hA hx0
    have hx1 : xCoeff 1 = 0 := by linarith [h 1 (by omega), e1]
    have hx2 : xCoeff 2 = 0 := by have := h 2 (by omega); rw [e2, hx1] at this; linarith
    have hx3 : xCoeff 3 = 0 := by have := h 3 (by omega); rw [e3, hx1, hx2] at this; linarith
    obtain ⟨e4, e5, _⟩ := h456 hx1 hx2 hx3
    exact ⟨hx0, hx1, hx2, hx3, by linarith [h 4 (by omega), e4], by linarith [h 5 (by omega), e5]⟩
  · rintro ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ j hj
    interval_cases j
    · rw [laurentODEResidualCoeff_apply]; simp [hx0]; field_simp; ring
    · rw [(laurentODEResidualCoeff_small hA hx0).1, hx1]; ring
    · rw [(laurentODEResidualCoeff_small hA hx0).2.1, hx1, hx2]; ring
    · rw [(laurentODEResidualCoeff_small hA hx0).2.2.1, hx1, hx2, hx3]; ring
    · rw [((laurentODEResidualCoeff_small hA hx0).2.2.2 hx1 hx2 hx3).1, hx4]; ring
    · rw [((laurentODEResidualCoeff_small hA hx0).2.2.2 hx1 hx2 hx3).2.1, hx5]; ring

/-- At resonance $j = 6$, `xCoeff 6` drops out identically and `E₆ = B * η * fCoeff 2`. -/
theorem laurentODEResidualCoeff_six {A B η : ℝ} {xCoeff fCoeff : ℕ → ℝ}
    (hA : A ≠ 0) (hx₀ : xCoeff 0 ≠ 0)
    (hle5 : ∀ j ≤ 5, laurentODEResidualCoeff A B η xCoeff fCoeff j = 0) :
    laurentODEResidualCoeff A B η xCoeff fCoeff 6 = B * η * fCoeff 2 := by
  obtain ⟨hx0, hx1, hx2, hx3, _, _⟩ := (laurentODEResidualCoeff_eq_zero_le_five hA hx₀).mp hle5
  exact (laurentODEResidualCoeff_small hA hx0).2.2.2 hx1 hx2 hx3 |>.2.2

/-- Resonance compatibility at `j = 6`: when `A, B, η ≠ 0` and `x₀ ≠ 0`, `E₆ = 0 ↔ f₂ = 0`. -/
theorem laurentODEResidualCoeff_six_eq_zero_iff {A B η : ℝ} {xCoeff fCoeff : ℕ → ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hη : η ≠ 0) (hx₀ : xCoeff 0 ≠ 0)
    (hle5 : ∀ j ≤ 5, laurentODEResidualCoeff A B η xCoeff fCoeff j = 0) :
    laurentODEResidualCoeff A B η xCoeff fCoeff 6 = 0 ↔ fCoeff 2 = 0 := by
  rw [laurentODEResidualCoeff_six hA hx₀ hle5, mul_assoc, mul_eq_zero, or_iff_right hB,
    mul_eq_zero, or_iff_right hη]

/-- **All-order Laurent recurrence verification**: whenever `A ≠ 0` and `fCoeff 2 = 0`,
`perturbedLaurentCoeff A B η x₆ fCoeff` annihilates `laurentODEResidualCoeff` for EVERY `j : ℕ`
and ANY free constant `x₆ : ℝ`. -/
theorem perturbedLaurentCoeff_solves_all {A B η x₆ : ℝ} {fCoeff : ℕ → ℝ}
    (hA : A ≠ 0) (hf2 : fCoeff 2 = 0) (j : ℕ) :
    laurentODEResidualCoeff A B η (perturbedLaurentCoeff A B η x₆ fCoeff) fCoeff j = 0 := by
  have hx0_ne : perturbedLaurentCoeff A B η x₆ fCoeff 0 ≠ 0 := by
    rw [perturbedLaurentCoeff_zero]; exact div_ne_zero (by norm_num) hA
  have hle5 : ∀ k ≤ 5,
      laurentODEResidualCoeff A B η (perturbedLaurentCoeff A B η x₆ fCoeff) fCoeff k = 0 :=
    (laurentODEResidualCoeff_eq_zero_le_five hA hx0_ne).mpr
      ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  rcases lt_trichotomy j 6 with hj | rfl | hj
  · exact hle5 j (Nat.lt_succ_iff.mp hj)
  · rw [laurentODEResidualCoeff_six hA hx0_ne hle5, hf2, mul_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 7 := ⟨j - 7, by omega⟩
    rw [laurentODEResidualCoeff_succ hA (perturbedLaurentCoeff_zero _ _ _ _ _) (by omega),
      perturbedLaurentCoeff_add_seven]
    simp only [show (4 : ℕ) ≤ m + 7 by omega, ↓reduceIte,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 1 = m + 6 by omega]
    have h8 : (m : ℝ) + 8 ≠ 0 := (by positivity); have h1 : (m : ℝ) + 1 ≠ 0 := (by positivity)
    push_cast; field_simp; ring

/-- Uniqueness of the Laurent solution for all `j ≠ 6` given `xCoeff 0 ≠ 0`. -/
theorem perturbedLaurentCoeff_unique {A B η : ℝ} {xCoeff fCoeff : ℕ → ℝ}
    (hA : A ≠ 0) (hx₀ : xCoeff 0 ≠ 0)
    (hsol : ∀ j : ℕ, laurentODEResidualCoeff A B η xCoeff fCoeff j = 0) (j : ℕ) :
    xCoeff j = perturbedLaurentCoeff A B η (xCoeff 6) fCoeff j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hle5 := (laurentODEResidualCoeff_eq_zero_le_five hA hx₀).mp (fun k _ ↦ hsol k)
    rcases lt_trichotomy j 6 with hj | rfl | hj
    · interval_cases j <;> simp [hle5]
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 7 := ⟨j - 7, by omega⟩
      have hres := hsol (m + 7)
      rw [laurentODEResidualCoeff_succ hA hle5.1 (by omega), Finset.sum_congr rfl fun k hk ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
        rw [ih k (by omega), ih (m + 7 - k) (by omega)]] at hres
      simp only [show (4 : ℕ) ≤ m + 7 by omega, ↓reduceIte,
        show m + 7 - 4 = m + 3 by omega, show m + 7 - 1 = m + 6 by omega] at hres
      have h8 : (m : ℝ) + 8 ≠ 0 := (by positivity); have h1 : (m : ℝ) + 1 ≠ 0 := (by positivity)
      rw [perturbedLaurentCoeff_add_seven]; push_cast at hres; field_simp; linarith

private lemma changeOriginSeries_ofScalars_eval (c : ℕ → ℝ) (m l : ℕ) (y : ℝ) :
    ((FormalMultilinearSeries.ofScalars ℝ c).changeOriginSeries m l (fun _ ↦ y))
        (fun _ ↦ (1 : ℝ)) = (((m + l).choose l : ℕ) : ℝ) * c (m + l) * y ^ l := by
  rw [FormalMultilinearSeries.changeOriginSeries, sum_apply, sum_apply]
  have hterm : ∀ s : { s : Finset (Fin (m + l)) // s.card = l },
      (((FormalMultilinearSeries.ofScalars ℝ c).changeOriginSeriesTerm m l s.1 s.2
        (fun _ ↦ y)) (fun _ ↦ (1 : ℝ))) = c (m + l) * y ^ l := fun s ↦ by
    rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply, FormalMultilinearSeries.ofScalars,
      smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn,
      Finset.prod_piecewise, Finset.prod_const, Finset.prod_const_one, mul_one]; simp [s.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_of_subtype (Finset.powersetCard l Finset.univ) (fun _ ↦ by simp),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; ring

private lemma hasSum_iteratedDeriv_div_factorial {F : ℝ → ℝ} {a : ℕ → ℝ}
    {lam₀ lam_pole : ℝ} {r : ℝ≥0∞}
    (hF : HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℝ a) lam₀ r)
    (hlp : lam_pole ∈ Metric.eball lam₀ r) (m : ℕ) :
    HasSum (fun l : ℕ ↦ (((m + l).choose l : ℕ) : ℝ) * a (m + l) * (lam_pole - lam₀) ^ l)
      (iteratedDeriv m F lam_pole / (m.factorial : ℝ)) := by
  set p := FormalMultilinearSeries.ofScalars ℝ a; set y : ℝ := lam_pole - lam₀
  have hy : y ∈ Metric.eball (0 : ℝ) r := by simpa [eDist_eq_eNorm_sub, y] using hlp
  have h_ch := hF.changeOrigin (by simpa [eNorm_eq_nnNorm] using hy)
  rw [show lam₀ + y = lam_pole by dsimp [y]; ring] at h_ch
  have h_eval := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q m (fun _ ↦ 1))
    ((hF.analyticAt_of_mem hlp).hasFPowerSeriesAt.eq_formalMultilinearSeries
      h_ch.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.ofScalars, smul_apply, List.prod_ofFn,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, Finset.prod_const_one, smul_eq_mul,
    mul_one] at h_eval
  have h_hasSum : HasSum (fun l ↦ p.changeOriginSeries m l (fun _ ↦ y)) (p.changeOrigin y m) := by
    simpa only [zero_add] using (p.hasFPowerSeriesOnBall_changeOrigin m
      (hF.r_pos.trans_le hF.r_le)).hasSum (Metric.eball_subset_eball hF.r_le hy)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ (fun _ ↦ 1)
  have h_hasSum_ev : HasSum (fun l ↦ ev (p.changeOriginSeries m l (fun _ ↦ y)))
      (ev (p.changeOrigin y m)) := h_hasSum.map ev ev.continuous
  simp_rw [show ∀ l : ℕ, ev (p.changeOriginSeries m l (fun _ ↦ y)) =
      (((m + l).choose l : ℕ) : ℝ) * a (m + l) * y ^ l from fun l ↦ by
    dsimp only [ev, p]
    rw [ContinuousMultilinearMap.apply_apply, changeOriginSeries_ofScalars_eval]] at h_hasSum_ev
  rwa [h_eval]

/-- Taylor coefficient identity for a scalar power series after shifting origin to `lam_pole`. -/
theorem iteratedDeriv_div_factorial_of_hasFPowerSeriesOnBall {F : ℝ → ℝ} {a : ℕ → ℝ}
    {lam₀ lam_pole : ℝ} {r : ℝ≥0∞}
    (hF : HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℝ a) lam₀ r)
    (hlp : lam_pole ∈ Metric.eball lam₀ r) (m : ℕ) :
    iteratedDeriv m F lam_pole / (m.factorial : ℝ) =
      ∑' l : ℕ, (((m + l).choose l : ℕ) : ℝ) * a (m + l) * (lam_pole - lam₀) ^ l :=
  (hasSum_iteratedDeriv_div_factorial hF hlp m).tsum_eq.symm

/-- **Analytic forcing bridge**: any absolutely convergent forcing series `F(λ) = ∑ cᵢ (λ - λ₀)ⁱ`
has local Taylor coefficients `fCoeff 0 = F(λₚ)`, `fCoeff 1 = F'(λₚ)`, and
`fCoeff 2 = F''(λₚ)/2 = ∑' i, c_{i+1} (i+1) i / 2 · (λₚ - λ₀)^{i-1}`, and passes the Painlevé
recurrence iff this `j = 6` resonance sum vanishes. -/
theorem analyticForcing_laurent_bridge {F : ℝ → ℝ} {c : ℕ → ℝ} {lam₀ lam_pole R : ℝ}
    (hR : 0 < R) (hlp : |lam_pole - lam₀| < R)
    (hsum : Summable (fun i : ℕ ↦ |c (i + 1)| * R ^ (i + 1)))
    (hF : ∀ lam, |lam - lam₀| < R → F lam = ∑' i : ℕ, c (i + 1) * (lam - lam₀) ^ (i + 1)) :
    let fCoeff : ℕ → ℝ := fun m ↦ iteratedDeriv m F lam_pole / (m.factorial : ℝ)
    HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℝ fCoeff) lam_pole ∧
      fCoeff 0 = F lam_pole ∧ fCoeff 1 = deriv F lam_pole ∧
      fCoeff 2 = deriv (deriv F) lam_pole / 2 ∧
      fCoeff 0 = ∑' i : ℕ, c (i + 1) * (lam_pole - lam₀) ^ (i + 1) ∧
      fCoeff 1 = ∑' i : ℕ, c (i + 1) * ((i : ℝ) + 1) * (lam_pole - lam₀) ^ i ∧
      fCoeff 2 = ∑' i : ℕ, c (i + 1) * (((i : ℝ) + 1) * (i : ℝ) / 2) *
        (lam_pole - lam₀) ^ (i - 1) ∧
      (∀ A B η x₆ : ℝ, A ≠ 0 → B ≠ 0 → η ≠ 0 →
        ((∀ j : ℕ, laurentODEResidualCoeff A B η
            (perturbedLaurentCoeff A B η x₆ fCoeff) fCoeff j = 0) ↔
          (∑' i : ℕ, c (i + 1) * (((i : ℝ) + 1) * (i : ℝ) / 2) *
            (lam_pole - lam₀) ^ (i - 1)) = 0)) := by
  intro fCoeff
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else c n
  let p := FormalMultilinearSeries.ofScalars ℝ a
  let rNN : ℝ≥0 := ⟨R, hR.le⟩; have hrR : (rNN : ℝ) = R := rfl
  have hrad : (rNN : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm (by
    rw [← summable_nat_add_iff 1]; exact hsum.congr fun i ↦ by
      dsimp [p, a]; rw [FormalMultilinearSeries.ofScalars_norm, hrR]; simp)
  have hball : HasFPowerSeriesOnBall F p lam₀ (rNN : ℝ≥0∞) :=
    ⟨hrad, ENNReal.coe_pos.mpr hR, fun {y} hy ↦ by
      have hyR : |y| < R := by simpa [Real.eNorm_eq_ofReal_abs, hrR] using hy
      have hps := p.summable (Metric.eball_subset_eball hrad hy)
      have hterm : ∀ n, p n (fun _ ↦ y) = a n * y ^ n := fun n ↦ by
        dsimp [p]; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      rw [hF (lam₀ + y) (by rwa [add_sub_cancel_left]), add_sub_cancel_left,
        show ∑' i : ℕ, c (i + 1) * y ^ (i + 1) = ∑' n, p n (fun _ ↦ y) from by
          symm; rw [tsum_congr hterm, (hps.congr hterm).tsum_eq_zero_add]; simp [a]]
      exact hps.hasSum⟩
  have hlp_ball : lam_pole ∈ Metric.eball lam₀ (rNN : ℝ≥0∞) := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, hrR] using hlp
  have h1_sum : fCoeff 1 = ∑' i : ℕ, c (i + 1) * ((i : ℝ) + 1) * (lam_pole - lam₀) ^ i := by
    rw [show fCoeff 1 = iteratedDeriv 1 F lam_pole / ((1 : ℕ).factorial : ℝ) from rfl,
      iteratedDeriv_div_factorial_of_hasFPowerSeriesOnBall hball hlp_ball 1]
    exact tsum_congr fun i ↦ by
      rw [Nat.add_comm 1 i, Nat.choose_succ_self_right]
      dsimp only [a]; rw [ite_eq_right_iff.mpr (by omega)]; push_cast; ring
  have h2_sum : fCoeff 2 = ∑' i : ℕ,
      c (i + 1) * (((i : ℝ) + 1) * (i : ℝ) / 2) * (lam_pole - lam₀) ^ (i - 1) := by
    have hmatch : ∀ l : ℕ, c (l + 2) * (((((l + 1 : ℕ) : ℝ) + 1) * ((l + 1 : ℕ) : ℝ) / 2)) *
        (lam_pole - lam₀) ^ l =
        (((2 + l).choose l : ℕ) : ℝ) * a (2 + l) * (lam_pole - lam₀) ^ l := fun l ↦ by
      have hnat : 2 * ((2 + l).choose l) = (l + 2) * (l + 1) := by
        rw [Nat.add_comm 2 l, ← Nat.choose_symm (by omega : l ≤ l + 2), Nat.add_sub_cancel_left,
          mul_comm]; exact (Nat.add_one_mul_choose_eq (l + 1) 1).symm.trans (by simp)
      have hch := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hch
      have ha : a (2 + l) = c (l + 2) := by
        dsimp [a]; rw [ite_eq_right_iff.mpr (by omega)]; congr 1; omega
      rw [show (((2 + l).choose l : ℕ) : ℝ) = ((l : ℝ) + 2) * ((l : ℝ) + 1) / 2 by linarith, ha]
      push_cast; ring
    have hs_i : Summable (fun i : ℕ ↦
        c (i + 1) * (((i : ℝ) + 1) * (i : ℝ) / 2) * (lam_pole - lam₀) ^ (i - 1)) :=
      (summable_nat_add_iff 1).mp ((hasSum_iteratedDeriv_div_factorial hball hlp_ball 2).summable
        |>.congr fun l ↦ (hmatch l).symm)
    dsimp only [fCoeff]
    rw [iteratedDeriv_div_factorial_of_hasFPowerSeriesOnBall hball hlp_ball 2,
      hs_i.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_zero, mul_zero, zero_div, zero_mul]
    exact tsum_congr fun l ↦ by simpa [show l + 1 + 1 = l + 2 by omega] using (hmatch l).symm
  refine ⟨(hball.analyticAt_of_mem hlp_ball).hasFPowerSeriesAt, by simp [fCoeff],
    by simp [fCoeff, iteratedDeriv_one], by simp [fCoeff, iteratedDeriv_succ, Nat.factorial],
    by simp [fCoeff, hF lam_pole hlp], h1_sum, h2_sum, fun A B η x₆ hA hB hη ↦ ⟨fun hsol ↦ ?_,
      fun h0 j ↦ perturbedLaurentCoeff_solves_all hA (h2_sum.trans h0) j⟩⟩
  rw [← h2_sum]; exact (laurentODEResidualCoeff_six_eq_zero_iff hA hB hη
    (by rw [perturbedLaurentCoeff_zero]; exact div_ne_zero (by norm_num) hA)
    (fun j _ ↦ hsol j)).mp (hsol 6)

/-- Affine forcing $F(\lambda) = c_0 + c_1 (\lambda - \lambda_0)$ automatically satisfies the
`j = 6` resonance condition `f₂ = 0` everywhere, yielding all-order Laurent solutions. -/
theorem affineForcing_passes_painleveTest (c₀ c₁ lam₀ lam_pole A B η x₆ : ℝ) (hA : A ≠ 0) :
    let F : ℝ → ℝ := fun lam ↦ c₀ + c₁ * (lam - lam₀)
    let fCoeff : ℕ → ℝ := fun m ↦ iteratedDeriv m F lam_pole / (m.factorial : ℝ)
    fCoeff 0 = c₀ + c₁ * (lam_pole - lam₀) ∧ fCoeff 1 = c₁ ∧ (∀ m ≥ 2, fCoeff m = 0) ∧
      ∀ j : ℕ, laurentODEResidualCoeff A B η
        (perturbedLaurentCoeff A B η x₆ fCoeff) fCoeff j = 0 := by
  intro F fCoeff
  have hderiv : deriv F = fun _ ↦ c₁ := funext fun lam ↦
    ((((hasDerivAt_id' lam).sub_const lam₀).const_mul c₁).const_add c₀).deriv.trans (by ring)
  have hm2 : ∀ m ≥ 2, fCoeff m = 0 := fun m hm ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show fCoeff (k + 2) = iteratedDeriv ((k + 1) + 1) F lam_pole /
      ((k + 2 : ℕ).factorial : ℝ) from rfl, iteratedDeriv_succ', hderiv, iteratedDeriv_const]
    simp
  refine ⟨by simp [fCoeff, F], by dsimp only [fCoeff]; rw [iteratedDeriv_one, hderiv]; simp, hm2,
    fun j ↦ perturbedLaurentCoeff_solves_all hA (hm2 2 le_rfl) j⟩

end PainleveTest

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Genuine joint witness for Schwarzschild ISCO matching and Painlevé test. -/
theorem schwarzschild_matching_painleve_witness :
    let M : ℝ := 1; let a : ℝ := 0; let r₀ : ℝ := 6; let E₀ : ℝ := 2 * Real.sqrt 2 / 3
    let L₀ : ℝ := 2 * Real.sqrt 3; let Q₀ : ℝ := 0; let κE : ℝ := 1
    let κL : ℝ := 6 * Real.sqrt 6; let κQ : ℝ := 0; let η : ℝ := 1 / 100000; let lam₀ : ℝ := 0
    let A := transitionCoeffA M a E₀ L₀ Q₀ r₀; let B := transitionCoeffB M a E₀ L₀ Q₀ r₀ κE κL κQ
    let r₄ := a ^ 2 * Q₀ / ((1 - E₀ ^ 2) * r₀ ^ 3)
    let k := lam₀ - approxPoleT0 / (η * A * B) ^ (1 / 5 : ℝ)
    let fCoeff : ℕ → ℝ := fun m ↦ iteratedDeriv m id 0 / (m.factorial : ℝ)
    IsISSO M a E₀ L₀ Q₀ r₀ ∧ A = 1 ∧ 0 < B ∧ r₄ = 0 ∧ (∀ lam ≠ k,
      rTransRight r₀ η A B lam₀ approxPoleT0 lam = rPlungeLeft r₀ r₄ E₀ k lam) ∧
      (∀ lam, (deriv (rPlunge r₀ r₄ E₀ k) lam) ^ 2 =
        kerrRadialPot M a E₀ L₀ Q₀ (rPlunge r₀ r₄ E₀ k lam)) ∧
      Tendsto (fun lam ↦ rMatched r₀ r₄ E₀ η A B lam₀ k 0 lam - rPlunge r₀ r₄ E₀ k lam)
        (𝓝[≠] k) (𝓝 0) ∧
      IsBigO atTop (fun lam ↦ rMatched r₀ r₄ E₀ η A B lam₀ k 0 lam - rTrans r₀ η A B lam₀ 0 lam)
        (fun lam ↦ (lam - k) ^ (-4 : ℤ)) ∧ (fuchsIndicial (-1) = 0 ∧ fuchsIndicial 6 = 0) ∧
      (∀ x₆ : ℝ, ∀ j : ℕ, laurentODEResidualCoeff A B η
        (perturbedLaurentCoeff A B η x₆ fCoeff) fCoeff j = 0) := by
  obtain ⟨hisso, _, hA, _, _, hB⟩ := schwarzschild_transition_witness
  set E₀ : ℝ := 2 * Real.sqrt 2 / 3
  set B := transitionCoeffB 1 0 E₀ (2 * Real.sqrt 3) 0 6 1 (6 * Real.sqrt 6) 0
  have hE : E₀ ^ 2 < 1 := by
    dsimp [E₀]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr₄_eq : (0 : ℝ) ^ 2 * 0 / ((1 - E₀ ^ 2) * (6 : ℝ) ^ 3) = 0 := by ring
  obtain ⟨_, _, hmatch, _⟩ := rTransRight_eq_rPlungeLeft_at_ISSO (T₀ := approxPoleT0) (lam₀ := 0)
    (η := 1 / 100000) (B := B) hE (by norm_num) hisso (by rw [hr₄_eq]; norm_num)
  have haff := affineForcing_passes_painleveTest 0 1 0 0
    (transitionCoeffA 1 0 E₀ (2 * Real.sqrt 3) 0 6) B (1 / 100000)
  simp_rw [show (fun lam : ℝ ↦ (0 : ℝ) + 1 * (lam - 0)) = id from
    funext fun _ ↦ by dsimp [id]; ring] at haff
  exact ⟨hisso, hA, hB, hr₄_eq, hmatch,
    fun lam ↦ rPlunge_solves_kerrRadialPot_at_ISSO hE (by norm_num) hisso _ lam,
    rMatched_sub_rPlunge_tendsto 6 _ E₀ (by norm_num) (by rw [hA]; norm_num) hB 0 _ 0,
    (rMatched_sub_rTrans_isBigO_at_ISSO (lam₀ := 0) (η := 1 / 100000) (B := B)
      hE (by norm_num) hisso (by rw [hr₄_eq]; norm_num) 0).1,
    ⟨(fuchsIndicial_eq_zero_iff (-1)).mpr (Or.inl rfl),
      (fuchsIndicial_eq_zero_iff 6).mpr (Or.inr rfl)⟩,
    fun x₆ j ↦ (haff x₆ (by rw [hA]; norm_num)).2.2.2 j⟩

/-- Genuine Kerr equatorial witness at `M = 1`, `χ = 81/169`, `r₀ = 729/169`. -/
theorem kerr_equatorial_matching_witness :
    let M : ℝ := 1; let χ : ℝ := 81 / 169; let r₀ : ℝ := 729 / 169
    let E₀ := kerrEquatorialEnergy χ (Real.sqrt (M / r₀)) true
    let L₀ := kerrEquatorialL M χ (Real.sqrt (M / r₀)) true
    let A := transitionCoeffA M (M * χ) E₀ L₀ 0 r₀
    let B := transitionCoeffB M (M * χ) E₀ L₀ 0 r₀ 1 1 0
    let k := -(approxPoleT0 / ((1 / 100000 : ℝ) * A * B) ^ (1 / 5 : ℝ))
    IsISSO M (M * χ) E₀ L₀ 0 r₀ ∧ A = 1 ∧ 0 < B ∧ ∀ lam ≠ k,
      rTransRight r₀ (1 / 100000) A B 0 approxPoleT0 lam = rPlungeLeft r₀ 0 E₀ k lam := by
  obtain ⟨hisso, hA, _, hB⟩ := kerr_equatorial_81_169_witness
  set E₀ := kerrEquatorialEnergy (81 / 169) (Real.sqrt (1 / (729 / 169))) true
  set B := transitionCoeffB 1 (1 * (81 / 169)) E₀
    (kerrEquatorialL 1 (81 / 169) (Real.sqrt (1 / (729 / 169))) true) 0 (729 / 169) 1 1 0
  have hE : E₀ ^ 2 < 1 := by
    dsimp [E₀]; rw [show Real.sqrt (1 / (729 / 169 : ℝ)) = 13 / 27 by
      rw [show (1 / (729 / 169 : ℝ)) = (13 / 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      kerrEquatorialEnergy_apply]
    simp only [↓reduceIte, div_pow]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hr₄_eq : (1 * (81 / 169 : ℝ)) ^ 2 * 0 / ((1 - E₀ ^ 2) * (729 / 169) ^ 3) = 0 := by ring
  obtain ⟨_, _, hmatch, _⟩ := rTransRight_eq_rPlungeLeft_at_ISSO (T₀ := approxPoleT0)
    (lam₀ := 0) (η := 1 / 100000) (B := B) hE (by norm_num) hisso (by rw [hr₄_eq]; norm_num)
  simp_rw [hr₄_eq, zero_sub] at hmatch; exact ⟨hisso, hA, hB, hmatch⟩

end Witnesses

end Papers.arxiv_2606_13786

end
