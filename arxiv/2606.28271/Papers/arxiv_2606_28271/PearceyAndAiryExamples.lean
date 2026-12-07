module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.ThimbleFlow
public import Papers.arxiv_2606_28271.SouthEastRule
public import Papers.arxiv_2606_28271.CatastropheSeriesAndWick
public import PaperLib.Analysis.SpecialFunctions.AiryFourier
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2606_28271.PearceyContour
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pearcey and Regulated Airy ($A_2$) Diffraction Integral Examples

This module formalizes the Pearcey ($A_3$) and regulated Airy ($A_2$) applications of the
South-East Rule in `arXiv:2606.28271v2` under standard Lean axioms, covering the Pearcey integral
with its figure-caption counterexamples and the $u^4 / L$-regulated Airy integral with its
auxiliary real saddle asymptotics.

## Main declarations

- **Pearcey integral and caption notes**: `pearceyPhase`, `pearceyCatastrophe`,
  `pearceyIntegral`, `pearceyIntegral_zero_zero_ne_zero`, `rotatedPearceyIntegral`,
  `pearceyIntegral_eq_rotatedPearceyIntegral_zero`, `pearceyIntegral_ofReal_eq_oscillatoryIntegral`,
  `pearceyZeroOneRoot`, `pearceyZeroOneSaddle`,
  `southEastRule_pearceyZeroOne`, `southEastRule_pearceyZeroOne_of_ascent_support`,
  `figPearcey_caption_irrelevance_counterexample`, `figPearcey_rotate_stokes_angle_counterexample`,
  `pearceyComplex_critical_props`, `not_integrable_pearceyPhase_complex_real_axis`,
  `exists_pearceyComplex_critical_points_and_borel_geometry`, and
  `southEastRule_pearceyComplex_of_left_zero`.
- **Regulated Airy ($A_2$) integral**: `airyPhase`, `airyCatastrophe`, `regulatedAiryPhase`,
  `regulatedAiryPhaseReal`, `regulatedAiryCatastrophe`,
  `airyPhase_zero_not_integrable_and_tendsto_airyAi`, `regulatedAiryAuxRoot`,
  `regulatedAiryAux_borelValue_asymptotics`, and `southEastRule_regulatedAiry`.

## Source correspondence

- Eq. (9) and Figures 1, 2, 4, and 7 (`main.tex` lines 188--213, 278--423, 585--604, 680--729).
- Section V.B and Figures 8 and 9 (`main.tex` lines 755--925).

## Formalization notes

- Formalization note (Figure 1 caption, `main.tex` line 211): saddle `1` ($u_2$) has
  $\mathrm{Re}(t_1) < 0$ and is irrelevant whereas saddle `2` ($u_3$) is relevant
  (`figPearcey_caption_irrelevance_counterexample`).
- Formalization note (Figure 2 caption, `main.tex` line 334): Stokes transition
  between saddles `0` and `2` occurs at $\theta = \pi / 3$, not $\pi / 2$
  (`figPearcey_rotate_stokes_angle_counterexample`).
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology ENNReal

noncomputable section

/-! ### Private Calculus, Integrability, and Borel-Graph Helpers -/

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

@[simp]
private lemma coordCLM_apply {d : ℕ} (i : Fin d) (z : EuclideanSpace ℂ (Fin d)) :
    coordCLM i z = z i := rfl

private lemma hasFDerivAt_coord_comp {d : ℕ} (i : Fin d) {g : ℂ → ℂ} {g' : ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hg : HasDerivAt g g' (z i)) :
    HasFDerivAt (fun p : EuclideanSpace ℂ (Fin d) ↦ g (p i)) (g' • coordCLM i) z :=
  (hg.comp_hasFDerivAt z (coordCLM i).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma isHolomorphicCriticalPoint_fin_one_iff {g g' : ℂ → ℂ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (z : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (fun p : EuclideanSpace ℂ (Fin 1) ↦ g (p 0)) z ↔ g' (z 0) = 0 := by
  have hfd := hasFDerivAt_coord_comp (0 : Fin 1) (hg (z 0))
  rw [isHolomorphicCriticalPoint_iff]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun h0 ↦ ⟨hfd.differentiableAt, ?_⟩⟩
  · simpa using ContinuousLinearMap.ext_iff.mp (hfd.fderiv.symm.trans h0) (complexBasisVec 1 0)
  · rw [hfd.fderiv, h0]; ext v; simp

private lemma hasDerivAt_poly4 (a₄ a₃ a₂ a₁ a₀ u : ℂ) :
    HasDerivAt (fun v : ℂ ↦ a₄ * v ^ 4 + a₃ * v ^ 3 + a₂ * v ^ 2 + a₁ * v + a₀)
      (4 * a₄ * u ^ 3 + 3 * a₃ * u ^ 2 + 2 * a₂ * u + a₁) u :=
  ((((((hasDerivAt_pow 4 u).const_mul a₄).add ((hasDerivAt_pow 3 u).const_mul a₃)).add
    ((hasDerivAt_pow 2 u).const_mul a₂)).add ((hasDerivAt_id u).const_mul a₁)).add
    (hasDerivAt_const u a₀)).congr_deriv (by simp; ring)

private lemma integral_euclideanSpace_fin_one (g : ℝ → ℂ) :
    (∫ x : EuclideanSpace ℝ (Fin 1), g (x 0)) = ∫ u : ℝ, g u :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.measurePreserving_funUnique volume (Fin 1))).integral_comp' g

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  rintro ⟨_ | _ | _ | i, hi⟩; exacts [h0, h1, h2, by omega]

private lemma mul_ofReal_re (w : ℂ) (r : ℝ) : (w * (r : ℂ)).re = w.re * r := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma I_mul_ofReal_mul_exp_I_re (k θ : ℝ) :
    (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = -k * Real.sin θ := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma ofReal_sub_mul_I_re (a b : ℝ) : ((a : ℂ) - (b : ℂ) * Complex.I).re = a := by simp
private lemma ofReal_add_I_mul_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp
private lemma ofReal_add_I_mul_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp
private lemma ofReal_sub_I_mul_re (a b : ℝ) : ((a : ℂ) - Complex.I * (b : ℂ)).re = a := by simp
private lemma ofReal_sub_I_mul_im (a b : ℝ) : ((a : ℂ) - Complex.I * (b : ℂ)).im = -b := by simp

private lemma isStrictSouthEast_of_lt {z w : ℂ} (hre : z.re < w.re) (him : w.im < z.im) :
    IsStrictSouthEast z w := by
  rw [isStrictSouthEast_iff, Complex.sub_re, Complex.sub_im]
  exact ⟨sub_pos.mpr hre, sub_neg.mpr him⟩

private lemma not_isStrictSouthEast_of_re_ge {z w : ℂ} (hre : w.re ≤ z.re) :
    ¬ IsStrictSouthEast z w := fun h ↦ by have := h.1; rw [Complex.sub_re] at this; linarith

private lemma not_isStrictSouthEast_of_im_le {z w : ℂ} (him : z.im ≤ w.im) :
    ¬ IsStrictSouthEast z w := fun h ↦ by have := h.2; rw [Complex.sub_im] at this; linarith

private lemma integrable_exp_quartic {a b c d : ℝ} (ha : a < 0) :
    Integrable fun u : ℝ ↦ Real.exp (a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u) := by
  set r : ℝ := -a; have hr : 0 < r := neg_pos.mpr ha
  set K : ℝ := b ^ 2 / r + |c| + |d| + 1
  refine ((integrable_exp_neg_mul_sq (show 0 < r / 4 by linarith)).const_mul
    (Real.exp (r / 4 + |d| + K ^ 2 / r))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hb : b * u ^ 3 ≤ r / 4 * u ^ 4 + b ^ 2 / r * u ^ 2 := by
    have : 0 ≤ u ^ 2 * (r * u - 2 * b) ^ 2 / (4 * r) := by positivity
    linarith [show r / 4 * u ^ 4 + b ^ 2 / r * u ^ 2 - b * u ^ 3 =
      u ^ 2 * (r * u - 2 * b) ^ 2 / (4 * r) by field_simp [hr.ne']; ring]
  have hK : K * u ^ 2 ≤ r / 4 * u ^ 4 + K ^ 2 / r := by
    have : 0 ≤ (r * u ^ 2 - 2 * K) ^ 2 / (4 * r) := by positivity
    linarith [show r / 4 * u ^ 4 + K ^ 2 / r - K * u ^ 2 =
      (r * u ^ 2 - 2 * K) ^ 2 / (4 * r) by field_simp [hr.ne']; ring]
  have hd : d * u ≤ |d| * u ^ 2 + |d| := by
    have := (le_abs_self (d * u)).trans_eq (abs_mul d u)
    nlinarith [abs_nonneg d, sq_abs u, sq_nonneg (|u| - 1 / 2)]
  have hc : c * u ^ 2 ≤ |c| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg u)
  have hu4 : -(r / 2) * u ^ 4 ≤ -(r / 4) * u ^ 2 + r / 4 := by
    nlinarith [sq_nonneg (u ^ 2 - 1 / 2), sq_nonneg u]
  have hKb : (b ^ 2 / r + |c| + |d|) * u ^ 2 ≤ K * u ^ 2 := by
    rw [show K = b ^ 2 / r + |c| + |d| + 1 from rfl]; nlinarith [sq_nonneg u]
  rw [show a = -r from (neg_neg a).symm,
    show -r * u ^ 4 = -(r / 2) * u ^ 4 - r / 4 * u ^ 4 - r / 4 * u ^ 4 by ring]; linarith

private lemma southEastRule_fin3_standard {t : Fin 3 → ℂ} {K : Fin 3 → Fin 3 → ℤ}
    {n₀ : Fin 3 → ℤ} (ht0_re : (t 0).re = 0) (ht1_re : (t 1).re < 0) (ht2_re : 0 < (t 2).re)
    (ht12_im : (t 1).im = (t 2).im) (ht20_im : (t 2).im < (t 0).im) (hK02 : K 0 2 ≠ 0)
    (hn0 : n₀ 0 ≠ 0) (hn1 : n₀ 1 = 0) (hn2 : n₀ 2 = 0) :
    activeStokesAngles t K = {-borelEdgeSlope (t 0) (t 2)} ∧
      southEastRule t K n₀ 0 = n₀ 0 ∧ southEastRule t K n₀ 1 = 0 ∧
      southEastRule t K n₀ 2 = n₀ 0 * K 0 2 ∧
      {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0, 2} := by
  classical
  have hse02 : IsStrictSouthEast (t 0) (t 2) := isStrictSouthEast_of_lt (by linarith) ht20_im
  have honly : ∀ j k : Fin 3, IsStrictSouthEast (t j) (t k) → j = 0 ∧ k = 2 := by
    intro j k hse; fin_cases j <;> fin_cases k <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact absurd hse (not_isStrictSouthEast_self _)
      | exact absurd hse (not_isStrictSouthEast_of_re_ge (by dsimp at *; linarith))
      | exact absurd hse (not_isStrictSouthEast_of_im_le (by dsimp at *; linarith))
  have hang : activeStokesAngles t K = {-borelEdgeSlope (t 0) (t 2)} := by
    ext θ; rw [mem_activeStokesAngles_iff, Finset.mem_singleton]
    exact ⟨fun ⟨j, k, _, hse, hθ⟩ ↦ by rcases honly j k hse with ⟨rfl, rfl⟩; exact hθ.symm,
      fun hθ ↦ ⟨0, 2, hK02, hse02, hθ.symm⟩⟩
  have hseed : ∀ j : Fin 3, n₀ j ≠ 0 → (t j).re = 0 :=
    fin3_forall (fun _ ↦ ht0_re) (fun h ↦ absurd hn1 h) (fun h ↦ absurd hn2 h)
  have hr0 : southEastRule t K n₀ 0 = n₀ 0 := southEastRule_real_saddle_eq hseed ht0_re
  have hr1 : southEastRule t K n₀ 1 = 0 := southEastRule_left_half_plane_eq_zero hseed ht1_re
  have hr2 : southEastRule t K n₀ 2 = n₀ 0 * K 0 2 := by
    rw [southEastRule_singleton_angle hang n₀, stokesAngleJump_apply, Finset.sum_filter,
      Fin.sum_univ_three, hn1, hn2]; simp only [zero_mul, ite_self, add_zero, zero_add]
    split_ifs with h
    · rfl
    · exact absurd ⟨hK02, hse02, (neg_neg _).symm⟩ h
  refine ⟨hang, hr0, hr1, hr2, ?_⟩
  ext j; change IsRelevantWeight (southEastRule t K n₀ j) ↔ j ∈ ({0, 2} : Set (Fin 3))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, isRelevantWeight_iff]
  revert j; refine fin3_forall ?_ ?_ ?_ <;> simp [hr0, hr1, hr2, hn0, hK02]

/-! ### 1. Pearcey Integral, Stokes Geometry, and Caption Counterexamples -/

/-- Pearcey catastrophe phase function $f(y, z; u) = u^4 + y u^2 + z u$. -/
def pearceyPhase (y z u : ℂ) : ℂ := catastropheA3Phase z y u

/-- Unapplied definitional form of `pearceyPhase`. -/
theorem pearceyPhase_def (y z : ℂ) : pearceyPhase y z = fun u ↦ catastropheA3Phase z y u := by rfl

/-- Pointwise evaluation of `pearceyPhase`. -/
@[simp, grind =]
theorem pearceyPhase_apply (y z u : ℂ) : pearceyPhase y z u = u ^ 4 + y * u ^ 2 + z * u := by
  simp only [pearceyPhase, catastropheA3Phase_apply]

/-- Pearcey phase on `EuclideanSpace ℂ (Fin 1)`. -/
def pearceyCatastrophe (y z : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ := pearceyPhase y z (p 0)

/-- Unapplied definitional form of `pearceyCatastrophe`. -/
theorem pearceyCatastrophe_def (y z : ℂ) :
    pearceyCatastrophe y z = fun p ↦ pearceyPhase y z (p 0) := by rfl

/-- Pointwise evaluation of `pearceyCatastrophe`. -/
@[simp, grind =]
theorem pearceyCatastrophe_apply (y z : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    pearceyCatastrophe y z p = (p 0) ^ 4 + y * (p 0) ^ 2 + z * p 0 := by
  simp only [pearceyCatastrophe, pearceyPhase_apply]

/-- Coordinate translation between `pearceyCatastrophe y z` and Appendix A's `catastropheA3 z y`. -/
theorem pearceyCatastrophe_eq_catastropheA3 (y z : ℂ) :
    pearceyCatastrophe y z = catastropheA3 z y := by
  ext p; simp only [pearceyCatastrophe_apply, catastropheA3_apply]

/-- Phase-rotated Pearcey integral $\Psi_\theta(y, z; k)$. -/
def rotatedPearceyIntegral (y z : ℂ) (k θ : ℝ) : ℂ :=
  oscillatoryPrefactor 1 k *
    ∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      pearceyPhase y z (u : ℂ))

/-- Definitional unfolding of `rotatedPearceyIntegral`. -/
theorem rotatedPearceyIntegral_def (y z : ℂ) (k θ : ℝ) :
    rotatedPearceyIntegral y z k θ = oscillatoryPrefactor 1 k *
      ∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        pearceyPhase y z (u : ℂ)) := by rfl

/-- Unrotated Pearcey integral $\Psi(y, z; k) = \lim_{\theta \to 0^+} \Psi_\theta(y, z; k)$,
defined via analytic phase-rotation continuation (`main.tex` Eq. (9) and Section II). -/
def pearceyIntegral (y z : ℂ) (k : ℝ) : ℂ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (rotatedPearceyIntegral y z k)

/-- Definitional unfolding of `pearceyIntegral`. -/
theorem pearceyIntegral_def (y z : ℂ) (k : ℝ) :
    pearceyIntegral y z k =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (rotatedPearceyIntegral y z k) := by rfl

/-- For real parameters $y, z \in \mathbb{R}$, `rotatedPearceyIntegral` agrees with
`rotatedOscillatoryIntegral` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem rotatedPearceyIntegral_ofReal_eq_rotatedOscillatoryIntegral (y z k θ : ℝ) :
    rotatedPearceyIntegral (y : ℂ) (z : ℂ) k θ =
      rotatedOscillatoryIntegral 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (x 0) ^ 4 + y * (x 0) ^ 2 + z * (x 0)) k θ := by
  rw [rotatedPearceyIntegral_def, rotatedOscillatoryIntegral_def, ← integral_euclideanSpace_fin_one]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [pearceyPhase_apply]))

/-- Non-collapse witness for `pearceyIntegral`: $\Psi(0, 0; k) \neq 0$ for every $k > 0$. -/
theorem pearceyIntegral_zero_zero_ne_zero {k : ℝ} (hk : 0 < k) : pearceyIntegral 0 0 k ≠ 0 := by
  obtain ⟨L, hL0, hlim⟩ := exists_ne_zero_tendsto_oscillatoryPrefactor_quartic hk
  have hlim' : Tendsto (rotatedPearceyIntegral 0 0 k) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L) :=
    hlim.congr fun θ ↦ by simp [rotatedPearceyIntegral_def, pearceyPhase_apply]
  rw [pearceyIntegral_def, hlim'.limUnder_eq]
  exact hL0

private lemma rotatedPearceyIntegral_eq_fun (y z : ℂ) (k : ℝ) :
    rotatedPearceyIntegral y z k = fun θ : ℝ ↦ oscillatoryPrefactor 1 k *
      ∫ u : ℝ, Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((u : ℂ) ^ 4 + y * (u : ℂ) ^ 2 + z * (u : ℂ))) :=
  funext fun θ ↦ by simp only [rotatedPearceyIntegral_def, pearceyPhase_apply]

/-- For $k > 0$ and $\mathrm{Im}(y) > 0$, `pearceyIntegral y z k` recovers the unrotated
($\theta = 0$) Bochner integral `rotatedPearceyIntegral y z k 0`. -/
theorem pearceyIntegral_eq_rotatedPearceyIntegral_zero {y z : ℂ} {k : ℝ}
    (hk : 0 < k) (hy : 0 < y.im) :
    pearceyIntegral y z k = rotatedPearceyIntegral y z k 0 := by
  rw [pearceyIntegral_def, rotatedPearceyIntegral_eq_fun]
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
    tendsto_pearcey_rotated_eq_zero_of_im_pos hk hy

/-- For real parameters $y, z \in \mathbb{R}$ and $k \ge 0$, `pearceyIntegral` agrees with
`oscillatoryIntegral` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem pearceyIntegral_ofReal_eq_oscillatoryIntegral (y z : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    pearceyIntegral (y : ℂ) (z : ℂ) k =
      oscillatoryIntegral 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (x 0) ^ 4 + y * (x 0) ^ 2 + z * (x 0)) k := by
  rw [pearceyIntegral_def, rotatedPearceyIntegral_eq_fun]
  exact tendsto_rotated_pearcey_eq_oscillatoryIntegral y z hk

/-- For $k > 0$ and $\theta \in (0, \pi)$, the rotated Pearcey integrand is Lebesgue integrable on
$\mathbb{R}$ for arbitrary complex parameters $y, z \in \mathbb{C}$. -/
theorem integrable_rotatedPearceyIntegrand (y z : ℂ) {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Integrable fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        pearceyPhase y z (u : ℂ)) := by
  let w : ℂ := Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have ha : -(k * Real.sin θ) < 0 :=
    neg_lt_zero.mpr (mul_pos hk (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  refine (integrable_exp_quartic (b := 0) (c := (w * y).re) (d := (w * z).re) ha).mono'
    ((Complex.continuous_exp.comp (continuous_const.mul
      (by simp only [pearceyPhase_apply]; fun_prop))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr (le_of_eq ?_)
  rw [pearceyPhase_apply, mul_add, mul_add, Complex.add_re, Complex.add_re,
    ← mul_assoc w y _, ← mul_assoc w z _, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    mul_ofReal_re, mul_ofReal_re, mul_ofReal_re, I_mul_ofReal_mul_exp_I_re]; ring

/-- The three critical points $u_0, u_1, u_2 \in \mathbb{C}$ of the Pearcey integral at
$(y, z) = (0, 1)$, solving $4 u^3 + 1 = 0$. -/
def pearceyZeroOneRoot : Fin 3 → ℂ
  | 0 => -(((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  | 1 => (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℂ))
  | 2 => (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ))

/-- Definitional unfolding of `pearceyZeroOneRoot`. -/
theorem pearceyZeroOneRoot_def (j : Fin 3) :
    pearceyZeroOneRoot j = match j with
      | 0 => -(((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ)
      | 1 => (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℂ))
      | 2 => (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ)) := by
  revert j; exact fin3_forall rfl rfl rfl

/-- Evaluation of `pearceyZeroOneRoot` at index `0` (real saddle). -/
@[simp] theorem pearceyZeroOneRoot_zero :
    pearceyZeroOneRoot 0 = -(((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by rfl

/-- Evaluation of `pearceyZeroOneRoot` at index `1` (lower-half-plane complex saddle). -/
@[simp] theorem pearceyZeroOneRoot_one : pearceyZeroOneRoot 1 =
    (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℂ)) := by
  rfl

/-- Evaluation of `pearceyZeroOneRoot` at index `2` (upper-half-plane complex saddle). -/
@[simp] theorem pearceyZeroOneRoot_two : pearceyZeroOneRoot 2 =
    (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ((1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ)) := by
  rfl

/-- Embedding of `pearceyZeroOneRoot` into `EuclideanSpace ℂ (Fin 1)`. -/
def pearceyZeroOneSaddle (j : Fin 3) : EuclideanSpace ℂ (Fin 1) :=
  toLp 2 fun _ ↦ pearceyZeroOneRoot j

/-- Definitional unfolding of `pearceyZeroOneSaddle`. -/
theorem pearceyZeroOneSaddle_def (j : Fin 3) :
    pearceyZeroOneSaddle j = toLp 2 fun _ ↦ pearceyZeroOneRoot j := by rfl

/-- Coordinate evaluation of `pearceyZeroOneSaddle`. -/
@[simp, grind =] theorem pearceyZeroOneSaddle_apply (j : Fin 3) (i : Fin 1) :
    pearceyZeroOneSaddle j i = pearceyZeroOneRoot j := by rfl

private lemma fourth_inv_rpow_third_eq_inv :
    (4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) = ((4 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := Real.inv_rpow (by norm_num) _

private lemma four_rpow_third_ne_zero : (((4 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private lemma sqrt3_sq_complex : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Exact polynomial factorization $4 u^3 + 1 = 4 (u - u_0)(u - u_1)(u - u_2)$ over $\mathbb{C}$. -/
theorem pearceyZeroOne_cubic_factorization (u : ℂ) :
    4 * u ^ 3 + 1 =
      4 * (u - pearceyZeroOneRoot 0) * (u - pearceyZeroOneRoot 1) * (u - pearceyZeroOneRoot 2) := by
  have hr : (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) ^ 3 = 1 / 4 := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have haux : ∀ r : ℂ, r ^ 3 = 1 / 4 →
      4 * u ^ 3 + 1 = 4 * (u - (-r)) * (u - r * (1 / 2 - Complex.I * ((Real.sqrt 3 : ℝ) / 2))) *
        (u - r * (1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) / 2))) := fun r hr' ↦ by
    ring_nf; simp only [hr', sqrt3_sq_complex, Complex.I_sq]; ring
  exact haux _ hr

/-- All three points `pearceyZeroOneSaddle j` are nondegenerate holomorphic saddles of
`pearceyCatastrophe 0 1`, and they exhaust all critical points. -/
theorem isHolomorphicCriticalPoint_pearceyZeroOne_iff (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (pearceyCatastrophe 0 1) p ↔
      ∃ j : Fin 3, p = pearceyZeroOneSaddle j := by
  rw [pearceyCatastrophe_eq_catastropheA3, isHolomorphicCriticalPoint_catastropheA3_iff,
    show 4 * (p 0) ^ 3 + 2 * 0 * p 0 + 1 = 4 * (p 0) ^ 3 + 1 by ring,
    pearceyZeroOne_cubic_factorization]
  refine ⟨fun h ↦ ?_, by rintro ⟨j, rfl⟩; revert j; refine fin3_forall ?_ ?_ ?_ <;> simp⟩
  rcases mul_eq_zero.mp (by linear_combination h / 4 :
      (p 0 - pearceyZeroOneRoot 0) * (p 0 - pearceyZeroOneRoot 1) *
        (p 0 - pearceyZeroOneRoot 2) = 0) with h01 | h2
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · exact ⟨0, by ext i; fin_cases i; exact sub_eq_zero.mp h0⟩
    · exact ⟨1, by ext i; fin_cases i; exact sub_eq_zero.mp h1⟩
  · exact ⟨2, by ext i; fin_cases i; exact sub_eq_zero.mp h2⟩

/-- Each `pearceyZeroOneSaddle j` is a nondegenerate holomorphic saddle of
`pearceyCatastrophe 0 1`. -/
theorem pearceyZeroOneSaddle_isNondegenerate (j : Fin 3) :
    IsNondegenerateHolomorphicSaddle (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j) := by
  refine ⟨(isHolomorphicCriticalPoint_pearceyZeroOne_iff _).mpr ⟨j, rfl⟩, ?_⟩
  rw [pearceyCatastrophe_eq_catastropheA3, Matrix.det_fin_one, complexHessian_catastropheA3_apply]
  simp only [pearceyZeroOneSaddle_apply, mul_zero, add_zero]
  have hr_ne : (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hunit : ((1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℂ)) *
      ((1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ)) = 1 := by
    ring_nf; simp only [sqrt3_sq_complex, Complex.I_sq]; ring
  have hne0 : pearceyZeroOneRoot 0 ≠ 0 := by
    rw [pearceyZeroOneRoot_zero, neg_ne_zero]; exact hr_ne
  have hne1 : pearceyZeroOneRoot 1 ≠ 0 := by
    rw [pearceyZeroOneRoot_one]; exact mul_ne_zero hr_ne (left_ne_zero_of_mul_eq_one hunit)
  have hne2 : pearceyZeroOneRoot 2 ≠ 0 := by
    rw [pearceyZeroOneRoot_two]; exact mul_ne_zero hr_ne (right_ne_zero_of_mul_eq_one hunit)
  revert j; exact fin3_forall (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne0))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne1))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne2))

private lemma pearceyZeroOne_borel_eq_three_quarter (j : Fin 3) :
    borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j) =
      -Complex.I * ((3 / 4 : ℂ) * pearceyZeroOneRoot j) := by
  have hcrit : 4 * (pearceyZeroOneRoot j) ^ 3 + 1 = 0 := by
    rw [pearceyZeroOne_cubic_factorization]; revert j; refine fin3_forall ?_ ?_ ?_ <;> simp
  rw [borelValue_def, pearceyCatastrophe_apply, pearceyZeroOneSaddle_apply]
  congr 1; linear_combination (1 / 4 : ℂ) * pearceyZeroOneRoot j * hcrit

/-- Exact Borel branch value $t_0 = \frac{3}{4 \cdot 4^{1/3}} i$ of the real saddle. -/
theorem pearceyZeroOne_borelValue_zero :
    borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 0) =
      ((3 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) * Complex.I := by
  rw [pearceyZeroOne_borel_eq_three_quarter 0, pearceyZeroOneRoot_zero,
    fourth_inv_rpow_third_eq_inv]; push_cast; ring

/-- Exact Borel branch value $t_1 = -\frac{3\sqrt{3}}{8 \cdot 4^{1/3}} -
\frac{3}{8 \cdot 4^{1/3}} i$ of the lower-half-plane complex saddle. -/
theorem pearceyZeroOne_borelValue_one :
    borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 1) =
      -((3 * Real.sqrt 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) -
        ((3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) * Complex.I := by
  rw [pearceyZeroOne_borel_eq_three_quarter 1, pearceyZeroOneRoot_one,
    fourth_inv_rpow_third_eq_inv]
  push_cast; field_simp [four_rpow_third_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring

/-- Exact Borel branch value $t_2 = +\frac{3\sqrt{3}}{8 \cdot 4^{1/3}} -
\frac{3}{8 \cdot 4^{1/3}} i$ of the upper-half-plane complex saddle. -/
theorem pearceyZeroOne_borelValue_two :
    borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 2) =
      ((3 * Real.sqrt 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) -
        ((3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) * Complex.I := by
  rw [pearceyZeroOne_borel_eq_three_quarter 2, pearceyZeroOneRoot_two,
    fourth_inv_rpow_third_eq_inv]
  push_cast; field_simp [four_rpow_third_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring

private lemma borelEdgeSlope_eq_neg_of_polar {t₁ t₂ : ℂ} {a θ : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (h : t₂ - t₁ = (a : ℂ) * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)) :
    borelEdgeSlope t₁ t₂ = -θ := by
  have hpolar : ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) =
      Complex.cos (((-θ : ℝ) : ℂ)) + Complex.sin (((-θ : ℝ) : ℂ)) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [borelEdgeSlope_def, h, hpolar]
  exact Complex.arg_mul_cos_add_sin_mul_I ha ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩

/-- Exact Stokes edge slope $-\pi / 3$ between saddles $0$ and $2$ of Pearcey $(0, 1)$. -/
theorem borelEdgeSlope_pearceyZeroOne_zero_two :
    borelEdgeSlope (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 0))
      (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 2)) = -(Real.pi / 3) := by
  refine borelEdgeSlope_eq_neg_of_polar (a := 3 * Real.sqrt 3 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)))
    (by positivity) ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three, pearceyZeroOne_borelValue_zero,
    pearceyZeroOne_borelValue_two]
  push_cast; field_simp [four_rpow_third_ne_zero]; ring_nf; simp only [sqrt3_sq_complex]; ring

/-- Exact Stokes edge slope $-2\pi / 3$ between saddles $0$ and $1$ of Pearcey $(0, 1)$. -/
theorem borelEdgeSlope_pearceyZeroOne_zero_one :
    borelEdgeSlope (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 0))
      (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 1)) = -(2 * Real.pi / 3) := by
  refine borelEdgeSlope_eq_neg_of_polar (a := 3 * Real.sqrt 3 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)))
    (by positivity) ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three, pearceyZeroOne_borelValue_zero,
    pearceyZeroOne_borelValue_one]
  push_cast; field_simp [four_rpow_third_ne_zero]; ring_nf; simp only [sqrt3_sq_complex]; ring

/-- Exact Stokes edge slope $0$ between saddles $1$ and $2$ of Pearcey $(0, 1)$. -/
theorem borelEdgeSlope_pearceyZeroOne_one_two :
    borelEdgeSlope (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 1))
      (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 2)) = 0 := by
  rw [borelEdgeSlope_def, pearceyZeroOne_borelValue_one, pearceyZeroOne_borelValue_two,
    show (((3 * Real.sqrt 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) -
        ((3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) * Complex.I) -
      (-((3 * Real.sqrt 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) -
        ((3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ((3 * Real.sqrt 3 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.arg_ofReal_of_nonneg (by positivity)

/-- At $\theta = \pi / 3$, $e^{i\pi/3}$ lies on `Asymptotics.stokesLine` for `singulant` between
saddles $0$ and $2$ of Pearcey $(0, 1)$. -/
theorem exp_pi_div_three_mem_stokesLine_pearceyZeroOne :
    Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) ∈
      Asymptotics.stokesLine (fun w ↦ w * singulant (pearceyCatastrophe 0 1)
        (pearceyZeroOneSaddle 0) (pearceyZeroOneSaddle 2)) := by
  have hse : IsStrictSouthEast (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 0))
      (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 2)) := by
    rw [pearceyZeroOne_borelValue_zero, pearceyZeroOne_borelValue_two]
    refine isStrictSouthEast_of_lt ?_ ?_
    · simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linarith [show 0 < 3 * Real.sqrt 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) by positivity]
    · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linarith [show 0 < 3 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) by positivity,
        show 0 < 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) by positivity]
  exact (exp_mem_stokesLine_open_quarter_iff hse.ne.symm
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mpr
    ⟨hse, by rw [borelEdgeSlope_pearceyZeroOne_zero_two, neg_neg]⟩

private lemma southEastRule_pearceyZeroOne_of_zero {K : Fin 3 → Fin 3 → ℤ} {n₀ : Fin 3 → ℤ}
    (hK02 : K 0 2 ≠ 0) (hn0 : n₀ 0 ≠ 0) (hn1 : n₀ 1 = 0) (hn2 : n₀ 2 = 0) :
    let t : Fin 3 → ℂ := fun j ↦ borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j)
    activeStokesAngles t K = {Real.pi / 3} ∧
      southEastRule t K n₀ 0 = n₀ 0 ∧ southEastRule t K n₀ 1 = 0 ∧
      southEastRule t K n₀ 2 = n₀ 0 * K 0 2 ∧
      {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0, 2} := by
  intro t
  have hpos1 : 0 < 3 * Real.sqrt 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) := by positivity
  have hpos2 : 0 < 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) := by positivity
  have hpos3 : 0 < 3 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) := by positivity
  have ht0_re : (t 0).re = 0 := by
    dsimp [t]; rw [pearceyZeroOne_borelValue_zero]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have ht1_re : (t 1).re < 0 := by
    dsimp [t]; rw [pearceyZeroOne_borelValue_one, ← Complex.ofReal_neg, ofReal_sub_mul_I_re]
    linarith
  have ht2_re : 0 < (t 2).re := by
    dsimp [t]; rw [pearceyZeroOne_borelValue_two, ofReal_sub_mul_I_re]; linarith
  have ht12_im : (t 1).im = (t 2).im := by
    dsimp [t]; rw [pearceyZeroOne_borelValue_one, pearceyZeroOne_borelValue_two]
    simp [Complex.sub_im, Complex.mul_im, Complex.div_im]
  have ht20_im : (t 2).im < (t 0).im := by
    dsimp [t]; rw [pearceyZeroOne_borelValue_zero, pearceyZeroOne_borelValue_two]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; linarith
  rcases southEastRule_fin3_standard (t := t) ht0_re ht1_re ht2_re ht12_im ht20_im hK02
      hn0 hn1 hn2 with ⟨hang, hr0, hr1, hr2, hrel⟩
  rw [show -borelEdgeSlope (t 0) (t 2) = Real.pi / 3 by
    dsimp [t]; rw [borelEdgeSlope_pearceyZeroOne_zero_two, neg_neg]] at hang
  exact ⟨hang, hr0, hr1, hr2, hrel⟩

/-- **Pearcey $(0, 1)$ South-East Rule Theorem**: starting from $n_0 = ![1, 0, 0]$ with
$K_{02} \neq 0$, `southEastRule` selects saddles `{0, 2}` ($u_1$ and $u_3$) and assigns weight
$0$ to saddle `1` ($u_2$). -/
theorem southEastRule_pearceyZeroOne {K : Fin 3 → Fin 3 → ℤ} (hK02 : K 0 2 ≠ 0) :
    let t : Fin 3 → ℂ := fun j ↦ borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j)
    let n₀ : Fin 3 → ℤ := ![1, 0, 0]
    activeStokesAngles t K = {Real.pi / 3} ∧
      southEastRule t K n₀ 0 = 1 ∧ southEastRule t K n₀ 1 = 0 ∧
      southEastRule t K n₀ 2 = K 0 2 ∧
      {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0, 2} := by
  simpa only [one_mul, Matrix.cons_val_zero] using
    southEastRule_pearceyZeroOne_of_zero (n₀ := ![1, 0, 0]) hK02 one_ne_zero rfl rfl

/-- **Pearcey $(0, 1)$ Geometric-Seed South-East Rule Theorem**: for any initial weight
assignment $n_0 : \mathrm{Fin}\,3 \to \mathbb{Z}$ supported on saddles whose $\theta = \pi / 2$
dual thimble intersects $\mathbb{R}$, Cauchy--Riemann flow invariance
(`southEastRule_of_schwarzSymmetric_ascent_support`) forces $n_0(1) = n_0(2) = 0$; when
$n_0(0) \neq 0$ and $K_{02} \neq 0$, `southEastRule` selects `{0, 2}` with weights $n_0(0)$ and
$n_0(0) K_{02}$. -/
theorem southEastRule_pearceyZeroOne_of_ascent_support {K : Fin 3 → Fin 3 → ℤ} {n₀ : Fin 3 → ℤ}
    (hK02 : K 0 2 ≠ 0) (hn₀ : n₀ 0 ≠ 0)
    (hsupp : ∀ j : Fin 3, n₀ j ≠ 0 →
      (steepestAscentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
        (pearceyZeroOneSaddle j) ∩ realLocus 1).Nonempty) :
    let t : Fin 3 → ℂ := fun j ↦ borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j)
    n₀ 1 = 0 ∧ n₀ 2 = 0 ∧ activeStokesAngles t K = {Real.pi / 3} ∧
      southEastRule t K n₀ 0 = n₀ 0 ∧ southEastRule t K n₀ 1 = 0 ∧
      southEastRule t K n₀ 2 = n₀ 0 * K 0 2 ∧
      {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0, 2} := by
  have hf : ContDiff ℂ 2 (pearceyCatastrophe 0 1) := by
    rw [show pearceyCatastrophe 0 1 = fun p ↦ (coordCLM 0 p) ^ 4 + coordCLM 0 p by ext p; simp]
    exact ((coordCLM 0).contDiff.pow 4).add (coordCLM 0).contDiff
  have hS : IsSchwarzSymmetric (pearceyCatastrophe 0 1) := fun z ↦ by
    simp [pearceyCatastrophe_apply, conjSpace_apply]
  have hbr := (southEastRule_of_schwarzSymmetric_ascent_support
    (contDiff_real_rotatedActionRe hf (Real.pi / 2)) hS pearceyZeroOneSaddle K hsupp).1
  have hn1 : n₀ 1 = 0 := hbr 1 fun ⟨x, hx⟩ ↦ by
    simpa [pearceyZeroOneRoot_one] using congrArg (fun p : _ ↦ (p 0).im) hx
  have hn2 : n₀ 2 = 0 := hbr 2 fun ⟨x, hx⟩ ↦ by
    simpa [pearceyZeroOneRoot_two] using congrArg (fun p : _ ↦ (p 0).im) hx
  exact ⟨hn1, hn2, southEastRule_pearceyZeroOne_of_zero hK02 hn₀ hn1 hn2⟩

/-- **Formalization note (`fig:Pearcey` caption)**: for Pearcey $(y = 0, z = 1)$, saddle `1`
($u_2$) has $\mathrm{Re}(t_1) < 0$, so its steepest ascent manifold has empty intersection with
$\mathbb{R}$ and its `southEastRule` weight vanishes, refuting the caption claim that saddles 1 and
2 are relevant and saddle 3 is irrelevant. -/
theorem figPearcey_caption_irrelevance_counterexample {K : Fin 3 → Fin 3 → ℤ} (hK02 : K 0 2 ≠ 0) :
    (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 1)).re < 0 ∧
      steepestAscentManifold (pearceyCatastrophe 0 1) 0 (pearceyZeroOneSaddle 1) ∩ realLocus 1 = ∅ ∧
      ¬ IsRelevantWeight
        (southEastRule (fun j ↦ borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j))
          K ![1, 0, 0] 1) ∧
      IsRelevantWeight
        (southEastRule (fun j ↦ borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j))
          K ![1, 0, 0] 2) := by
  have hre : (borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 1)).re < 0 := by
    rw [pearceyZeroOne_borelValue_one, ← Complex.ofReal_neg, ofReal_sub_mul_I_re]
    exact neg_lt_zero.mpr (by positivity)
  have hentire : Differentiable ℂ (pearceyCatastrophe 0 1) := by
    rw [show pearceyCatastrophe 0 1 = fun q : EuclideanSpace ℂ (Fin 1) ↦
      (1 : ℂ) * (q 0) ^ 4 + 0 * (q 0) ^ 3 + 0 * (q 0) ^ 2 + 1 * q 0 + 0 by ext q; simp]
    exact fun p ↦ (hasFDerivAt_coord_comp 0 (hasDerivAt_poly4 1 0 0 1 0 (p 0))).differentiableAt
  have hreal : IsRealOnRealLocus (pearceyCatastrophe 0 1) := fun x ↦ by
    simp only [pearceyCatastrophe_apply, realToComplex_apply, zero_mul, add_zero, one_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_im]
  have hs := southEastRule_pearceyZeroOne hK02
  exact ⟨hre, ascent_inter_realLocus_eq_empty_of_borelValue_re_neg hentire hreal hre,
    by rw [isRelevantWeight_iff, not_not]; exact hs.2.2.1,
    by rw [isRelevantWeight_iff, hs.2.2.2.1]; exact hK02⟩

/-- **Formalization note (`fig:Pearcey_rotate` caption)**: at $\theta = \pi / 2$,
$e^{i\pi/2}$ does NOT lie on `Asymptotics.stokesLine` of `singulant` for `(0, 2)`, whereas
$e^{i\pi/3}$ DOES. -/
theorem figPearcey_rotate_stokes_angle_counterexample :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) ∉
        Asymptotics.stokesLine (fun w ↦ w * singulant (pearceyCatastrophe 0 1)
          (pearceyZeroOneSaddle 0) (pearceyZeroOneSaddle 2)) ∧
      Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) ∈
        Asymptotics.stokesLine (fun w ↦ w * singulant (pearceyCatastrophe 0 1)
          (pearceyZeroOneSaddle 0) (pearceyZeroOneSaddle 2)) := by
  refine ⟨fun hmem ↦ ?_, exp_pi_div_three_mem_stokesLine_pearceyZeroOne⟩
  rcases exp_mem_stokesLine_singulant_iff.mp hmem with ⟨him, _⟩
  rw [show Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I by
    rw [mul_comm]; simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I,
    pearceyZeroOne_borelValue_zero, pearceyZeroOne_borelValue_two] at him
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at him
  linarith [show 0 < 3 * Real.sqrt 3 / (8 * (4 : ℝ) ^ (1 / 3 : ℝ)) by positivity]

/-- Critical-point characterization for complex-exponent Pearcey ($y = 5, z = 1 + i$). -/
theorem isHolomorphicCriticalPoint_pearceyComplex_iff (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (pearceyCatastrophe 5 (1 + Complex.I)) p ↔
      4 * (p 0) ^ 3 + 10 * p 0 + (1 + Complex.I) = 0 := by
  rw [pearceyCatastrophe_eq_catastropheA3, isHolomorphicCriticalPoint_catastropheA3_iff]; ring_nf

private lemma pearceyComplex_no_double_root {u : ℂ}
    (heq : 4 * u ^ 3 + 10 * u + (1 + Complex.I) = 0) (h12 : 12 * u ^ 2 + 10 = 0) : False := by
  have hu : 20 * u + 3 * (1 + Complex.I) = 0 := by linear_combination 3 * heq - u * h12
  have hcontra : (400 : ℂ) * (12 * u ^ 2 + 10) = 0 := by rw [h12, mul_zero]
  rw [show (400 : ℂ) * (12 * u ^ 2 + 10) = 12 * (20 * u + 3 * (1 + Complex.I)) *
    (20 * u - 3 * (1 + Complex.I)) + 4000 + 108 * (1 + Complex.I) ^ 2 by ring,
    hu, mul_zero, zero_mul, zero_add] at hcontra
  have hre := congrArg Complex.re hcontra; norm_num [sq, Complex.mul_re] at hre

/-- Every critical point of complex-exponent Pearcey ($y = 5, z = 1 + i$) is non-real,
nondegenerate, and has Borel value strictly off the imaginary axis. -/
theorem pearceyComplex_critical_props {p : EuclideanSpace ℂ (Fin 1)}
    (hcrit : IsHolomorphicCriticalPoint (pearceyCatastrophe 5 (1 + Complex.I)) p) :
    p ∉ realLocus 1 ∧
      IsNondegenerateHolomorphicSaddle (pearceyCatastrophe 5 (1 + Complex.I)) p ∧
      (borelValue (pearceyCatastrophe 5 (1 + Complex.I)) p).re ≠ 0 := by
  have heq : 4 * (p 0) ^ 3 + 10 * p 0 + (1 + Complex.I) = 0 :=
    (isHolomorphicCriticalPoint_pearceyComplex_iff p).mp hcrit
  refine ⟨by rintro ⟨x, rfl⟩; have him := congrArg Complex.im heq
             simp only [realToComplex_apply] at him; norm_num [pow_three, Complex.mul_im] at him,
    ⟨hcrit, by
      rw [pearceyCatastrophe_eq_catastropheA3, Matrix.det_fin_one,
        complexHessian_catastropheA3_apply]
      exact fun h0 ↦ pearceyComplex_no_double_root heq (by linear_combination h0)⟩,
    fun hre0 ↦ ?_⟩
  rw [borelValue_re, pearceyCatastrophe_apply] at hre0
  set a : ℝ := (p 0).re; set b : ℝ := (p 0).im
  have hp_eq : p 0 = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im (p 0)).symm
  have hre_c : 4 * a ^ 3 - 12 * a * b ^ 2 + 10 * a + 1 = 0 := by
    have h := congrArg Complex.re heq; rw [hp_eq] at h
    norm_num [pow_three, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at h
    linarith
  have him_c : 12 * a ^ 2 * b - 4 * b ^ 3 + 10 * b + 1 = 0 := by
    have h := congrArg Complex.im heq; rw [hp_eq] at h
    norm_num [pow_three, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at h
    linarith
  have him_f : 20 * a * b + 3 * a + 3 * b = 0 := by
    have h := congrArg Complex.im (show 4 * ((p 0) ^ 4 + 5 * (p 0) ^ 2 + (1 + Complex.I) * p 0) =
      p 0 * (4 * (p 0) ^ 3 + 10 * p 0 + (1 + Complex.I)) +
        10 * (p 0) ^ 2 + 3 * (1 + Complex.I) * p 0 by ring)
    rw [show Complex.im (4 * ((p 0) ^ 4 + 5 * (p 0) ^ 2 + (1 + Complex.I) * p 0)) = 0 by
      simp [Complex.mul_im, hre0], heq, mul_zero, zero_add, hp_eq] at h
    norm_num [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at h; linarith
  have hcub : 4 * (26 * b + 3) * ((17 * b + 3) ^ 2 + 27 * b ^ 2) = 0 := by
    linear_combination (20 * b + 3) ^ 3 * hre_c + 9 * (20 * b + 3) ^ 2 * him_c -
      (4 * ((20 * b + 3) * a) ^ 2 - 12 * b * ((20 * b + 3) * a) + 36 * b ^ 2 +
        (-12 * b ^ 2 + 10) * (20 * b + 3) ^ 2 + 108 * b * ((20 * b + 3) * a - 3 * b)) * him_f
  have hpos : 0 < (17 * b + 3) ^ 2 + 27 * b ^ 2 := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · rw [hb0]; norm_num
    · positivity
  have hb_eq : b = -3 / 26 := by
    linarith [(mul_eq_zero.mp (by linear_combination hcub / 4 :
      (26 * b + 3) * ((17 * b + 3) ^ 2 + 27 * b ^ 2) = 0)).resolve_right hpos.ne']
  have ha_eq : a = 1 / 2 := by linear_combination (26 * him_f - 26 * (20 * a + 3) * hb_eq) / 18
  rw [ha_eq, hb_eq] at him_c; norm_num at him_c

/-- Any three roots $r_0, r_1, r_2$ factoring $4 u^3 + 10 u + (1 + i)$ are pairwise distinct. -/
theorem pearceyComplex_roots_pairwise_ne {r : Fin 3 → ℂ}
    (hfac : ∀ u : ℂ, 4 * u ^ 3 + 10 * u + (1 + Complex.I) =
      4 * (u - r 0) * (u - r 1) * (u - r 2)) :
    r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2 := by
  have hpair : ∀ a c : ℂ,
      (∀ u : ℂ, 4 * u ^ 3 + 10 * u + (1 + Complex.I) = 4 * (u - a) ^ 2 * (u - c)) → False := by
    intro a c h; have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
    have hc : 2 * a + c = 0 := by linear_combination (h1 + hm1 - 2 * h0) / 8
    have h12 : 12 * a ^ 2 + 10 = 0 := by linear_combination (h1 - hm1) / 2 + 8 * a * hc
    exact pearceyComplex_no_double_root (by linear_combination h0 - 4 * a ^ 2 * hc + a * h12) h12
  refine ⟨fun h01 ↦ hpair (r 0) (r 2) fun u ↦ by rw [hfac u, h01]; ring,
    fun h02 ↦ hpair (r 0) (r 1) fun u ↦ by rw [hfac u, h02]; ring,
    fun h12 ↦ hpair (r 1) (r 0) fun u ↦ by rw [hfac u, h12]; ring⟩

/-- Real-axis divergence of the complex-exponent Pearcey integral (`fig:Pearcey-pade` right
panel, $y = 5$, $z = 1 + i$, `main.tex:585`): since $\mathrm{Re}(i k (u^4 + 5 u^2 + (1 + i) u)) =
-k u \ge 0$ for $u \le 0$ and $k > 0$, the integrand fails to be Lebesgue integrable on
$\mathbb{R}$. -/
theorem not_integrable_pearceyPhase_complex_real_axis {k : ℝ} (hk : 0 < k) :
    ¬ Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * pearceyPhase 5 (1 + Complex.I) (u : ℂ))) := by
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (k : ℂ) * pearceyPhase 5 (1 + Complex.I) (u : ℂ))
  intro (hint : Integrable g)
  have hge : ∀ u ∈ Set.Iic (0 : ℝ), (1 : ℝ≥0∞) ≤ ‖g u‖₊ := fun u (hu : u ≤ 0) ↦ by
    have hre : (Complex.I * (k : ℂ) * pearceyPhase 5 (1 + Complex.I) (u : ℂ)).re = -k * u := by
      have h : Complex.I * (k : ℂ) * pearceyPhase 5 (1 + Complex.I) (u : ℂ) =
          ((-k * u : ℝ) : ℂ) + (((k * (u ^ 4 + 5 * u ^ 2 + u) : ℝ) : ℂ)) * Complex.I := by
        rw [pearceyPhase_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; ring
    have hnorm : 1 ≤ ‖g u‖ := by
      dsimp only [g]
      rw [Complex.norm_exp, hre]
      exact Real.one_le_exp (by nlinarith)
    exact ENNReal.one_le_coe_iff.mpr (by exact_mod_cast hnorm)
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ u in Set.Iic (0 : ℝ), ‖g u‖₊ := by
    calc
      (⊤ : ℝ≥0∞) = volume (Set.Iic (0 : ℝ)) := Real.volume_Iic.symm
      _ = ∫⁻ _ in Set.Iic (0 : ℝ), (1 : ℝ≥0∞) := (setLIntegral_one (Set.Iic 0)).symm
      _ ≤ _ := setLIntegral_mono' measurableSet_Iic hge
  exact lt_irrefl ⊤ (htop.trans_lt hint.integrableOn.2)

private lemma pearceyComplex_crit_of_real_imag {a b : ℝ}
    (hre : 4 * a ^ 3 - 12 * a * b ^ 2 + 10 * a + 1 = 0)
    (him : 12 * a ^ 2 * b - 4 * b ^ 3 + 10 * b + 1 = 0) :
    IsHolomorphicCriticalPoint (pearceyCatastrophe 5 (1 + Complex.I))
      (toLp 2 fun _ ↦ (a : ℂ) + (b : ℂ) * Complex.I) := by
  rw [isHolomorphicCriticalPoint_pearceyComplex_iff]
  change 4 * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 +
      10 * ((a : ℂ) + (b : ℂ) * Complex.I) + (1 + Complex.I) = 0
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hpoly : 4 * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 +
      10 * ((a : ℂ) + (b : ℂ) * Complex.I) + (1 + Complex.I) =
      ((4 * a ^ 3 - 12 * a * b ^ 2 + 10 * a + 1 : ℝ) : ℂ) +
      ((12 * a ^ 2 * b - 4 * b ^ 3 + 10 * b + 1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; rw [hI2, hI3]; ring
  rw [hpoly, hre, him]; simp

private lemma pearceyComplex_borel_coord {a b : ℝ}
    (hcrit : IsHolomorphicCriticalPoint (pearceyCatastrophe 5 (1 + Complex.I))
      (toLp 2 fun _ ↦ (a : ℂ) + (b : ℂ) * Complex.I)) :
    let t := borelValue (pearceyCatastrophe 5 (1 + Complex.I))
      (toLp 2 fun _ ↦ (a : ℂ) + (b : ℂ) * Complex.I)
    t.re = 5 * a * b + (3 / 4 : ℝ) * (a + b) ∧
      t.im = (5 / 2 : ℝ) * (b ^ 2 - a ^ 2) + (3 / 4 : ℝ) * (b - a) := by
  have heq : 4 * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 +
      10 * ((a : ℂ) + (b : ℂ) * Complex.I) + (1 + Complex.I) = 0 :=
    (isHolomorphicCriticalPoint_pearceyComplex_iff _).mp hcrit
  set u : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hf : u ^ 4 + 5 * u ^ 2 + (1 + Complex.I) * u =
      (5 / 2 : ℂ) * u ^ 2 + (3 / 4 : ℂ) * (1 + Complex.I) * u := by
    linear_combination (u / 4) * heq
  have ht : borelValue (pearceyCatastrophe 5 (1 + Complex.I)) (toLp 2 fun _ ↦ u) =
      -Complex.I * ((5 / 2 : ℂ) * u ^ 2 + (3 / 4 : ℂ) * (1 + Complex.I) * u) := by
    rw [borelValue_def, pearceyCatastrophe_apply,
      show (toLp 2 fun _ ↦ u) 0 = u from rfl, hf]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have ht_eq : -Complex.I * ((5 / 2 : ℂ) * u ^ 2 + (3 / 4 : ℂ) * (1 + Complex.I) * u) =
      ((5 * a * b + (3 / 4 : ℝ) * (a + b) : ℝ) : ℂ) +
      (((5 / 2 : ℝ) * (b ^ 2 - a ^ 2) + (3 / 4 : ℝ) * (b - a) : ℝ) : ℂ) * Complex.I := by
    dsimp only [u]; push_cast; ring_nf; rw [hI2, hI3]; ring
  rw [ht, ht_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  exact ⟨by ring, by ring⟩

private lemma pearceyComplex_saddle0_exists :
    ∃ p₀ : EuclideanSpace ℂ (Fin 1),
      IsNondegenerateHolomorphicSaddle (pearceyCatastrophe 5 (1 + Complex.I)) p₀ ∧
      let t := borelValue (pearceyCatastrophe 5 (1 + Complex.I)) p₀;
      (-1 : ℝ) < t.re ∧ t.re < 0 ∧ |t.im| < 1 := by
  let v₁ : ℝ → ℝ := fun b ↦ (4 * b ^ 3 - 10 * b - 1) / (12 * b)
  have hv₁_bounds : ∀ b ∈ Set.Icc (-(1 / 10 : ℝ)) (-(99 / 1000 : ℝ)),
      (1 / 400 : ℝ) < v₁ b ∧ v₁ b ≤ (1 / 64 : ℝ) := fun b ⟨hb1, hb2⟩ ↦ by
    have hden_neg : 12 * b < 0 := by linarith
    have hnum_le : 4 * b ^ 3 - 10 * b - 1 ≤ -(1 / 250 : ℝ) := by
      have hid : 4 * b ^ 3 - 10 * b - 1 + (1 / 250 : ℝ) =
          (b + 1 / 10) * (4 * b ^ 2 - (2 / 5 : ℝ) * b - (249 / 25 : ℝ)) := by ring
      have hb_sq : b ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := sq_le_sq' hb1 (by linarith)
      have hmul := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b + 1 / 10)
        (by linarith : 4 * b ^ 2 - (2 / 5 : ℝ) * b - (249 / 25 : ℝ) ≤ 0)
      linarith
    have hnum_ge : -(15 / 1000 : ℝ) ≤ 4 * b ^ 3 - 10 * b - 1 := by
      have hb2_le : b ^ 2 ≤ (1 / 100 : ℝ) := (sq_le_sq' hb1 (by linarith)).trans (by norm_num)
      have h1 : -(1 / 10 : ℝ) * b ^ 2 ≤ b * b ^ 2 := mul_le_mul_of_nonneg_right hb1 (sq_nonneg b)
      rw [show b ^ 3 = b * b ^ 2 by ring]; linarith
    exact ⟨(lt_div_iff_of_neg hden_neg).mpr (by linarith),
      (div_le_iff_of_neg hden_neg).mpr (by linarith)⟩
  let F₁ : ℝ → ℝ := fun b ↦
    let a := -Real.sqrt (v₁ b); 4 * a ^ 3 - 12 * a * b ^ 2 + 10 * a + 1
  have hv₁_cont : ContinuousOn (fun b ↦ Real.sqrt (v₁ b))
      (Set.Icc (-(1 / 10 : ℝ)) (-(99 / 1000))) :=
    ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun b hb ↦ by linarith [hb.2])
  have hF₁_cont : ContinuousOn F₁ (Set.Icc (-(1 / 10 : ℝ)) (-(99 / 1000 : ℝ))) :=
    (((continuousOn_const.mul (hv₁_cont.neg.pow 3)).sub
      ((continuousOn_const.mul hv₁_cont.neg).mul (by fun_prop))).add
      (continuousOn_const.mul hv₁_cont.neg)).add continuousOn_const
  have hF₁_left : 0 ≤ F₁ (-(1 / 10 : ℝ)) := by
    dsimp [F₁, v₁]
    rw [show (4 * (-(1 / 10 : ℝ)) ^ 3 - 10 * (-(1 / 10 : ℝ)) - 1) / (12 * (-(1 / 10 : ℝ))) =
        (1 / 300 : ℝ) by norm_num]
    set s := Real.sqrt (1 / 300 : ℝ)
    have hs_sq : s ^ 2 = 1 / 300 := Real.sq_sqrt (by norm_num)
    have hs_lt : s ≤ 1 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [show (-s) ^ 3 = -(s ^ 2 * s) by ring, hs_sq]; linarith
  have hF₁_right : F₁ (-(99 / 1000 : ℝ)) ≤ 0 := by
    dsimp [F₁, v₁]
    rw [show (4 * (-(99 / 1000 : ℝ)) ^ 3 - 10 * (-(99 / 1000 : ℝ)) - 1) /
      (12 * (-(99 / 1000 : ℝ))) = 3470299 / 297000000 by norm_num]
    set s := Real.sqrt (3470299 / 297000000 : ℝ)
    have hs_sq : s ^ 2 = 3470299 / 297000000 := Real.sq_sqrt (by norm_num)
    have hs_ge : (107 / 1000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show (-s) ^ 3 = -(s ^ 2 * s) by ring, hs_sq]; linarith
  obtain ⟨b₁, hb₁_mem, hb₁_eq⟩ := intermediate_value_Icc'
    (by norm_num : -(1 / 10 : ℝ) ≤ -(99 / 1000)) hF₁_cont ⟨hF₁_right, hF₁_left⟩
  let a₁ : ℝ := -Real.sqrt (v₁ b₁)
  have hv₁ := hv₁_bounds b₁ hb₁_mem
  have ha₁_sq : a₁ ^ 2 = v₁ b₁ := by dsimp [a₁]; rw [neg_sq, Real.sq_sqrt (by linarith [hv₁.1])]
  have hp₁_crit : IsHolomorphicCriticalPoint (pearceyCatastrophe 5 (1 + Complex.I))
      (toLp 2 fun _ ↦ (a₁ : ℂ) + (b₁ : ℂ) * Complex.I) := by
    refine pearceyComplex_crit_of_real_imag hb₁_eq ?_
    have hdiv := (div_eq_iff (by linarith [hb₁_mem.2] : 12 * b₁ ≠ 0)).mp ha₁_sq.symm; linarith
  have ha₁_bounds : -(1 / 8 : ℝ) ≤ a₁ ∧ a₁ ≤ -(1 / 20 : ℝ) := by
    have hs_le : Real.sqrt (v₁ b₁) ≤ 1 / 8 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hv₁.2]⟩
    have hs_ge : 1 / 20 ≤ Real.sqrt (v₁ b₁) := Real.le_sqrt_of_sq_le (by linarith [hv₁.1])
    dsimp only [a₁]; constructor <;> linarith
  have ht₁ := pearceyComplex_borel_coord hp₁_crit
  refine ⟨_, (pearceyComplex_critical_props hp₁_crit).2.1, ?_, ?_, ?_⟩
  · rw [ht₁.1]
    have hmul : 0 ≤ 5 * a₁ * b₁ := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) (by linarith [ha₁_bounds.2])) (by linarith [hb₁_mem.2])
    linarith [ha₁_bounds.1, hb₁_mem.1]
  · rw [ht₁.1]
    have ha1b1 : (-a₁) * (-b₁) ≤ (1 / 8 : ℝ) * (1 / 10) := mul_le_mul
      (by linarith [ha₁_bounds.1]) (by linarith [hb₁_mem.1]) (by linarith [hb₁_mem.2]) (by norm_num)
    linarith [ha₁_bounds.2, hb₁_mem.2]
  · rw [ht₁.2, abs_lt]
    have hb1_sq : b₁ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := sq_le_sq' hb₁_mem.1 (by linarith [hb₁_mem.2])
    have ha1_sq_le : a₁ ^ 2 ≤ (1 / 64 : ℝ) := by linarith [ha₁_sq, hv₁.2]
    have hb0 : 0 ≤ b₁ ^ 2 := sq_nonneg b₁; have ha0 : 0 ≤ a₁ ^ 2 := sq_nonneg a₁
    constructor <;> linarith [ha₁_bounds.1, ha₁_bounds.2, hb₁_mem.1, hb₁_mem.2]

private lemma pearceyComplex_saddle1_exists :
    ∃ p₁ : EuclideanSpace ℂ (Fin 1),
      IsNondegenerateHolomorphicSaddle (pearceyCatastrophe 5 (1 + Complex.I)) p₁ ∧
      let t := borelValue (pearceyCatastrophe 5 (1 + Complex.I)) p₁; 1 < t.re ∧ 7 < t.im := by
  let v₂ : ℝ → ℝ := fun a ↦ (4 * a ^ 3 + 10 * a + 1) / (12 * a)
  have hv₂_pos : ∀ a ∈ Set.Icc (1 / 25 : ℝ) (1 / 20 : ℝ), (5 / 2 : ℝ) ≤ v₂ a := fun a ha ↦ by
    have : 0 ≤ a ^ 3 := pow_nonneg (by linarith [ha.1]) 3
    exact (le_div_iff₀ (by linarith [ha.1] : 0 < 12 * a)).mpr (by linarith [ha.1, ha.2])
  let F₂ : ℝ → ℝ := fun a ↦
    let b := Real.sqrt (v₂ a); 12 * a ^ 2 * b - 4 * b ^ 3 + 10 * b + 1
  have hv₂_cont : ContinuousOn (fun a ↦ Real.sqrt (v₂ a)) (Set.Icc (1 / 25 : ℝ) (1 / 20)) :=
    ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha ↦ by linarith [ha.1])
  have hF₂_cont : ContinuousOn F₂ (Set.Icc (1 / 25 : ℝ) (1 / 20 : ℝ)) :=
    ((((by fun_prop : ContinuousOn (fun a : ℝ ↦ 12 * a ^ 2) _).mul hv₂_cont).sub
      (continuousOn_const.mul (hv₂_cont.pow 3))).add
      (continuousOn_const.mul hv₂_cont)).add continuousOn_const
  have hF₂_left : F₂ (1 / 25 : ℝ) ≤ 0 := by
    dsimp [F₂, v₂]
    rw [show (4 * (1 / 25 : ℝ) ^ 3 + 10 * (1 / 25 : ℝ) + 1) / (12 * (1 / 25 : ℝ)) =
      7293 / 2500 by norm_num]
    set s := Real.sqrt (7293 / 2500 : ℝ)
    have hs_sq : s ^ 2 = 7293 / 2500 := Real.sq_sqrt (by norm_num)
    have hs_ge : (17 / 10 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show s ^ 3 = s ^ 2 * s by ring, hs_sq]; linarith
  have hF₂_right : 0 ≤ F₂ (1 / 20 : ℝ) := by
    dsimp [F₂, v₂]
    rw [show (4 * (1 / 20 : ℝ) ^ 3 + 10 * (1 / 20 : ℝ) + 1) / (12 * (1 / 20 : ℝ)) =
      3001 / 1200 by norm_num]
    set s := Real.sqrt (3001 / 1200 : ℝ)
    have hs_sq : s ^ 2 = 3001 / 1200 := Real.sq_sqrt (by norm_num)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    rw [show s ^ 3 = s ^ 2 * s by ring, hs_sq]; linarith
  obtain ⟨a₂, ha₂_mem, ha₂_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 25 : ℝ) ≤ 1 / 20)
    hF₂_cont ⟨hF₂_left, hF₂_right⟩
  let b₂ : ℝ := Real.sqrt (v₂ a₂)
  have hv₂ := hv₂_pos a₂ ha₂_mem
  have hb₂_sq : b₂ ^ 2 = v₂ a₂ := by dsimp [b₂]; rw [Real.sq_sqrt (by linarith)]
  have hp₂_crit : IsHolomorphicCriticalPoint (pearceyCatastrophe 5 (1 + Complex.I))
      (toLp 2 fun _ ↦ (a₂ : ℂ) + (b₂ : ℂ) * Complex.I) := by
    refine pearceyComplex_crit_of_real_imag ?_ ha₂_eq
    have hdiv := (div_eq_iff (by linarith [ha₂_mem.1] : 12 * a₂ ≠ 0)).mp hb₂_sq.symm; linarith
  have hb₂_ge : (3 / 2 : ℝ) ≤ b₂ := Real.le_sqrt_of_sq_le (by linarith)
  have ht₂ := pearceyComplex_borel_coord hp₂_crit
  refine ⟨_, (pearceyComplex_critical_props hp₂_crit).2.1, ?_, ?_⟩
  · rw [ht₂.1]
    have : (1 / 25 : ℝ) * (3 / 2) ≤ a₂ * b₂ :=
      mul_le_mul ha₂_mem.1 hb₂_ge (by norm_num) (by linarith [ha₂_mem.1])
    linarith [ha₂_mem.1, hb₂_ge]
  · rw [ht₂.2]
    have : a₂ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := sq_le_sq' (by linarith [ha₂_mem.1]) ha₂_mem.2
    linarith [ha₂_mem.2, hb₂_ge, hb₂_sq]

private lemma pearceyComplex_saddle2_exists :
    ∃ p₂ : EuclideanSpace ℂ (Fin 1),
      IsNondegenerateHolomorphicSaddle (pearceyCatastrophe 5 (1 + Complex.I)) p₂ ∧
      let t := borelValue (pearceyCatastrophe 5 (1 + Complex.I)) p₂
      t.re < -1 ∧ 4 < t.im ∧ t.im < 6 := by
  let v₂ : ℝ → ℝ := fun a ↦ (4 * a ^ 3 + 10 * a + 1) / (12 * a)
  have hv₂_bounds : ∀ a ∈ Set.Icc (1 / 20 : ℝ) (3 / 50 : ℝ),
      (20 / 9 : ℝ) ≤ v₂ a ∧ v₂ a ≤ (251 / 100 : ℝ) := fun a ha ↦ by
    have ha_pos : 0 < 12 * a := by linarith [ha.1]
    have ha3_nn : 0 ≤ a ^ 3 := pow_nonneg (by linarith [ha.1]) 3
    have ha3_le : a ^ 3 ≤ (3 / 50 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [ha.1]) ha.2 3
    exact ⟨(le_div_iff₀ ha_pos).mpr (by linarith [ha.1, ha.2]),
      (div_le_iff₀ ha_pos).mpr (by linarith [ha.1])⟩
  let F₃ : ℝ → ℝ := fun a ↦
    let b := -Real.sqrt (v₂ a); 12 * a ^ 2 * b - 4 * b ^ 3 + 10 * b + 1
  have hv₂_cont : ContinuousOn (fun a ↦ -Real.sqrt (v₂ a)) (Set.Icc (1 / 20 : ℝ) (3 / 50)) :=
    (ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun a ha ↦ by linarith [ha.1])).neg
  have hF₃_cont : ContinuousOn F₃ (Set.Icc (1 / 20 : ℝ) (3 / 50 : ℝ)) :=
    ((((by fun_prop : ContinuousOn (fun a : ℝ ↦ 12 * a ^ 2) _).mul hv₂_cont).sub
      (continuousOn_const.mul (hv₂_cont.pow 3))).add
      (continuousOn_const.mul hv₂_cont)).add continuousOn_const
  have hF₃_left : 0 ≤ F₃ (1 / 20 : ℝ) := by
    dsimp [F₃, v₂]
    rw [show (4 * (1 / 20 : ℝ) ^ 3 + 10 * (1 / 20 : ℝ) + 1) / (12 * (1 / 20 : ℝ)) =
      3001 / 1200 by norm_num]
    set s := Real.sqrt (3001 / 1200 : ℝ)
    have hs_sq : s ^ 2 = 3001 / 1200 := Real.sq_sqrt (by norm_num)
    have hs_le : s ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [show (-s) ^ 3 = -(s ^ 2 * s) by ring, hs_sq]; linarith
  have hF₃_right : F₃ (3 / 50 : ℝ) ≤ 0 := by
    dsimp [F₃, v₂]
    rw [show (4 * (3 / 50 : ℝ) ^ 3 + 10 * (3 / 50 : ℝ) + 1) / (12 * (3 / 50 : ℝ)) =
      50027 / 22500 by norm_num]
    set s := Real.sqrt (50027 / 22500 : ℝ)
    have hs_sq : s ^ 2 = 50027 / 22500 := Real.sq_sqrt (by norm_num)
    have hs_ge : (7 / 5 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    rw [show (-s) ^ 3 = -(s ^ 2 * s) by ring, hs_sq]; linarith
  obtain ⟨a₃, ha₃_mem, ha₃_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 20 : ℝ) ≤ 3 / 50)
    hF₃_cont ⟨hF₃_right, hF₃_left⟩
  let b₃ : ℝ := -Real.sqrt (v₂ a₃); have hv₃ := hv₂_bounds a₃ ha₃_mem
  have hb₃_sq : b₃ ^ 2 = v₂ a₃ := by dsimp [b₃]; rw [neg_sq, Real.sq_sqrt (by linarith [hv₃.1])]
  have hp₃_crit : IsHolomorphicCriticalPoint (pearceyCatastrophe 5 (1 + Complex.I))
      (toLp 2 fun _ ↦ (a₃ : ℂ) + (b₃ : ℂ) * Complex.I) := by
    refine pearceyComplex_crit_of_real_imag ?_ ha₃_eq
    have hdiv := (div_eq_iff (by linarith [ha₃_mem.1] : 12 * a₃ ≠ 0)).mp hb₃_sq.symm; linarith
  have hb₃_bounds : -(8 / 5 : ℝ) ≤ b₃ ∧ b₃ ≤ -(7 / 5 : ℝ) := by
    have hs_le : Real.sqrt (v₂ a₃) ≤ 8 / 5 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hv₃.2]⟩
    have hs_ge : 7 / 5 ≤ Real.sqrt (v₂ a₃) := Real.le_sqrt_of_sq_le (by linarith [hv₃.1])
    dsimp only [b₃]; constructor <;> linarith
  have ht₃ := pearceyComplex_borel_coord hp₃_crit
  refine ⟨_, (pearceyComplex_critical_props hp₃_crit).2.1, ?_, ?_, ?_⟩
  · rw [ht₃.1]; have := mul_le_mul ha₃_mem.1 (by linarith [hb₃_bounds.2] : 7 / 5 ≤ -b₃)
      (by norm_num) (by linarith [ha₃_mem.1]); linarith [ha₃_mem.2, hb₃_bounds.2]
  · rw [ht₃.2]; have := sq_le_sq' (by linarith [ha₃_mem.1]) ha₃_mem.2
    linarith [ha₃_mem.2, hb₃_bounds.1, hb₃_sq, hv₃.1]
  · rw [ht₃.2]; have := sq_nonneg a₃; linarith [ha₃_mem.1, hb₃_bounds.2, hb₃_sq, hv₃.2]

/-- Constructive existence and exact Borel-plane localization of the three complex-exponent
Pearcey critical points at $(y = 5, z = 1 + i)$ (`fig:Pearcey-pade` right panel,
`cusp-adjacency-complex-pade.pdf`):
- Saddle `0` ($t_1 \approx -0.1000 + 0.0004 i$) lies just left of the imaginary axis near the
  origin ($\mathrm{Re}(t_0) < 0$, $| \mathrm{Im}(t_0) | < 1$).
- Saddle `1` ($t_2 \approx 1.630 + 7.833 i$) lies strictly in the North-East quadrant
  ($1 < \mathrm{Re}(t_1)$, $7 < \mathrm{Im}(t_1)$).
- Saddle `2` ($t_3 \approx -1.530 + 4.667 i$) lies strictly in the North-West quadrant
  ($\mathrm{Re}(t_2) < -1$, $4 < \mathrm{Im}(t_2) < 6$).
Consequently `t 0` is South-East of `t 2` (`IsStrictSouthEast (t 2) (t 0)`), while no other pair
has a South-East orientation. -/
theorem exists_pearceyComplex_critical_points_and_borel_geometry :
    ∃ p : Fin 3 → EuclideanSpace ℂ (Fin 1),
      (∀ i : Fin 3, IsNondegenerateHolomorphicSaddle (pearceyCatastrophe 5 (1 + Complex.I)) (p i)) ∧
      (p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2) ∧
      let t : Fin 3 → ℂ := fun i ↦ borelValue (pearceyCatastrophe 5 (1 + Complex.I)) (p i)
      (t 0).re < 0 ∧ |(t 0).im| < 1 ∧
      1 < (t 1).re ∧ 7 < (t 1).im ∧
      (t 2).re < -1 ∧ 4 < (t 2).im ∧ (t 2).im < 6 ∧
      IsStrictSouthEast (t 2) (t 0) ∧
      ¬ IsStrictSouthEast (t 0) (t 1) ∧ ¬ IsStrictSouthEast (t 1) (t 0) ∧
      ¬ IsStrictSouthEast (t 0) (t 2) ∧ ¬ IsStrictSouthEast (t 1) (t 2) ∧
      ¬ IsStrictSouthEast (t 2) (t 1) := by
  obtain ⟨p₀, hs₀, hre₀_lb, hre₀, him₀⟩ := pearceyComplex_saddle0_exists
  obtain ⟨p₁, hs₁, hre₁, him₁⟩ := pearceyComplex_saddle1_exists
  obtain ⟨p₂, hs₂, hre₂, him₂_lb, him₂_ub⟩ := pearceyComplex_saddle2_exists
  let p : Fin 3 → EuclideanSpace ℂ (Fin 1) := ![p₀, p₁, p₂]
  have h0im := abs_lt.mp him₀
  let bv := borelValue (pearceyCatastrophe 5 (1 + Complex.I))
  have hne : p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 :=
    ⟨fun h ↦ by have hc := congrArg (fun q ↦ (bv q).re) h; dsimp [p, bv] at hc; linarith,
     fun h ↦ by have hc := congrArg (fun q ↦ (bv q).im) h; dsimp [p, bv] at hc; linarith,
     fun h ↦ by have hc := congrArg (fun q ↦ (bv q).re) h; dsimp [p, bv] at hc; linarith⟩
  refine ⟨p, fin3_forall hs₀ hs₁ hs₂, hne, hre₀, him₀, hre₁, him₁, hre₂, him₂_lb, him₂_ub,
    isStrictSouthEast_of_lt (by dsimp [p]; linarith) (by dsimp [p]; linarith),
    not_isStrictSouthEast_of_im_le (by dsimp [p]; linarith),
    not_isStrictSouthEast_of_re_ge (by dsimp [p]; linarith),
    not_isStrictSouthEast_of_im_le (by dsimp [p]; linarith),
    not_isStrictSouthEast_of_re_ge (by dsimp [p]; linarith),
    not_isStrictSouthEast_of_im_le (by dsimp [p]; linarith)⟩

/-- On the actual `fig:Pearcey-pade` right-panel configuration ($y = 5, z = 1 + i$), the only
South-East ordered pair is `(2, 0)` (saddle `3` $\to$ saddle `1`), while saddle `2` lies in
the North-East and `3` lies in the North-West (`(t 2).re < -1 < 0`). Whenever `n₀ 2 = 0`
(including `n₀ = ![0, 0, 0]`), `southEastRule` is stationary (`southEastRule t K n₀ = n₀`),
reflecting `main.tex:879`: complex exponents require separate $\theta = \pi / 2$ contour
tracking rather than standard real-exponent initialization. -/
theorem southEastRule_pearceyComplex_of_left_zero {t : Fin 3 → ℂ} {K : Fin 3 → Fin 3 → ℤ}
    {n₀ : Fin 3 → ℤ} (ht0_im : |(t 0).im| < 1) (ht1_re : 1 < (t 1).re) (ht1_im : 7 < (t 1).im)
    (ht2_re : (t 2).re < -1) (ht2_im : 4 < (t 2).im) (ht2_im_ub : (t 2).im < 6)
    (ht0_re : (t 0).re < 0) (hn2 : n₀ 2 = 0) :
    southEastRule t K n₀ = n₀ := by
  classical
  have h0im := abs_lt.mp ht0_im
  have honly : ∀ j k : Fin 3, IsStrictSouthEast (t j) (t k) → j = 2 ∧ k = 0 := by
    intro j k hse; revert j k hse
    refine fin3_forall
      (fin3_forall (fun h ↦ absurd h (not_isStrictSouthEast_self _))
        (fun h ↦ absurd h (not_isStrictSouthEast_of_im_le (by linarith)))
        (fun h ↦ absurd h (not_isStrictSouthEast_of_im_le (by linarith))))
      (fin3_forall (fun h ↦ absurd h (not_isStrictSouthEast_of_re_ge (by linarith)))
        (fun h ↦ absurd h (not_isStrictSouthEast_self _))
        (fun h ↦ absurd h (not_isStrictSouthEast_of_re_ge (by linarith))))
      (fin3_forall (fun _ ↦ ⟨rfl, rfl⟩)
        (fun h ↦ absurd h (not_isStrictSouthEast_of_im_le (by linarith)))
        (fun h ↦ absurd h (not_isStrictSouthEast_self _)))
  have hstep : ∀ (θ : ℝ) (n : Fin 3 → ℤ), n 2 = 0 →
      stokesAngleJump t K θ n = n := fun θ n hn ↦ by
    ext k
    rw [stokesAngleJump_apply, Finset.sum_filter, Finset.sum_eq_zero fun j _ ↦ ?_, add_zero]
    split_ifs with h
    · rcases honly j k h.2.1 with ⟨rfl, _⟩; rw [hn, zero_mul]
    · rfl
  rw [southEastRule_def]
  have hfold : ∀ L : List ℝ,
      L.foldl (fun n θ ↦ stokesAngleJump t K θ n) n₀ = n₀ := fun L ↦ by
    induction L using List.reverseRecOn with
    | nil => rfl
    | append_singleton L' θ ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hstep θ n₀ hn2]
  exact hfold _

/-! ### 2. Regulated Airy ($A_2$) Integral and Auxiliary Saddle Asymptotics -/

/-- Canonical Airy ($A_2$) phase function $f(u) = u^3 / 3 + y u$. -/
def airyPhase (y u : ℂ) : ℂ := u ^ 3 / 3 + y * u

/-- Unapplied definitional form of `airyPhase`. -/
theorem airyPhase_def (y : ℂ) : airyPhase y = fun u ↦ u ^ 3 / 3 + y * u := by rfl

/-- Pointwise evaluation of `airyPhase`. -/
@[simp, grind =]
theorem airyPhase_apply (y u : ℂ) : airyPhase y u = u ^ 3 / 3 + y * u := by rfl

/-- Airy phase on `EuclideanSpace ℂ (Fin 1)`. -/
def airyCatastrophe (y : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ := airyPhase y (p 0)

/-- Unapplied definitional form of `airyCatastrophe`. -/
theorem airyCatastrophe_def (y : ℂ) : airyCatastrophe y = fun p ↦ airyPhase y (p 0) := by rfl

/-- Pointwise evaluation of `airyCatastrophe`. -/
@[simp, grind =]
theorem airyCatastrophe_apply (y : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    airyCatastrophe y p = (p 0) ^ 3 / 3 + y * p 0 := by rfl

/-- Quartic-regulated Airy phase $f_L(u) = u^3 / 3 + y u + u^4 / L$ over $\mathbb{C}$. -/
def regulatedAiryPhase (y L u : ℂ) : ℂ := u ^ 3 / 3 + y * u + u ^ 4 / L

/-- Unapplied definitional form of `regulatedAiryPhase`. -/
theorem regulatedAiryPhase_def (y L : ℂ) :
    regulatedAiryPhase y L = fun u ↦ u ^ 3 / 3 + y * u + u ^ 4 / L := by rfl

/-- Pointwise evaluation of `regulatedAiryPhase`. -/
@[simp, grind =]
theorem regulatedAiryPhase_apply (y L u : ℂ) :
    regulatedAiryPhase y L u = u ^ 3 / 3 + y * u + u ^ 4 / L := by rfl

/-- Real-valued quartic-regulated Airy phase $u^3 / 3 + y u + u^4 / L$ on $\mathbb{R}$. -/
def regulatedAiryPhaseReal (y L u : ℝ) : ℝ := u ^ 3 / 3 + y * u + u ^ 4 / L

/-- Unapplied definitional form of `regulatedAiryPhaseReal`. -/
theorem regulatedAiryPhaseReal_def (y L : ℝ) :
    regulatedAiryPhaseReal y L = fun u ↦ u ^ 3 / 3 + y * u + u ^ 4 / L := by rfl

/-- Pointwise evaluation of `regulatedAiryPhaseReal`. -/
@[simp, grind =]
theorem regulatedAiryPhaseReal_apply (y L u : ℝ) :
    regulatedAiryPhaseReal y L u = u ^ 3 / 3 + y * u + u ^ 4 / L := by rfl

/-- Quartic-regulated Airy catastrophe phase on `EuclideanSpace ℂ (Fin 1)`. -/
def regulatedAiryCatastrophe (y L : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ :=
  regulatedAiryPhase y L (p 0)

/-- Unapplied definitional form of `regulatedAiryCatastrophe`. -/
theorem regulatedAiryCatastrophe_def (y L : ℂ) :
    regulatedAiryCatastrophe y L = fun p ↦ regulatedAiryPhase y L (p 0) := by rfl

/-- Pointwise evaluation of `regulatedAiryCatastrophe`. -/
@[simp, grind =]
theorem regulatedAiryCatastrophe_apply (y L : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    regulatedAiryCatastrophe y L p = (p 0) ^ 3 / 3 + y * p 0 + (p 0) ^ 4 / L := by rfl

/-- Rescaling connection between `airyPhase y` and `catastropheA2Phase (3 * y)`. -/
theorem airyPhase_eq_third_catastropheA2Phase (y u : ℂ) :
    airyPhase y u = (1 / 3 : ℂ) * catastropheA2Phase (3 * y) u := by
  simp only [airyPhase_apply, catastropheA2Phase_apply]; ring

/-- Critical-point characterization for `airyCatastrophe y`: $p_0^2 + y = 0$. -/
theorem isHolomorphicCriticalPoint_airyCatastrophe_iff (y : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (airyCatastrophe y) p ↔ (p 0) ^ 2 + y = 0 := by
  have hg : ∀ u : ℂ, HasDerivAt (airyPhase y) (u ^ 2 + y) u := fun u ↦
    ((hasDerivAt_poly4 0 (1 / 3) 0 y 0 u).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by simp only [airyPhase_apply]; ring)).congr_deriv
      (by ring)
  exact isHolomorphicCriticalPoint_fin_one_iff hg p

/-- Upper critical saddle $p_+ = (+i\sqrt{y})$ of `airyCatastrophe y` for $y > 0$. -/
def airyPosSaddlePlus (y : ℝ) : EuclideanSpace ℂ (Fin 1) :=
  toLp 2 fun _ ↦ Complex.I * (Real.sqrt y : ℂ)

/-- Lower critical saddle $p_- = (-i\sqrt{y})$ of `airyCatastrophe y` for $y > 0$. -/
def airyPosSaddleMinus (y : ℝ) : EuclideanSpace ℂ (Fin 1) :=
  toLp 2 fun _ ↦ -Complex.I * (Real.sqrt y : ℂ)

/-- Pointwise evaluation of `airyPosSaddlePlus`. -/
@[simp, grind =] theorem airyPosSaddlePlus_apply (y : ℝ) (i : Fin 1) :
    airyPosSaddlePlus y i = Complex.I * (Real.sqrt y : ℂ) := by rfl

/-- Pointwise evaluation of `airyPosSaddleMinus`. -/
@[simp, grind =] theorem airyPosSaddleMinus_apply (y : ℝ) (i : Fin 1) :
    airyPosSaddleMinus y i = -Complex.I * (Real.sqrt y : ℂ) := by rfl

/-- For $y > 0$, `airyCatastrophe (y : ℂ)` has exactly the two critical points
$p_\pm = \pm i\sqrt{y}$ with real Borel values $t_\pm = \pm \frac{2}{3} y^{3/2}$. -/
theorem airyCatastrophe_pos_saddles_and_borel {y : ℝ} (hy : 0 < y) :
    (∀ p : EuclideanSpace ℂ (Fin 1),
        IsHolomorphicCriticalPoint (airyCatastrophe (y : ℂ)) p ↔
          p = airyPosSaddlePlus y ∨ p = airyPosSaddleMinus y) ∧
      borelValue (airyCatastrophe (y : ℂ)) (airyPosSaddlePlus y) =
        (((2 / 3 : ℝ) * y ^ (3 / 2 : ℝ) : ℝ) : ℂ) ∧
      borelValue (airyCatastrophe (y : ℂ)) (airyPosSaddleMinus y) =
        -(((2 / 3 : ℝ) * y ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt y : ℝ) : ℂ) ^ 2 = (y : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hy.le]
  have hpow3 : ((Real.sqrt y : ℝ) : ℂ) ^ 3 = (y : ℂ) * (Real.sqrt y : ℂ) := by
    rw [pow_succ', hsq, mul_comm]
  have hrpow : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hy.le (by norm_num)]; norm_num
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · rw [isHolomorphicCriticalPoint_airyCatastrophe_iff,
      show (p 0) ^ 2 + (y : ℂ) = (p 0 - Complex.I * (Real.sqrt y : ℂ)) *
        (p 0 - (-Complex.I * (Real.sqrt y : ℂ))) by ring_nf; simp only [hsq, Complex.I_sq]; ring,
      mul_eq_zero]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by ext i; fin_cases i; exact sub_eq_zero.mp h1))
        (fun h2 ↦ Or.inr (by ext i; fin_cases i; exact sub_eq_zero.mp h2)),
      by rintro (rfl | rfl); exacts [Or.inl (sub_self _), Or.inr (sub_self _)]⟩
  · rw [borelValue_def, airyCatastrophe_apply, airyPosSaddlePlus_apply, hrpow,
      mul_pow, Complex.I_pow_three, hpow3]
    push_cast; linear_combination -(2 / 3 : ℂ) * ((y : ℂ) * (Real.sqrt y : ℂ)) * Complex.I_sq
  · rw [borelValue_def, airyCatastrophe_apply, airyPosSaddleMinus_apply, hrpow, mul_pow,
      show (-Complex.I) ^ 3 = Complex.I by ring_nf; simp [Complex.I_pow_three], hpow3]
    push_cast; linear_combination (2 / 3 : ℂ) * ((y : ℂ) * (Real.sqrt y : ℂ)) * Complex.I_sq

/-- Unregulated Airy integral diverges for all $\theta \in (0, \pi / 2]$ when $k > 0$. -/
theorem not_integrable_rotated_airyPhase {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2)) (y : ℝ) :
    ¬ Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        airyPhase (y : ℂ) (u : ℂ))) := by
  convert not_integrable_rotated_cubic_phase hk hθ y using 2; ext u; simp [airyPhase_apply]

/-- At $\theta = 0$, the unregulated Airy integrand is not Lebesgue integrable on $\mathbb{R}$,
while its improper interval integral converges to $2 \pi \mathrm{Ai}(y)$. -/
theorem airyPhase_zero_not_integrable_and_tendsto_airyAi (y : ℝ) :
    ¬ Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * airyPhase (y : ℂ) (u : ℂ))) ∧
      Tendsto (fun R : ℝ × ℝ ↦
          ∫ u in (-R.1)..R.2, Complex.exp (Complex.I * airyPhase (y : ℂ) (u : ℂ)))
        (atTop ×ˢ atTop) (𝓝 ((2 * Real.pi * Real.airyAi y : ℝ) : ℂ)) := by
  simp_rw [airyPhase_apply]
  exact ⟨Real.not_integrable_exp_I_airyPhase y, Real.tendsto_intervalIntegral_exp_I_airyPhase y⟩

/-- Explicit global lower bound on `regulatedAiryPhaseReal y L u` for $L > 0$. -/
theorem regulatedAiryPhaseReal_ge {L : ℝ} (hL : 0 < L) (y u : ℝ) :
    -(L ^ 3 / 324 + L / 4 + y ^ 2 / 2) ≤ regulatedAiryPhaseReal y L u := by
  have hid : regulatedAiryPhaseReal y L u + (L ^ 3 / 324 + L / 4 + y ^ 2 / 2) =
      (1 / (2 * L)) * u ^ 2 * (u + L / 3) ^ 2 + (1 / (4 * L)) * (u ^ 2 - L ^ 2 / 9) ^ 2 +
        (1 / (4 * L)) * (u ^ 2 - L) ^ 2 + (1 / 2) * (u + y) ^ 2 := by
    rw [regulatedAiryPhaseReal_apply]; field_simp [hL.ne']; ring
  linarith [show 0 ≤ (1 / (2 * L)) * u ^ 2 * (u + L / 3) ^ 2 +
    (1 / (4 * L)) * (u ^ 2 - L ^ 2 / 9) ^ 2 +
    (1 / (4 * L)) * (u ^ 2 - L) ^ 2 + (1 / 2) * (u + y) ^ 2 by positivity]

/-- For every $L > 0$ and $y \in \mathbb{R}$, the regulated Airy phase is bounded below on
$\mathbb{R}$. -/
theorem bddBelow_range_regulatedAiryPhaseReal {L : ℝ} (hL : 0 < L) (y : ℝ) :
    BddBelow (Set.range (regulatedAiryPhaseReal y L)) :=
  ⟨-(L ^ 3 / 324 + L / 4 + y ^ 2 / 2), by rintro _ ⟨u, rfl⟩; exact regulatedAiryPhaseReal_ge hL y u⟩

/-- For $L > 0$, $k > 0$, and $\theta \in (0, \pi)$, the rotated regulated Airy integrand is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_rotated_regulatedAiryPhase {L k θ : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (y : ℝ) :
    Integrable fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        (regulatedAiryPhaseReal y L u : ℂ)) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ha : -(k * Real.sin θ / L) < 0 := neg_lt_zero.mpr (by positivity)
  have hcont : Continuous fun u : ℝ ↦ regulatedAiryPhaseReal y L u := by
    change Continuous fun u : ℝ ↦ u ^ 3 / 3 + y * u + u ^ 4 / L; fun_prop
  refine (integrable_exp_quartic (a := -(k * Real.sin θ / L)) (b := -(k * Real.sin θ / 3))
    (c := 0) (d := -(k * Real.sin θ * y)) ha).mono'
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hcont))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr (le_of_eq ?_)
  rw [mul_ofReal_re, I_mul_ofReal_mul_exp_I_re, regulatedAiryPhaseReal_apply]; ring

/-- Critical-point characterization for `regulatedAiryCatastrophe y L`:
$4 p_0^3 / L + p_0^2 + y = 0$. -/
theorem isHolomorphicCriticalPoint_regulatedAiryCatastrophe_iff (y L : ℂ)
    (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (regulatedAiryCatastrophe y L) p ↔
      4 * (p 0) ^ 3 / L + (p 0) ^ 2 + y = 0 := by
  have hg : ∀ u : ℂ, HasDerivAt (regulatedAiryPhase y L) (4 * u ^ 3 / L + u ^ 2 + y) u := fun u ↦
    ((hasDerivAt_poly4 (1 / L) (1 / 3) 0 y 0 u).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun v ↦ by simp only [regulatedAiryPhase_apply]; ring)).congr_deriv (by ring)
  exact isHolomorphicCriticalPoint_fin_one_iff hg p

private lemma regulatedAiry_shift_identity {y L s : ℝ} (hL : 0 < L) :
    4 * (-L / 4 - s) ^ 3 / L + (-L / 4 - s) ^ 2 + y =
      y - (L / 4 * s + 2 * s ^ 2 + 4 / L * s ^ 3) := by field_simp [hL.ne']; ring

private lemma regulatedAiry_pos_of_ge {y L u : ℝ} (hy : 0 < y) (hL : 0 < L) (hu : -L / 4 ≤ u) :
    0 < 4 * u ^ 3 / L + u ^ 2 + y := by
  have h1 : 0 ≤ 1 + 4 * u / L := by
    have := (le_div_iff₀ hL).mpr (by linarith : -1 * L ≤ 4 * u); linarith
  rw [show 4 * u ^ 3 / L + u ^ 2 + y = u ^ 2 * (1 + 4 * u / L) + y by field_simp [hL.ne']; ring]
  positivity

/-- For every $y > 0$ and $L > 0$, the regulated Airy critical cubic $4 u^3 / L + u^2 + y = 0$
admits a unique real root $u_{\mathrm{aux}}(L)$, and it satisfies $u_{\mathrm{aux}}(L) < -L / 4$. -/
theorem existsUnique_regulatedAiry_aux_real_root {y L : ℝ} (hy : 0 < y) (hL : 0 < L) :
    ∃! u : ℝ, 4 * u ^ 3 / L + u ^ 2 + y = 0 := by
  let P : ℝ → ℝ := fun u ↦ 4 * u ^ 3 / L + u ^ 2 + y
  have hmono : StrictMonoOn P (Set.Iic (-L / 4)) := fun u₁ hu₁ u₂ hu₂ hlt ↦ by
    rw [Set.mem_Iic] at hu₁ hu₂
    let s₁ : ℝ := -L / 4 - u₁; let s₂ : ℝ := -L / 4 - u₂
    have hs₂ : 0 ≤ s₂ := by dsimp [s₂]; linarith
    have hs_lt : s₂ < s₁ := by dsimp [s₁, s₂]; linarith
    dsimp [P]
    rw [show u₁ = -L / 4 - s₁ by dsimp [s₁]; ring, show u₂ = -L / 4 - s₂ by dsimp [s₂]; ring,
      regulatedAiry_shift_identity hL, regulatedAiry_shift_identity hL]
    have h3 : 4 / L * s₂ ^ 3 < 4 / L * s₁ ^ 3 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt hs₂ (by norm_num)) (by positivity)
    linarith [mul_lt_mul_of_pos_left hs_lt (by positivity : 0 < L / 4),
      show 2 * s₂ ^ 2 < 2 * s₁ ^ 2 by nlinarith]
  let a : ℝ := -L / 4 - 4 * y / L
  have ha_lt : a < -L / 4 := by dsimp [a]; linarith [show 0 < 4 * y / L by positivity]
  have hPa : P a < 0 := by
    dsimp [P, a]
    rw [show -L / 4 - 4 * y / L = -L / 4 - (4 * y / L) by ring, regulatedAiry_shift_identity hL,
      show L / 4 * (4 * y / L) = y by field_simp [hL.ne']]
    linarith [show 0 < 2 * (4 * y / L) ^ 2 + 4 / L * (4 * y / L) ^ 3 by positivity]
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc ha_lt.le
    (by dsimp [P]; fun_prop : Continuous P).continuousOn
    ⟨hPa.le, (regulatedAiry_pos_of_ge hy hL le_rfl).le⟩
  exact ⟨u₀, hu₀_eq, fun u hu ↦ hmono.injOn
    (by by_contra hgt; exact (regulatedAiry_pos_of_ge hy hL (Set.notMem_Iic.mp hgt).le).ne' hu)
    hu₀_mem.2 (hu.trans hu₀_eq.symm)⟩

/-- Auxiliary real saddle $u_{\mathrm{aux}}(L)$ of the regulated Airy phase for $y > 0, L > 0$. -/
def regulatedAiryAuxRoot {y L : ℝ} (hy : 0 < y) (hL : 0 < L) : ℝ :=
  Classical.choose (existsUnique_regulatedAiry_aux_real_root hy hL).exists

private lemma regulatedAiryAuxRoot_spec {y L : ℝ} (hy : 0 < y) (hL : 0 < L) :
    4 * (regulatedAiryAuxRoot hy hL) ^ 3 / L + (regulatedAiryAuxRoot hy hL) ^ 2 + y = 0 :=
  Classical.choose_spec (existsUnique_regulatedAiry_aux_real_root hy hL).exists

private lemma regulatedAiryAuxRoot_lt {y L : ℝ} (hy : 0 < y) (hL : 0 < L) :
    regulatedAiryAuxRoot hy hL < -L / 4 :=
  not_le.mp fun hge ↦ (regulatedAiry_pos_of_ge hy hL hge).ne' (regulatedAiryAuxRoot_spec hy hL)

/-- Exact complex factorization of $4 u^3 / L + u^2 + y$ into the real auxiliary root
$u_{\mathrm{aux}}(L)$ and its complex conjugate pair $u_\pm(L)$. -/
theorem regulatedAiry_complex_roots_factorization {y L : ℝ} (hy : 0 < y) (hL : 0 < L) (u : ℂ) :
    let u₀ : ℝ := regulatedAiryAuxRoot hy hL
    let b : ℝ := u₀ + L / 4
    let disc : ℝ := -(u₀ + L / 4) * (L / 4 - 3 * u₀)
    let uPlus : ℂ := -((b : ℂ) / 2) + Complex.I * ((Real.sqrt disc : ℝ) : ℂ) / 2
    let uMinus : ℂ := -((b : ℂ) / 2) - Complex.I * ((Real.sqrt disc : ℝ) : ℂ) / 2
    4 * u ^ 3 / (L : ℂ) + u ^ 2 + (y : ℂ) =
      (4 / (L : ℂ)) * (u - (u₀ : ℂ)) * (u - uPlus) * (u - uMinus) := by
  intro u₀ b disc uPlus uMinus
  have hu₀_lt : u₀ < -L / 4 := regulatedAiryAuxRoot_lt hy hL
  have hdisc_pos : 0 < disc := mul_pos (by linarith) (by linarith)
  have hsq : ((Real.sqrt disc : ℝ) : ℂ) ^ 2 = -((u₀ : ℂ) + (L : ℂ) / 4) *
      ((L : ℂ) / 4 - 3 * (u₀ : ℂ)) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hdisc_pos.le]; dsimp [disc]; push_cast; rfl
  have hy_eq : (y : ℂ) = -4 * (u₀ : ℂ) ^ 3 / (L : ℂ) - (u₀ : ℂ) ^ 2 := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (regulatedAiryAuxRoot_spec hy hL)
    push_cast at h; linear_combination h
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  apply mul_left_cancel₀ hLc
  rw [hy_eq]; dsimp [uPlus, uMinus, b]; push_cast
  field_simp [hLc]; ring_nf; simp only [hsq, Complex.I_sq]; ring

/-- **Asymptotic Auxiliary Branch Point Theorem for Regulated Airy**: for $y > 0$, the auxiliary
real saddle $u_{\mathrm{aux}}(L)$ maps to $t_{\mathrm{aux}}(L)$ on the positive imaginary axis
with $\mathrm{Im}(t_{\mathrm{aux}}(L)) > L^3 / 768 \to +\infty$, becoming strictly North-West of
the Airy saddle $t_+ = \frac{2}{3} y^{3/2}$ with edge slope tending to $-\pi / 2$. -/
theorem regulatedAiryAux_borelValue_asymptotics {y : ℝ} (hy : 0 < y) :
    let t_aux : ℝ → ℂ := fun L ↦ if hL : 0 < L then
      borelValue (regulatedAiryCatastrophe (y : ℂ) (L : ℂ))
        (realToComplex 1 (toLp 2 fun _ ↦ regulatedAiryAuxRoot hy hL)) else 0
    (∀ L : ℝ, (t_aux L).re = 0) ∧
      (∀ {L : ℝ}, 0 < L → L ^ 3 / 768 < (t_aux L).im) ∧
      Tendsto (fun L : ℝ ↦ (t_aux L).im) atTop atTop ∧
      ((∀ᶠ L in atTop,
          IsStrictSouthEast (t_aux L)
            (borelValue (airyCatastrophe (y : ℂ)) (airyPosSaddlePlus y))) ∧
        Tendsto (fun L : ℝ ↦
            borelEdgeSlope (t_aux L) (borelValue (airyCatastrophe (y : ℂ)) (airyPosSaddlePlus y)))
          atTop (nhds (-(Real.pi / 2)))) := by
  intro t_aux
  have hval : ∀ {L : ℝ} (hL : 0 < L), regulatedAiryCatastrophe (y : ℂ) (L : ℂ)
      (realToComplex 1 (toLp 2 fun _ ↦ regulatedAiryAuxRoot hy hL)) =
      ((regulatedAiryPhaseReal y L (regulatedAiryAuxRoot hy hL) : ℝ) : ℂ) := fun {L} _ ↦ by
    simp only [regulatedAiryCatastrophe_apply, realToComplex_apply, regulatedAiryPhaseReal_apply]
    push_cast; rfl
  have hre : ∀ L : ℝ, (t_aux L).re = 0 := fun L ↦ by
    dsimp [t_aux]; split_ifs with hL; · rw [borelValue_re, hval hL, Complex.ofReal_im]
    · simp
  have him_gt : ∀ {L : ℝ}, 0 < L → L ^ 3 / 768 < (t_aux L).im := fun {L} hL ↦ by
    dsimp [t_aux]; split_ifs
    rw [borelValue_im, hval hL, Complex.ofReal_re]
    set u₀ : ℝ := regulatedAiryAuxRoot hy hL
    have hid : regulatedAiryPhaseReal y L u₀ =
        u₀ ^ 3 / 12 + 3 * y * u₀ / 4 + (u₀ / 4) * (4 * u₀ ^ 3 / L + u₀ ^ 2 + y) := by
      rw [regulatedAiryPhaseReal_apply]; field_simp [hL.ne']; ring
    rw [hid, regulatedAiryAuxRoot_spec hy hL, mul_zero, add_zero]
    have hcub : u₀ ^ 3 < (-L / 4) ^ 3 :=
      (by decide : Odd 3).pow_lt_pow.mpr (regulatedAiryAuxRoot_lt hy hL)
    have hlin : 3 * y * u₀ / 4 < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (by linarith [regulatedAiryAuxRoot_lt hy hL]))
      (by norm_num)
    linarith
  have him_top : Tendsto (fun L : ℝ ↦ (t_aux L).im) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ (him_gt hL).le)
      ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num))
  have htplus_re : 0 < (borelValue (airyCatastrophe (y : ℂ)) (airyPosSaddlePlus y)).re := by
    rw [(airyCatastrophe_pos_saddles_and_borel hy).2.1]; simp only [Complex.ofReal_re]; positivity
  exact ⟨hre, him_gt, him_top,
    eventually_isStrictSouthEast_and_tendsto_slope_of_im_atTop hre him_top htplus_re⟩

private lemma regulatedAiry_phase_at_roots {L s d : ℂ} (hL : L ≠ 0)
    (hd : d ^ 2 = s * (L + 3 * s)) :
    let y : ℂ := L / 4 * s + 2 * s ^ 2 + 4 / L * s ^ 3
    let uP : ℂ := s / 2 + Complex.I * d / 2; let uM : ℂ := s / 2 - Complex.I * d / 2
    uP ^ 3 / 3 + y * uP + uP ^ 4 / L =
      ((3 / 4 * L * s ^ 2 + 8 * s ^ 3 + 18 / L * s ^ 4) / 12) +
        Complex.I * ((2 * L * s + 18 * s ^ 2 + 36 / L * s ^ 3) * d / 24) ∧
    uM ^ 3 / 3 + y * uM + uM ^ 4 / L =
      ((3 / 4 * L * s ^ 2 + 8 * s ^ 3 + 18 / L * s ^ 4) / 12) -
        Complex.I * ((2 * L * s + 18 * s ^ 2 + 36 / L * s ^ 3) * d / 24) := by
  intro y uP uM
  have hd3 : d ^ 3 = d * (s * (L + 3 * s)) := by rw [pow_succ', hd]
  have hd4 : d ^ 4 = (s * (L + 3 * s)) ^ 2 := by rw [(show d ^ 4 = (d ^ 2) ^ 2 by ring), hd]
  refine ⟨?_, ?_⟩ <;> [dsimp [y, uP]; dsimp [y, uM]] <;> field_simp [hL] <;> ring_nf <;>
    simp only [hd, hd3, hd4, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four] <;> ring

/-- **Regulated Airy South-East Rule Theorem**: on `Fin 2 ⊕ Unit`, for every $y > 0$ and $L > 0$,
`southEastRule` turns on `+i√y` with weight `1` and leaves `-i√y` at `0` (even when all three
critical points are adjacent). -/
theorem southEastRule_regulatedAiry {y L : ℝ} (hy : 0 < y) (hL : 0 < L)
    {K : (Fin 2 ⊕ Unit) → (Fin 2 ⊕ Unit) → ℤ}
    (hK_aux0 : K (Sum.inr ()) (Sum.inl 0) = 1) :
    let u₀ : ℝ := regulatedAiryAuxRoot hy hL
    let b : ℝ := u₀ + L / 4
    let disc : ℝ := -(u₀ + L / 4) * (L / 4 - 3 * u₀)
    let uPlus : ℂ := -((b : ℂ) / 2) + Complex.I * ((Real.sqrt disc : ℝ) : ℂ) / 2
    let uMinus : ℂ := -((b : ℂ) / 2) - Complex.I * ((Real.sqrt disc : ℝ) : ℂ) / 2
    let t : Fin 2 ⊕ Unit → ℂ := Sum.elim
      ![borelValue (regulatedAiryCatastrophe (y : ℂ) (L : ℂ)) (toLp 2 fun _ ↦ uPlus),
        borelValue (regulatedAiryCatastrophe (y : ℂ) (L : ℂ)) (toLp 2 fun _ ↦ uMinus)]
      (fun _ ↦ borelValue (regulatedAiryCatastrophe (y : ℂ) (L : ℂ))
        (realToComplex 1 (toLp 2 fun _ ↦ u₀)))
    let n₀ : Fin 2 ⊕ Unit → ℤ := Sum.elim ![0, 0] (fun _ ↦ 1)
    southEastRule t K n₀ (Sum.inl 0) = 1 ∧ southEastRule t K n₀ (Sum.inl 1) = 0 := by
  classical
  intro u₀ b disc uPlus uMinus t n₀
  have hu₀_lt : u₀ < -L / 4 := regulatedAiryAuxRoot_lt hy hL
  let s : ℝ := -L / 4 - u₀
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hdisc_pos : 0 < disc := mul_pos (by linarith) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc_pos
  have hu_c : (u₀ : ℂ) = -((L : ℂ) / 4) - (s : ℂ) := by dsimp [s]; push_cast; ring
  have hy_c : (y : ℂ) = (L : ℂ) / 4 * s + 2 * (s : ℂ) ^ 2 + 4 / (L : ℂ) * s ^ 3 := by
    have hspec := regulatedAiryAuxRoot_spec hy hL
    change 4 * u₀ ^ 3 / L + u₀ ^ 2 + y = 0 at hspec
    rw [show u₀ = -L / 4 - s by dsimp [s]; ring, regulatedAiry_shift_identity hL] at hspec
    have h := congrArg (Complex.ofReal : ℝ → ℂ)
      (show y = L / 4 * s + 2 * s ^ 2 + 4 / L * s ^ 3 by linarith); push_cast at h; exact h
  have hph := regulatedAiry_phase_at_roots (Complex.ofReal_ne_zero.mpr hL.ne')
    (show ((Real.sqrt disc : ℝ) : ℂ) ^ 2 = (s : ℂ) * ((L : ℂ) + 3 * (s : ℂ)) by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hdisc_pos.le]; dsimp [disc]; push_cast
      rw [hu_c]; ring)
  have hf_plus : regulatedAiryPhase (y : ℂ) (L : ℂ) uPlus =
      (((3 / 4 * L * s ^ 2 + 8 * s ^ 3 + 18 / L * s ^ 4) / 12 : ℝ) : ℂ) + Complex.I *
        (((2 * L * s + 18 * s ^ 2 + 36 / L * s ^ 3) * Real.sqrt disc / 24 : ℝ) : ℂ) := by
    rw [regulatedAiryPhase_apply, hy_c, show uPlus = (s : ℂ) / 2 + Complex.I *
      ((Real.sqrt disc : ℝ) : ℂ) / 2 by dsimp [uPlus, b]; push_cast; rw [hu_c]; ring]
    push_cast; exact hph.1
  have hf_minus : regulatedAiryPhase (y : ℂ) (L : ℂ) uMinus =
      (((3 / 4 * L * s ^ 2 + 8 * s ^ 3 + 18 / L * s ^ 4) / 12 : ℝ) : ℂ) - Complex.I *
        (((2 * L * s + 18 * s ^ 2 + 36 / L * s ^ 3) * Real.sqrt disc / 24 : ℝ) : ℂ) := by
    rw [regulatedAiryPhase_apply, hy_c, show uMinus = (s : ℂ) / 2 - Complex.I *
      ((Real.sqrt disc : ℝ) : ℂ) / 2 by dsimp [uMinus, b]; push_cast; rw [hu_c]; ring]
    push_cast; exact hph.2
  have ht0_re : 0 < (t (Sum.inl 0)).re := by
    dsimp [t]; rw [borelValue_re, regulatedAiryCatastrophe_apply, ← regulatedAiryPhase_apply,
      hf_plus, ofReal_add_I_mul_im]; positivity
  have ht1_re : (t (Sum.inl 1)).re < 0 := by
    dsimp [t]; rw [borelValue_re, regulatedAiryCatastrophe_apply, ← regulatedAiryPhase_apply,
      hf_minus, ofReal_sub_I_mul_im]; exact neg_lt_zero.mpr (by positivity)
  have ht0_im : (t (Sum.inl 0)).im < 0 := by
    dsimp [t]; rw [borelValue_im, regulatedAiryCatastrophe_apply, ← regulatedAiryPhase_apply,
      hf_plus, ofReal_add_I_mul_re]; exact neg_lt_zero.mpr (by positivity)
  have ht1_im : (t (Sum.inl 1)).im = (t (Sum.inl 0)).im := by
    dsimp [t]; simp only [borelValue_im, regulatedAiryCatastrophe_apply, ← regulatedAiryPhase_apply,
      hf_minus, hf_plus, ofReal_sub_I_mul_re, ofReal_add_I_mul_re]
  have hasymp := regulatedAiryAux_borelValue_asymptotics hy
  have htaux_re : (t (Sum.inr ())).re = 0 := by
    have h := hasymp.1 L; dsimp [t] at *; split_ifs at h; exact h
  have htaux_im : 0 < (t (Sum.inr ())).im := by
    have h := hasymp.2.1 hL; dsimp [t] at *; split_ifs at h; exact lt_trans (by positivity) h
  have hno_in_aux : ∀ x : Fin 2 ⊕ Unit, ∀ a : Unit,
      ¬ (IsAdjacentStokes K x (Sum.inr a) ∧ IsStrictSouthEast (t x) (t (Sum.inr a))) := by
    have h0_le : (t (Sum.inl 0)).im ≤ (t (Sum.inr ())).im := ht0_im.le.trans htaux_im.le
    have hall : ∀ j : Fin 2, (t (Sum.inl j)).im ≤ (t (Sum.inr ())).im :=
      Fin.forall_fin_two.mpr ⟨h0_le, ht1_im.trans_le h0_le⟩
    rintro (j | ⟨⟩) ⟨⟩ ⟨_, hse⟩
    exacts [not_isStrictSouthEast_of_im_le (hall j) hse, not_isStrictSouthEast_self _ hse]
  have hno_inl_se : ∀ j k : Fin 2, ¬ IsStrictSouthEast (t (Sum.inl j)) (t (Sum.inl k)) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨not_isStrictSouthEast_self _,
      fun h ↦ not_isStrictSouthEast_of_im_le (by linarith) h⟩, Fin.forall_fin_two.mpr
      ⟨fun h ↦ not_isStrictSouthEast_of_im_le (by linarith) h, not_isStrictSouthEast_self _⟩⟩
  have hemp : activeStokesAngles (t ∘ Sum.inl) (fun j k ↦ K (Sum.inl j) (Sum.inl k)) = ∅ := by
    ext θ; simp only [mem_activeStokesAngles_iff, Finset.notMem_empty, iff_false]
    rintro ⟨j, k, _, hse, _⟩; exact hno_inl_se j k hse
  rw [southEastRule_sum_aux_eq t K n₀ hno_in_aux (fun _ _ j k _ _ _ h ↦ absurd h (hno_inl_se j k)),
    southEastRule_sum_aux_eq t K n₀ hno_in_aux (fun _ _ j k _ _ _ h ↦ absurd h (hno_inl_se j k)),
    southEastRule_eq_n₀_of_empty hemp]
  have hsum : ∀ f : Unit → ℤ, (∑ x : Unit, f x) = f () := fun f ↦ Finset.sum_eq_single ()
    (by rintro ⟨⟩ _ h; exact absurd rfl h) (fun h ↦ absurd (Finset.mem_univ ()) h)
  simp only [Finset.sum_filter, hsum, n₀, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨?_, ?_⟩ <;> split_ifs with h
  · simp [hK_aux0]
  · exact absurd ⟨isAdjacentStokes_iff.mpr (by simp [hK_aux0]),
      isStrictSouthEast_of_lt (by linarith) (by linarith)⟩ h
  · exact absurd h.2 (not_isStrictSouthEast_of_re_ge (by linarith))
  · exact add_zero _

end

end Papers.arxiv_2606_28271
