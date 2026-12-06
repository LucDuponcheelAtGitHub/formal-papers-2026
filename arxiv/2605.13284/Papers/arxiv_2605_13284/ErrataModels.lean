module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.Model
public import Papers.arxiv_2605_13284.FisherConsistency
public import Papers.arxiv_2605_13284.OverparametrizedConsistency
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shared Cutoffs, 2D Euclidean Helpers, Observation Measurability, and Sample-Mean Tails

Provides shared calculus, 2D Euclidean geometry, observation measurability, and Gaussian
sample-mean tail utilities used by the non-vacuity witnesses and compiling counterexamples
(`GaussianModel.lean`, `OverparametrizedWitness.lean`, `EnvelopeErrata.lean`, `Errata.lean`,
`RateErratum.lean`, and `NormalityErratum.lean`):

* `sq_le_sq_iff_abs`, `memLp_smul_const`, `posPartPow`, `bump4`, `bump4Deriv`, `bump4Deriv2`,
  `oddBump4`, `oddBump4Deriv`, `oddBump4Deriv2`, `oddBump4Inv`: $C^2$ polynomial cutoffs vanishing
  on `{t | t ^ 2 ≤ rSq}` and closed-form right inverse.
* `e₀`, `e₀_def`, `e₁`, `e₁_def`, `p₀`, `p₁`, `clmE`, `matCLM`, `boxSet2D`, `segSet2D`,
  `ceQ`, `ceH`, `ce_assHessian_of`: standard 2D Euclidean vectors, projections, `2 × 2` linear
  operators, compact boxes, stationary segments, and rank-1 aligned Hessian utilities.
* `measurable_perturbObs`, `measurable_obs_seq`, `measurable_obs_tildeNoise`, `obsD`,
  `measurable_obsD`, `inv_nsmul_sum_toLp2`: `PerturbTrainingObs` measurability and sum helpers.
* `xBar`, `hasLaw_sqrt_mul_xBar`, `integral_abs_gaussianReal_le_one`, `probReal_abs_xBar_ge_le`,
  `tendsto_probReal_abs_xBar_ge`, `probReal_sqrt_mul_xBar_Icc_eq`: Gaussian sample-mean tail laws.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

/-! ### 1. Polynomial Cutoff Calculus (`posPartPow`, `bump4`, `oddBump4`) -/

section CutoffCalculus

/-- Square-comparison equivalence `a ^ 2 ≤ b ^ 2 ↔ |a| ≤ b` when `0 ≤ b`. -/
theorem sq_le_sq_iff_abs {a b : ℝ} (hb : 0 ≤ b) : a ^ 2 ≤ b ^ 2 ↔ |a| ≤ b := by
  rw [← sq_abs a, sq_le_sq₀ (abs_nonneg a) hb]

/-- `MemLp` preservation under scalar multiplication of a fixed vector. -/
theorem memLp_smul_const {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞} {f : α → ℝ} (hf : MemLp f p μ) (c : E) :
    MemLp (fun a ↦ f a • c) p μ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight c).comp_memLp' hf

/-- Positive-part power `(max s 0) ^ k` used to construct $C^2$ compactly flat cutoffs. -/
def posPartPow (k : ℕ) (s : ℝ) : ℝ := (max s 0) ^ k

theorem posPartPow_def (k : ℕ) (s : ℝ) : posPartPow k s = (max s 0) ^ k := by rfl

/-- Nonnegativity of `posPartPow k s`. -/
theorem posPartPow_nonneg (k : ℕ) (s : ℝ) : 0 ≤ posPartPow k s :=
  pow_nonneg (le_max_right s 0) k

/-- Vanishing of `posPartPow k s` for `k ≥ 1` and `s ≤ 0`. -/
theorem posPartPow_eq_zero {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : s ≤ 0) :
    posPartPow k s = 0 := by
  simp only [posPartPow_def, max_eq_right hs]
  exact zero_pow (by omega)

/-- Upper power bound `posPartPow k s ≤ B ^ k` when `0 ≤ B` and `s ≤ B`. -/
theorem posPartPow_le_pow {k : ℕ} {s B : ℝ} (hB : 0 ≤ B) (hs : s ≤ B) :
    posPartPow k s ≤ B ^ k :=
  pow_le_pow_left₀ (le_max_right s 0) (max_le hs hB) k

/-- Exact derivative of `posPartPow (k + 1)` for `k ≥ 1`. -/
theorem posPartPow_hasDerivAt (k : ℕ) (hk : 1 ≤ k) (s : ℝ) :
    HasDerivAt (posPartPow (k + 1)) ((k + 1 : ℝ) * posPartPow k s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [posPartPow_eq_zero hk hs.le, mul_zero]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hs)
      fun x (hx : x < 0) ↦ posPartPow_eq_zero (by omega) hx.le)
  · rw [posPartPow_eq_zero hk le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm (t : ℝ) :
        ‖t⁻¹ • (posPartPow (k + 1) (0 + t) - posPartPow (k + 1) 0)‖ ≤ |t| ^ k := by
      rw [zero_add, posPartPow_eq_zero (by omega) le_rfl, sub_zero, smul_eq_mul, norm_mul,
        norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (posPartPow_nonneg (k + 1) t)]
      rcases eq_or_ne t 0 with rfl | ht
      · simp [zero_pow (by omega : k ≠ 0)]
      · calc |t|⁻¹ * posPartPow (k + 1) t
          _ ≤ |t|⁻¹ * |t| ^ (k + 1) := by
              gcongr; exact posPartPow_le_pow (abs_nonneg t) (le_abs_self t)
          _ = |t|⁻¹ * (|t| * |t| ^ k) := by rw [pow_succ']
          _ = |t| ^ k := by rw [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ k) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ k)) :=
      (continuous_abs.pow k).tendsto 0
    rw [abs_zero, zero_pow (by omega)] at h0
    exact squeeze_zero_norm' (Eventually.of_forall hnorm) (h0.mono_left nhdsWithin_le_nhds)
  · rw [show posPartPow k s = s ^ k from by simp [posPartPow_def, max_eq_left hs.le]]
    simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (k + 1) s).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x (hx : 0 < x) ↦ by
        simp [posPartPow_def, max_eq_left hx.le])

/-- Smooth $C^2$ cutoff `(max (t ^ 2 - rSq) 0) ^ 4` vanishing on `{t | t ^ 2 ≤ rSq}`. -/
def bump4 (rSq t : ℝ) : ℝ := posPartPow 4 (t ^ 2 - rSq)

theorem bump4_def (rSq t : ℝ) : bump4 rSq t = posPartPow 4 (t ^ 2 - rSq) := by rfl

/-- First derivative of `bump4 rSq`: `8 * t * posPartPow 3 (t ^ 2 - rSq)`. -/
def bump4Deriv (rSq t : ℝ) : ℝ := 8 * t * posPartPow 3 (t ^ 2 - rSq)

theorem bump4Deriv_def (rSq t : ℝ) :
    bump4Deriv rSq t = 8 * t * posPartPow 3 (t ^ 2 - rSq) := by rfl

/-- Second derivative of `bump4 rSq`. -/
def bump4Deriv2 (rSq t : ℝ) : ℝ :=
  8 * posPartPow 3 (t ^ 2 - rSq) + 48 * t ^ 2 * posPartPow 2 (t ^ 2 - rSq)

theorem bump4Deriv2_def (rSq t : ℝ) :
    bump4Deriv2 rSq t =
      8 * posPartPow 3 (t ^ 2 - rSq) + 48 * t ^ 2 * posPartPow 2 (t ^ 2 - rSq) := by rfl

/-- Nonnegativity of `bump4`. -/
theorem bump4_nonneg (rSq t : ℝ) : 0 ≤ bump4 rSq t := posPartPow_nonneg 4 _

/-- Vanishing of `bump4 rSq t` on `{t | t ^ 2 ≤ rSq}`. -/
theorem bump4_eq_zero {rSq t : ℝ} (ht : t ^ 2 ≤ rSq) : bump4 rSq t = 0 :=
  posPartPow_eq_zero (k := 4) (by norm_num) (sub_nonpos.mpr ht)

/-- Vanishing of `bump4Deriv rSq t` on `{t | t ^ 2 ≤ rSq}`. -/
theorem bump4Deriv_eq_zero {rSq t : ℝ} (ht : t ^ 2 ≤ rSq) : bump4Deriv rSq t = 0 := by
  simp [bump4Deriv_def, posPartPow_eq_zero (k := 3) (by norm_num) (sub_nonpos.mpr ht)]

/-- Vanishing of `bump4Deriv2 rSq t` on `{t | t ^ 2 ≤ rSq}`. -/
theorem bump4Deriv2_eq_zero {rSq t : ℝ} (ht : t ^ 2 ≤ rSq) : bump4Deriv2 rSq t = 0 := by
  rw [bump4Deriv2_def, posPartPow_eq_zero (k := 3) (by norm_num) (sub_nonpos.mpr ht),
    posPartPow_eq_zero (k := 2) (by norm_num) (sub_nonpos.mpr ht)]
  ring

/-- Exact zero-locus characterization of `bump4Deriv rSq` for `0 < rSq`. -/
theorem bump4Deriv_eq_zero_iff {rSq t : ℝ} (hr : 0 < rSq) :
    bump4Deriv rSq t = 0 ↔ t ^ 2 ≤ rSq := by
  refine ⟨fun h ↦ ?_, bump4Deriv_eq_zero⟩
  by_contra! hsq
  have ht : t ≠ 0 := fun hz ↦ by rw [hz] at hsq; linarith
  have hp : 0 < posPartPow 3 (t ^ 2 - rSq) := by
    rw [posPartPow_def, max_eq_left (sub_nonneg.mpr hsq.le)]
    exact pow_pos (sub_pos.mpr hsq) 3
  rw [bump4Deriv_def] at h
  rcases mul_eq_zero.mp h with h1 | h2
  · exact ht (by linarith)
  · exact hp.ne' h2

/-- Exact zero-locus characterization of `bump4 rSq`. -/
theorem bump4_eq_zero_iff {rSq t : ℝ} : bump4 rSq t = 0 ↔ t ^ 2 ≤ rSq := by
  refine ⟨fun h ↦ ?_, bump4_eq_zero⟩
  by_contra! hsq
  have hp : 0 < posPartPow 4 (t ^ 2 - rSq) := by
    rw [posPartPow_def, max_eq_left (sub_nonneg.mpr hsq.le)]
    exact pow_pos (sub_pos.mpr hsq) 4
  rw [bump4_def] at h; exact hp.ne' h

/-- First derivative identity for `bump4`. -/
theorem bump4_hasDerivAt (rSq t : ℝ) : HasDerivAt (bump4 rSq) (bump4Deriv rSq t) t := by
  rw [show bump4 rSq = fun x ↦ posPartPow 4 (x ^ 2 - rSq) from funext fun x ↦ bump4_def rSq x]
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 - rSq) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const rSq
  refine ((posPartPow_hasDerivAt 3 (by norm_num) (t ^ 2 - rSq)).comp t hsq).congr_deriv ?_
  rw [bump4Deriv_def]; ring

/-- Second derivative identity for `bump4`. -/
theorem bump4Deriv_hasDerivAt (rSq t : ℝ) :
    HasDerivAt (bump4Deriv rSq) (bump4Deriv2 rSq t) t := by
  rw [show bump4Deriv rSq = fun x ↦ 8 * x * posPartPow 3 (x ^ 2 - rSq) from
    funext fun x ↦ bump4Deriv_def rSq x]
  have hlin : HasDerivAt (fun x : ℝ ↦ 8 * x) 8 t := by
    simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 - rSq) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const rSq
  have hp3 := (posPartPow_hasDerivAt 2 (by norm_num) (t ^ 2 - rSq)).comp t hsq
  refine (hlin.mul hp3).congr_deriv ?_
  rw [bump4Deriv2_def]; dsimp only [Function.comp_apply]; ring

/-- Continuity of `bump4 rSq`. -/
theorem continuous_bump4 (rSq : ℝ) : Continuous (bump4 rSq) :=
  continuous_iff_continuousAt.mpr fun t ↦ (bump4_hasDerivAt rSq t).continuousAt

/-- Continuity of `bump4Deriv rSq`. -/
theorem continuous_bump4Deriv (rSq : ℝ) : Continuous (bump4Deriv rSq) :=
  continuous_iff_continuousAt.mpr fun t ↦ (bump4Deriv_hasDerivAt rSq t).continuousAt

/-- Continuity of `bump4Deriv2 rSq`. -/
theorem continuous_bump4Deriv2 (rSq : ℝ) : Continuous (bump4Deriv2 rSq) := by
  rw [show bump4Deriv2 rSq = fun t ↦
      8 * posPartPow 3 (t ^ 2 - rSq) + 48 * t ^ 2 * posPartPow 2 (t ^ 2 - rSq) from
    funext fun t ↦ bump4Deriv2_def rSq t]
  have hc : Continuous (fun t : ℝ ↦ t ^ 2 - rSq) := (continuous_pow 2).sub continuous_const
  exact (continuous_const.mul ((hc.max continuous_const).pow 3)).add
    ((continuous_const.mul (continuous_pow 2)).mul ((hc.max continuous_const).pow 2))

/-- Uniform polynomial bounds on `bump4`, `bump4Deriv`, and `bump4Deriv2` on `[-R, R]`. -/
theorem bump4_bounds {rSq t R : ℝ} (_hr : 0 ≤ rSq) (hR : 0 ≤ R) (ht : |t| ≤ R) :
    bump4 rSq t ≤ R ^ 8 ∧ |bump4Deriv rSq t| ≤ 8 * R ^ 7 ∧ |bump4Deriv2 rSq t| ≤ 56 * R ^ 6 := by
  have htsq : t ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hsq : t ^ 2 - rSq ≤ R ^ 2 := by linarith
  have h4 := posPartPow_le_pow (k := 4) (sq_nonneg R) hsq
  have h3 := posPartPow_le_pow (k := 3) (sq_nonneg R) hsq
  have h2 := posPartPow_le_pow (k := 2) (sq_nonneg R) hsq
  have h3nn := posPartPow_nonneg 3 (t ^ 2 - rSq)
  have h2nn := posPartPow_nonneg 2 (t ^ 2 - rSq)
  refine ⟨by simpa [bump4_def, posPartPow_def, ← pow_mul] using h4, ?_, ?_⟩
  · rw [bump4Deriv_def, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg h3nn]
    calc 8 * |t| * posPartPow 3 (t ^ 2 - rSq) ≤ 8 * R * (R ^ 2) ^ 3 := by gcongr
      _ = 8 * R ^ 7 := by ring
  · rw [bump4Deriv2_def, abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) h3nn)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) h2nn))]
    calc 8 * posPartPow 3 (t ^ 2 - rSq) + 48 * t ^ 2 * posPartPow 2 (t ^ 2 - rSq)
      _ ≤ 8 * (R ^ 2) ^ 3 + 48 * R ^ 2 * (R ^ 2) ^ 2 := by gcongr
      _ = 56 * R ^ 6 := by ring

/-- Signed $C^2$ cutoff `sgn(t) * bump4 rSq t`, odd and vanishing on `{t | t ^ 2 ≤ rSq}`. -/
def oddBump4 (rSq t : ℝ) : ℝ := if 0 ≤ t then bump4 rSq t else -bump4 rSq t

theorem oddBump4_def (rSq t : ℝ) :
    oddBump4 rSq t = if 0 ≤ t then bump4 rSq t else -bump4 rSq t := by rfl

/-- First derivative of `oddBump4 rSq` (when `0 < rSq`). -/
def oddBump4Deriv (rSq t : ℝ) : ℝ :=
  if 0 ≤ t then bump4Deriv rSq t else -bump4Deriv rSq t

theorem oddBump4Deriv_def (rSq t : ℝ) :
    oddBump4Deriv rSq t = if 0 ≤ t then bump4Deriv rSq t else -bump4Deriv rSq t := by rfl

/-- Second derivative of `oddBump4 rSq` (when `0 < rSq`). -/
def oddBump4Deriv2 (rSq t : ℝ) : ℝ :=
  if 0 ≤ t then bump4Deriv2 rSq t else -bump4Deriv2 rSq t

theorem oddBump4Deriv2_def (rSq t : ℝ) :
    oddBump4Deriv2 rSq t = if 0 ≤ t then bump4Deriv2 rSq t else -bump4Deriv2 rSq t := by rfl

/-- Closed-form right inverse `sgn(u) * √(1 + |u| ^ (1 / 4))` of `oddBump4 1`. -/
def oddBump4Inv (u : ℝ) : ℝ :=
  (if 0 ≤ u then (1 : ℝ) else -1) * √(1 + |u| ^ ((1 : ℝ) / 4))

theorem oddBump4Inv_def (u : ℝ) :
    oddBump4Inv u = (if 0 ≤ u then (1 : ℝ) else -1) * √(1 + |u| ^ ((1 : ℝ) / 4)) := by rfl

/-- Vanishing of `oddBump4 rSq t` on `{t | t ^ 2 ≤ rSq}`. -/
theorem oddBump4_eq_zero {rSq t : ℝ} (ht : t ^ 2 ≤ rSq) : oddBump4 rSq t = 0 := by
  dsimp only [oddBump4]; split_ifs <;> simp [bump4_eq_zero ht]

/-- Vanishing of `oddBump4Deriv rSq t` on `{t | t ^ 2 ≤ rSq}`. -/
theorem oddBump4Deriv_eq_zero {rSq t : ℝ} (ht : t ^ 2 ≤ rSq) : oddBump4Deriv rSq t = 0 := by
  dsimp only [oddBump4Deriv]; split_ifs <;> simp [bump4Deriv_eq_zero ht]

/-- Vanishing of `oddBump4Deriv2 rSq t` on `{t | t ^ 2 ≤ rSq}`. -/
theorem oddBump4Deriv2_eq_zero {rSq t : ℝ} (ht : t ^ 2 ≤ rSq) : oddBump4Deriv2 rSq t = 0 := by
  dsimp only [oddBump4Deriv2]; split_ifs <;> simp [bump4Deriv2_eq_zero ht]

/-- Zero-locus equivalence `oddBump4 rSq t = 0 ↔ t ^ 2 ≤ rSq`. -/
theorem oddBump4_eq_zero_iff {rSq t : ℝ} : oddBump4 rSq t = 0 ↔ t ^ 2 ≤ rSq := by
  dsimp only [oddBump4]; split_ifs
  · exact bump4_eq_zero_iff
  · rw [neg_eq_zero]; exact bump4_eq_zero_iff

/-- Zero-locus equivalence `oddBump4Deriv rSq t = 0 ↔ t ^ 2 ≤ rSq` for `0 < rSq`. -/
theorem oddBump4Deriv_eq_zero_iff {rSq t : ℝ} (hr : 0 < rSq) :
    oddBump4Deriv rSq t = 0 ↔ t ^ 2 ≤ rSq := by
  dsimp only [oddBump4Deriv]; split_ifs
  · exact bump4Deriv_eq_zero_iff hr
  · rw [neg_eq_zero]; exact bump4Deriv_eq_zero_iff hr

/-- Strict positivity of `oddBump4Deriv rSq t` when `rSq < t ^ 2` and `0 < rSq`. -/
theorem oddBump4Deriv_pos {rSq t : ℝ} (hr : 0 < rSq) (ht : rSq < t ^ 2) :
    0 < oddBump4Deriv rSq t := by
  have hp : 0 < posPartPow 3 (t ^ 2 - rSq) := by
    rw [posPartPow_def, max_eq_left (sub_nonneg.mpr ht.le)]; exact pow_pos (sub_pos.mpr ht) 3
  dsimp only [oddBump4Deriv, bump4Deriv]; split_ifs with h0
  · have ht_pos : 0 < t := lt_of_le_of_ne h0 fun hz ↦ by rw [← hz] at ht; linarith
    positivity
  · have hnt : 0 < -t := neg_pos.mpr (not_le.mp h0)
    have heq : -(8 * t * posPartPow 3 (t ^ 2 - rSq)) = 8 * (-t) * posPartPow 3 (t ^ 2 - rSq) := by
      ring
    rw [heq]; positivity

/-- First derivative of `oddBump4 rSq` everywhere when `0 < rSq`. -/
theorem oddBump4_hasDerivAt {rSq : ℝ} (hr : 0 < rSq) (t : ℝ) :
    HasDerivAt (oddBump4 rSq) (oddBump4Deriv rSq t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [oddBump4Deriv_def]; simp only [not_le.mpr ht, ↓reduceIte]
    exact (bump4_hasDerivAt rSq t).neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [oddBump4_def, not_le.mpr hx])
  · rw [oddBump4Deriv_eq_zero (by simpa using hr.le)]
    exact (hasDerivAt_const 0 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
        (by simpa using hr)) fun x (hx : x ^ 2 < rSq) ↦ oddBump4_eq_zero hx.le)
  · rw [oddBump4Deriv_def]; simp only [ht.le, ↓reduceIte]
    exact (bump4_hasDerivAt rSq t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [oddBump4_def, hx.le])

/-- Second derivative of `oddBump4 rSq` everywhere when `0 < rSq`. -/
theorem oddBump4Deriv_hasDerivAt {rSq : ℝ} (hr : 0 < rSq) (t : ℝ) :
    HasDerivAt (oddBump4Deriv rSq) (oddBump4Deriv2 rSq t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [oddBump4Deriv2_def]; simp only [not_le.mpr ht, ↓reduceIte]
    exact (bump4Deriv_hasDerivAt rSq t).neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [oddBump4Deriv_def, not_le.mpr hx])
  · rw [oddBump4Deriv2_eq_zero (by simpa using hr.le)]
    exact (hasDerivAt_const 0 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
        (by simpa using hr)) fun x (hx : x ^ 2 < rSq) ↦ oddBump4Deriv_eq_zero hx.le)
  · rw [oddBump4Deriv2_def]; simp only [ht.le, ↓reduceIte]
    exact (bump4Deriv_hasDerivAt rSq t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [oddBump4Deriv_def, hx.le])

/-- Continuity of `oddBump4 rSq` for `0 < rSq`. -/
theorem continuous_oddBump4 {rSq : ℝ} (hr : 0 < rSq) : Continuous (oddBump4 rSq) :=
  continuous_iff_continuousAt.mpr fun t ↦ (oddBump4_hasDerivAt hr t).continuousAt

/-- Continuity of `oddBump4Deriv rSq` for `0 < rSq`. -/
theorem continuous_oddBump4Deriv {rSq : ℝ} (hr : 0 < rSq) : Continuous (oddBump4Deriv rSq) :=
  continuous_iff_continuousAt.mpr fun t ↦ (oddBump4Deriv_hasDerivAt hr t).continuousAt

/-- Continuity of `oddBump4Deriv2 rSq` for `0 < rSq`. -/
theorem continuous_oddBump4Deriv2 {rSq : ℝ} (hr : 0 < rSq) : Continuous (oddBump4Deriv2 rSq) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (continuous_bump4Deriv2 rSq).neg.continuousAt.congr
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun x (hx : x < 0) ↦ by
        simp [oddBump4Deriv2_def, not_le.mpr hx])
  · exact continuousAt_const.congr
      (Filter.eventually_of_mem ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
        (by simpa using hr)) fun x (hx : x ^ 2 < rSq) ↦ (oddBump4Deriv2_eq_zero hx.le).symm)
  · exact (continuous_bump4Deriv2 rSq).continuousAt.congr
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x (hx : 0 < x) ↦ by
        simp [oddBump4Deriv2_def, hx.le])

/-- Uniform polynomial bounds on `oddBump4`, `oddBump4Deriv`, and `oddBump4Deriv2` on `[-R, R]`. -/
theorem oddBump4_bounds {rSq t R : ℝ} (hr : 0 ≤ rSq) (hR : 0 ≤ R) (ht : |t| ≤ R) :
    |oddBump4 rSq t| ≤ R ^ 8 ∧ |oddBump4Deriv rSq t| ≤ 8 * R ^ 7 ∧
      |oddBump4Deriv2 rSq t| ≤ 56 * R ^ 6 := by
  obtain ⟨h0, h1, h2⟩ := bump4_bounds hr hR ht
  have habs0 : |oddBump4 rSq t| = bump4 rSq t := by
    dsimp only [oddBump4]; split_ifs <;> simp [abs_of_nonneg (bump4_nonneg rSq t)]
  have habs1 : |oddBump4Deriv rSq t| = |bump4Deriv rSq t| := by
    dsimp only [oddBump4Deriv]; split_ifs <;> simp
  have habs2 : |oddBump4Deriv2 rSq t| = |bump4Deriv2 rSq t| := by
    dsimp only [oddBump4Deriv2]; split_ifs <;> simp
  exact ⟨habs0 ▸ h0, habs1 ▸ h1, habs2 ▸ h2⟩

/-- Exact right-inverse identity `oddBump4 1 (oddBump4Inv u) = u`. -/
theorem oddBump4_oddBump4Inv (u : ℝ) : oddBump4 1 (oddBump4Inv u) = u := by
  let a : ℝ := |u| ^ ((1 : ℝ) / 4)
  have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg u) _
  have h1a : 1 ≤ 1 + a := by linarith
  have hy_pos : 0 < √(1 + a) := Real.sqrt_pos.mpr (by linarith)
  have hpow4 : a ^ 4 = |u| := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg u)]; norm_num
  have hsq : √(1 + a) ^ 2 - 1 = a := by rw [Real.sq_sqrt (by positivity)]; ring
  dsimp only [oddBump4Inv]
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte, one_mul]
    rw [oddBump4_def, ite_eq_left_iff.mpr fun h ↦ absurd hy_pos.le h,
      bump4_def, posPartPow_def, hsq, max_eq_left ha, hpow4, abs_of_nonneg hu]
  · simp only [hu, ↓reduceIte, neg_mul, one_mul]
    rw [oddBump4_def, ite_eq_right_iff.mpr fun h ↦ absurd (neg_neg_of_pos hy_pos) (not_lt.mpr h),
      bump4_def, posPartPow_def, neg_sq, hsq, max_eq_left ha, hpow4, abs_of_neg (not_le.mp hu),
      neg_neg]

/-- Absolute-value bounds `1 ≤ |oddBump4Inv u|` and `|u| ≤ 1 → |oddBump4Inv u| ≤ √2`. -/
theorem oddBump4Inv_abs_bounds {u : ℝ} (hu : |u| ≤ 1) :
    1 ≤ |oddBump4Inv u| ∧ |oddBump4Inv u| ≤ √2 := by
  have ha : 0 ≤ |u| ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (abs_nonneg u) _
  have ha1 : |u| ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one (abs_nonneg u) hu (by positivity)
  have habs : |oddBump4Inv u| = √(1 + |u| ^ ((1 : ℝ) / 4)) := by
    dsimp only [oddBump4Inv]; split_ifs <;>
      simp [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [habs]
  exact ⟨by simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + |u| ^ ((1 : ℝ) / 4)),
    Real.sqrt_le_sqrt (by linarith)⟩

/-- Measurability of `oddBump4Inv`. -/
theorem measurable_oddBump4Inv : Measurable oddBump4Inv := by
  have hpow : Measurable (fun u : ℝ ↦ √(1 + |u| ^ ((1 : ℝ) / 4))) :=
    (Continuous.sqrt (continuous_const.add
      (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))))).measurable
  have hsgn : Measurable (fun u : ℝ ↦ if 0 ≤ u then (1 : ℝ) else -1) :=
    measurable_const.piecewise (measurableSet_le measurable_const measurable_id) measurable_const
  exact hsgn.mul hpow

end CutoffCalculus

/-! ### 2. Two-Dimensional Euclidean Vectors, Operators, and Aligned Hessian Helpers -/

section TwoDimLinear

/-- First standard basis vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

theorem e₀_def : e₀ = WithLp.toLp 2 ![1, 0] := by rfl

/-- Second standard basis vector `(0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

theorem e₁_def : e₁ = WithLp.toLp 2 ![0, 1] := by rfl

/-- First coordinate projection `γ ↦ γ 0` on `EuclideanSpace ℝ (Fin 2)` as a CLM. -/
def p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).toContinuousLinearMap

/-- Second coordinate projection `γ ↦ γ 1` on `EuclideanSpace ℝ (Fin 2)` as a CLM. -/
def p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 1).toContinuousLinearMap

@[simp] theorem p₀_apply (v : EuclideanSpace ℝ (Fin 2)) : p₀ v = v 0 := by rfl
@[simp] theorem p₁_apply (v : EuclideanSpace ℝ (Fin 2)) : p₁ v = v 1 := by rfl

/-- Basis expansion `WithLp.toLp 2 ![a, b] = a • e₀ + b • e₁` in `ℝ²`. -/
theorem toLp_eq_smul_add (a b : ℝ) : WithLp.toLp 2 ![a, b] = a • e₀ + b • e₁ := by
  ext i; fin_cases i <;> simp [e₀_def, e₁_def]

/-- Norm bound `‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b|` via `e₀`, `e₁`. -/
theorem norm_toLp2_le (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b| := by
  have he₀ : ‖e₀‖ = 1 := by simp [e₀_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [toLp_eq_smul_add]; refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, he₀, he₁, mul_one, le_refl]

/-- Riesz dual of `WithLp.toLp 2 ![a, b]` expressed as `a • p₀ + b • p₁`. -/
theorem toDual_toLp2 (a b : ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a, b]) =
      a • p₀ + b • p₁ := by
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, add_apply,
    smul_apply, smul_eq_mul, p₀_apply, p₁_apply]
  change v 0 * a + v 1 * b = a * v 0 + b * v 1; ring

/-- Fréchet derivative of `x ↦ bump4 rSq (c + x 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_bump4_coord1 (rSq c : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4 rSq (c + x 1))
      (bump4Deriv rSq (c + γ 1) • p₁) γ := by
  refine ((bump4_hasDerivAt rSq (c + γ 1)).comp_hasFDerivAt γ
    (p₁.hasFDerivAt.const_add c)).congr_fderiv ?_
  ext v; simp

/-- Fréchet derivative of `x ↦ bump4Deriv rSq (c + x 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_bump4Deriv_coord1 (rSq c : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4Deriv rSq (c + x 1))
      (bump4Deriv2 rSq (c + γ 1) • p₁) γ := by
  refine ((bump4Deriv_hasDerivAt rSq (c + γ 1)).comp_hasFDerivAt γ
    (p₁.hasFDerivAt.const_add c)).congr_fderiv ?_
  ext v; simp

/-- Fréchet derivative of `x ↦ oddBump4 rSq (c + x 1)` on `ℝ²` (`0 < rSq`). -/
theorem hasFDerivAt_oddBump4_coord1 {rSq : ℝ} (hr : 0 < rSq) (c : ℝ)
    (γ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ oddBump4 rSq (c + x 1))
      (oddBump4Deriv rSq (c + γ 1) • p₁) γ := by
  refine ((oddBump4_hasDerivAt hr (c + γ 1)).comp_hasFDerivAt γ
    (p₁.hasFDerivAt.const_add c)).congr_fderiv ?_
  ext v; simp

/-- Fréchet derivative of `x ↦ oddBump4Deriv rSq (c + x 1)` on `ℝ²` (`0 < rSq`). -/
theorem hasFDerivAt_oddBump4Deriv_coord1 {rSq : ℝ} (hr : 0 < rSq) (c : ℝ)
    (γ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ oddBump4Deriv rSq (c + x 1))
      (oddBump4Deriv2 rSq (c + γ 1) • p₁) γ := by
  refine ((oddBump4Deriv_hasDerivAt hr (c + γ 1)).comp_hasFDerivAt γ
    (p₁.hasFDerivAt.const_add c)).congr_fderiv ?_
  ext v; simp

/-- Fréchet derivative of `x ↦ Real.sin (c + x 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_sin_coord1 (c : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c + x 1))
      (Real.cos (c + γ 1) • p₁) γ := by
  refine ((Real.hasDerivAt_sin (c + γ 1)).comp_hasFDerivAt γ
    (p₁.hasFDerivAt.const_add c)).congr_fderiv ?_; ext v; simp

/-- Fréchet derivative of `x ↦ Real.cos (c + x 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_cos_coord1 (c : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c + x 1))
      ((-Real.sin (c + γ 1)) • p₁) γ := by
  refine ((Real.hasDerivAt_cos (c + γ 1)).comp_hasFDerivAt γ
    (p₁.hasFDerivAt.const_add c)).congr_fderiv ?_; ext v; simp

/-- Matrix unit operator `eᵢ ⊗ pⱼ` on `EuclideanSpace ℝ (Fin 2)`. -/
def clmE (i j : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.smulRight (if i = 0 then e₀ else e₁)

theorem clmE_def (i j : Fin 2) :
    clmE i j = (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.smulRight
      (if i = 0 then e₀ else e₁) := by rfl

/-- Explicit `2 × 2` continuous linear operator on `EuclideanSpace ℝ (Fin 2)` from entries. -/
def matCLM (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a₀₀ • clmE 0 0 + a₀₁ • clmE 0 1 + a₁₀ • clmE 1 0 + a₁₁ • clmE 1 1

theorem matCLM_def (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) :
    matCLM a₀₀ a₀₁ a₁₀ a₁₁ =
      a₀₀ • clmE 0 0 + a₀₁ • clmE 0 1 + a₁₀ • clmE 1 0 + a₁₁ • clmE 1 1 := by rfl

/-- Coordinate application formula for `matCLM`. -/
@[simp]
theorem matCLM_apply (a₀₀ a₀₁ a₁₀ a₁₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    matCLM a₀₀ a₀₁ a₁₀ a₁₁ v =
      WithLp.toLp 2 ![a₀₀ * v 0 + a₀₁ * v 1, a₁₀ * v 0 + a₁₁ * v 1] := by
  ext i; fin_cases i <;> simp [matCLM_def, clmE_def, e₀_def, e₁_def]

/-- Continuity on a set `s` of a `matCLM`-valued family from entrywise `ContinuousOn`. -/
theorem continuousOn_matCLM {s : Set (EuclideanSpace ℝ (Fin 2))}
    {a₀₀ a₀₁ a₁₀ a₁₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h00 : ContinuousOn a₀₀ s) (h01 : ContinuousOn a₀₁ s)
    (h10 : ContinuousOn a₁₀ s) (h11 : ContinuousOn a₁₁ s) :
    ContinuousOn (fun x ↦ matCLM (a₀₀ x) (a₀₁ x) (a₁₀ x) (a₁₁ x)) s := by
  simp_rw [matCLM_def]
  exact (((h00.smul continuousOn_const).add (h01.smul continuousOn_const)).add
    (h10.smul continuousOn_const)).add (h11.smul continuousOn_const)

/-- Measurability of a `matCLM`-valued map from measurable entry functions. -/
theorem measurable_matCLM {α : Type*} [MeasurableSpace α] {a₀₀ a₀₁ a₁₀ a₁₁ : α → ℝ}
    (h00 : Measurable a₀₀) (h01 : Measurable a₀₁)
    (h10 : Measurable a₁₀) (h11 : Measurable a₁₁) :
    Measurable (fun x ↦ matCLM (a₀₀ x) (a₀₁ x) (a₁₀ x) (a₁₁ x)) := by
  simp_rw [matCLM_def]
  exact (((h00.smul_const (clmE 0 0)).add (h01.smul_const (clmE 0 1))).add
    (h10.smul_const (clmE 1 0))).add (h11.smul_const (clmE 1 1))

/-- Operator-norm bound for `matCLM` in terms of an entrywise absolute bound `B`. -/
theorem norm_matCLM_le_of_bounds {a₀₀ a₀₁ a₁₀ a₁₁ B : ℝ}
    (h00 : |a₀₀| ≤ B) (h01 : |a₀₁| ≤ B) (h10 : |a₁₀| ≤ B) (h11 : |a₁₁| ≤ B) :
    ‖matCLM a₀₀ a₀₁ a₁₀ a₁₁‖ ≤
      B * (‖clmE 0 0‖ + ‖clmE 0 1‖ + ‖clmE 1 0‖ + ‖clmE 1 1‖) := by
  have hnorm : ‖matCLM a₀₀ a₀₁ a₁₀ a₁₁‖ ≤
      |a₀₀| * ‖clmE 0 0‖ + |a₀₁| * ‖clmE 0 1‖ + |a₁₀| * ‖clmE 1 0‖ + |a₁₁| * ‖clmE 1 1‖ := by
    rw [matCLM_def]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
      simp only [norm_smul, Real.norm_eq_abs, le_refl]
  have hnn : ∀ i j, 0 ≤ ‖clmE i j‖ := fun _ _ ↦ norm_nonneg _
  nlinarith [hnn 0 0, hnn 0 1, hnn 1 0, hnn 1 1]

/-- Fréchet derivative of a 2D Euclidean map `x ↦ WithLp.toLp 2 ![f₀ x, f₁ x]` as `matCLM`. -/
theorem hasFDerivAt_vec2 {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ : EuclideanSpace ℝ (Fin 2)} {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ}
    (hf₀ : HasFDerivAt f₀ (a₀₀ • p₀ + a₀₁ • p₁) γ)
    (hf₁ : HasFDerivAt f₁ (a₁₀ • p₀ + a₁₁ • p₁) γ) :
    HasFDerivAt (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) (matCLM a₀₀ a₀₁ a₁₀ a₁₁) γ := by
  rw [show (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) = fun x ↦ f₀ x • e₀ + f₁ x • e₁ from
    funext fun x ↦ toLp_eq_smul_add (f₀ x) (f₁ x)]
  refine ((hf₀.smul_const e₀).add (hf₁.smul_const e₁)).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [e₀_def, e₁_def]

/-- Compact square `[-R, R]^2` centered at `(c₀, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def boxSet2D (c₀ R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {γ | |γ 0 - c₀| ≤ R ∧ |γ 1| ≤ R}

theorem boxSet2D_def (c₀ R : ℝ) : boxSet2D c₀ R = {γ | |γ 0 - c₀| ≤ R ∧ |γ 1| ≤ R} := by rfl

@[simp]
theorem mem_boxSet2D_iff {c₀ R : ℝ} {γ : EuclideanSpace ℝ (Fin 2)} :
    γ ∈ boxSet2D c₀ R ↔ |γ 0 - c₀| ≤ R ∧ |γ 1| ≤ R := by rfl

/-- Compactness of `boxSet2D c₀ R`. -/
theorem boxSet2D_isCompact (c₀ R : ℝ) : IsCompact (boxSet2D c₀ R) := by
  rw [Metric.isCompact_iff_isClosed_bounded, boxSet2D_def]
  refine ⟨(isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const).abs
      continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.abs continuous_const), ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * (max R 0 + |c₀|), fun γ hγ ↦ ?_⟩
  have hR0 : |γ 0 - c₀| ≤ max R 0 := hγ.1.trans (le_max_left R 0)
  have h0 : |γ 0| ≤ max R 0 + |c₀| := by
    calc |γ 0| = |(γ 0 - c₀) + c₀| := by ring_nf
      _ ≤ |γ 0 - c₀| + |c₀| := abs_add_le _ _
      _ ≤ max R 0 + |c₀| := by gcongr
  have h1 : |γ 1| ≤ max R 0 + |c₀| :=
    hγ.2.trans ((le_max_left R 0).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hB : 0 ≤ max R 0 + |c₀| := add_nonneg (le_max_right R 0) (abs_nonneg _)
  have hsq : ‖γ‖ ^ 2 ≤ (2 * (max R 0 + |c₀|)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (γ 0), sq_abs (γ 1), abs_nonneg (γ 0), abs_nonneg (γ 1)]
  nlinarith [norm_nonneg γ]

/-- Strict coordinate bounds place a point in `interior (boxSet2D c₀ R)`. -/
theorem mem_interior_boxSet2D {c₀ R : ℝ} {γ : EuclideanSpace ℝ (Fin 2)}
    (h0 : |γ 0 - c₀| < R) (h1 : |γ 1| < R) : γ ∈ interior (boxSet2D c₀ R) :=
  mem_interior.mpr ⟨{x : EuclideanSpace ℝ (Fin 2) | |x 0 - c₀| < R ∧ |x 1| < R},
    fun _ hx ↦ mem_boxSet2D_iff.mpr ⟨hx.1.le, hx.2.le⟩,
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const).abs
      continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.abs continuous_const),
    ⟨h0, h1⟩⟩

/-- Vertical line segment `{γ : γ 0 = c₀ ∧ |γ 1| ≤ Rb}` in `EuclideanSpace ℝ (Fin 2)`. -/
def segSet2D (c₀ Rb : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {γ | γ 0 = c₀ ∧ |γ 1| ≤ Rb}

theorem segSet2D_def (c₀ Rb : ℝ) : segSet2D c₀ Rb = {γ | γ 0 = c₀ ∧ |γ 1| ≤ Rb} := by rfl

@[simp]
theorem mem_segSet2D_iff {c₀ Rb : ℝ} {γ : EuclideanSpace ℝ (Fin 2)} :
    γ ∈ segSet2D c₀ Rb ↔ γ 0 = c₀ ∧ |γ 1| ≤ Rb := by rfl

/-- Closedness of `segSet2D c₀ Rb`. -/
theorem segSet2D_isClosed (c₀ Rb : ℝ) : IsClosed (segSet2D c₀ Rb) :=
  (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).inter
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.abs continuous_const)

/-- Convexity of `segSet2D c₀ Rb`. -/
theorem segSet2D_convex (c₀ Rb : ℝ) : Convex ℝ (segSet2D c₀ Rb) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_segSet2D_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨by rw [hx.1, hy.1]; linear_combination c₀ * hab, ?_⟩
  calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
    _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * Rb + b * Rb := by gcongr; exacts [hx.2, hy.2]
    _ = Rb := by linear_combination Rb * hab

/-- Column-orthonormal basis matrix `Q = !![1; 0] ∈ ℝ^{2 × 1}`. -/
def ceQ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

theorem ceQ_def : ceQ = !![1; 0] := by rfl

/-- Rank-1 symmetric aligned negative-semidefinite Hessian `!![-1, 0; 0, 0]`. -/
def ceH : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 0]

theorem ceH_def : ceH = !![-1, 0; 0, 0] := by rfl

/-- Column orthonormality `ceQᵀ * ceQ = 1`. -/
theorem ceQ_transpose_mul_self : ceQᵀ * ceQ = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [ceQ_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Symmetry of `ceH`. -/
theorem ceH_isSymm : ceH.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ceH_def]

/-- Orthogonal-complement alignment `(1 - ceQ * ceQᵀ) * ceH = 0`. -/
theorem ceQ_align_ceH : (1 - ceQ * ceQᵀ) * ceH = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ceQ_def, ceH_def, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
      Function.swap, Matrix.vecHead]

/-- Reduced Hessian `ceQᵀ * ceH * ceQ = !![-1]`. -/
theorem ceQ_mul_ceH_mul_ceQ : ceQᵀ * ceH * ceQ = !![-1] := by
  ext i j; fin_cases i; fin_cases j; simp [ceQ_def, ceH_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Rank identity `ceH.rank = 1`. -/
theorem ceH_rank : ceH.rank = 1 := by
  have hle : ceH.rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    exact ⟨!![-1; 0], !![1, 0], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ceH_def, Matrix.mul_apply]⟩
  have hge : 1 ≤ ceH.rank := by
    by_contra hlt; have hzero : ceH.rank = 0 := by omega
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hzero
    have hv : (ceH.mulVecLin ![1, 0]) 0 = 0 :=
      congrFun (congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) ↦ f ![1, 0]) hzero) 0
    simp [Matrix.mulVec, dotProduct, ceH_def, Fin.sum_univ_two] at hv
  omega

/-- Positive definiteness of the 1-by-1 identity matrix `!![(1 : ℝ)]`. -/
theorem posDef_one_mat : (!![(1 : ℝ)]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hq : star x ⬝ᵥ !![(1 : ℝ)] *ᵥ x = (x 0) ^ 2 := by simp [dotProduct, Matrix.mulVec]; ring
  rw [hq]; exact sq_pos_of_ne_zero hx0

/-- Positive definiteness of the 1-by-1 matrix `!![(2 : ℝ)]`. -/
theorem posDef_two_mat : (!![(2 : ℝ)]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hq : star x ⬝ᵥ !![(2 : ℝ)] *ᵥ x = 2 * (x 0) ^ 2 := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hq]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx0)

/-- Assemble `AssHessian M μ Γ ceQ` when `Γ* = segSet2D c₀ Rb` and `hessMat = ceH` on `Γ*`. -/
theorem ce_assHessian_of {Θ B : Type*} {d L K r : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) [IsProbabilityMeasure μ]
    (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 2))) (c₀ Rb : ℝ) (hSmooth : AssSmoothJ M μ Γ Γ₀)
    (hstat : stationarySet M μ Γ = segSet2D c₀ Rb)
    (hhess : ∀ γ ∈ stationarySet M μ Γ, hessMat M μ γ = ceH) : AssHessian M μ Γ ceQ :=
  (assHessian_iff).mpr
    ⟨by rw [hstat]; exact segSet2D_isClosed c₀ Rb, by rw [hstat]; exact segSet2D_convex c₀ Rb,
      (continuousOn_popHessian_of_assSmoothJ M hSmooth).mono (assSmoothJ_iff.mp hSmooth).2.1,
      ⟨1, fun γ hγ ↦ by rw [hhess γ hγ, ceH_rank]⟩, ceQ_transpose_mul_self,
      fun γ hγ ↦ by rw [hhess γ hγ, ceQ_mul_ceH_mul_ceQ]; simpa using posDef_one_mat⟩

end TwoDimLinear

/-! ### 3. Observation Measurability and Averaging Helpers -/

section PerturbObsHelpers

/-- Componentwise measurability criterion for `PerturbTrainingObs`-valued maps. -/
theorem measurable_perturbObs {α : Type*} [MeasurableSpace α] {d L K r : ℕ}
    {f : α → PerturbTrainingObs d L K r}
    (hseq : ∀ t j, Measurable (fun a ↦ (f a).seq t j))
    (hlat : ∀ k t j, Measurable (fun a ↦ (f a).latent k t j))
    (htlat : ∀ k t j, Measurable (fun a ↦ (f a).tildeLatent k t j))
    (htnoise : ∀ k t j, Measurable (fun a ↦ (f a).tildeNoise k t j)) : Measurable f := by
  rw [measurable_iff_comap_le]
  have hcomp : PerturbTrainingObs.toProd ∘ f = fun a ↦
      ((f a).seq, (f a).latent, (f a).tildeLatent, (f a).tildeNoise) :=
    funext fun a ↦ PerturbTrainingObs.toProd_def (f a)
  have hprod : Measurable (PerturbTrainingObs.toProd ∘ f) := by
    rw [hcomp]
    exact (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ hseq t j).prodMk
      ((measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦
        measurable_pi_iff.mpr fun j ↦ hlat k t j).prodMk
      ((measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦
        measurable_pi_iff.mpr fun j ↦ htlat k t j).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦
        measurable_pi_iff.mpr fun j ↦ htnoise k t j)))
  change MeasurableSpace.comap f
    (MeasurableSpace.comap (@PerturbTrainingObs.toProd d L K r) inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]; exact hprod

/-- Measurability of observed sequence entry `z ↦ z.seq t j`. -/
theorem measurable_obs_seq {d L K r : ℕ} (t : Fin L) (j : Fin d) :
    Measurable (fun z : PerturbTrainingObs d L K r ↦ z.seq t j) := by
  have _ : Measurable (@PerturbTrainingObs.toProd d L K r) := comap_measurable _
  have heq : (fun z : PerturbTrainingObs d L K r ↦ z.seq t j) =
      fun z ↦ z.toProd.1 t j := funext fun z ↦ by rw [PerturbTrainingObs.toProd_def]
  rw [heq]; fun_prop

/-- Measurability of auxiliary noise entry `z ↦ z.tildeNoise k t j`. -/
theorem measurable_obs_tildeNoise {d L K r : ℕ} (k : Fin K) (t : Fin L) (j : Fin d) :
    Measurable (fun z : PerturbTrainingObs d L K r ↦ z.tildeNoise k t j) := by
  have _ : Measurable (@PerturbTrainingObs.toProd d L K r) := comap_measurable _
  have heq : (fun z : PerturbTrainingObs d L K r ↦ z.tildeNoise k t j) =
      fun z ↦ z.toProd.2.2.2 k t j := funext fun z ↦ by rw [PerturbTrainingObs.toProd_def]
  rw [heq]; fun_prop

/-- Difference `obs.seq 1 j - obs.tildeNoise 0 1 j` entering two-step score differentials. -/
def obsD {d : ℕ} (obs : PerturbTrainingObs d 2 1 1) (j : Fin d) : ℝ :=
  obs.seq 1 j - obs.tildeNoise 0 1 j

theorem obsD_def {d : ℕ} (obs : PerturbTrainingObs d 2 1 1) (j : Fin d) :
    obsD obs j = obs.seq 1 j - obs.tildeNoise 0 1 j := by rfl

/-- Measurability of `obs ↦ obsD obs j`. -/
theorem measurable_obsD {d : ℕ} (j : Fin d) :
    Measurable (fun obs : PerturbTrainingObs d 2 1 1 ↦ obsD obs j) := by
  simp_rw [obsD_def]
  exact (measurable_obs_seq 1 j).sub (measurable_obs_tildeNoise 0 1 j)

/-- Sample-average vector identity `(n : ℝ)⁻¹ • ∑ i, ![f i, g i] = ![avg f, avg g]`. -/
theorem inv_nsmul_sum_toLp2 {n : ℕ} (f g : Fin n → ℝ) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 ![f i, g i] =
      WithLp.toLp 2 ![(n : ℝ)⁻¹ * ∑ i, f i, (n : ℝ)⁻¹ * ∑ i, g i] := by
  ext j; simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases j <;> simp

end PerturbObsHelpers

/-! ### 4. Gaussian Sample-Mean Distribution and Tail Lemmas -/

section GaussianSampleMean

/-- Sample mean `(n : ℝ)⁻¹ * ∑ i : Fin n, X i.1 ω` of a stochastic sequence `X`. -/
def xBar {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, X i.1 ω

theorem xBar_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    xBar X n ω = (n : ℝ)⁻¹ * ∑ i : Fin n, X i.1 ω := by rfl

/-- Measurability of `xBar X n`. -/
theorem measurable_xBar {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (xBar X n) := by
  rw [show xBar X n = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i.1 ω from
    funext fun ω ↦ xBar_def X n ω]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ hX i.1)

private lemma hasLaw_finset_sum_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (s : Finset ℕ) : HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal 0 (s.card : ℝ≥0)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨aemeasurable_const, by simp [gaussianReal_zero_var, Measure.map_const]⟩
  | insert a s ha ih =>
    have hsum_fn : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by ext ω; simp [Finset.sum_apply]
    have hind : IndepFun (X a) (fun ω ↦ ∑ i ∈ s, X i ω) P := by
      rw [hsum_fn]; exact (hindep.indepFun_finsetSum_of_notMem hX_meas ha).symm
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind (hX a) ih
    have heq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) = fun ω ↦ X a ω + ∑ i ∈ s, X i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [heq, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm (s.card : ℝ≥0) 1]
    refine ⟨((hX_meas a).add (Finset.measurable_sum s fun i _ ↦ hX_meas i)).aemeasurable, ?_⟩
    rw [zero_add] at hsum; convert hsum using 2

/-- Exact standard Gaussian law `𝒩(0, 1)` of `√n * xBar X n` for i.i.d. `𝒩(0, 1)` terms. -/
theorem hasLaw_sqrt_mul_xBar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ √(n : ℝ) * xBar X n ω) (gaussianReal 0 1) P := by
  have hsum := hasLaw_finset_sum_gaussianReal hindep hX_meas hX (Finset.range n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : (fun ω ↦ √(n : ℝ) * xBar X n ω) =
      fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω := by
    ext ω; rw [xBar_def, ← Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n]
    have hmul : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hn_pos.le, mul_inv]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
    rw [← mul_assoc, hmul]
  rw [heq]; have hscaled := gaussianReal_const_mul hsum (√(n : ℝ))⁻¹
  have hv : NNReal.mk (((√(n : ℝ))⁻¹) ^ 2) (sq_nonneg _) * (Finset.range n).card = 1 := by
    apply NNReal.coe_injective; simp only [NNReal.coe_mul, NNReal.coe_mk, Finset.card_range,
      NNReal.coe_natCast, NNReal.coe_one, inv_pow, Real.sq_sqrt hn_pos.le]
    exact inv_mul_cancel₀ hn_pos.ne'
  rwa [hv, mul_zero] at hscaled

/-- First-moment bound `∫ x, |x| ∂gaussianReal 0 1 ≤ 1`. -/
theorem integral_abs_gaussianReal_le_one : ∫ x : ℝ, |x| ∂gaussianReal 0 1 ≤ 1 := by
  have h1 : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).norm
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal 2).integrable_sq
  have hsq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hv
    norm_num at hv; exact hv
  have hint : ∫ x : ℝ, (x ^ 2 + 1) / 2 ∂gaussianReal 0 1 = 1 := by
    rw [integral_div, integral_add h2 (integrable_const _), hsq, integral_const, probReal_univ]
    norm_num
  refine (integral_mono h1 ((h2.add (integrable_const _)).div_const 2) fun x ↦ ?_).trans_eq hint
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Uniform Markov tail bound on `P(|√n * xBar X n| ≥ t)`. -/
theorem probReal_abs_xBar_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ √(n : ℝ) * |xBar X n ω|} ≤ (∫ x : ℝ, |x| ∂gaussianReal 0 1) / t := by
  have hint : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).norm
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlaw := hasLaw_sqrt_mul_xBar hindep hX_meas hX hn
  have hev : {ω | t ≤ √(n : ℝ) * |xBar X n ω|} = {ω | t ≤ |√(n : ℝ) * xBar X n ω|} := by
    ext ω; simp [abs_mul, abs_of_nonneg hsqrt_pos.le]
  rw [hev, hlaw.measureReal_eq (measurableSet_le measurable_const continuous_abs.measurable)]
  exact (le_div_iff₀' ht).mpr (MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) hint t)

/-- Convergence in probability `xBar X n →p 0`. -/
theorem tendsto_probReal_abs_xBar_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n ↦ P.real {ω | ε ≤ |xBar X n ω|}) atTop (𝓝 0) := by
  let I : ℝ := ∫ x : ℝ, |x| ∂gaussianReal 0 1
  have hle : ∀ n ≥ 1, P.real {ω | ε ≤ |xBar X n ω|} ≤ I / (ε * √(n : ℝ)) := fun n hn ↦ by
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hev : {ω | ε ≤ |xBar X n ω|} = {ω | √(n : ℝ) * ε ≤ √(n : ℝ) * |xBar X n ω|} := by
      ext ω; change (ε ≤ |xBar X n ω|) ↔ (√(n : ℝ) * ε ≤ √(n : ℝ) * |xBar X n ω|)
      exact (mul_le_mul_iff_right₀ hsqrt_pos).symm
    rw [hev, mul_comm (√(n : ℝ)) ε]
    exact probReal_abs_xBar_ge_le hindep hX_meas hX hn (mul_pos hε hsqrt_pos)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (eventually_atTop.mpr ⟨1, hle⟩)

/-- Exact probability of `√n * xBar X n ∈ [a, b]` for `n ≥ 1`. -/
theorem probReal_sqrt_mul_xBar_Icc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    P.real {ω | a ≤ √(n : ℝ) * xBar X n ω ∧ √(n : ℝ) * xBar X n ω ≤ b} =
      (gaussianReal 0 1).real (Set.Icc a b) :=
  (hasLaw_sqrt_mul_xBar hindep hX_meas hX hn).measureReal_eq measurableSet_Icc

end GaussianSampleMean

end Papers.arxiv_2605_13284
