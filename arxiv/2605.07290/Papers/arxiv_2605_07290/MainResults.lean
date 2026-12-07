module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masakazu Kato, Hiroyuki Takamura, Kyouhei
   Wakasa, "A revisit via slicing method on a quadratic semilinear wave equation in two space
   dimensions", arXiv:2605.07290 (v2), https://arxiv.org/abs/2605.07290. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07290.SlicingIteration

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Main Blow-Up Theorem, Lifespan Upper Bound, and Zero-Moment Remark for 2D Quadratic Waves

This module formalizes the main blow-up theorem, the `ℝ≥0∞`-valued lifespan
upper bound, the zero-0th-moment wave-like blow-up remark, and a concrete
smooth compactly supported non-vacuity witness from Kato–Takamura–Wakasa, "A revisit via slicing
method on a quadratic semilinear wave equation in two space dimensions" (`arXiv:2605.07290v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_07290.not_isQuadraticWaveSol_of_slicingFunctional_gt_one`: blow-up on
  `Σ_∞` whenever `I(r₀, t₀) > 1` by letting `j → ∞` in `limit_domain_estimate`.
* `Papers.arxiv_2605_07290.main_theorem`: non-existence of classical solutions beyond `C a(ε)`
  for `0 < ε ≤ ε₀`.
* `Papers.arxiv_2605_07290.main_theorem_and_lifespan_upper_bound` and
  `Papers.arxiv_2605_07290.lifespan_upper_bound`: `T(ε) ≤ ENNReal.ofReal (C a(ε))` in `ℝ≥0∞`
  with the same `ε₀` and `C`.
* `Papers.arxiv_2605_07290.remark_zero_moment_first_step`,
  `Papers.arxiv_2605_07290.remark_zero_moment_inductive_step`,
  `Papers.arxiv_2605_07290.remark_zero_moment_blowup_of_slicedDomain`, and
  `Papers.arxiv_2605_07290.remark_zero_moment_blowup`: non-logarithmic first-step bound and
  wave-like `T(ε) ≤ C ε⁻¹` blow-up under the `(t - r)^{-3/2}` linear lower bound.
* `Papers.arxiv_2605_07290.main_theorem_witness`: explicit smooth compactly supported
  non-vacuity witness via `ContDiffBump`.

## Source correspondence

* `Japan-Spain_KTW_arxiv_revised.tex` (`arXiv:2605.07290v2`):
  `\label{thm:main}`, `\label{a}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07290

open PlanarWave TauCeti MeasureTheory Metric Set Filter Topology
open scoped ENNReal

/-! ### Blow-up from the slicing functional on `Σ_∞` -/

section BlowupCriterion

private lemma exists_lt_const_mul_exp_two_pow_mul {A L : ℝ} (U : ℝ) (hA : 0 < A) (hL : 0 < L) :
    ∃ j : ℕ, U < A * Real.exp ((2 : ℝ) ^ j * L) := by
  have ht2 : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have ht : Tendsto (fun j : ℕ ↦ A * Real.exp ((2 : ℝ) ^ j * L)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (ht2.atTop_mul_const hL)).const_mul_atTop hA
  obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp ht (U + 1)).exists
  exact ⟨j, by linarith⟩

/-- If there exists `(r₀, t₀) ∈ Σ_∞` with `1 < I(r₀, t₀)`, then no classical solution of the 2D
quadratic wave IVP exists on `[0, T)`, by letting `j → ∞` in `limit_domain_estimate`. -/
theorem not_isQuadraticWaveSol_of_slicingFunctional_gt_one
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M B r₀ t₀ : ℝ}
    (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B) (hε : 0 < ε)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hlin : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * Real.sqrt (t' - r')) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0)
    (hp : (r₀, t₀) ∈ limitSlicedDomain M T) (hI : 1 < slicingFunctional B M ε r₀ t₀) :
    ¬ ∃ u, IsQuadraticWaveSol f g ε T u := by
  rintro ⟨u, hu⟩
  have hM_pos : 0 < M := by linarith
  have hp_mem := mem_limitSlicedDomain.mp hp
  rcases hp_mem with ⟨hr₀_pos, _, _, h2M_le, _⟩
  have htr_pos : 0 < t₀ - r₀ := by linarith
  have hadd_pos : 0 < t₀ + r₀ := by linarith
  have hE_pos : 0 < slicingConstE := slicingConstE_pos
  have hA_pos : 0 < (slicingConstE⁻¹ / Real.sqrt (t₀ + r₀)) *
      ((t₀ - r₀) / (2 * M)) ^ (-3 / 2 : ℝ) := by
    refine mul_pos (div_pos (inv_pos.mpr hE_pos) (Real.sqrt_pos.mpr hadd_pos)) ?_
    exact Real.rpow_pos_of_pos (div_pos htr_pos (by positivity)) _
  have hI_pos : 0 < slicingFunctional B M ε r₀ t₀ := zero_lt_one.trans hI
  have hlog_pos : 0 < Real.log (slicingFunctional B M ε r₀ t₀) := Real.log_pos hI
  obtain ⟨j, hj⟩ := exists_lt_const_mul_exp_two_pow_mul
    (TauCeti.sphericalMean (fun y ↦ u y t₀) r₀ 0) hA_pos hlog_pos
  have hle := limit_domain_estimate hk hkM hB hε hf hg hu hlin hp hI_pos j
  linarith

end BlowupCriterion

/-! ### Main blow-up theorem and lifespan upper bound (Theorem 2.1, Remark 2.1) -/

section MainTheorem

/-- Main blow-up theorem: for `f ∈ C_0^3(ℝ²)` and `g ∈ C_0^2(ℝ²)` with
`∫ g > 0`, there exist `ε₀ > 0` and `C > 0` such that no classical solution of the 2D quadratic
semilinear wave IVP exists on `[0, T)` whenever `0 < ε ≤ ε₀` and `C a(ε) < T`. -/
theorem main_theorem
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_reg : ContDiff ℝ 3 f) (hg_reg : ContDiff ℝ 2 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hg_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), g x) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ T : ℝ, C * lifespanScale ε < T →
      ¬ ∃ u, IsQuadraticWaveSol f g ε T u := by
  obtain ⟨k, hk, hsupp_f, hsupp_g⟩ := exists_radius_ge_one_of_hasCompactSupport hf_supp hg_supp
  obtain ⟨B, hB, M, hkM, hlin_base⟩ :=
    exists_linear_lower_bound hk hf_reg hg_reg hsupp_f hsupp_g hg_pos
  have hM_pos : 0 < M := by linarith
  have hM2 : 2 ≤ M := by linarith
  set B₁ : ℝ := Real.sqrt 2 * slicingConstD * B ^ 2 * slicingConstE / (256 * 9 * M ^ 2)
  have hD_pos : 0 < slicingConstD := slicingConstD_pos
  have hE_pos : 0 < slicingConstE := slicingConstE_pos
  have hB₁_pos : 0 < B₁ := by positivity
  set B₂ : ℝ := min 1 (Real.sqrt (B₁ / 4))
  have hB₂_pos : 0 < B₂ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hB₂_le_one : B₂ ≤ 1 := min_le_left _ _
  have hB₂_sq_le : 4 * B₂ ^ 2 ≤ B₁ := by
    have hle : B₂ ≤ Real.sqrt (B₁ / 4) := min_le_right _ _
    have hsq : B₂ ^ 2 ≤ B₁ / 4 := by
      calc B₂ ^ 2 ≤ Real.sqrt (B₁ / 4) ^ 2 := pow_le_pow_left₀ hB₂_pos.le hle 2
        _ = B₁ / 4 := Real.sq_sqrt (by positivity)
    linarith
  obtain ⟨ε₀, hε₀_pos, haε₀⟩ :=
    exists_lifespanScale_eq (show (0 : ℝ) < (8 * M) ^ 2 by positivity)
  refine ⟨ε₀, hε₀_pos, B₂⁻¹, inv_pos.mpr hB₂_pos, fun ε hε hε_le T hT ↦ ?_⟩
  set t₀ : ℝ := B₂⁻¹ * lifespanScale ε
  set r₀ : ℝ := t₀ / 2
  have ha_ge : (8 * M) ^ 2 ≤ lifespanScale ε := by
    rw [← haε₀]
    exact lifespanScale_antitone hε hε_le
  have hinv_ge_one : 1 ≤ B₂⁻¹ := (one_le_inv₀ hB₂_pos).mpr hB₂_le_one
  have ha_pos : 0 < lifespanScale ε := lifespanScale_pos hε
  have ha_le_t₀ : lifespanScale ε ≤ t₀ := le_mul_of_one_le_left ha_pos.le hinv_ge_one
  have ht₀_ge : (8 * M) ^ 2 ≤ t₀ := ha_ge.trans ha_le_t₀
  have ht₀_ge_4M : 4 * M ≤ t₀ := by nlinarith
  have ht₀_ge_one : 1 ≤ t₀ := by nlinarith
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hp_mem : (r₀, t₀) ∈ limitSlicedDomain M T := by
    rw [mem_limitSlicedDomain]
    refine ⟨hr₀_pos, ht₀_pos.le, hT, ?_, ?_⟩
    · dsimp only [r₀]; linarith
    · dsimp only [r₀]; linarith
  have hI_eq : slicingFunctional B M ε r₀ t₀ =
      B₁ * t₀ ^ 2 * ε ^ 2 * Real.log (t₀ / (4 * M)) := by
    rw [slicingFunctional_apply, firstIterConst_apply]
    have hdiff : t₀ - r₀ = t₀ / 2 := by dsimp only [r₀]; ring
    have hq : (t₀ - r₀) / (2 * M) = t₀ / (4 * M) := by rw [hdiff]; ring
    rw [hq]
    dsimp only [B₁]
    ring
  have hlog1 : Real.log ((t₀ + 1) / (8 * M)) ≤ Real.log (t₀ / (4 * M)) := by
    refine Real.log_le_log (by positivity) ?_
    calc (t₀ + 1) / (8 * M) ≤ (2 * t₀) / (8 * M) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = t₀ / (4 * M) := by ring
  have hlog2 : (1 / 2 : ℝ) * Real.log (t₀ + 1) ≤ Real.log ((t₀ + 1) / (8 * M)) := by
    have hsq_le : t₀ + 1 ≤ ((t₀ + 1) / (8 * M)) ^ 2 := by
      have h8M2 : (8 * M) ^ 2 ≤ t₀ + 1 := by linarith
      have hdiv : 1 ≤ (t₀ + 1) / (8 * M) ^ 2 := (one_le_div (by positivity)).mpr h8M2
      calc t₀ + 1 = (t₀ + 1) * 1 := (mul_one _).symm
        _ ≤ (t₀ + 1) * ((t₀ + 1) / (8 * M) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((t₀ + 1) / (8 * M)) ^ 2 := by ring
    have hlog_sq : Real.log (t₀ + 1) ≤ Real.log (((t₀ + 1) / (8 * M)) ^ 2) :=
      Real.log_le_log (by positivity) hsq_le
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
    linarith
  have hlog_ge : (1 / 2 : ℝ) * Real.log (t₀ + 1) ≤ Real.log (t₀ / (4 * M)) := hlog2.trans hlog1
  have hB₂t₀ : B₂ * t₀ = lifespanScale ε := by
    dsimp only [t₀]
    rw [← mul_assoc, mul_inv_cancel₀ hB₂_pos.ne', one_mul]
  have hspec : lifespanScale ε ^ 2 * ε ^ 2 * Real.log (1 + lifespanScale ε) = 1 :=
    lifespanScale_spec hε
  have hlog_add : Real.log (1 + lifespanScale ε) ≤ Real.log (t₀ + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hI_ge_two : 2 ≤ slicingFunctional B M ε r₀ t₀ := by
    calc (2 : ℝ) = 2 * (lifespanScale ε ^ 2 * ε ^ 2 * Real.log (1 + lifespanScale ε)) := by
          rw [hspec, mul_one]
      _ ≤ 2 * (lifespanScale ε ^ 2 * ε ^ 2 * Real.log (t₀ + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact mul_le_mul_of_nonneg_left hlog_add (by positivity)
      _ = 2 * B₂ ^ 2 * t₀ ^ 2 * ε ^ 2 * Real.log (t₀ + 1) := by
          rw [← hB₂t₀, mul_pow]; ring
      _ = (4 * B₂ ^ 2) * (1 / 2 : ℝ) * t₀ ^ 2 * ε ^ 2 * Real.log (t₀ + 1) := by ring
      _ ≤ B₁ * (1 / 2 : ℝ) * t₀ ^ 2 * ε ^ 2 * Real.log (t₀ + 1) := by
          have hlog_nn : 0 ≤ Real.log (t₀ + 1) := Real.log_nonneg (by linarith)
          gcongr
      _ = B₁ * t₀ ^ 2 * ε ^ 2 * ((1 / 2 : ℝ) * Real.log (t₀ + 1)) := by ring
      _ ≤ B₁ * t₀ ^ 2 * ε ^ 2 * Real.log (t₀ / (4 * M)) := by
          gcongr
      _ = slicingFunctional B M ε r₀ t₀ := hI_eq.symm
  have hlin_T : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * Real.sqrt (t' - r')) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0 := by
    intro r' t' hp'
    rw [mem_slicedDomain, slicer_zero, one_mul] at hp'
    exact hlin_base r' t' hp'.2.2.2.1 hp'.2.2.2.2
  exact not_isQuadraticWaveSol_of_slicingFunctional_gt_one hk hkM hB hε hf_reg hg_reg hlin_T
    hp_mem (by linarith)

/-- Combined blow-up and lifespan upper bound: the non-existence threshold and `ℝ≥0∞` lifespan
upper bound `lifespan f g ε ≤ ENNReal.ofReal (C * lifespanScale ε)` hold with the same `ε₀ > 0`
and `C > 0`. -/
theorem main_theorem_and_lifespan_upper_bound
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_reg : ContDiff ℝ 3 f) (hg_reg : ContDiff ℝ 2 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hg_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), g x) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ T : ℝ, C * lifespanScale ε < T → ¬ ∃ u, IsQuadraticWaveSol f g ε T u) ∧
        lifespan f g ε ≤ ENNReal.ofReal (C * lifespanScale ε) := by
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ := main_theorem hf_reg hg_reg hf_supp hg_supp hg_pos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε hε_le ↦ ?_⟩
  have hno := hmain ε hε hε_le
  exact ⟨hno, lifespan_le_of_forall_not_exists hno⟩

/-- Upper bound `lifespan f g ε ≤ ENNReal.ofReal (C * lifespanScale ε)` in `ℝ≥0∞` on the lifespan
of classical solutions to the 2D quadratic semilinear wave IVP for `0 < ε ≤ ε₀`. -/
theorem lifespan_upper_bound
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_reg : ContDiff ℝ 3 f) (hg_reg : ContDiff ℝ 2 g)
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g)
    (hg_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), g x) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      lifespan f g ε ≤ ENNReal.ofReal (C * lifespanScale ε) := by
  obtain ⟨ε₀, hε₀, C, hC, hcomb⟩ :=
    main_theorem_and_lifespan_upper_bound hf_reg hg_reg hf_supp hg_supp hg_pos
  exact ⟨ε₀, hε₀, C, hC, fun ε hε hε_le ↦ (hcomb ε hε hε_le).2⟩

end MainTheorem

/-! ### Remark 2.2: zero 0th moment case and wave-like lifespan `T(ε) ≤ C ε⁻¹` -/

section ZeroMomentRemark

private lemma zero_moment_beta_integral_eq {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) :
    ∫ β in a..y, (y - β) / β ^ 3 = (y - a) ^ 2 / (2 * a ^ 2 * y) := by
  have hy_pos : 0 < y := ha.trans_le hy
  let F : ℝ → ℝ := fun x ↦ (2 * x - y) / (2 * x ^ 2)
  have hderiv : ∀ β ∈ Set.uIcc a y, HasDerivAt F ((y - β) / β ^ 3) β := by
    intro β hβ
    have hβ_pos : 0 < β := ha.trans_le ((Set.uIcc_of_le hy).subset hβ).1
    have hu : HasDerivAt (fun x : ℝ ↦ 2 * x - y) 2 β := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) β := (hasDerivAt_id' β).const_mul 2
      have h2 := h1.sub (hasDerivAt_const β y)
      convert h2 using 1
      ring
    have hv : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (2 * (2 * β ^ 1)) β :=
      (hasDerivAt_pow 2 β).const_mul 2
    have hd := hu.div hv (by positivity)
    convert hd using 1
    field_simp [hβ_pos.ne']
    ring
  have hcont : ContinuousOn (fun β : ℝ ↦ (y - β) / β ^ 3) (Set.uIcc a y) :=
    (continuous_const.sub continuous_id).continuousOn.div ((continuous_pow 3).continuousOn)
      fun β hβ ↦ pow_ne_zero 3 (ha.trans_le ((Set.uIcc_of_le hy).subset hβ).1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  field_simp [ha.ne', hy_pos.ne']
  ring

private lemma zero_moment_beta_integral_ge {M y : ℝ} (hM : 0 < M) (hy : slicer 1 * M ≤ y) :
    y / (18 * M ^ 2) ≤ ∫ β in (slicer 0 * M)..y, (y - β) / β ^ 3 := by
  have hl0 : slicer 0 = 1 := slicer_zero
  have hl1 : slicer 1 = 3 / 2 := by rw [slicer_succ, slicer_zero]; norm_num
  have ha : 0 < slicer 0 * M := by rw [hl0, one_mul]; exact hM
  have hay : slicer 0 * M ≤ y := by
    have : (3 / 2 : ℝ) * M ≤ y := by rwa [hl1] at hy
    rw [hl0, one_mul]; linarith
  rw [zero_moment_beta_integral_eq ha hay, hl0, one_mul]
  have hy_pos : 0 < y := ha.trans_le hay
  have hy3 : y / 3 ≤ y - M := by
    have : (3 / 2 : ℝ) * M ≤ y := by rwa [hl1] at hy
    linarith
  have hsq : (y / 3) ^ 2 ≤ (y - M) ^ 2 := pow_le_pow_left₀ (by positivity) hy3 2
  calc y / (18 * M ^ 2) = (y / 3) ^ 2 / (2 * M ^ 2 * y) := by
        field_simp [hM.ne', hy_pos.ne']; ring
    _ ≤ (y - M) ^ 2 / (2 * M ^ 2 * y) :=
        div_le_div_of_nonneg_right hsq (by positivity)

private lemma inner_inv_integral_ge_of_nonneg {y β : ℝ} (hy : 0 < y) (hβ0 : 0 ≤ β) (hβy : β ≤ y) :
    (y - β) / (3 * y) ≤ ∫ α in (2 * y + β)..(3 * y), α⁻¹ := by
  have hlow_pos : 0 < 2 * y + β := by linarith
  have hle : 2 * y + β ≤ 3 * y := by linarith
  have hcont : ContinuousOn (fun α : ℝ ↦ α⁻¹) (Set.Icc (2 * y + β) (3 * y)) :=
    continuousOn_inv₀.mono fun α hα ↦ (hlow_pos.trans_le hα.1).ne'
  have hmono : ∫ _α in (2 * y + β)..(3 * y), (3 * y)⁻¹ ≤ ∫ α in (2 * y + β)..(3 * y), α⁻¹ :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc hle) fun α hα ↦ inv_anti₀ (hlow_pos.trans_le hα.1) hα.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (show (y - β) / (3 * y) = (3 * y - (2 * y + β)) * (3 * y)⁻¹ by ring).trans_le hmono

/-- First iteration step without logarithmic loss: under the stronger linear decay lower bound
`ũ⁰(r', t') ≥ B / (√(t' + r') (t' - r')^{3/2})` on `Σ₀`, substituting `ũ ≥ ε ũ⁰` into the
slicing frame at `j = 0` yields a pure power lower bound on `Σ₁` with no `log` factor. -/
theorem remark_zero_moment_first_step
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M B r t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B) (hε : 0 < ε)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (hu : IsQuadraticWaveSol f g ε T u)
    (hlin : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * (t' - r') ^ (3 / 2 : ℝ)) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0)
    (hp : (r, t) ∈ slicedDomain M T 1) :
    ((Real.sqrt 2 * slicingConstD * B ^ 2 * ε ^ 2) /
        (54 * M ^ 2 * Real.sqrt (t + r))) * Real.sqrt (t - r) ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hM2 : 2 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hp0 : (r, t) ∈ slicedDomain M T 0 := slicedDomain_succ_subset hM_pos.le 0 hp
  have hp1_mem := mem_slicedDomain.mp hp
  rcases hp1_mem with ⟨hr_pos, ht0, htT, hl1_le, htr_le_r⟩
  have hl0 : slicer 0 = 1 := slicer_zero
  have hl1 : slicer 1 = 3 / 2 := by rw [slicer_succ, slicer_zero]; norm_num
  have hl0M_pos : 0 < slicer 0 * M := by rw [hl0, one_mul]; exact hM_pos
  have hk_le_l0M : k ≤ slicer 0 * M := by rw [hl0]; linarith
  have htr_pos : 0 < t - r := by
    have : (3 / 2 : ℝ) * M ≤ t - r := by rwa [hl1] at hl1_le
    linarith
  have hadd_pos : 0 < t + r := by linarith
  have h3tr_le : 3 * (t - r) ≤ t + r := by linarith
  have hlin_rt : 0 ≤ TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 := by
    have := hlin r t hp0
    exact (div_nonneg hB.le (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg htr_pos.le _))).trans this
  have hframe := slicing_frame_ineq hk hkM hε hf hg hu hlin_rt hp0
  let Φ : ℝ × ℝ → ℝ := fun p ↦ TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 (t + r) ×ˢ Set.Icc 0 t) :=
    (continuousOn_sphericalMean_of_isQuadraticWaveSol hu htT).pow 2
  let G : ℝ → ℝ → ℝ := fun α β ↦ Real.sqrt (α - β) * Φ ((α - β) / 2, (α + β) / 2)
  let Rect : Set (ℝ × ℝ) :=
    Set.Icc (2 * (t - r) + slicer 0 * M) (3 * (t - r)) ×ˢ Set.Icc (slicer 0 * M) (t - r)
  have hG_cont : ContinuousOn (Function.uncurry G) Rect := by
    have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.1 - q.2) / 2, (q.1 + q.2) / 2)) Rect :=
      (((continuous_fst.sub continuous_snd).div_const 2).prodMk
        ((continuous_fst.add continuous_snd).div_const 2)).continuousOn
    refine (Real.continuous_sqrt.comp (continuous_fst.sub continuous_snd)).continuousOn.mul
      (hΦ_cont.comp hmap fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦ ?_)
    exact ⟨⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1, h3tr_le]⟩,
      ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2, htr_le_r]⟩⟩
  have hlow_map : MapsTo (fun β : ℝ ↦ 2 * (t - r) + β) (Set.Icc (slicer 0 * M) (t - r))
      (Set.Icc (2 * (t - r) + slicer 0 * M) (3 * (t - r))) :=
    fun β hβ ↦ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have h0_le : slicer 0 * M ≤ t - r := (mem_slicedDomain.mp hp0).2.2.2.1
  have hH_cont : ContinuousOn (fun β ↦ ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β)
      (Set.Icc (slicer 0 * M) (t - r)) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hG_cont
      (continuous_const.add continuous_id).continuousOn continuousOn_const hlow_map
      fun _ _ ↦ ⟨by linarith [h0_le], le_rfl⟩
  let L_inner : ℝ → ℝ := fun β ↦
    (Real.sqrt 2 / (3 * Real.sqrt (t - r))) * (B ^ 2 * ε ^ 2 * ((t - r - β) / β ^ 3))
  have hL_cont : ContinuousOn L_inner (Set.Icc (slicer 0 * M) (t - r)) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact (continuous_const.sub continuous_id).continuousOn.div (continuous_pow 3).continuousOn
      fun β hβ ↦ pow_ne_zero 3 (hl0M_pos.trans_le hβ.1).ne'
  have houter_ge : ∫ β in (slicer 0 * M)..(t - r), L_inner β ≤
      ∫ β in (slicer 0 * M)..(t - r), ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β := by
    refine intervalIntegral.integral_mono_on h0_le (hL_cont.intervalIntegrable_of_Icc h0_le)
      (hH_cont.intervalIntegrable_of_Icc h0_le) fun β hβ ↦ ?_
    have hβ_pos : 0 < β := hl0M_pos.trans_le hβ.1
    have hα_le : 2 * (t - r) + β ≤ 3 * (t - r) := by linarith [hβ.2]
    have hα_pos : ∀ α ∈ Set.Icc (2 * (t - r) + β) (3 * (t - r)), 0 < α :=
      fun α hα ↦ by linarith [hα.1]
    have hlow_int : IntervalIntegrable
        (fun α : ℝ ↦ (Real.sqrt (2 * (t - r)) * (B ^ 2 * ε ^ 2 / β ^ 3)) * α⁻¹)
        volume (2 * (t - r) + β) (3 * (t - r)) :=
      ((continuousOn_inv₀.mono fun α hα ↦ (hα_pos α hα).ne').const_mul
        _).intervalIntegrable_of_Icc hα_le
    have hG_slice : IntervalIntegrable (fun α ↦ G α β) volume (2 * (t - r) + β) (3 * (t - r)) :=
      intervalIntegral.intervalIntegrable_slice_left hG_cont (hlow_map hβ)
        ⟨by linarith [h0_le], le_rfl⟩ hβ
    have hinner_pt : ∫ α in (2 * (t - r) + β)..(3 * (t - r)),
          (Real.sqrt (2 * (t - r)) * (B ^ 2 * ε ^ 2 / β ^ 3)) * α⁻¹ ≤
        ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β := by
      refine intervalIntegral.integral_mono_on hα_le hlow_int hG_slice fun α hα ↦ ?_
      have hα_pos' : 0 < α := hα_pos α hα
      have hmem0 : ((α - β) / 2, (α + β) / 2) ∈ slicedDomain M T 0 := by
        rw [mem_slicedDomain]
        refine ⟨by linarith [hα.1], by linarith [hα.1, hβ_pos], ?_,
          by linarith [hβ.1], by linarith [hα.1, hβ.2]⟩
        linarith [hα.2, hβ.2, htr_le_r]
      have hlin_pt := hlin ((α - β) / 2) ((α + β) / 2) hmem0
      have hsum : (α + β) / 2 + (α - β) / 2 = α := by ring
      have hdiff : (α + β) / 2 - (α - β) / 2 = β := by ring
      rw [hsum, hdiff] at hlin_pt
      have htriv := trivial_linear_lower_bound hk hf hg hu
        (by rw [hdiff]; exact hk_le_l0M.trans hβ.1)
        (by linarith [hα.1, hβ.2])
        ⟨by linarith [hα.1, hβ_pos], by linarith [hα.2, hβ.2, htr_le_r, htT]⟩
      have hu_ge : ε * (B / (Real.sqrt α * β ^ (3 / 2 : ℝ))) ≤
          TauCeti.sphericalMean (fun y ↦ u y ((α + β) / 2)) ((α - β) / 2) 0 :=
        (mul_le_mul_of_nonneg_left hlin_pt hε.le).trans htriv
      have hβ3 : (β ^ (3 / 2 : ℝ)) ^ 2 = β ^ 3 := by
        rw [← Real.rpow_mul_natCast hβ_pos.le]
        norm_num
      have hsq_eq : (ε * (B / (Real.sqrt α * β ^ (3 / 2 : ℝ)))) ^ 2 =
          (B ^ 2 * ε ^ 2 / β ^ 3) * α⁻¹ := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hα_pos'.le, hβ3]
        field_simp [hα_pos'.ne', hβ_pos.ne']
      have hΦ_ge : (B ^ 2 * ε ^ 2 / β ^ 3) * α⁻¹ ≤ Φ ((α - β) / 2, (α + β) / 2) := by
        rw [← hsq_eq]
        exact pow_le_pow_left₀ (by positivity) hu_ge 2
      have hsqrt_ge : Real.sqrt (2 * (t - r)) ≤ Real.sqrt (α - β) :=
        Real.sqrt_le_sqrt (by linarith [hα.1])
      calc (Real.sqrt (2 * (t - r)) * (B ^ 2 * ε ^ 2 / β ^ 3)) * α⁻¹
          = Real.sqrt (2 * (t - r)) * ((B ^ 2 * ε ^ 2 / β ^ 3) * α⁻¹) := by ring
        _ ≤ Real.sqrt (α - β) * Φ ((α - β) / 2, (α + β) / 2) :=
            mul_le_mul hsqrt_ge hΦ_ge (by positivity) (Real.sqrt_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hinner_pt
    have hinv := inner_inv_integral_ge_of_nonneg htr_pos hβ_pos.le hβ.2
    have hstep : L_inner β ≤ (Real.sqrt (2 * (t - r)) * (B ^ 2 * ε ^ 2 / β ^ 3)) *
        ∫ α in (2 * (t - r) + β)..(3 * (t - r)), α⁻¹ := by
      have h1 : L_inner β =
          (Real.sqrt (2 * (t - r)) * (B ^ 2 * ε ^ 2 / β ^ 3)) * ((t - r - β) / (3 * (t - r))) := by
        dsimp only [L_inner]
        have hsqrt2 : Real.sqrt (2 * (t - r)) = Real.sqrt 2 * Real.sqrt (t - r) :=
          Real.sqrt_mul zero_le_two (t - r)
        have hsr : Real.sqrt (t - r) ≠ 0 := (Real.sqrt_pos.mpr htr_pos).ne'
        have hsq : Real.sqrt (t - r) ^ 2 = t - r := Real.sq_sqrt htr_pos.le
        rw [hsqrt2]
        field_simp [htr_pos.ne', hsr, hβ_pos.ne']
        rw [hsq]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    exact hstep.trans hinner_pt
  have hL_pull : ∫ β in (slicer 0 * M)..(t - r), L_inner β =
      (Real.sqrt 2 * B ^ 2 * ε ^ 2 / (3 * Real.sqrt (t - r))) *
        ∫ β in (slicer 0 * M)..(t - r), (t - r - β) / β ^ 3 := by
    have hfun : L_inner = fun β ↦
        (Real.sqrt 2 * B ^ 2 * ε ^ 2 / (3 * Real.sqrt (t - r))) * ((t - r - β) / β ^ 3) := by
      ext β; dsimp only [L_inner]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hbeta := zero_moment_beta_integral_ge hM_pos hl1_le
  have hD_pos : 0 < slicingConstD := slicingConstD_pos
  have hsr : Real.sqrt (t - r) ≠ 0 := (Real.sqrt_pos.mpr htr_pos).ne'
  have hsq : Real.sqrt (t - r) ^ 2 = t - r := Real.sq_sqrt htr_pos.le
  have halg : ((Real.sqrt 2 * slicingConstD * B ^ 2 * ε ^ 2) /
        (54 * M ^ 2 * Real.sqrt (t + r))) * Real.sqrt (t - r) =
      (slicingConstD / Real.sqrt (t + r)) *
        ((Real.sqrt 2 * B ^ 2 * ε ^ 2 / (3 * Real.sqrt (t - r))) *
          ((t - r) / (18 * M ^ 2))) := by
    field_simp [hsr, hM_pos.ne', (Real.sqrt_pos.mpr hadd_pos).ne']
    rw [hsq]
    ring
  calc ((Real.sqrt 2 * slicingConstD * B ^ 2 * ε ^ 2) /
          (54 * M ^ 2 * Real.sqrt (t + r))) * Real.sqrt (t - r)
      = (slicingConstD / Real.sqrt (t + r)) *
          ((Real.sqrt 2 * B ^ 2 * ε ^ 2 / (3 * Real.sqrt (t - r))) *
            ((t - r) / (18 * M ^ 2))) := halg
    _ ≤ (slicingConstD / Real.sqrt (t + r)) *
          ((Real.sqrt 2 * B ^ 2 * ε ^ 2 / (3 * Real.sqrt (t - r))) *
            ∫ β in (slicer 0 * M)..(t - r), (t - r - β) / β ^ 3) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbeta (by positivity))
          (by positivity)
    _ = (slicingConstD / Real.sqrt (t + r)) *
          ∫ β in (slicer 0 * M)..(t - r), L_inner β := by rw [← hL_pull]
    _ ≤ (slicingConstD / Real.sqrt (t + r)) *
          ∫ β in (slicer 0 * M)..(t - r),
            ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β :=
        mul_le_mul_of_nonneg_left houter_ge (by positivity)
    _ ≤ TauCeti.sphericalMean (fun y ↦ u y t) r 0 := hframe

/-- Inductive iteration in the zero-0th-moment case: starting from
`remark_zero_moment_first_step` and iterating `inductive_step_single` with logarithmic exponent
`b = 0` yields `(iterConst E C₁' j / √(t + r)) ((t - r) / (l_j M))^{a_j} ≤ ũ(r, t)` on `Σ_j`,
where `C₁' = (√2 D B² / (54 M²)) ε²`. -/
theorem remark_zero_moment_inductive_step
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M B r t : ℝ} {j : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B) (hε : 0 < ε)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (hu : IsQuadraticWaveSol f g ε T u)
    (hlin : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * (t' - r') ^ (3 / 2 : ℝ)) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0)
    (hj : 1 ≤ j) (hp : (r, t) ∈ slicedDomain M T j) :
    (iterConst slicingConstE ((Real.sqrt 2 * slicingConstD * B ^ 2 / (54 * M ^ 2)) * ε ^ 2) j /
        Real.sqrt (t + r)) * ((t - r) / (slicer j * M)) ^ iterExpA j ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  set C₁' : ℝ := (Real.sqrt 2 * slicingConstD * B ^ 2 / (54 * M ^ 2)) * ε ^ 2
  have hD_pos : 0 < slicingConstD := slicingConstD_pos
  have hM_pos : 0 < M := by linarith
  have hC₁'_pos : 0 < C₁' := by positivity
  revert r t
  induction j, hj using Nat.le_induction with
  | base =>
    intro r t hp
    rw [iterConst_one, iterExpA_one]
    have hstep1 := remark_zero_moment_first_step hk hkM hB hε hf hg hu hlin hp
    have htr_le : slicer 1 * M ≤ t - r := (mem_slicedDomain.mp hp).2.2.2.1
    have hl1 : slicer 1 = 3 / 2 := by rw [slicer_succ, slicer_zero]; norm_num
    have hl1M_ge : 1 ≤ slicer 1 * M := by rw [hl1]; linarith
    have htr_pos : 0 < t - r := by linarith
    have hrpow_le : ((t - r) / (slicer 1 * M)) ^ (1 / 2 : ℝ) ≤ Real.sqrt (t - r) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (div_le_self htr_pos.le hl1M_ge)
    have hpref_eq : C₁' / Real.sqrt (t + r) =
        (Real.sqrt 2 * slicingConstD * B ^ 2 * ε ^ 2) / (54 * M ^ 2 * Real.sqrt (t + r)) := by
      dsimp only [C₁']; ring
    rw [hpref_eq]
    calc ((Real.sqrt 2 * slicingConstD * B ^ 2 * ε ^ 2) / (54 * M ^ 2 * Real.sqrt (t + r))) *
          ((t - r) / (slicer 1 * M)) ^ (1 / 2 : ℝ)
        ≤ ((Real.sqrt 2 * slicingConstD * B ^ 2 * ε ^ 2) / (54 * M ^ 2 * Real.sqrt (t + r))) *
            Real.sqrt (t - r) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ TauCeti.sphericalMean (fun y ↦ u y t) r 0 := hstep1
  | succ m hm ih =>
    intro r t hp
    have hp0 : (r, t) ∈ slicedDomain M T 0 :=
      slicedDomain_antitone hM_pos.le (Nat.zero_le (m + 1)) hp
    have htr_pos : 0 < t - r := by
      have : slicer 0 * M ≤ t - r := (mem_slicedDomain.mp hp0).2.2.2.1
      rw [slicer_zero, one_mul] at this
      linarith
    have hlin0 : 0 ≤ TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 :=
      (div_nonneg hB.le (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg htr_pos.le _))).trans (hlin r t hp0)
    have ha_nn : 0 ≤ iterExpA m := by
      rw [iterExpA_def]
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
      linarith
    have hC_nn : 0 ≤ iterConst slicingConstE C₁' m :=
      (iterConst_pos slicingConstE_pos hC₁'_pos hm).le
    have hIH : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T m →
        (iterConst slicingConstE C₁' m / Real.sqrt (t' + r')) *
          ((t' - r') / (slicer m * M)) ^ iterExpA m *
          (Real.log ((t' - r') / (slicer m * M))) ^ (0 : ℝ) ≤
          TauCeti.sphericalMean (fun y ↦ u y t') r' 0 := by
      intro r' t' hp'
      rw [Real.rpow_zero, mul_one]
      exact ih hp'
    have hstep := inductive_step_single hk hkM hε ha_nn le_rfl hC_nn hf hg hu hlin0 hIH hp
    rw [mul_zero, Real.rpow_zero, mul_one] at hstep
    rw [iterConst_succ slicingConstE C₁' hm, iterExpA_succ]
    have hljs1 : 1 ≤ slicer (m + 1) := slicer_ge_one (m + 1)
    have hljs_le : slicer (m + 1) * M ≤ t - r := (mem_slicedDomain.mp hp).2.2.2.1
    have hq_ge_one : 1 ≤ (t - r) / (slicer (m + 1) * M) :=
      (one_le_div (by positivity)).mpr hljs_le
    have hconst_le :
        (slicingConstE / 4 ^ m * iterConst slicingConstE C₁' m ^ 2) / Real.sqrt (t + r) ≤
          Real.sqrt 2 * slicingConstD * iterConst slicingConstE C₁' m ^ 2 /
            (2 ^ (2 * m + 5) * 3 * Real.sqrt (t + r)) := by
      have hp2 : (2 : ℝ) ^ (2 * m + 5) * 3 = 4 ^ m * (2 ^ 5 * 3) := by
        rw [pow_add, pow_mul]; norm_num; ring
      have hrew :
          Real.sqrt 2 * slicingConstD * iterConst slicingConstE C₁' m ^ 2 /
              (2 ^ (2 * m + 5) * 3 * Real.sqrt (t + r)) =
            ((Real.sqrt 2 * slicingConstD / (2 ^ 5 * 3)) / 4 ^ m *
              iterConst slicingConstE C₁' m ^ 2) / Real.sqrt (t + r) := by
        rw [hp2]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right slicingConstE_le_div (by positivity)) (sq_nonneg _))
        (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_right hconst_le
      (Real.rpow_nonneg (zero_le_one.trans hq_ge_one) _)).trans hstep

/-- Wave-like blow-up criterion on `slicedDomain`: there exist constants
`ε₀ > 0` and `C > 0` depending only on `k, M, B` (independent of `ε` and `T`) such that for
`0 < ε ≤ ε₀` and `C ε⁻¹ < T`, the `(t - r)^{-3/2}` linear lower bound on `Σ₀` prevents any
classical solution of the 2D quadratic wave IVP on `[0, T)`. -/
theorem remark_zero_moment_blowup_of_slicedDomain
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {k M B : ℝ}
    (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ T : ℝ,
      (∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
        B / (Real.sqrt (t' + r') * (t' - r') ^ (3 / 2 : ℝ)) ≤
          TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0) →
      C * ε⁻¹ < T → ¬ ∃ u, IsQuadraticWaveSol f g ε T u := by
  have hM_pos : 0 < M := by linarith
  have hD_pos : 0 < slicingConstD := slicingConstD_pos
  have hE_pos : 0 < slicingConstE := slicingConstE_pos
  set K : ℝ := slicingConstE * (Real.sqrt 2 * slicingConstD * B ^ 2 / (54 * M ^ 2)) / (256 * M ^ 2)
  have hK_pos : 0 < K := by positivity
  set C : ℝ := max (4 * M) (Real.sqrt (2 / K))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨1, zero_lt_one, C, hC_pos, fun ε hε hε1 T hlin hT ⟨u, hu⟩ ↦ ?_⟩
  set t₀ : ℝ := C * ε⁻¹
  set r₀ : ℝ := t₀ / 2
  have hinv_ge_one : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have h4M_le_C : 4 * M ≤ C := le_max_left _ _
  have ht₀_ge_4M : 4 * M ≤ t₀ := by
    calc 4 * M ≤ C := h4M_le_C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * ε⁻¹ := mul_le_mul_of_nonneg_left hinv_ge_one hC_pos.le
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hp_mem : (r₀, t₀) ∈ limitSlicedDomain M T := by
    rw [mem_limitSlicedDomain]
    refine ⟨hr₀_pos, ht₀_pos.le, hT, ?_, ?_⟩
    · dsimp only [r₀]; linarith
    · dsimp only [r₀]; linarith
  set C₁' : ℝ := (Real.sqrt 2 * slicingConstD * B ^ 2 / (54 * M ^ 2)) * ε ^ 2
  have hC₁'_pos : 0 < C₁' := by positivity
  set I' : ℝ := (slicingConstE * C₁' / 16) * ((t₀ - r₀) / (2 * M)) ^ 2
  have hI'_eq : I' = K * t₀ ^ 2 * ε ^ 2 := by
    dsimp only [I', K, C₁', r₀]
    ring
  have hC_sq_ge : 2 / K ≤ C ^ 2 := by
    have h1 : Real.sqrt (2 / K) ≤ C := le_max_right _ _
    calc 2 / K = Real.sqrt (2 / K) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hI'_ge_two : 2 ≤ I' := by
    rw [hI'_eq]
    calc (2 : ℝ) = K * (2 / K) := by field_simp [hK_pos.ne']
      _ ≤ K * C ^ 2 := mul_le_mul_of_nonneg_left hC_sq_ge hK_pos.le
      _ = K * (C * ε⁻¹) ^ 2 * ε ^ 2 := by field_simp [hε.ne']
      _ = K * t₀ ^ 2 * ε ^ 2 := rfl
  have hI'_pos : 0 < I' := by linarith
  have hlog_pos : 0 < Real.log I' := Real.log_pos (by linarith)
  have hq_ge_one : 1 ≤ (t₀ - r₀) / (2 * M) := by
    dsimp only [r₀]
    rw [one_le_div (by positivity)]
    linarith
  have hq_pos : 0 < (t₀ - r₀) / (2 * M) := zero_lt_one.trans_le hq_ge_one
  have hA_pos : 0 < (slicingConstE⁻¹ / Real.sqrt (t₀ + r₀)) *
      ((t₀ - r₀) / (2 * M)) ^ (-3 / 2 : ℝ) :=
    mul_pos (div_pos (inv_pos.mpr hE_pos) (Real.sqrt_pos.mpr (by linarith)))
      (Real.rpow_pos_of_pos hq_pos _)
  obtain ⟨j, hj⟩ := exists_lt_const_mul_exp_two_pow_mul
    (TauCeti.sphericalMean (fun y ↦ u y t₀) r₀ 0) hA_pos hlog_pos
  have hpj : (r₀, t₀) ∈ slicedDomain M T (j + 1) :=
    limitSlicedDomain_subset_slicedDomain hM_pos.le (j + 1) hp_mem
  have hind := remark_zero_moment_inductive_step hk hkM hB hε hf hg hu hlin
    (by omega : 1 ≤ j + 1) hpj
  have hljs_lt : slicer (j + 1) < 2 := slicer_lt_two (j + 1)
  have hljs_pos : 0 < slicer (j + 1) := zero_lt_one.trans_le (slicer_ge_one (j + 1))
  have htr0_nn : 0 ≤ t₀ - r₀ := by dsimp only [r₀]; linarith
  have hq_le : (t₀ - r₀) / (2 * M) ≤ (t₀ - r₀) / (slicer (j + 1) * M) :=
    div_le_div_of_nonneg_left htr0_nn (by positivity)
      (mul_le_mul_of_nonneg_right hljs_lt.le hM_pos.le)
  have hA_nn : 0 ≤ iterExpA (j + 1) := by
    rw [iterExpA_def]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ j + 1)
    linarith
  have hqa_le : ((t₀ - r₀) / (2 * M)) ^ iterExpA (j + 1) ≤
      ((t₀ - r₀) / (slicer (j + 1) * M)) ^ iterExpA (j + 1) :=
    Real.rpow_le_rpow hq_pos.le hq_le hA_nn
  have hC_ge := iterConst_ge hE_pos.le hC₁'_pos.le j
  have hC_id : slicingConstE ^ (2 ^ j - 1) * C₁' ^ (2 ^ j) / (4 : ℝ) ^ (2 ^ (j + 1)) =
      slicingConstE⁻¹ * (slicingConstE * C₁' / 16) ^ (2 ^ j) := by
    have h1 : slicingConstE ^ (2 ^ j) = slicingConstE * slicingConstE ^ (2 ^ j - 1) := by
      have hp2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      conv_lhs => rw [show 2 ^ j = 1 + (2 ^ j - 1) by omega, pow_add, pow_one]
    have h4 : (4 : ℝ) ^ (2 ^ (j + 1)) = (16 : ℝ) ^ (2 ^ j) := by rw [pow_succ', pow_mul]; norm_num
    rw [h4, div_pow, mul_pow slicingConstE C₁', h1]
    field_simp [hE_pos.ne']
  have hqa_split : ((t₀ - r₀) / (2 * M)) ^ iterExpA (j + 1) =
      ((t₀ - r₀) / (2 * M)) ^ (-3 / 2 : ℝ) * (((t₀ - r₀) / (2 * M)) ^ 2) ^ (2 ^ j) := by
    have hexp : iterExpA (j + 1) = (-3 / 2 : ℝ) + ((2 * 2 ^ j : ℕ) : ℝ) := by
      rw [iterExpA_def, pow_succ']; push_cast; ring
    rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast, pow_mul]
  have hexp_eq : Real.exp ((2 : ℝ) ^ j * Real.log I') = I' ^ (2 ^ j) := by
    rw [show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by norm_cast, Real.exp_nat_mul, Real.exp_log hI'_pos]
  have hCj_pos : 0 < iterConst slicingConstE C₁' (j + 1) :=
    iterConst_pos hE_pos hC₁'_pos (by omega)
  have hlow : (slicingConstE⁻¹ / Real.sqrt (t₀ + r₀)) *
        ((t₀ - r₀) / (2 * M)) ^ (-3 / 2 : ℝ) *
        Real.exp ((2 : ℝ) ^ j * Real.log I') ≤
      TauCeti.sphericalMean (fun y ↦ u y t₀) r₀ 0 := by
    rw [hexp_eq]
    calc (slicingConstE⁻¹ / Real.sqrt (t₀ + r₀)) * ((t₀ - r₀) / (2 * M)) ^ (-3 / 2 : ℝ) *
            I' ^ (2 ^ j)
        = ((slicingConstE⁻¹ * (slicingConstE * C₁' / 16) ^ (2 ^ j)) / Real.sqrt (t₀ + r₀)) *
            ((t₀ - r₀) / (2 * M)) ^ iterExpA (j + 1) := by
          dsimp only [I']; rw [mul_pow, hqa_split]; ring
      _ = ((slicingConstE ^ (2 ^ j - 1) * C₁' ^ (2 ^ j) / (4 : ℝ) ^ (2 ^ (j + 1))) /
            Real.sqrt (t₀ + r₀)) * ((t₀ - r₀) / (2 * M)) ^ iterExpA (j + 1) := by rw [hC_id]
      _ ≤ (iterConst slicingConstE C₁' (j + 1) / Real.sqrt (t₀ + r₀)) *
            ((t₀ - r₀) / (slicer (j + 1) * M)) ^ iterExpA (j + 1) :=
          mul_le_mul (div_le_div_of_nonneg_right hC_ge (Real.sqrt_nonneg _)) hqa_le
            (Real.rpow_nonneg hq_pos.le _) (div_nonneg hCj_pos.le (Real.sqrt_nonneg _))
      _ ≤ TauCeti.sphericalMean (fun y ↦ u y t₀) r₀ 0 := hind
  linarith

/-- Wave-like blow-up upper bound: under the `(t - r)^{-3/2}` linear lower
bound on `{(r, t) : M ≤ t - r ≤ r}`, there exist `ε₀ > 0` and `C > 0` such that no classical
solution exists on `[0, T)` whenever `0 < ε ≤ ε₀` and `C ε⁻¹ < T`. -/
theorem remark_zero_moment_blowup
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {k M B : ℝ}
    (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hlin : ∀ r' t' : ℝ, M ≤ t' - r' → t' - r' ≤ r' →
      B / (Real.sqrt (t' + r') * (t' - r') ^ (3 / 2 : ℝ)) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ T : ℝ, C * ε⁻¹ < T →
      ¬ ∃ u, IsQuadraticWaveSol f g ε T u := by
  obtain ⟨ε₀, hε₀, C, hC, hblow⟩ :=
    remark_zero_moment_blowup_of_slicedDomain (f := f) (g := g) hk hkM hB hf hg
  refine ⟨ε₀, hε₀, C, hC, fun ε hε hε_le T hT ↦ hblow ε hε hε_le T (fun r' t' hp' ↦ ?_) hT⟩
  rw [mem_slicedDomain, slicer_zero, one_mul] at hp'
  exact hlin r' t' hp'.2.2.2.1 hp'.2.2.2.2

end ZeroMomentRemark

/-! ### Non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness for `main_theorem` and `lifespan_upper_bound`: smooth bump
functions `f, g : ℝ² → ℝ` satisfy all regularity, compact-support, and `∫ g > 0` hypotheses
jointly with `f 0 = 1` and both blow-up conclusions. -/
theorem main_theorem_witness :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ 3 f ∧ ContDiff ℝ 2 g ∧
      HasCompactSupport f ∧ HasCompactSupport g ∧
      (0 < ∫ x : EuclideanSpace ℝ (Fin 2), g x) ∧
      f 0 = 1 ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ T : ℝ, C * lifespanScale ε < T →
        ¬ ∃ u, IsQuadraticWaveSol f g ε T u) ∧
      (∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        lifespan f g ε ≤ ENNReal.ofReal (C * lifespanScale ε)) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := default
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := b
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := b.normed volume
  have hf_reg : ContDiff ℝ 3 f := b.contDiff
  have hg_reg : ContDiff ℝ 2 g := b.contDiff_normed
  have hf_supp : HasCompactSupport f := b.hasCompactSupport
  have hg_supp : HasCompactSupport g := b.hasCompactSupport_normed
  have hg_int : ∫ x : EuclideanSpace ℝ (Fin 2), g x = 1 := b.integral_normed
  have hg_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), g x := by rw [hg_int]; exact zero_lt_one
  have hf0 : f 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  exact ⟨f, g, hf_reg, hg_reg, hf_supp, hg_supp, hg_pos, hf0,
    main_theorem hf_reg hg_reg hf_supp hg_supp hg_pos,
    lifespan_upper_bound hf_reg hg_reg hf_supp hg_supp hg_pos⟩

end Witness

end Papers.arxiv_2605_07290
