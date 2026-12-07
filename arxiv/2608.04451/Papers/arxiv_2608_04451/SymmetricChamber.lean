module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.SmoothODE

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Symmetric Central-Gate Chamber and Exact ODE Conservation Law (`arXiv:2608.04451`)

This module defines symmetric parameter configurations `symmParam` and `deadBasePoint`, proves
`C¹` regularity and global linear growth of `centralSmoothField`, and establishes the reduced
central-gate ODE and exact hyperbolic invariant `g² - (p / (2 * (p - 1))) * s² = const`.

## Main declarations

* `symmParam`, `deadBasePoint`, `preact_symmParam_zero_zero`, `preact_symmParam_zero_ne`,
  `preact_symmParam_ne_zero`, `preact_symmParam_ne_ne`, `kinkSlope_twoLevel_zero`,
  `fourierEnergyFrac_symmParam`: symmetric central-gate parameters and Fourier fractions.
* `contDiff_centralSmoothField`, `linearGrowth_centralSmoothField`: regularity and linear growth of
  the central-gate vector field.
* `symm_along_centralSmoothField`: symmetry preservation, reduced `(s, a, b, g)` ODEs, and exact
  conservation law along `centralSmoothField`.

## Source correspondence

* `appendix.tex` (`\label{app:dead-u}`–`\label{app:dead-g-dot}`)
* `proof.tex` (`\label{proof::initial condition}`–`\label{proof::equation satisfied by g and s}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function intervalIntegral MeasureTheory Metric ODE Set
open VariationalAnalysis
open scoped InnerProductSpace NNReal ProbabilityTheory Topology

public section

section SymmetricChamber

/-- Symmetric parameter vector in the central chamber: `u(0)=v(0)=s/2`, `u(j)=v(j)=-B` (`j ≠ 0`),
`w(0)=a`, and `w(j)=b` (`j ≠ 0`). -/
noncomputable def symmParam (p : ℕ) (s B a b : ℝ) : ParamSpace p :=
  mkParam p
    (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then s / 2 else -B)
    (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then s / 2 else -B)
    (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then a else b)

/-- Canonical base point `deadBasePoint p` (`s₀ = 1`, `B = p`, `a₀ = -p`, `b₀ = 0`) for
`thm_app_dead`. -/
noncomputable def deadBasePoint (p : ℕ) : ParamSpace p :=
  symmParam p 1 p (-p) 0

/-- Definitional formula for `symmParam`. -/
theorem symmParam_def {p : ℕ} (s B a b : ℝ) :
    symmParam p s B a b =
      mkParam p
        (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then s / 2 else -B)
        (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then s / 2 else -B)
        (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then a else b) := by rfl

/-- Definitional formula for `deadBasePoint`. -/
theorem deadBasePoint_def {p : ℕ} :
    deadBasePoint p = symmParam p 1 p (-p) 0 := by rfl

variable {p : ℕ} [NeZero p]

/-- `uPart` of `symmParam`. -/
@[simp]
theorem uPart_symmParam (s B a b : ℝ) :
    uPart p (symmParam p s B a b) =
      WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then s / 2 else -B := by
  rw [symmParam_def, uPart_mkParam]

/-- `vPart` of `symmParam`. -/
@[simp]
theorem vPart_symmParam (s B a b : ℝ) :
    vPart p (symmParam p s B a b) =
      WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then s / 2 else -B := by
  rw [symmParam_def, vPart_mkParam]

/-- `wPart` of `symmParam`. -/
@[simp]
theorem wPart_symmParam (s B a b : ℝ) :
    wPart p (symmParam p s B a b) =
      WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then a else b := by
  rw [symmParam_def, wPart_mkParam]

/-- Central preactivation at `symmParam p s B a b` equals `s`. -/
@[simp]
theorem preact_symmParam_zero_zero (s B a b : ℝ) :
    preact p (symmParam p s B a b) 0 0 = s := by
  simp [symmParam_def, preact_def]

/-- Row-cross preactivation `(0, j)` (`j ≠ 0`) at `symmParam p s B a b` equals `s / 2 - B`. -/
@[simp]
theorem preact_symmParam_zero_ne (s B a b : ℝ) {j : ZMod p} (hj : j ≠ 0) :
    preact p (symmParam p s B a b) 0 j = s / 2 - B := by
  simp [symmParam, preact_def, hj]; ring

/-- Column-cross preactivation `(j, 0)` (`j ≠ 0`) at `symmParam p s B a b` equals `s / 2 - B`. -/
@[simp]
theorem preact_symmParam_ne_zero (s B a b : ℝ) {j : ZMod p} (hj : j ≠ 0) :
    preact p (symmParam p s B a b) j 0 = s / 2 - B := by
  simp [symmParam, preact_def, hj]; ring

/-- Off-cross preactivation `(j, k)` (`j ≠ 0, k ≠ 0`) at `symmParam p s B a b` equals `-2 * B`. -/
@[simp]
theorem preact_symmParam_ne_ne (s B a b : ℝ) {j k : ZMod p} (hj : j ≠ 0) (hk : k ≠ 0) :
    preact p (symmParam p s B a b) j k = -2 * B := by
  simp [symmParam, preact_def, hj, hk]; ring

/-- Central kink slope at a two-level output vector `w` equals `((p - 1) / p) * (b - a)`. -/
theorem kinkSlope_twoLevel_zero (a b : ℝ) :
    kinkSlope p 0 (WithLp.toLp 2 fun j : ZMod p ↦ if j = 0 then a else b) =
      (((p : ℝ) - 1) / p) * (b - a) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hsum : (∑ j : ZMod p, if j = (0 : ZMod p) then a else b) = a + ((p : ℝ) - 1) * b := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : ZMod p ↦ if j = (0 : ZMod p) then a else b) (Finset.mem_univ (0 : ZMod p))]
    simp only [ite_true]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : ZMod p), (if j = (0 : ZMod p) then a else b) =
        ∑ _ ∈ Finset.univ.erase (0 : ZMod p), b :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  rw [kinkSlope_def, meanWeight_def]
  simp only [ite_true, hsum]
  field_simp [hp]; ring

/-- Centered-norm positivity and Fourier energy fraction `2 / (p - 1)` at `symmParam`. -/
theorem fourierEnergyFrac_symmParam (hp5 : 5 ≤ p) {s B a b : ℝ} (hB : s / 2 + B ≠ 0 ∨ a - b ≠ 0) :
    0 < centeredNormSq p (symmParam p s B a b) ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
        fourierEnergyFrac p ζ (symmParam p s B a b) = 2 / ((p : ℝ) - 1) := by
  have hu : centerVec p (uPart p (symmParam p s B a b)) = (s / 2 + B) • qVec p := by
    simpa [symmParam, sub_neg_eq_add] using centerVec_ite_zero (p := p) (s / 2) (-B)
  have hv : centerVec p (vPart p (symmParam p s B a b)) = (s / 2 + B) • qVec p := by
    simpa [symmParam, sub_neg_eq_add] using centerVec_ite_zero (p := p) (s / 2) (-B)
  have hw : centerVec p (wPart p (symmParam p s B a b)) = (a - b) • qVec p := by
    simpa [symmParam] using centerVec_ite_zero (p := p) a b
  have hne : (s / 2 + B) ^ 2 + (s / 2 + B) ^ 2 + (a - b) ^ 2 ≠ 0 := by
    rcases hB with h | h <;> [exact ne_of_gt (by nlinarith [sq_pos_iff.mpr h]);
      exact ne_of_gt (by nlinarith [sq_pos_iff.mpr h])]
  refine ⟨centeredNormSq_pos_of_qVec_smul (by omega) hu hv hw hne, fun ζ hζ1 hζ2 ↦ ?_⟩
  exact fourierEnergyFrac_eq_two_div_sub_one hp5 hζ1 hζ2 hu hv hw hne

/-- `centralSmoothField p` is `C¹` on `ParamSpace p`. -/
theorem contDiff_centralSmoothField : ContDiff ℝ 1 (centralSmoothField p) := by
  have hpre : ContDiff ℝ 1 (fun θ : ParamSpace p ↦ preact p θ 0 0) := by
    simpa only [← preactCLM_apply] using (preactCLM p 0 0).contDiff
  have hw_coord : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦ wPart p θ c := fun c ↦
    (EuclideanSpace.proj c).contDiff.comp (wPart p).contDiff
  have hexp : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
      Real.exp (preact p θ 0 0 * wPart p θ c) := fun c ↦
    (hpre.mul (hw_coord c)).exp
  have hZ : ContDiff ℝ 1 fun θ : ParamSpace p ↦
      ∑ d : ZMod p, Real.exp (preact p θ 0 0 * wPart p θ d) :=
    ContDiff.sum fun d _ ↦ hexp d
  have hsoft : ∀ c : ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
      softmaxProb p (preact p θ 0 0) (wPart p θ) c := fun c ↦ by
    simp_rw [softmaxProb_def]
    exact (hexp c).div hZ fun θ ↦ (sum_exp_pos _ _).ne'
  have hslope : ContDiff ℝ 1 fun θ : ParamSpace p ↦
      lossSlope p 0 (preact p θ 0 0) (wPart p θ) := by
    simp_rw [lossSlope_def]
    exact (ContDiff.sum fun c _ ↦ (hsoft c).mul (hw_coord c)).sub (hw_coord 0)
  have hcoord : ∀ k : Fin 3 × ZMod p, ContDiff ℝ 1 fun θ : ParamSpace p ↦
      centralSmoothField p θ k := by
    intro ⟨i, c⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · have heq : (fun θ : ParamSpace p ↦ centralSmoothField p θ (0, c)) =
          fun θ ↦ -((p : ℝ) ^ 2)⁻¹ * (lossSlope p 0 (preact p θ 0 0) (wPart p θ) * eVec p 0 c) := by
        ext θ; simp [centralSmoothField_def, gateGrad_def, mkParam_def]; split_ifs <;> ring
      rw [heq]; exact contDiff_const.mul (hslope.mul contDiff_const)
    · have heq : (fun θ : ParamSpace p ↦ centralSmoothField p θ (1, c)) =
          fun θ ↦ -((p : ℝ) ^ 2)⁻¹ * (lossSlope p 0 (preact p θ 0 0) (wPart p θ) * eVec p 0 c) := by
        ext θ; simp [centralSmoothField_def, gateGrad_def, mkParam_def]; split_ifs <;> ring
      rw [heq]; exact contDiff_const.mul (hslope.mul contDiff_const)
    · have heq : (fun θ : ParamSpace p ↦ centralSmoothField p θ (2, c)) =
          fun θ ↦ -((p : ℝ) ^ 2)⁻¹ * (preact p θ 0 0 *
            (softmaxProb p (preact p θ 0 0) (wPart p θ) c - if c = 0 then 1 else 0)) := by
        ext θ; simp [centralSmoothField_def, gateGrad_def, mkParam_def]
      rw [heq]; exact contDiff_const.mul (hpre.mul ((hsoft c).sub contDiff_const))
  have hpi : (centralSmoothField p) =
      (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm ∘ fun θ k ↦ centralSmoothField p θ k := by
    ext θ k; rfl
  rw [hpi]
  exact (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

/-- Global linear growth bound on `centralSmoothField p`. -/
theorem linearGrowth_centralSmoothField (θ : ParamSpace p) :
    ‖centralSmoothField p θ‖ ≤ (4 + 2 * Real.sqrt p) * ‖θ‖ + 0 := by
  have h00 : (0 : ZMod p) + 0 = 0 := add_zero 0
  rw [add_zero, centralSmoothField_def, norm_neg, gateGrad_def, h00, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    nlinarith
  have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hw_le : ‖wPart p θ‖ ≤ ‖θ‖ := norm_wPart_le θ
  have hcoord : ∀ c : ZMod p, |wPart p θ c| ≤ ‖θ‖ := fun c ↦
    (Real.norm_eq_abs (wPart p θ c) ▸ PiLp.norm_apply_le (wPart p θ) c).trans hw_le
  have hls : |lossSlope p 0 (preact p θ 0 0) (wPart p θ)| ≤ 2 * ‖θ‖ := by
    rw [lossSlope_def]
    have hsum : |∑ c : ZMod p, softmaxProb p (preact p θ 0 0) (wPart p θ) c * wPart p θ c| ≤
        ‖θ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ c : ZMod p, |softmaxProb p (preact p θ 0 0) (wPart p θ) c * wPart p θ c|
          ≤ ∑ c : ZMod p, softmaxProb p (preact p θ 0 0) (wPart p θ) c * ‖θ‖ :=
            Finset.sum_le_sum fun c _ ↦ by
              rw [abs_mul, abs_of_nonneg (softmaxProb_pos _ _ _).le]
              exact mul_le_mul_of_nonneg_left (hcoord c) (softmaxProb_pos _ _ _).le
        _ = ‖θ‖ := by rw [← Finset.sum_mul, sum_softmaxProb, one_mul]
    exact (abs_sub _ _).trans (by linarith [hcoord 0])
  have hpre : |preact p θ 0 0| ≤ 2 * ‖θ‖ := by
    rw [preact_def]
    have hu := (Real.norm_eq_abs (uPart p θ 0) ▸ PiLp.norm_apply_le (uPart p θ) 0).trans
      (norm_uPart_le θ)
    have hv := (Real.norm_eq_abs (vPart p θ 0) ▸ PiLp.norm_apply_le (vPart p θ) 0).trans
      (norm_vPart_le θ)
    exact (abs_add_le _ _).trans (by linarith)
  let wg : VecSpace p := WithLp.toLp 2 fun c : ZMod p ↦
    preact p θ 0 0 * (softmaxProb p (preact p θ 0 0) (wPart p θ) c - if c = 0 then 1 else 0)
  have hwg : ‖wg‖ ≤ 2 * Real.sqrt p * ‖θ‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    have hterm : ∀ c : ZMod p, ‖wg c‖ ^ 2 ≤ (2 * ‖θ‖) ^ 2 := fun c ↦ by
      rw [Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      change |preact p θ 0 0 * (softmaxProb _ _ _ c - if c = 0 then 1 else 0)| ≤ _
      rw [abs_mul]
      have h0 := (softmaxProb_pos (preact p θ 0 0) (wPart p θ) c).le
      have h1 := softmaxProb_le_one (preact p θ 0 0) (wPart p θ) c
      have hdiff : |softmaxProb p (preact p θ 0 0) (wPart p θ) c - if c = 0 then 1 else 0| ≤ 1 := by
        split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul hpre hdiff (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (Finset.sum_le_sum fun c _ ↦ hterm c).trans_eq
      (by simp [ZMod.card, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring)
  have hmk : ‖mkParam p (lossSlope p 0 (preact p θ 0 0) (wPart p θ) • eVec p 0)
      (lossSlope p 0 (preact p θ 0 0) (wPart p θ) • eVec p 0) wg‖ ≤
      (4 + 2 * Real.sqrt p) * ‖θ‖ := by
    have hsq : ‖mkParam p (lossSlope p 0 (preact p θ 0 0) (wPart p θ) • eVec p 0)
        (lossSlope p 0 (preact p θ 0 0) (wPart p θ) • eVec p 0) wg‖ ^ 2 ≤
        ((4 + 2 * Real.sqrt p) * ‖θ‖) ^ 2 := by
      rw [norm_sq_mkParam, norm_smul, norm_eVec, mul_one, Real.norm_eq_abs]
      nlinarith [norm_nonneg wg, sq_nonneg (‖wg‖ - 2 * Real.sqrt p * ‖θ‖),
        abs_nonneg (lossSlope p 0 (preact p θ 0 0) (wPart p θ)), Real.sqrt_nonneg p, norm_nonneg θ]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ((p : ℝ) ^ 2)⁻¹ * ‖mkParam p (lossSlope p 0 (preact p θ 0 0) (wPart p θ) • eVec p 0)
        (lossSlope p 0 (preact p θ 0 0) (wPart p θ) • eVec p 0) wg‖
      ≤ ((p : ℝ) ^ 2)⁻¹ * ((4 + 2 * Real.sqrt p) * ‖θ‖) :=
        mul_le_mul_of_nonneg_left hmk (by positivity)
    _ ≤ 1 * ((4 + 2 * Real.sqrt p) * ‖θ‖) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (4 + 2 * Real.sqrt p) * ‖θ‖ := one_mul _

/-- Along any solution of `centralSmoothField` starting at `symmParam p s₀ B a₀ b₀` while
`preact 0 0 ≥ 0`, parameter symmetry is preserved and `(s, a, b, g)` satisfy the exact reduced
ODE and conservation law `g^2 - (p / (2 * (p - 1))) * s^2 = const`. -/
theorem symm_along_centralSmoothField (hp2 : 2 ≤ p) {s₀ B a₀ b₀ T : ℝ} (hT : 0 ≤ T)
    {θ : ℝ → ParamSpace p} (h0 : θ 0 = symmParam p s₀ B a₀ b₀)
    (hode : ∀ t ∈ Icc 0 T, HasDerivAt θ (centralSmoothField p (θ t)) t)
    (hs_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ preact p (θ t) 0 0) :
    let s : ℝ → ℝ := fun t ↦ preact p (θ t) 0 0
    let a : ℝ → ℝ := fun t ↦ wPart p (θ t) 0
    let b : ℝ → ℝ := fun t ↦ wPart p (θ t) 1
    let g : ℝ → ℝ := fun t ↦ b t - a t
    let π₀ : ℝ → ℝ := fun t ↦ 1 / (1 + ((p : ℝ) - 1) * Real.exp (s t * g t))
    (∀ t ∈ Icc 0 T, θ t = symmParam p (s t) B (a t) (b t)) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivAt s (-(2 / (p : ℝ) ^ 2) * (1 - π₀ t) * g t) t ∧
      HasDerivAt a ((s t / (p : ℝ) ^ 2) * (1 - π₀ t)) t ∧
      HasDerivAt b (-(s t / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) * (1 - π₀ t)) t ∧
      HasDerivAt g (-(s t / ((p : ℝ) * ((p : ℝ) - 1))) * (1 - π₀ t)) t) ∧
    (∀ t ∈ Icc 0 T,
      g t ^ 2 - ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s t ^ 2 =
        (b₀ - a₀) ^ 2 - ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s₀ ^ 2) := by
  intro s a b g π₀
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv
    omega
  have hconst_zero : ∀ {φ : ℝ → ℝ}, (∀ t ∈ Icc 0 T, HasDerivAt φ 0 t) →
      ∀ t ∈ Icc 0 T, φ t = φ 0 := fun {φ} hd t ht ↦ by
    have hc : ContinuousOn φ (Icc 0 T) := fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt
    have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc
      (fun r hr ↦ (hd r (interior_subset hr)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    have h2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hc
      (fun r hr ↦ (hd r (interior_subset hr)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    exact le_antisymm (h2 ⟨le_rfl, hT⟩ ht ht.1) (h1 ⟨le_rfl, hT⟩ ht ht.1)
  have huv_eq : ∀ t ∈ Icc 0 T, uPart p (θ t) 0 = vPart p (θ t) 0 := fun t ht ↦ by
    have hd : ∀ r ∈ Icc 0 T, HasDerivAt (fun τ ↦ uPart p (θ τ) 0 - vPart p (θ τ) 0) 0 r :=
      fun r hr ↦ by
        have h1 := ((EuclideanSpace.proj 0).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
          (hode r hr)
        have h2 := ((EuclideanSpace.proj 0).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
          (hode r hr)
        refine (h1.sub h2).congr_deriv ?_
        simp [centralSmoothField_def, gateGrad_def, mkParam_def]
    have h0' : uPart p (θ 0) 0 - vPart p (θ 0) 0 = 0 := by simp [h0, symmParam]
    exact sub_eq_zero.mp ((hconst_zero hd t ht).trans h0')
  have hu_ne : ∀ (j : ZMod p), j ≠ 0 → ∀ t ∈ Icc 0 T, uPart p (θ t) j = -B := fun j hj t ht ↦ by
    have hd : ∀ r ∈ Icc 0 T, HasDerivAt (fun τ ↦ uPart p (θ τ) j) 0 r := fun r hr ↦ by
      refine (((EuclideanSpace.proj j).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
        (hode r hr)).congr_deriv ?_
      simp [centralSmoothField_def, gateGrad_def, mkParam_def, hj]
    exact (hconst_zero hd t ht).trans (by simp [h0, symmParam, hj])
  have hv_ne : ∀ (j : ZMod p), j ≠ 0 → ∀ t ∈ Icc 0 T, vPart p (θ t) j = -B := fun j hj t ht ↦ by
    have hd : ∀ r ∈ Icc 0 T, HasDerivAt (fun τ ↦ vPart p (θ τ) j) 0 r := fun r hr ↦ by
      refine (((EuclideanSpace.proj j).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
        (hode r hr)).congr_deriv ?_
      simp [centralSmoothField_def, gateGrad_def, mkParam_def, hj]
    exact (hconst_zero hd t ht).trans (by simp [h0, symmParam, hj])
  have hw_d : ∀ (m : ZMod p), ∀ r ∈ Icc 0 T,
      HasDerivAt (fun τ ↦ wPart p (θ τ) m)
        (-((p : ℝ) ^ 2)⁻¹ * (s r * (softmaxProb p (s r) (wPart p (θ r)) m -
          if m = 0 then 1 else 0))) r := fun m r hr ↦ by
    refine (((EuclideanSpace.proj m).comp (wPart p)).hasFDerivAt.comp_hasDerivAt r
      (hode r hr)).congr_deriv ?_
    simp [centralSmoothField_def, gateGrad_def, mkParam_def, s]
  have hw_eq : ∀ (j k : ZMod p), j ≠ 0 → k ≠ 0 →
      ∀ t ∈ Icc 0 T, wPart p (θ t) j = wPart p (θ t) k := fun j k hj hk t ht ↦ by
    let φ : ℝ → ℝ := fun τ ↦ (wPart p (θ τ) j - wPart p (θ τ) k) ^ 2
    have hφd : ∀ r ∈ Icc 0 T, HasDerivAt φ
        (2 * (wPart p (θ r) j - wPart p (θ r) k) *
          (-((p : ℝ) ^ 2)⁻¹ * s r *
            ((Real.exp (s r * wPart p (θ r) j) - Real.exp (s r * wPart p (θ r) k)) /
              ∑ d : ZMod p, Real.exp (s r * wPart p (θ r) d)))) r := fun r hr ↦ by
      refine (((hw_d j r hr).sub (hw_d k r hr)).pow 2).congr_deriv ?_
      rw [ite_eq_right hj, ite_eq_right hk, sub_zero, sub_zero, softmaxProb_def, softmaxProb_def]
      simp only [Pi.sub_apply]
      ring
    have hnonpos : ∀ r ∈ Icc 0 T, 2 * (wPart p (θ r) j - wPart p (θ r) k) *
        (-((p : ℝ) ^ 2)⁻¹ * s r *
          ((Real.exp (s r * wPart p (θ r) j) - Real.exp (s r * wPart p (θ r) k)) /
            ∑ d : ZMod p, Real.exp (s r * wPart p (θ r) d))) ≤ 0 := fun r hr ↦ by
      have hs0 := hs_nonneg r hr
      have hZ : 0 < ∑ d : ZMod p, Real.exp (s r * wPart p (θ r) d) := sum_exp_pos _ _
      have hexp : 0 ≤ (wPart p (θ r) j - wPart p (θ r) k) *
          (Real.exp (s r * wPart p (θ r) j) - Real.exp (s r * wPart p (θ r) k)) := by
        rcases le_total (wPart p (θ r) j) (wPart p (θ r) k) with hjk | hjk
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hjk)
            (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjk hs0)))
        · exact mul_nonneg (sub_nonneg.mpr hjk)
            (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjk hs0)))
      have hprod : 2 * (wPart p (θ r) j - wPart p (θ r) k) *
          (-((p : ℝ) ^ 2)⁻¹ * s r *
            (Real.exp (s r * wPart p (θ r) j) - Real.exp (s r * wPart p (θ r) k))) ≤ 0 := by
        rw [show 2 * (wPart p (θ r) j - wPart p (θ r) k) *
            (-((p : ℝ) ^ 2)⁻¹ * s r *
              (Real.exp (s r * wPart p (θ r) j) - Real.exp (s r * wPart p (θ r) k))) =
            2 * (-((p : ℝ) ^ 2)⁻¹ * s r) *
              ((wPart p (θ r) j - wPart p (θ r) k) *
                (Real.exp (s r * wPart p (θ r) j) - Real.exp (s r * wPart p (θ r) k))) by ring]
        have hfac : -((p : ℝ) ^ 2)⁻¹ * s r ≤ 0 := by
          nlinarith [hs0, show (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp
      simp_rw [← mul_div_assoc]
      exact div_nonpos_of_nonpos_of_nonneg hprod hZ.le
    have hc : ContinuousOn φ (Icc 0 T) := fun r hr ↦ (hφd r hr).continuousAt.continuousWithinAt
    have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hc
      (fun r hr ↦ (hφd r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr ↦ hnonpos r (interior_subset hr))
    have h0_val : φ 0 = 0 := by
      dsimp only [φ]
      rw [h0, wPart_symmParam]
      simp [hj, hk]
    have hle0 : φ t ≤ 0 := (hant ⟨le_rfl, hT⟩ ht ht.1).trans_eq h0_val
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
  have hsymm : ∀ t ∈ Icc 0 T, θ t = symmParam p (s t) B (a t) (b t) := fun t ht ↦ by
    apply eq_of_parts_eq
    · ext j; by_cases hj : j = 0
      · subst hj; simp only [symmParam, uPart_mkParam, PiLp.toLp_apply, ite_true]
        have hu0 := huv_eq t ht; simp [s, preact_def] at hu0 ⊢; linarith
      · simp [symmParam, hj, hu_ne j hj t ht]
    · ext j; by_cases hj : j = 0
      · subst hj; simp only [symmParam, vPart_mkParam, PiLp.toLp_apply, ite_true]
        have hu0 := huv_eq t ht; simp [s, preact_def] at hu0 ⊢; linarith
      · simp [symmParam, hj, hv_ne j hj t ht]
    · ext j; by_cases hj : j = 0
      · subst hj; simp [symmParam, a]
      · simp [symmParam, hj, b, hw_eq j 1 hj h1ne0 t ht]
  have hZ_eq : ∀ t ∈ Icc 0 T, ∑ c : ZMod p, Real.exp (s t * wPart p (θ t) c) =
      Real.exp (s t * a t) + ((p : ℝ) - 1) * Real.exp (s t * b t) := fun t ht ↦ by
    rw [← Finset.add_sum_erase Finset.univ
      (fun c : ZMod p ↦ Real.exp (s t * wPart p (θ t) c)) (Finset.mem_univ (0 : ZMod p))]
    have hrest : ∑ c ∈ Finset.univ.erase (0 : ZMod p), Real.exp (s t * wPart p (θ t) c) =
        ∑ _ ∈ Finset.univ.erase (0 : ZMod p), Real.exp (s t * b t) :=
      Finset.sum_congr rfl fun c hc ↦ by
        rw [hw_eq c 1 (Finset.ne_of_mem_erase hc) h1ne0 t ht]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
  have hsoft0 : ∀ t ∈ Icc 0 T, softmaxProb p (s t) (wPart p (θ t)) 0 = π₀ t := fun t ht ↦ by
    rw [softmaxProb_def, hZ_eq t ht]
    have hexp_pos : 0 < Real.exp (s t * a t) := Real.exp_pos _
    have hsum_pos : 0 < Real.exp (s t * a t) + ((p : ℝ) - 1) * Real.exp (s t * b t) := by positivity
    have hprod : Real.exp (s t * b t) = Real.exp (s t * a t) * Real.exp (s t * g t) := by
      rw [← Real.exp_add]; congr 1; simp only [g]; ring
    rw [hprod]
    have hden_pos : 0 < 1 + ((p : ℝ) - 1) * Real.exp (s t * g t) := by positivity
    dsimp only [π₀]
    field_simp [hexp_pos.ne', hsum_pos.ne', hden_pos.ne']; ring
  have hsoft1 : ∀ t ∈ Icc 0 T, softmaxProb p (s t) (wPart p (θ t)) 1 = (1 - π₀ t) / ((p : ℝ) - 1) :=
    fun t ht ↦ by
      have hsum := sum_softmaxProb (p := p) (s t) (wPart p (θ t))
      rw [← Finset.add_sum_erase Finset.univ
        (fun c : ZMod p ↦ softmaxProb p (s t) (wPart p (θ t)) c)
        (Finset.mem_univ (0 : ZMod p)), hsoft0 t ht] at hsum
      have hrest : ∑ c ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p (s t) (wPart p (θ t)) c =
          ((p : ℝ) - 1) * softmaxProb p (s t) (wPart p (θ t)) 1 := by
        have hcon : ∑ c ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p (s t) (wPart p (θ t)) c =
            ∑ _ ∈ Finset.univ.erase (0 : ZMod p), softmaxProb p (s t) (wPart p (θ t)) 1 :=
          Finset.sum_congr rfl fun c hc ↦ by
            simp only [softmaxProb_def, hw_eq c 1 (Finset.ne_of_mem_erase hc) h1ne0 t ht]
        rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
      rw [hrest] at hsum
      field_simp [hp1_pos.ne']; linarith
  have hls_eq : ∀ t ∈ Icc 0 T, lossSlope p 0 (s t) (wPart p (θ t)) = (1 - π₀ t) * g t :=
    fun t ht ↦ by
      rw [lossSlope_def, ← Finset.add_sum_erase Finset.univ
        (fun c : ZMod p ↦ softmaxProb p (s t) (wPart p (θ t)) c * wPart p (θ t) c)
        (Finset.mem_univ (0 : ZMod p)), hsoft0 t ht]
      have hrest : ∑ c ∈ Finset.univ.erase (0 : ZMod p),
          softmaxProb p (s t) (wPart p (θ t)) c * wPart p (θ t) c =
          ((p : ℝ) - 1) * (softmaxProb p (s t) (wPart p (θ t)) 1 * b t) := by
        have hcon : ∑ c ∈ Finset.univ.erase (0 : ZMod p),
            softmaxProb p (s t) (wPart p (θ t)) c * wPart p (θ t) c =
            ∑ _ ∈ Finset.univ.erase (0 : ZMod p),
              softmaxProb p (s t) (wPart p (θ t)) 1 * b t :=
          Finset.sum_congr rfl fun c hc ↦ by
            have hcw := hw_eq c 1 (Finset.ne_of_mem_erase hc) h1ne0 t ht
            simp only [softmaxProb_def, hcw]; rfl
        rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
      rw [hrest, hsoft1 t ht]
      change π₀ t * a t + ((p : ℝ) - 1) * ((1 - π₀ t) / ((p : ℝ) - 1) * b t) - a t =
        (1 - π₀ t) * (b t - a t)
      field_simp [hp1_pos.ne']; ring
  have hderivs : ∀ t ∈ Icc 0 T,
      HasDerivAt s (-(2 / (p : ℝ) ^ 2) * (1 - π₀ t) * g t) t ∧
      HasDerivAt a ((s t / (p : ℝ) ^ 2) * (1 - π₀ t)) t ∧
      HasDerivAt b (-(s t / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) * (1 - π₀ t)) t ∧
      HasDerivAt g (-(s t / ((p : ℝ) * ((p : ℝ) - 1))) * (1 - π₀ t)) t := fun t ht ↦ by
    have hs_eq : (⇑(preactCLM p 0 0) ∘ θ) = s := by
      ext r; simp [s, preactCLM_apply]
    have hs_d : HasDerivAt s (-(2 / (p : ℝ) ^ 2) * (1 - π₀ t) * g t) t := by
      have hd := (preactCLM p 0 0).hasFDerivAt.comp_hasDerivAt t (hode t ht)
      rw [hs_eq] at hd
      refine hd.congr_deriv ?_
      rw [preactCLM_apply, centralSmoothField_def, gateGrad_def, preact_def]
      simp only [map_neg, map_smul, uPart_mkParam, vPart_mkParam, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, eVec_apply, ite_true, mul_one, add_zero]
      rw [show preact p (θ t) 0 0 = s t from rfl, hls_eq t ht]
      ring
    have ha_d : HasDerivAt a ((s t / (p : ℝ) ^ 2) * (1 - π₀ t)) t := by
      refine (hw_d 0 t ht).congr_deriv ?_
      rw [ite_eq_left rfl, hsoft0 t ht]
      ring
    have hb_d : HasDerivAt b (-(s t / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) * (1 - π₀ t)) t := by
      refine (hw_d 1 t ht).congr_deriv ?_
      rw [ite_eq_right h1ne0, sub_zero, hsoft1 t ht]
      field_simp [hp_ne, hp1_pos.ne']
    have hg_d : HasDerivAt g (-(s t / ((p : ℝ) * ((p : ℝ) - 1))) * (1 - π₀ t)) t := by
      refine (hb_d.sub ha_d).congr_deriv ?_
      field_simp [hp_ne, hp1_pos.ne']; ring
    exact ⟨hs_d, ha_d, hb_d, hg_d⟩
  refine ⟨hsymm, hderivs, fun t ht ↦ ?_⟩
  let inv : ℝ → ℝ := fun τ ↦ g τ ^ 2 - ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s τ ^ 2
  have hinv_d : ∀ r ∈ Icc 0 T, HasDerivAt inv 0 r := fun r hr ↦ by
    obtain ⟨hs_d, _, _, hg_d⟩ := hderivs r hr
    refine ((hg_d.pow 2).sub ((hs_d.pow 2).const_mul ((p : ℝ) / (2 * ((p : ℝ) - 1))))).congr_deriv
      ?_
    field_simp [hp_ne, hp1_pos.ne']; ring
  have h0_eq : inv 0 = (b₀ - a₀) ^ 2 - ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s₀ ^ 2 := by
    dsimp only [inv, s, a, b, g]
    rw [h0, preact_symmParam_zero_zero, wPart_symmParam]
    simp [h1ne0]
  exact (hconst_zero hinv_d t ht).trans h0_eq

end SymmetricChamber

end

end Papers.arxiv_2608_04451
