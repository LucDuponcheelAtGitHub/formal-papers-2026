module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HadamardLacunary
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2608_27326.C1VanDerCorput
public import Papers.arxiv_2608_27326.CrystalFloquet

import PaperLib.Analysis.Fourier.AnalyticSublevel
import PaperLib.Analysis.Fourier.LacunaryLevelSet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $C^{1+\alpha}$ Van der Corput Estimates and Dispersive Corollaries

Formalization of Corollary 4.2 (Theorem 1.6(i)), Theorem 4.3, and Corollaries 4.4–4.5
(Theorem 1.6(ii)) of Leclerc–Sabri–Sahlsten, *Arbitrarily Fast Quantum Dispersion in Long-Range
Crystals*, under standard Lean axioms.

## Main declarations

- `counterexample_lacunary_dispersive_zero`, `lacunaryCrystal_dispersive`: Corollary 4.2 /
  Theorem 1.6(i) (counterexample for `μ ≡ 0` + repaired statement with `∃ j, 0 < μ j`).
- `counterexample_c1Alpha_vanDerCorput_homogeneous`, `c1Alpha_vanDerCorput`: Theorem 4.3
  (counterexample to the literal homogeneous bound + repaired `(1 + ‖h‖_{C^{1+α}})` bound).
- `poly_oscIntegral_of_periodic_analytic`, `poly_dispersion_of_analytic_floquet`: Corollary 4.4.
- `floquetFun_analytic_of_hasExpDecay`, `hasExpDecay_of_isLocallyFinite`,
  `poly_dispersion_of_hasExpDecay`, `poly_dispersion_of_locallyFinite`: Corollary 4.5 /
  Theorem 1.6(ii).
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

namespace Papers.arxiv_2608_27326

/-! ### 1. Corollary 4.2 / Theorem 1.6(i): Lacunary crystal dispersion -/

private lemma opNorm_expOpL1ToLinfty_le_iSup_real (W : CrystalWeights) (t : ℝ) :
    ‖expOpL1ToLinfty W t‖ ≤ ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I *
        (((t / (2 * Real.pi)) * floquetFun W θ - m * θ : ℝ) : ℂ)) * (1 : ℂ)‖ := by
  rw [opNorm_expOpL1ToLinfty_eq_iSup_pos]
  have hbdd : BddAbove (Set.range fun m : ℝ ↦ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I *
        (((t / (2 * Real.pi)) * floquetFun W θ - m * θ : ℝ) : ℂ)) * (1 : ℂ)‖) := by
    refine ⟨1, ?_⟩; rintro _ ⟨m, rfl⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦ ?_).trans_eq
      (by simp)
    rw [mul_one, show 2 * (Real.pi : ℂ) * Complex.I *
        (((t / (2 * Real.pi)) * floquetFun W θ - m * θ : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * ((t / (2 * Real.pi)) * floquetFun W θ - m * θ) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  refine ciSup_le fun m ↦ ?_
  have heq : (∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ))) =
      ∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I *
          (((t / (2 * Real.pi)) * floquetFun W θ - (-(m : ℝ)) * θ : ℝ) : ℂ)) * (1 : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_one, ← Complex.exp_add]; congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [hpi]; ring
  rw [heq]
  exact le_ciSup hbdd (-(m : ℝ))

/-- **Counterexample for the literal phrasing of Corollary 4.2 / Theorem 1.6(i)**: when `μ ≡ 0`,
the lacunary crystal operator is `0`, so `‖e^{it H_w}‖_{ℓ¹ → ℓ∞} = 1` for all `t` and dispersion
fails without requiring `∃ j, 0 < μ j`. -/
theorem counterexample_lacunary_dispersive_zero {q : ℝ} {n : ℕ → ℕ}
    (hn : AddCircle.IsHadamardLacunary q n) :
    let W := lacunaryCrystalWeights n hn.strictMono hn.one_le_zero
      (fun _ ↦ 0) (fun _ ↦ le_rfl) summable_zero
    ∀ t : ℝ, ‖expOpL1ToLinfty W t‖ = 1 := by
  intro W t
  have hfloq (θ : ℝ) : floquetFun W θ = 0 := by
    dsimp only [W]
    rw [floquetFun_lacunaryCrystalWeights]; simp
  rw [opNorm_expOpL1ToLinfty_eq_iSup_pos]
  have hnorm_le (m : ℤ) : ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ))‖ ≤ 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦ ?_).trans_eq
      (by simp)
    rw [norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) =
        Complex.I * ((2 * Real.pi * (m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul,
      show Complex.I * (t : ℂ) * (floquetFun W θ : ℂ) =
        Complex.I * ((t * floquetFun W θ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hbdd : BddAbove (Set.range fun m : ℤ ↦ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (floquetFun W θ : ℂ))‖) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact hnorm_le m⟩
  refine le_antisymm (ciSup_le hnorm_le) ?_
  refine le_trans ?_ (le_ciSup hbdd (0 : ℤ))
  simp [hfloq]

/-- **Corollary 4.2 / Theorem 1.6(i) (`cor:dis`, `CCrystals.tex:930-937`)**: any non-trivial
Hadamard lacunary crystal with `∑_j μ_j n_j < ∞` satisfies the dispersive limit
`‖e^{it H_w}‖_{ℓ¹ → ℓ∞} → 0` as `|t| → ∞`. -/
theorem lacunaryCrystal_dispersive {q : ℝ} {n : ℕ → ℕ}
    (hn : AddCircle.IsHadamardLacunary q n)
    (μ : ℕ → ℝ) (hμ0 : ∀ j, 0 ≤ μ j) (hnc : ∃ j, 0 < μ j)
    (hsum : Summable (fun j ↦ μ j * (n j : ℝ))) :
    let hμ_sum : Summable μ := hsum.of_nonneg_of_le hμ0 fun j ↦
      le_mul_of_one_le_right (hμ0 j) (by exact_mod_cast hn.one_le j)
    Tendsto (fun t : ℝ ↦
        ‖expOpL1ToLinfty (lacunaryCrystalWeights n hn.strictMono hn.one_le_zero μ hμ0 hμ_sum) t‖)
      (cocompact ℝ) (𝓝 0) := by
  intro hμ_sum
  let W := lacunaryCrystalWeights n hn.strictMono hn.one_le_zero μ hμ0 hμ_sum
  let g : ℕ → ℝ → ℝ := fun j θ ↦ 2 * μ j * Real.cos (2 * Real.pi * (n j : ℝ) * θ)
  let g' : ℕ → ℝ → ℝ :=
    fun j θ ↦ -(4 * Real.pi * (μ j * (n j : ℝ))) * Real.sin (2 * Real.pi * (n j : ℝ) * θ)
  let u : ℕ → ℝ := fun j ↦ 4 * Real.pi * (μ j * (n j : ℝ))
  have hu : Summable u := hsum.mul_left (4 * Real.pi)
  have hfloq_eq : floquetFun W = fun θ ↦ ∑' j : ℕ, g j θ := by
    funext θ
    dsimp only [W, g]
    rw [floquetFun_lacunaryCrystalWeights, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  have hg_deriv (j : ℕ) (θ : ℝ) : HasDerivAt (g j) (g' j θ) θ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (n j : ℝ) * x)
        (2 * Real.pi * (n j : ℝ)) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi * (n j : ℝ))
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * (n j : ℝ) * x))
        (-Real.sin (2 * Real.pi * (n j : ℝ) * θ) * (2 * Real.pi * (n j : ℝ))) θ := h1.cos
    have h3 := h2.const_mul (2 * μ j)
    convert h3 using 1; dsimp only [g']; ring
  have hg'_bd (j : ℕ) (θ : ℝ) : ‖g' j θ‖ ≤ u j := by
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (hμ0 j) (Nat.cast_nonneg _)))]
    exact mul_le_of_le_one_right
      (mul_nonneg (by positivity) (mul_nonneg (hμ0 j) (Nat.cast_nonneg _)))
      (Real.abs_sin_le_one _)
  have hg0 : Summable fun j : ℕ ↦ g j 0 := by
    simpa [g] using hμ_sum.mul_left 2
  have hderiv (θ : ℝ) : HasDerivAt (floquetFun W) (∑' j : ℕ, g' j θ) θ := by
    rw [hfloq_eq]; exact hasDerivAt_tsum hu hg_deriv hg'_bd hg0 θ
  have hderiv_cont : Continuous (fun θ : ℝ ↦ ∑' j : ℕ, g' j θ) :=
    continuous_tsum (fun j ↦ by dsimp only [g']; fun_prop) hu hg'_bd
  have hlevel (y : ℝ) :
      volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | (∑' j : ℕ, g' j θ) = y}) = 0 := by
    let b : ℕ → ℝ := fun j ↦ -(4 * Real.pi * (μ j * (n j : ℝ)))
    have hb_sum : Summable (fun j ↦ |b j|) := by
      refine hu.congr fun j ↦ ?_
      dsimp only [b, u]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (hμ0 j) (Nat.cast_nonneg _)))]
    have hb_nc : ∃ j : ℕ, (0 : ℝ) ≠ 0 ∨ b j ≠ 0 := by
      obtain ⟨j, hj⟩ := hnc
      refine ⟨j, Or.inr ?_⟩
      dsimp only [b]
      have hnj : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hn.pos j
      have h4pi : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      exact neg_ne_zero.mpr (mul_ne_zero h4pi (mul_ne_zero hj.ne' hnj.ne'))
    have hvol := AddCircle.volume_levelSet_eq_zero_of_isHadamardLacunary hn 0
      (fun _ ↦ 0) b (by simp [summable_zero]) hb_sum hb_nc y
    convert hvol using 3
    ext θ; simp [g', b]
  have hvdc := c1_vanDerCorput (h := floquetFun W) (h' := fun θ ↦ ∑' j : ℕ, g' j θ)
    (χ := fun _ ↦ (1 : ℂ)) (fun θ _ ↦ (hderiv θ).hasDerivWithinAt)
    hderiv_cont.continuousOn continuousOn_const hlevel
  have hscale : Tendsto (fun t : ℝ ↦ t / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    rw [Filter.cocompact, Filter.tendsto_iInf]
    intro K
    rw [Filter.tendsto_iInf]
    intro hK
    rw [Filter.tendsto_principal]
    have hKc : IsCompact ((fun x : ℝ ↦ 2 * Real.pi * x) '' K) :=
      hK.image (continuous_const.mul continuous_id)
    refine Filter.mem_cocompact.mpr ⟨(fun x : ℝ ↦ 2 * Real.pi * x) '' K, hKc, fun t ht hmem ↦ ?_⟩
    exact ht ⟨t / (2 * Real.pi), hmem, mul_div_cancel₀ t Real.two_pi_pos.ne'⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ opNorm_expOpL1ToLinfty_le_iSup_real W t) (hvdc.comp hscale)

/-! ### 2. Theorem 4.3 (`thm:c1+alphavandercorput`): Counterexample and repaired estimate -/

private lemma holderSeminormOn_le_of_bound {E : Type*} [NormedAddCommGroup E] {α M : ℝ}
    {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ M * |x - y| ^ α) :
    holderSeminormOn α f ≤ M := by
  rw [holderSeminormOn_def]
  refine csSup_le ⟨‖f 0 - f 1‖ / |(0 : ℝ) - 1| ^ α, 0, ⟨le_rfl, zero_le_one⟩, 1,
    ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩ ?_
  rintro r ⟨x, hx, y, hy, hxy, rfl⟩
  have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
  exact (div_le_iff₀ hpos).mpr (hf x hx y hy)

private lemma holderSeminormOn_nonneg {E : Type*} [NormedAddCommGroup E] {α M : ℝ}
    {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ M * |x - y| ^ α) :
    0 ≤ holderSeminormOn α f := by
  rw [holderSeminormOn_def]
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y ∧
      r = ‖f x - f y‖ / |x - y| ^ α} := by
    refine ⟨M, fun r hr ↦ ?_⟩
    rcases hr with ⟨x, hx, y, hy, hxy, rfl⟩
    have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
    exact (div_le_iff₀ hpos).mpr (hf x hx y hy)
  refine le_trans (by positivity) (le_csSup hbdd
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one, rfl⟩)

private lemma norm_sub_le_holderSeminormOn {E : Type*} [NormedAddCommGroup E] {α M : ℝ}
    {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ M * |x - y| ^ α)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖f x - f y‖ ≤ holderSeminormOn α f * |x - y| ^ α := by
  by_cases hxy : x = y
  · subst hxy
    simp [mul_nonneg (holderSeminormOn_nonneg hf) (Real.rpow_nonneg le_rfl α)]
  · have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
    rw [← div_le_iff₀ hpos, holderSeminormOn_def]
    refine le_csSup ⟨M, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩
    rintro r ⟨a, ha, b, hb, hab, rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) α)).mpr
      (hf a ha b hb)

private lemma continuousOn_of_holderOn {E : Type*} [NormedAddCommGroup E] {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ M * |x - y| ^ α) :
    ContinuousOn f (Set.Icc 0 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨(ε / (M + 1)) ^ α⁻¹, Real.rpow_pos_of_pos (by positivity) _, fun y hy hxy ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖f y - f x‖ ≤ M * |y - x| ^ α := hf y hy x hx
    _ ≤ (M + 1) * |y - x| ^ α := mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (abs_nonneg _) _)
    _ < (M + 1) * ((ε / (M + 1)) ^ α⁻¹) ^ α := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        exact Real.rpow_lt_rpow (abs_nonneg _) (by simpa [Real.dist_eq] using hxy) hα
    _ = ε := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one,
          mul_div_cancel₀ _ (by positivity)]

private lemma norm_le_holderNormOn {E : Type*} [NormedAddCommGroup E] {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ M * |x - y| ^ α)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖f x‖ ≤ holderNormOn α f := by
  rw [holderNormOn_def]
  have hcont : ContinuousOn (fun y ↦ ‖f y‖) (Set.Icc 0 1) :=
    (continuousOn_of_holderOn hα hM hf).norm
  have hbdd : BddAbove ((fun y ↦ ‖f y‖) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans
    (le_add_of_nonneg_right (holderSeminormOn_nonneg hf))

private lemma holderSeminormOn_le_holderNormOn {E : Type*} [NormedAddCommGroup E] {α M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ M * |x - y| ^ α) :
    holderSeminormOn α f ≤ holderNormOn α f := by
  rw [holderNormOn_def]
  have hcont : ContinuousOn (fun y ↦ ‖f y‖) (Set.Icc 0 1) :=
    (continuousOn_of_holderOn hα hM hf).norm
  have hbdd : BddAbove ((fun y ↦ ‖f y‖) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hsup_nn : 0 ≤ sSup ((fun y ↦ ‖f y‖) '' Set.Icc (0 : ℝ) 1) :=
    (norm_nonneg (f 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  linarith

private lemma holderNormOn_le_c1AlphaNormOn {α : ℝ} {h h' : ℝ → ℝ}
    (hh : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' θ) (Set.Icc 0 1) θ) :
    holderNormOn α h' ≤ c1AlphaNormOn α h h' := by
  rw [c1AlphaNormOn_def]
  have hcont : ContinuousOn (fun y ↦ |h y|) (Set.Icc 0 1) :=
    ContinuousOn.abs (fun θ hθ ↦ (hh θ hθ).continuousWithinAt)
  have hbdd : BddAbove ((fun y ↦ |h y|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hsup_nn : 0 ≤ sSup ((fun y ↦ |h y|) '' Set.Icc (0 : ℝ) 1) :=
    (abs_nonneg (h 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  linarith

/-- **Counterexample for the literal homogeneous bound in Theorem 4.3
(`thm:c1+alphavandercorput`, `CCrystals.tex:943-948`)**: with `C₀ = 2`, `α = 1/2`, `χ ≡ 1`,
`ξ = 1`, and `h_γ(θ) = (1/2) 2^{-1/γ} θ²`, every `h_γ` satisfies the Frostman bound with constant
`C₀ = 2`, yet `‖h_γ‖_{C^{3/2}} = (5/2) 2^{-1/γ} → 0` as `γ → 0⁺` while the oscillatory integral at
`m = 0` stays `≥ 1/2`. Hence the literal homogeneous factor `C(C₀) ‖h‖_{C^{1+α}}` fails and must
be replaced by `C(C₀) (1 + ‖h‖_{C^{1+α}})`. -/
theorem counterexample_c1Alpha_vanDerCorput_homogeneous :
    ¬ ∃ C : ℝ, ∀ (γ : ℝ), 0 < γ → γ < 1 →
      ∀ (h h' : ℝ → ℝ) (χ : ℝ → ℂ),
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' θ) (Set.Icc 0 1) θ) →
        (∃ M ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |h' x - h' y| ≤ M * |x - y| ^ (1 / 2 : ℝ)) →
        (∃ M ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          ‖χ x - χ y‖ ≤ M * |x - y| ^ (1 / 2 : ℝ)) →
        (∀ u v : ℝ, u ≤ v →
          volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹' Set.Icc u v) ≤ 2 * (v - u) ^ γ) →
        ∀ ξ : ℝ, 1 ≤ |ξ| →
          (⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ‖) ≤
            C * c1AlphaNormOn (1 / 2) h h' * holderNormOn (1 / 2) χ *
              |ξ| ^ (-(1 / 2 : ℝ) * γ / 6) := by
  rintro ⟨C, hC⟩
  let K : ℝ := max (max C 1) 10
  have hK10 : 10 ≤ K := le_max_right _ _
  have hKC : C ≤ K := (le_max_left C 1).trans (le_max_left _ _)
  let γ : ℝ := (Real.logb 2 (10 * Real.pi * K))⁻¹
  have h10piK : 200 ≤ 10 * Real.pi * K := by nlinarith [Real.two_le_pi]
  have hlog_gt1 : 1 < Real.logb 2 (10 * Real.pi * K) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_one]; linarith
  have hγ0 : 0 < γ := inv_pos.mpr (zero_lt_one.trans hlog_gt1)
  have hγ1 : γ < 1 := inv_lt_one_of_one_lt₀ hlog_gt1
  let s : ℝ := (2 : ℝ) ^ (-(1 / γ))
  have hs_eq : s = (10 * Real.pi * K)⁻¹ := by
    dsimp only [s, γ]
    rw [div_inv_eq_mul, one_mul, Real.rpow_neg zero_le_two,
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  let h : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * s * θ ^ 2
  let h' : ℝ → ℝ := fun θ ↦ s * θ
  let χ : ℝ → ℂ := fun _ ↦ 1
  have hh_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' θ) (Set.Icc 0 1) θ := fun θ _ ↦ by
    have hd : HasDerivAt h (h' θ) θ := by
      have := ((hasDerivAt_pow 2 θ).const_mul ((1 / 2 : ℝ) * s))
      convert this using 1; dsimp only [h']; ring
    exact hd.hasDerivWithinAt
  have hh'_hold : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |h' x - h' y| ≤ s * |x - y| ^ (1 / 2 : ℝ) := fun x hx y hy ↦ by
    dsimp only [h']
    rw [← mul_sub, abs_mul, abs_of_pos hs_pos]
    refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
    have hxy1 : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hxy1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hχ_hold : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖χ x - χ y‖ ≤ 0 * |x - y| ^ (1 / 2 : ℝ) := by simp [χ]
  have hfrost : ∀ u v : ℝ, u ≤ v →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹' Set.Icc u v) ≤ 2 * (v - u) ^ γ := by
    intro u v huv
    have hsub : Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹' Set.Icc u v ⊆ Set.Icc (u / s) (v / s) := by
      rintro θ ⟨_, hθ1, hθ2⟩
      exact ⟨(div_le_iff₀ hs_pos).mpr (by simpa [h', mul_comm] using hθ1),
        (le_div_iff₀ hs_pos).mpr (by simpa [h', mul_comm] using hθ2)⟩
    have hle1 : volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹' Set.Icc u v) ≤ 1 :=
      (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans_eq
        (by simp [Real.volume_real_Icc])
    have hle2 : volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹' Set.Icc u v) ≤ (v - u) / s :=
      (measureReal_mono hsub measure_Icc_lt_top.ne).trans_eq (by
        rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right huv hs_pos.le), sub_div])
    have hs_pow : s ^ (-γ) = 2 := by
      dsimp only [s]
      rw [← Real.rpow_mul zero_le_two, show -(1 / γ) * -γ = 1 by field_simp [hγ0.ne'],
        Real.rpow_one]
    have hrhs : ((v - u) / s) ^ γ = 2 * (v - u) ^ γ := by
      rw [Real.div_rpow (sub_nonneg.mpr huv) hs_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hs_pos.le, hs_pow, mul_comm]
    by_cases hcmp : v - u ≤ s
    · have hdiv1 : (v - u) / s ≤ 1 := (div_le_one hs_pos).mpr hcmp
      refine hle2.trans ?_
      rw [← hrhs]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg (sub_nonneg.mpr huv) hs_pos.le) hdiv1 hγ0.le hγ1.le
    · push Not at hcmp
      have hdiv1 : 1 ≤ (v - u) / s := (one_le_div hs_pos).mpr hcmp.le
      refine hle1.trans ?_
      rw [← hrhs]
      exact Real.one_le_rpow hdiv1 hγ0.le
  have hspec := hC γ hγ0 hγ1 h h' χ hh_deriv ⟨s, hs_pos.le, hh'_hold⟩ ⟨0, le_rfl, hχ_hold⟩
    hfrost 1 (by norm_num)
  have hc1_le : c1AlphaNormOn (1 / 2) h h' ≤ (5 / 2 : ℝ) * s := by
    rw [c1AlphaNormOn_def, holderNormOn_def]
    have h1 : sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) ≤ (1 / 2 : ℝ) * s := by
      refine csSup_le ⟨|h 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [h]
      rw [abs_of_nonneg (by positivity)]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith [hs_pos]
    have h2 : sSup ((fun x ↦ ‖h' x‖) '' Set.Icc (0 : ℝ) 1) ≤ s := by
      refine csSup_le ⟨‖h' 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [h']
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hx.1])]
      nlinarith [hx.2]
    have h3 : holderSeminormOn (1 / 2) h' ≤ s :=
      holderSeminormOn_le_of_bound (by simpa [Real.norm_eq_abs] using hh'_hold)
    linarith
  have hχ_norm : holderNormOn (1 / 2) χ ≤ 1 := by
    rw [holderNormOn_def]
    have h1 : sSup ((fun x ↦ ‖χ x‖) '' Set.Icc (0 : ℝ) 1) ≤ 1 :=
      csSup_le ⟨‖χ 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; simp [χ])
    have h2 : holderSeminormOn (1 / 2) χ ≤ 0 := holderSeminormOn_le_of_bound hχ_hold
    linarith
  have hχ_nn : 0 ≤ holderNormOn (1 / 2) χ :=
    (norm_nonneg (χ 0)).trans
      (norm_le_holderNormOn (by norm_num) le_rfl hχ_hold ⟨le_rfl, zero_le_one⟩)
  have hc1_nn : 0 ≤ c1AlphaNormOn (1 / 2) h h' := by
    have := holderNormOn_le_c1AlphaNormOn (α := 1 / 2) hh_deriv
    have := norm_le_holderNormOn (α := 1 / 2) (f := h') (by norm_num) hs_pos.le
      (by simpa [Real.norm_eq_abs] using hh'_hold) (x := 0) ⟨le_rfl, zero_le_one⟩
    linarith [norm_nonneg (h' 0)]
  have hbdd : BddAbove (Set.range fun m : ℝ ↦ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (((1 : ℝ) * h θ - m * θ : ℝ) : ℂ)) * χ θ‖) := by
    refine ⟨1, ?_⟩; rintro _ ⟨m, rfl⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦ ?_).trans_eq
      (by simp)
    rw [show χ θ = 1 from rfl, mul_one,
      show 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℝ) * h θ - m * θ : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (h θ - m * θ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hlo : (1 / 2 : ℝ) ≤ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (((1 : ℝ) * h θ - 0 * θ : ℝ) : ℂ)) * χ θ‖ := by
    have hdiff : ‖(∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (((1 : ℝ) * h θ - 0 * θ : ℝ) : ℂ)) * χ θ) - 1‖ ≤
        Real.pi * s := by
      have h1 : (∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (((1 : ℝ) * h θ - 0 * θ : ℝ) : ℂ)) * χ θ) - 1 =
          ∫ θ in (0 : ℝ)..1, (Complex.exp (Complex.I * ((2 * Real.pi * h θ : ℝ) : ℂ)) - 1) := by
        symm
        rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun θ : ℝ ↦
            Complex.exp (Complex.I * ((2 * Real.pi * h θ : ℝ) : ℂ))).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [show χ θ = 1 from rfl, mul_one]; congr 1; push_cast; ring
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.pi * s)
        fun θ hθ ↦ ?_).trans_eq (by simp)
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hcexp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
        have h2 : Complex.exp (Complex.I * (x : ℂ)) - 1 =
            2 * Complex.I * Complex.exp ((x / 2 : ℝ) * Complex.I) * (Real.sin (x / 2) : ℂ) := by
          rw [show Complex.I * (x : ℂ) = ((2 * (x / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_two_mul,
            show Real.cos (2 * (x / 2)) = 1 - 2 * Real.sin (x / 2) ^ 2 by
              rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (x / 2)]]
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [h2, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        calc 2 * |Real.sin (x / 2)| ≤ 2 * |x / 2| :=
              mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
          _ = |x| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
      refine (hcexp (2 * Real.pi * h θ)).trans ?_
      dsimp only [h]
      rw [abs_of_nonneg (by positivity)]
      have hθ1 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1.le, hθ.2]
      have h2eq : 2 * Real.pi * (1 / 2 * s * θ ^ 2) = Real.pi * s * θ ^ 2 := by ring
      rw [h2eq]
      exact mul_le_of_le_one_right (mul_nonneg Real.pi_pos.le hs_pos.le) hθ1
    have hpi_s : Real.pi * s ≤ 1 / 2 := by
      rw [hs_eq, show Real.pi * (10 * Real.pi * K)⁻¹ = (10 * K)⁻¹ by
        field_simp [Real.pi_ne_zero]]
      have h2le : (2 : ℝ) ≤ 10 * K := by linarith
      exact (inv_anti₀ (by norm_num) h2le).trans (by norm_num)
    have htri := norm_sub_norm_le (1 : ℂ) (∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (((1 : ℝ) * h θ - 0 * θ : ℝ) : ℂ)) * χ θ)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hup : C * c1AlphaNormOn (1 / 2) h h' * holderNormOn (1 / 2) χ *
      |(1 : ℝ)| ^ (-(1 / 2 : ℝ) * γ / 6) ≤ 1 / 4 := by
    rw [abs_one, Real.one_rpow, mul_one]
    have hs_le : s ≤ (10 * K)⁻¹ := by
      rw [hs_eq]
      exact inv_anti₀ (by positivity) (by nlinarith [Real.two_le_pi])
    calc C * c1AlphaNormOn (1 / 2) h h' * holderNormOn (1 / 2) χ
        ≤ K * ((5 / 2 : ℝ) * s) * 1 := by
          have h1 : C * c1AlphaNormOn (1 / 2) h h' ≤ K * ((5 / 2 : ℝ) * s) :=
            (mul_le_mul_of_nonneg_right hKC hc1_nn).trans
              (mul_le_mul_of_nonneg_left hc1_le (by linarith))
          exact mul_le_mul h1 hχ_norm hχ_nn (by positivity)
      _ ≤ K * ((5 / 2 : ℝ) * (10 * K)⁻¹) * 1 := by gcongr
      _ = 1 / 4 := by field_simp [show K ≠ 0 by linarith]; ring
  have hle := hlo.trans ((le_ciSup hbdd (0 : ℝ)).trans hspec)
  linarith

/-- **Theorem 4.3 (`thm:c1+alphavandercorput`, `CCrystals.tex:943-948`, repaired)**: for
`α, γ ∈ (0, 1)` and `C₀ > 0`, there exists `C ≥ 1` depending only on `C₀` such that any
`h ∈ C^{1+α}([0,1])` whose derivative satisfies the Frostman sublevel bound `C₀ |I|^γ` and any
`χ ∈ C^α([0,1])` obey the uniform oscillatory estimate
`sup_m |∫_0^1 e^{2π i (ξ h(θ) - m θ)} χ(θ) dθ| ≤ C (1 + ‖h‖_{C^{1+α}}) ‖χ‖_{C^α} |ξ|^{-αγ/6}`
for all `|ξ| ≥ 1`. -/
theorem c1Alpha_vanDerCorput {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α γ : ℝ}, 0 < α → α < 1 → 0 < γ → γ < 1 →
      ∀ {h h' : ℝ → ℝ} {χ : ℝ → ℂ},
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' θ) (Set.Icc 0 1) θ) →
        (∃ M ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |h' x - h' y| ≤ M * |x - y| ^ α) →
        (∃ M ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          ‖χ x - χ y‖ ≤ M * |x - y| ^ α) →
        (∀ u v : ℝ, u ≤ v →
          volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹' Set.Icc u v) ≤ C₀ * (v - u) ^ γ) →
        ∀ ξ : ℝ, 1 ≤ |ξ| →
          (⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ‖) ≤
            C * (1 + c1AlphaNormOn α h h') * holderNormOn α χ * |ξ| ^ (-(α * γ) / 6) := by
  refine ⟨3 + 8 * Real.pi + 4 * C₀, by linarith [Real.pi_pos], ?_⟩
  intro α γ hα0 hα1 hγ0 hγ1 h h' χ hh ⟨Mh, hMh, hh'_hold⟩ ⟨Mχ, hMχ, hχ_hold⟩ hfrost ξ hξ1
  have hξ_pos : 0 < |ξ| := zero_lt_one.trans_le hξ1
  have hξ_ne : ξ ≠ 0 := abs_pos.mp hξ_pos
  let H : ℝ := c1AlphaNormOn α h h'
  let X : ℝ := holderNormOn α χ
  have hh'_hold_norm : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖h' x - h' y‖ ≤ Mh * |x - y| ^ α := by simpa [Real.norm_eq_abs] using hh'_hold
  have hH_nn : 0 ≤ H := by
    have h1 := norm_le_holderNormOn hα0 hMh hh'_hold_norm (x := 0) ⟨le_rfl, zero_le_one⟩
    have h2 := holderNormOn_le_c1AlphaNormOn (α := α) hh
    linarith [norm_nonneg (h' 0)]
  have hX_nn : 0 ≤ X :=
    (norm_nonneg (χ 0)).trans (norm_le_holderNormOn hα0 hMχ hχ_hold ⟨le_rfl, zero_le_one⟩)
  have hχ_cont : ContinuousOn χ (Set.Icc 0 1) := continuousOn_of_holderOn hα0 hMχ hχ_hold
  have hχ_bdd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖χ θ‖ ≤ X := fun θ hθ ↦
    norm_le_holderNormOn hα0 hMχ hχ_hold hθ
  have hχ_semi : holderSeminormOn α χ ≤ X := holderSeminormOn_le_holderNormOn hα0 hMχ hχ_hold
  have hh'_semi : holderSeminormOn α h' ≤ H :=
    (holderSeminormOn_le_holderNormOn hα0 hMh hh'_hold_norm).trans
      (holderNormOn_le_c1AlphaNormOn (α := α) hh)
  let p : ℝ := 2 / (2 + α)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hbase_ge1 : 1 ≤ |ξ| ^ p := Real.one_le_rpow hξ1 hp_pos.le
  let n : ℕ := Nat.floor (Real.logb 2 (|ξ| ^ p))
  have hlog_nn : 0 ≤ Real.logb 2 (|ξ| ^ p) := Real.logb_nonneg (by norm_num) hbase_ge1
  have hn_le : (n : ℝ) ≤ Real.logb 2 (|ξ| ^ p) := Nat.floor_le hlog_nn
  have hn_gt : Real.logb 2 (|ξ| ^ p) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  let δ : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have h2n_le : (2 : ℝ) ^ n ≤ |ξ| ^ p := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 (|ξ| ^ p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_le
      _ = |ξ| ^ p := Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hbase_ge1)
  have h2n_gt : |ξ| ^ p ≤ 2 * (2 : ℝ) ^ n := by
    calc |ξ| ^ p = (2 : ℝ) ^ Real.logb 2 (|ξ| ^ p) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hbase_ge1)).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_gt.le
      _ = 2 * (2 : ℝ) ^ n := by
          rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one, mul_comm]
  have hδ_eq : δ = ((2 : ℝ) ^ n)⁻¹ := by dsimp only [δ]; rw [zpow_neg, zpow_natCast]
  have hδ_lo : |ξ| ^ (-p) ≤ δ := by
    rw [hδ_eq, Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (by positivity) h2n_le
  have hδ_hi : δ ≤ 2 * |ξ| ^ (-p) := by
    rw [hδ_eq, Real.rpow_neg hξ_pos.le]
    have h1 : (2 * (2 : ℝ) ^ n)⁻¹ ≤ (|ξ| ^ p)⁻¹ := inv_anti₀ (by positivity) h2n_gt
    rw [mul_inv] at h1
    linarith
  have hδ_pow_α : δ ^ α ≤ 2 * |ξ| ^ (-(2 * α / (2 + α))) := by
    have h2α : (2 : ℝ) ^ α ≤ 2 := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
    calc δ ^ α ≤ (2 * |ξ| ^ (-p)) ^ α := Real.rpow_le_rpow hδ_pos.le hδ_hi hα0.le
      _ = (2 : ℝ) ^ α * (|ξ| ^ (-p)) ^ α := Real.mul_rpow two_pos.le (by positivity)
      _ = (2 : ℝ) ^ α * |ξ| ^ (-(2 * α / (2 + α))) := by
          rw [← Real.rpow_mul hξ_pos.le]; congr 2; dsimp only [p]; ring
      _ ≤ 2 * |ξ| ^ (-(2 * α / (2 + α))) := mul_le_mul_of_nonneg_right h2α (by positivity)
  have hexp1 : -(2 * α / (2 + α)) ≤ -(α * γ) / 6 := by
    have h2α_pos : 0 < 2 + α := by linarith
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) h2α_pos]
    have : γ * (2 + α) ≤ 3 := by nlinarith
    nlinarith
  have hexp2 : -(α / (2 + α)) ≤ -(α * γ) / 6 := by
    have h2α_pos : 0 < 2 + α := by linarith
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) h2α_pos]
    have : γ * (2 + α) ≤ 3 := by nlinarith
    nlinarith
  have hexp3 : -(α / (2 * (2 + α))) ≤ -(α / 6) := by
    have h2α_pos : 0 < 2 * (2 + α) := by linarith
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) h2α_pos]
    nlinarith
  have hexp4 : -(α / 6) ≤ -(α * γ) / 6 := by
    rw [neg_div, neg_le_neg_iff]; gcongr; nlinarith
  have hexp5 : -(2 * α / (2 + α)) ≤ -(α / 6) := by
    have h2α_pos : 0 < 2 + α := by linarith
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) h2α_pos]
    nlinarith
  let σ : ℝ := (Real.pi * |ξ| * δ)⁻¹
  have hsqrtσ : Real.sqrt σ ≤ |ξ| ^ (-(α / 6)) := by
    have h1 : |ξ| ^ (α / (2 + α)) ≤ Real.pi * |ξ| * δ := by
      have hmul : |ξ| * |ξ| ^ (-p) = |ξ| ^ (α / (2 + α)) := by
        calc |ξ| * |ξ| ^ (-p) = |ξ| ^ (1 : ℝ) * |ξ| ^ (-p) := by rw [Real.rpow_one]
          _ = |ξ| ^ ((1 : ℝ) + -p) := (Real.rpow_add hξ_pos 1 (-p)).symm
          _ = |ξ| ^ (α / (2 + α)) := by
              congr 1; dsimp only [p]; field_simp [show (2 : ℝ) + α ≠ 0 by linarith]; ring
      calc |ξ| ^ (α / (2 + α)) = 1 * (|ξ| * |ξ| ^ (-p)) := by rw [one_mul, hmul]
        _ ≤ Real.pi * (|ξ| * δ) := mul_le_mul (by linarith [Real.two_le_pi])
            (mul_le_mul_of_nonneg_left hδ_lo hξ_pos.le) (by positivity) Real.pi_pos.le
        _ = Real.pi * |ξ| * δ := by ring
    have h2 : σ ≤ |ξ| ^ (-(α / (2 + α))) := by
      rw [Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (by positivity) h1
    calc Real.sqrt σ ≤ Real.sqrt (|ξ| ^ (-(α / (2 + α)))) := Real.sqrt_le_sqrt h2
      _ = |ξ| ^ (-(α / (2 * (2 + α)))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hξ_pos.le]; congr 1
          field_simp [show (2 : ℝ) + α ≠ 0 by linarith]
      _ ≤ |ξ| ^ (-(α / 6)) := Real.rpow_le_rpow_of_exponent_le hξ1 hexp3
  have hterm1 : X * δ ^ α ≤ 2 * X * |ξ| ^ (-(α * γ) / 6) := by
    calc X * δ ^ α ≤ X * (2 * |ξ| ^ (-(2 * α / (2 + α)))) :=
          mul_le_mul_of_nonneg_left hδ_pow_α hX_nn
      _ = 2 * X * |ξ| ^ (-(2 * α / (2 + α))) := by ring
      _ ≤ 2 * X * |ξ| ^ (-(α * γ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hξ1 hexp1) (by positivity)
  have hterm2 : X * (2 * Real.pi * |ξ| * δ * (H * δ ^ α)) ≤
      8 * Real.pi * H * X * |ξ| ^ (-(α * γ) / 6) := by
    have hδ_1α : |ξ| * δ * δ ^ α ≤ 4 * |ξ| ^ (-(α / (2 + α))) := by
      have h1 : |ξ| * (2 * |ξ| ^ (-p)) * (2 * |ξ| ^ (-(2 * α / (2 + α)))) =
          4 * |ξ| ^ (-(α / (2 + α))) := by
        have hsum : (1 : ℝ) + (-p) + (-(2 * α / (2 + α))) = -(α / (2 + α)) := by
          dsimp only [p]; field_simp [show (2 : ℝ) + α ≠ 0 by linarith]; ring
        calc |ξ| * (2 * |ξ| ^ (-p)) * (2 * |ξ| ^ (-(2 * α / (2 + α))))
            = 4 * (|ξ| ^ (1 : ℝ) * |ξ| ^ (-p) * |ξ| ^ (-(2 * α / (2 + α)))) := by
              rw [Real.rpow_one]; ring
          _ = 4 * |ξ| ^ ((1 : ℝ) + (-p) + (-(2 * α / (2 + α)))) := by
              rw [← Real.rpow_add hξ_pos, ← Real.rpow_add hξ_pos]
          _ = 4 * |ξ| ^ (-(α / (2 + α))) := by rw [hsum]
      calc |ξ| * δ * δ ^ α ≤ |ξ| * (2 * |ξ| ^ (-p)) * (2 * |ξ| ^ (-(2 * α / (2 + α)))) := by
            gcongr
        _ = 4 * |ξ| ^ (-(α / (2 + α))) := h1
    calc X * (2 * Real.pi * |ξ| * δ * (H * δ ^ α))
        = 2 * Real.pi * H * X * (|ξ| * δ * δ ^ α) := by ring
      _ ≤ 2 * Real.pi * H * X * (4 * |ξ| ^ (-(α / (2 + α)))) :=
          mul_le_mul_of_nonneg_left hδ_1α (by positivity)
      _ = 8 * Real.pi * H * X * |ξ| ^ (-(α / (2 + α))) := by ring
      _ ≤ 8 * Real.pi * H * X * |ξ| ^ (-(α * γ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hξ1 hexp2) (by positivity)
  have hterm3 : X * Real.sqrt σ ≤ X * |ξ| ^ (-(α * γ) / 6) :=
    mul_le_mul_of_nonneg_left (hsqrtσ.trans (Real.rpow_le_rpow_of_exponent_le hξ1 hexp4)) hX_nn
  have hr_le : 2 * (H * δ ^ α + Real.sqrt σ) ≤ 4 * (1 + H) * |ξ| ^ (-(α / 6)) := by
    have hHδ : H * δ ^ α ≤ 2 * H * |ξ| ^ (-(α / 6)) := by
      calc H * δ ^ α ≤ H * (2 * |ξ| ^ (-(2 * α / (2 + α)))) :=
            mul_le_mul_of_nonneg_left hδ_pow_α hH_nn
        _ = 2 * H * |ξ| ^ (-(2 * α / (2 + α))) := by ring
        _ ≤ 2 * H * |ξ| ^ (-(α / 6)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hξ1 hexp5) (by positivity)
    linarith [Real.rpow_pos_of_pos hξ_pos (-(α / 6))]
  have hterm4_r : C₀ * (2 * (H * δ ^ α + Real.sqrt σ)) ^ γ ≤
      4 * C₀ * (1 + H) * |ξ| ^ (-(α * γ) / 6) := by
    have h4H : (4 * (1 + H)) ^ γ ≤ 4 * (1 + H) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : (1 : ℝ) ≤ 4 * (1 + H)) hγ1.le
    calc C₀ * (2 * (H * δ ^ α + Real.sqrt σ)) ^ γ
        ≤ C₀ * (4 * (1 + H) * |ξ| ^ (-(α / 6))) ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr_le hγ0.le) hC₀.le
      _ = C₀ * ((4 * (1 + H)) ^ γ * (|ξ| ^ (-(α / 6))) ^ γ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = C₀ * (4 * (1 + H)) ^ γ * |ξ| ^ (-(α * γ) / 6) := by
          rw [← Real.rpow_mul hξ_pos.le, show -(α / 6) * γ = -(α * γ) / 6 by ring]; ring
      _ ≤ C₀ * (4 * (1 + H)) * |ξ| ^ (-(α * γ) / 6) := by gcongr
      _ = 4 * C₀ * (1 + H) * |ξ| ^ (-(α * γ) / 6) := by ring
  refine ciSup_le fun m ↦ ?_
  have hdy := oscIntegral_dyadic_bound (ωχ := X * δ ^ α) (ωh' := H * δ ^ α) hh hχ_cont hX_nn
    (by positivity) (by positivity) hχ_bdd n
    (fun x hx y hy hxy ↦
      (norm_sub_le_holderSeminormOn hχ_hold hx hy).trans
        (mul_le_mul hχ_semi (Real.rpow_le_rpow (abs_nonneg _) hxy hα0.le)
          (Real.rpow_nonneg (abs_nonneg _) _) hX_nn))
    (fun x hx y hy hxy ↦ by
      have h1 := (norm_sub_le_holderSeminormOn hh'_hold_norm hx hy).trans
        (mul_le_mul hh'_semi (Real.rpow_le_rpow (abs_nonneg _) hxy hα0.le)
          (Real.rpow_nonneg (abs_nonneg _) _) hH_nn)
      rw [Real.norm_eq_abs] at h1
      exact h1) hξ_ne m
  dsimp only at hdy
  have hvol : X * volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹'
      Set.Icc (m / ξ - (H * δ ^ α + Real.sqrt σ)) (m / ξ + (H * δ ^ α + Real.sqrt σ))) ≤
      4 * C₀ * (1 + H) * X * |ξ| ^ (-(α * γ) / 6) := by
    have h1 := hfrost (m / ξ - (H * δ ^ α + Real.sqrt σ)) (m / ξ + (H * δ ^ α + Real.sqrt σ))
      (by linarith [Real.sqrt_nonneg σ, mul_nonneg hH_nn (Real.rpow_nonneg hδ_pos.le α)])
    rw [show m / ξ + (H * δ ^ α + Real.sqrt σ) - (m / ξ - (H * δ ^ α + Real.sqrt σ)) =
      2 * (H * δ ^ α + Real.sqrt σ) by ring] at h1
    calc X * volume.real _ ≤ X * (C₀ * (2 * (H * δ ^ α + Real.sqrt σ)) ^ γ) :=
          mul_le_mul_of_nonneg_left h1 hX_nn
      _ ≤ X * (4 * C₀ * (1 + H) * |ξ| ^ (-(α * γ) / 6)) :=
          mul_le_mul_of_nonneg_left hterm4_r hX_nn
      _ = 4 * C₀ * (1 + H) * X * |ξ| ^ (-(α * γ) / 6) := by ring
  have hpow_nn : 0 ≤ |ξ| ^ (-(α * γ) / 6) := Real.rpow_nonneg hξ_pos.le _
  have hsum4 : X * δ ^ α + X * (2 * Real.pi * |ξ| * δ * (H * δ ^ α)) + X * Real.sqrt σ +
      X * volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹'
        Set.Icc (m / ξ - (H * δ ^ α + Real.sqrt σ)) (m / ξ + (H * δ ^ α + Real.sqrt σ))) ≤
      2 * X * |ξ| ^ (-(α * γ) / 6) + 8 * Real.pi * H * X * |ξ| ^ (-(α * γ) / 6) +
        X * |ξ| ^ (-(α * γ) / 6) + 4 * C₀ * (1 + H) * X * |ξ| ^ (-(α * γ) / 6) :=
    add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hvol
  calc ‖∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ)) * χ θ‖
      ≤ X * δ ^ α + X * (2 * Real.pi * |ξ| * δ * (H * δ ^ α)) + X * Real.sqrt σ +
          X * volume.real (Set.Icc (0 : ℝ) 1 ∩ h' ⁻¹'
            Set.Icc (m / ξ - (H * δ ^ α + Real.sqrt σ)) (m / ξ + (H * δ ^ α + Real.sqrt σ))) := hdy
    _ ≤ 2 * X * |ξ| ^ (-(α * γ) / 6) + 8 * Real.pi * H * X * |ξ| ^ (-(α * γ) / 6) +
          X * |ξ| ^ (-(α * γ) / 6) + 4 * C₀ * (1 + H) * X * |ξ| ^ (-(α * γ) / 6) := hsum4
    _ = (3 + 8 * Real.pi * H + 4 * C₀ * (1 + H)) * X * |ξ| ^ (-(α * γ) / 6) := by ring
    _ ≤ (3 + 8 * Real.pi + 4 * C₀) * (1 + H) * X * |ξ| ^ (-(α * γ) / 6) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hX_nn) hpow_nn
        nlinarith [Real.pi_pos, hC₀]

/-! ### 3. Corollaries 4.4 & 4.5 / Theorem 1.6(ii): Analytic, exponentially decaying, and locally
finite crystals -/

/-- **Corollary 4.4 (oscillatory integral form)**: for any non-constant `1`-periodic real-analytic
function `h : ℝ → ℝ`, the uniform oscillatory integral decays polynomially in `|ξ|`. -/
theorem poly_oscIntegral_of_periodic_analytic {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h Set.univ)
    (hper : Function.Periodic h 1) (hnc : ∃ x y : ℝ, h x ≠ h y) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (σ : ℝ), 0 < σ ∧ ∀ ξ : ℝ, 1 ≤ |ξ| →
      (⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * ((ξ * h θ - m * θ : ℝ) : ℂ))‖) ≤
        C * |ξ| ^ (-σ) := by
  have hderiv_anal : AnalyticOnNhd ℝ (deriv h) Set.univ := fun x _ ↦ (hh x (mem_univ x)).deriv
  have hderiv_per : Function.Periodic (deriv h) 1 := fun x ↦ by
    have hd := (hh (x + 1) (mem_univ _)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t ↦ h (t + 1)) (deriv h (x + 1)) x := by
      have hc := hd.comp x ((hasDerivAt_id x).add_const (1 : ℝ))
      rw [mul_one] at hc
      exact hc
    have hfun : (fun t ↦ h (t + 1)) = h := funext hper
    rw [hfun] at hcomp
    exact hcomp.deriv.symm
  have hderiv_nc : ∃ x y : ℝ, deriv h x ≠ deriv h y := by
    by_contra hc
    push Not at hc
    have hconst : ∀ x : ℝ, deriv h x = deriv h 0 := fun x ↦ hc x 0
    have hlin : ∀ x : ℝ, h x = h 0 + deriv h 0 * x := fun x ↦ by
      let g : ℝ → ℝ := fun t ↦ h t - deriv h 0 * t
      have hg0 : ∀ t : ℝ, deriv g t = 0 := fun t ↦ by
        have hd := ((hh t (mem_univ t)).differentiableAt.hasDerivAt).sub
          ((hasDerivAt_id t).const_mul (deriv h 0))
        exact hd.deriv.trans (by rw [mul_one, hconst t, sub_self])
      have hge : h x - deriv h 0 * x = h 0 - deriv h 0 * 0 := is_const_of_deriv_eq_zero
        (fun t ↦ ((hh t (mem_univ t)).differentiableAt.sub
          (differentiableAt_id.const_mul (deriv h 0)))) hg0 x 0
      linarith
    have h1 := hper 0
    rw [zero_add, hlin 1, mul_one] at h1
    have hd0 : deriv h 0 = 0 := by linarith
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (by rw [hlin x, hlin y, hd0]; ring)
  obtain ⟨γ, ⟨hγ0, hγ1⟩, L, ⟨hL0, _⟩, hsub⟩ :=
    MeasureTheory.exists_frostman_sublevel_of_periodic_analytic hderiv_anal hderiv_per hderiv_nc
  let C₀ : ℝ := max (1 / 10 : ℝ) (L ^ (-γ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hfrost : ∀ u v : ℝ, u ≤ v →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ (deriv h) ⁻¹' Set.Icc u v) ≤ C₀ * (v - u) ^ γ := by
    intro u v huv
    by_cases hvu : v - u ≤ L
    · exact (hsub huv hvu).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (sub_nonneg.mpr huv) γ))
    · push Not at hvu
      have hle1 : volume.real (Set.Icc (0 : ℝ) 1 ∩ (deriv h) ⁻¹' Set.Icc u v) ≤ 1 :=
        (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans_eq
          (by simp [Real.volume_real_Icc])
      have h1 : 1 ≤ L ^ (-γ) * (v - u) ^ γ := by
        rw [Real.rpow_neg hL0.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hL0 γ)]
        exact Real.rpow_le_rpow hL0.le hvu.le hγ0.le
      exact hle1.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (sub_nonneg.mpr huv) γ)))
  have hd2_cont : ContinuousOn (deriv (deriv h)) (Set.Icc (0 : ℝ) 1) :=
    fun x _ ↦ (hderiv_anal x (mem_univ x)).deriv.continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont
  let M : ℝ := max M₂ 0
  have hh'_hold : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |deriv h x - deriv h y| ≤ M * |x - y| ^ (1 / 2 : ℝ) := fun x hx y hy ↦ by
    have hlip : |deriv h x - deriv h y| ≤ M * |x - y| := by
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv h) (s := Set.Icc 0 1)
        (fun z _ ↦ (hderiv_anal z (mem_univ z)).differentiableAt)
        (fun z hz ↦ (hM₂ z hz).trans (le_max_left M₂ 0)) (convex_Icc 0 1) hy hx
      simpa [Real.norm_eq_abs] using h1
    have hxy1 : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hxy1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  obtain ⟨C, hC1, hbound⟩ := c1Alpha_vanDerCorput hC₀
  have hχ_hold : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 : ℂ) - 1‖ ≤ 0 * |x - y| ^ (1 / 2 : ℝ) := by simp
  have hspec := fun ξ hξ ↦ hbound (α := 1 / 2) (γ := γ) (by norm_num) (by norm_num) hγ0 hγ1
    (h := h) (h' := deriv h) (χ := fun _ ↦ (1 : ℂ))
    (fun θ _ ↦ (hh θ (mem_univ θ)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    ⟨M, le_max_right _ _, hh'_hold⟩ ⟨0, le_rfl, hχ_hold⟩ hfrost ξ hξ
  let K : ℝ := C * (1 + c1AlphaNormOn (1 / 2) h (deriv h)) *
    holderNormOn (1 / 2) (fun _ : ℝ ↦ (1 : ℂ)) + 1
  have hK_pos : 0 < K := by
    have h1 := norm_le_holderNormOn (α := 1 / 2) (M := 0) (f := fun _ : ℝ ↦ (1 : ℂ))
      (by norm_num) le_rfl hχ_hold (x := 0) ⟨le_rfl, zero_le_one⟩
    have h2 := norm_le_holderNormOn (α := 1 / 2) (M := M) (f := deriv h)
      (by norm_num) (le_max_right _ _) (by simpa [Real.norm_eq_abs] using hh'_hold)
      (x := 0) ⟨le_rfl, zero_le_one⟩
    have h3 := holderNormOn_le_c1AlphaNormOn (α := 1 / 2)
      (fun θ _ ↦ (hh θ (mem_univ θ)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    have h4 : 0 ≤ c1AlphaNormOn (1 / 2) h (deriv h) := by linarith [norm_nonneg (deriv h 0)]
    have h5 : 0 ≤ holderNormOn (1 / 2) (fun _ : ℝ ↦ (1 : ℂ)) := by linarith [norm_one (α := ℂ)]
    dsimp only [K]; positivity
  refine ⟨K, hK_pos, (1 / 2 : ℝ) * γ / 6, by positivity, fun ξ hξ ↦ ?_⟩
  have hsp := hspec ξ hξ
  simp only [mul_one, neg_div] at hsp
  refine hsp.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  dsimp only [K]; linarith

/-- **Corollary 4.4 (`cor:a3`, `CCrystals.tex:964-966`)**: any crystal with a real-analytic
non-constant Floquet function exhibits polynomial dispersion
`‖e^{it H_w}‖_{ℓ¹ → ℓ∞} ≤ C |t|^{-σ}`. -/
theorem poly_dispersion_of_analytic_floquet (W : CrystalWeights)
    (hanal : AnalyticOnNhd ℝ (floquetFun W) Set.univ) (hnc : W.IsNonConstant) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (σ : ℝ), 0 < σ ∧
      ∀ t : ℝ, 1 ≤ |t| → ‖expOpL1ToLinfty W t‖ ≤ C * |t| ^ (-σ) := by
  obtain ⟨C, hC0, σ, hσ0, hosc⟩ := poly_oscIntegral_of_periodic_analytic hanal
    (floquetFun_periodic W) ((floquetFun_nonconstant_iff W).mpr hnc)
  refine ⟨max (C * (2 * Real.pi) ^ σ) ((2 * Real.pi) ^ σ), by positivity, σ, hσ0, fun t ht ↦ ?_⟩
  by_cases hbig : 2 * Real.pi ≤ |t|
  · have hξ1 : 1 ≤ |t / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, one_le_div Real.two_pi_pos]; exact hbig
    calc ‖expOpL1ToLinfty W t‖
        ≤ ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I *
              (((t / (2 * Real.pi)) * floquetFun W θ - m * θ : ℝ) : ℂ)) * (1 : ℂ)‖ :=
          opNorm_expOpL1ToLinfty_le_iSup_real W t
      _ = ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I *
              (((t / (2 * Real.pi)) * floquetFun W θ - m * θ : ℝ) : ℂ))‖ := by simp only [mul_one]
      _ ≤ C * |t / (2 * Real.pi)| ^ (-σ) := hosc (t / (2 * Real.pi)) hξ1
      _ = C * (2 * Real.pi) ^ σ * |t| ^ (-σ) := by
          rw [abs_div, abs_of_pos Real.two_pi_pos, Real.div_rpow (abs_nonneg t) Real.two_pi_pos.le,
            Real.rpow_neg Real.two_pi_pos.le, div_inv_eq_mul]; ring
      _ ≤ max (C * (2 * Real.pi) ^ σ) ((2 * Real.pi) ^ σ) * |t| ^ (-σ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg t) _)
  · push Not at hbig
    have hnorm1 : ‖expOpL1ToLinfty W t‖ ≤ 1 := by
      rw [opNorm_expOpL1ToLinfty_eq_iSup_pos]
      refine ciSup_le fun m ↦ ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦
        ?_).trans_eq (by simp)
      rw [norm_mul,
        show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) =
          Complex.I * ((2 * Real.pi * (m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul,
        show Complex.I * (t : ℂ) * (floquetFun W θ : ℂ) =
          Complex.I * ((t * floquetFun W θ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    have h1 : 1 ≤ (2 * Real.pi) ^ σ * |t| ^ (-σ) := by
      rw [Real.rpow_neg (abs_nonneg t), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) σ)]
      exact Real.rpow_le_rpow (abs_nonneg t) hbig.le hσ0.le
    exact hnorm1.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (abs_nonneg t) _)))

/-- Exponentially decaying crystal weights produce a real-analytic Floquet function on `ℝ`. -/
theorem floquetFun_analytic_of_hasExpDecay (W : CrystalWeights) (hexp : W.HasExpDecay) :
    AnalyticOnNhd ℝ (floquetFun W) Set.univ := by
  rw [CrystalWeights.hasExpDecay_def] at hexp
  obtain ⟨C, c, hC0, hc0, hbd⟩ := hexp
  let r : ℝ := c / (4 * Real.pi)
  have hr0 : 0 < r := by dsimp only [r]; positivity
  let S : Set ℂ := {z : ℂ | |z.im| < r}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  let F : ℤ → ℂ → ℂ := fun k z ↦ (W.w k : ℂ) * Complex.cos (2 * Real.pi * (k : ℂ) * z)
  let u : ℤ → ℝ := fun k ↦ C * Real.exp (-(c / 2) * |(k : ℝ)|)
  have hu : Summable u := by
    have hnat : Summable fun n : ℕ ↦ C * Real.exp (-(c / 2) * (n : ℝ)) := by
      have hgeom : Summable fun n : ℕ ↦ (Real.exp (-(c / 2))) ^ n :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine (hgeom.mul_left C).congr fun n ↦ ?_
      rw [← Real.exp_nat_mul]; congr 2; ring
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · exact hnat.congr fun n ↦ by simp [u]
    · exact hnat.congr fun n ↦ by simp [u]
  have hF_bd : ∀ (k : ℤ) (z : ℂ), z ∈ S → ‖F k z‖ ≤ u k := by
    intro k z hz
    dsimp only [F, u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W.nonneg k)]
    have hcos_bd : ‖Complex.cos (2 * Real.pi * (k : ℂ) * z)‖ ≤
        Real.exp (2 * Real.pi * |(k : ℝ)| * |z.im|) := by
      rw [Complex.cos]
      have h1 : ‖Complex.exp ((2 * Real.pi * (k : ℂ) * z) * Complex.I)‖ =
          Real.exp (-(2 * Real.pi * (k : ℝ) * z.im)) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re, Complex.mul_im]
      have h2 : ‖Complex.exp (-(2 * Real.pi * (k : ℂ) * z) * Complex.I)‖ =
          Real.exp (2 * Real.pi * (k : ℝ) * z.im) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re, Complex.mul_im]
      have habs : |2 * Real.pi * (k : ℝ) * z.im| = 2 * Real.pi * |(k : ℝ)| * |z.im| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      calc ‖(Complex.exp ((2 * Real.pi * (k : ℂ) * z) * Complex.I) +
              Complex.exp (-(2 * Real.pi * (k : ℂ) * z) * Complex.I)) / 2‖
          ≤ (‖Complex.exp ((2 * Real.pi * (k : ℂ) * z) * Complex.I)‖ +
              ‖Complex.exp (-(2 * Real.pi * (k : ℂ) * z) * Complex.I)‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]
            exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
        _ = (Real.exp (-(2 * Real.pi * (k : ℝ) * z.im)) +
              Real.exp (2 * Real.pi * (k : ℝ) * z.im)) / 2 := by rw [h1, h2]
        _ ≤ (Real.exp (2 * Real.pi * |(k : ℝ)| * |z.im|) +
              Real.exp (2 * Real.pi * |(k : ℝ)| * |z.im|)) / 2 := by
            rw [← habs]
            gcongr
            · exact neg_le_abs _
            · exact le_abs_self _
        _ = Real.exp (2 * Real.pi * |(k : ℝ)| * |z.im|) := by ring
    have him : 2 * Real.pi * |(k : ℝ)| * |z.im| ≤ (c / 2) * |(k : ℝ)| := by
      have hz' : |z.im| ≤ c / (4 * Real.pi) := hz.le
      calc 2 * Real.pi * |(k : ℝ)| * |z.im|
          ≤ 2 * Real.pi * |(k : ℝ)| * (c / (4 * Real.pi)) := by gcongr
        _ = (c / 2) * |(k : ℝ)| := by field_simp [Real.pi_ne_zero]; ring
    calc W.w k * ‖Complex.cos (2 * Real.pi * (k : ℂ) * z)‖
        ≤ (C * Real.exp (-c * |(k : ℝ)|)) * Real.exp ((c / 2) * |(k : ℝ)|) :=
          mul_le_mul (hbd k) (hcos_bd.trans (Real.exp_le_exp.mpr him)) (norm_nonneg _)
            (by positivity)
      _ = C * Real.exp (-(c / 2) * |(k : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' k : ℤ, F k z) S :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ (Complex.differentiable_cos.comp (differentiable_id.const_mul _)).const_mul _
        |>.differentiableOn)
      hS_open hF_bd
  have hanalC : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' k : ℤ, F k z) S :=
    hdiff.analyticOnNhd hS_open
  intro x _
  have hxS : (x : ℂ) ∈ S := by simp [S, hr0]
  have hreal : AnalyticAt ℝ (fun t : ℝ ↦ (∑' k : ℤ, F k (t : ℂ)).re) x := by
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ ∑' k : ℤ, F k (t : ℂ)) x :=
      (hanalC (x : ℂ) hxS).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)
    exact (Complex.reCLM.analyticAt _).comp h1
  have heq : (fun t : ℝ ↦ (∑' k : ℤ, F k (t : ℂ)).re) = floquetFun W := by
    funext t
    rw [floquetFun_apply]
    have hsum_t : Summable (fun k : ℤ ↦ F k (t : ℂ)) :=
      Summable.of_norm_bounded hu fun k ↦ hF_bd k (t : ℂ) (by simp [S, hr0])
    change Complex.reCLM (∑' k : ℤ, F k (t : ℂ)) = _
    rw [Complex.reCLM.map_tsum hsum_t]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [Complex.reCLM_apply,
      show 2 * (Real.pi : ℂ) * (k : ℂ) * (t : ℂ) = ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [heq] at hreal

/-- Every locally finite crystal has exponentially decaying weights. -/
theorem hasExpDecay_of_isLocallyFinite (W : CrystalWeights) (hlf : W.IsLocallyFinite) :
    W.HasExpDecay := by
  rw [CrystalWeights.isLocallyFinite_def] at hlf
  rw [CrystalWeights.hasExpDecay_def]
  let S : Finset ℤ := hlf.toFinset
  let M : ℕ := S.sup Int.natAbs
  have hW_nn : 0 ≤ W.l1Norm := W.l1Norm_nonneg
  refine ⟨(W.l1Norm + 1) * Real.exp (M : ℝ), 1, by positivity, zero_lt_one, fun k ↦ ?_⟩
  have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hk_abs]
  by_cases hk : k ∈ S
  · have hle : k.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hk
    calc W.w k ≤ W.l1Norm + 1 := by linarith [W.w_le_l1Norm k]
      _ = (W.l1Norm + 1) * Real.exp ((M : ℝ) - (M : ℝ)) := by simp
      _ ≤ (W.l1Norm + 1) * Real.exp ((M : ℝ) - (k.natAbs : ℝ)) := by gcongr
      _ = (W.l1Norm + 1) * Real.exp (M : ℝ) * Real.exp (-1 * (k.natAbs : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hw0 : W.w k = 0 := by
      by_contra hne
      exact hk (hlf.mem_toFinset.mpr hne)
    rw [hw0]; positivity

/-- **Corollary 4.5 (exponential-decay part) / Theorem 1.6(ii) (`CCrystals.tex:968-970`)**:
any non-constant long-range crystal with exponentially decaying weights exhibits polynomial
dispersion. -/
theorem poly_dispersion_of_hasExpDecay (W : CrystalWeights) (hexp : W.HasExpDecay)
    (hnc : W.IsNonConstant) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (σ : ℝ), 0 < σ ∧
      ∀ t : ℝ, 1 ≤ |t| → ‖expOpL1ToLinfty W t‖ ≤ C * |t| ^ (-σ) :=
  poly_dispersion_of_analytic_floquet W (floquetFun_analytic_of_hasExpDecay W hexp) hnc

/-- **Corollary 4.5 (locally finite part) / Theorem 1.6(ii) (`CCrystals.tex:968-970`)**:
any non-constant locally finite crystal exhibits polynomial dispersion. -/
theorem poly_dispersion_of_locallyFinite (W : CrystalWeights) (hlf : W.IsLocallyFinite)
    (hnc : W.IsNonConstant) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (σ : ℝ), 0 < σ ∧
      ∀ t : ℝ, 1 ≤ |t| → ‖expOpL1ToLinfty W t‖ ≤ C * |t| ^ (-σ) :=
  poly_dispersion_of_hasExpDecay W (hasExpDecay_of_isLocallyFinite W hlf) hnc

/-- Non-degenerate witness for Corollary 4.2 / Theorem 1.6(i): the Hadamard-lacunary sequence
`n j = 2 ^ j` with weights `μ j = (4 : ℝ)⁻¹ ^ j` has `0 < μ 0`, summable `μ j * 2 ^ j`, and
exhibits dispersive decay `‖e^{it H_w}‖_{ℓ¹ → ℓ∞} → 0` as `|t| → ∞`. -/
theorem witness_lacunaryCrystal_nontrivial :
    let q : ℝ := 2
    let n : ℕ → ℕ := fun j ↦ 2 ^ j
    let μ : ℕ → ℝ := fun j ↦ (4 : ℝ)⁻¹ ^ j
    AddCircle.IsHadamardLacunary q n ∧ (∀ j, 0 ≤ μ j) ∧ (∃ j, 0 < μ j) ∧
      Summable (fun j ↦ μ j * (n j : ℝ)) ∧
      (∀ (hn : AddCircle.IsHadamardLacunary q n) (hsum : Summable (fun j ↦ μ j * (n j : ℝ))),
        let hμ_sum : Summable μ := hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
          le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn.one_le j)
        Tendsto (fun t : ℝ ↦
            ‖expOpL1ToLinfty
              (lacunaryCrystalWeights n hn.strictMono hn.one_le_zero μ
                (fun _ ↦ by positivity) hμ_sum) t‖)
          (cocompact ℝ) (𝓝 0)) := by
  have hn : AddCircle.IsHadamardLacunary (2 : ℝ) (fun j ↦ 2 ^ j) := by
    simpa using AddCircle.isHadamardLacunary_pow (lam := 2) (by norm_num)
  have hsum : Summable (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j * ((2 ^ j : ℕ) : ℝ)) := by
    have heq : (fun j : ℕ ↦ (4 : ℝ)⁻¹ ^ j * ((2 ^ j : ℕ) : ℝ)) = fun j ↦ (1 / 2 : ℝ) ^ j := by
      ext j; rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    rw [heq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact ⟨hn, fun _ ↦ by positivity, ⟨0, by norm_num⟩, hsum, fun hn' _ ↦
    lacunaryCrystal_dispersive hn' _ (fun _ ↦ by positivity) ⟨0, by norm_num⟩ hsum⟩

/-- Non-degenerate witness for Corollary 4.5 / Theorem 1.6(ii): `CrystalWeights.discreteLaplacian`
exhibits polynomial dispersion. -/
theorem witness_discreteLaplacian_poly_dispersion :
    ∃ (C : ℝ), 0 < C ∧ ∃ (σ : ℝ), 0 < σ ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖expOpL1ToLinfty CrystalWeights.discreteLaplacian t‖ ≤ C * |t| ^ (-σ) :=
  poly_dispersion_of_locallyFinite _ CrystalWeights.discreteLaplacian_witness.2.1
    CrystalWeights.discreteLaplacian_witness.1

end Papers.arxiv_2608_27326
