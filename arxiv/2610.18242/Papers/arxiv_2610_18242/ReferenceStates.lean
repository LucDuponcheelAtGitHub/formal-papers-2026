module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.ValveDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Incoherence Reference States and Auxiliary Trigonometric Analysis

Exact characterizations of the incoherence reference states $u_{*a}^+$, $u_{*0}^+$, $u_{*a0}^+$,
and $u_{*a0}^-$, Cardano trigonometric roots of the depressed cubic, positivity of $\kappa - 1$,
and the cubic-trigonometric API for $S(z)$, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».uStarAPlus_mem_stateDomain`, `velocity_uStarAPlus`,
  `uStarZeroPlus_locus`, `uStarZeroPlusRho_eq`, `uStarZeroPlus_mem_backwardLaxGraph`,
  `uStarZeroPlus_unique`: exact formula and uniqueness of $u_{*0}^+$.
* `Papers.«arxiv-2610.18242».areaAuxS_zero`, `areaAuxS_mem_Ico`, `areaAuxS_pos`,
  `areaAuxS_cubic_identity`, `areaAuxS_strictMonoOn`, `depressedCubic_trigonometric_roots`:
  analytical properties of $S(z)$ and the depressed cubic roots.
* `Papers.«arxiv-2610.18242».kappaConst_gt_one`, `uStarA0MinusRho_isLeast`, `uStarA0MinusRho_eq`,
  `uStarA0PlusRho_eq`, `uStarA0PlusRho_isLeast`, `velocity_uStarA0Plus`,
  `uStarA0MinusRho_lt_uStarA0PlusRho`, `incoherenceLeftOne_zero`: least-density formulas for
  $u_{*a0}^\pm$, $\kappa > 1$, and emptiness of $\mathsf{CH}_{\ell, 1}^\complement(0, q_*^+)$.
* `Papers.«arxiv-2610.18242».shockReduced`, `shockCurveZero`: shared shock-curve helpers for
  area computations and slice geometry.

## Source correspondence

* `arXiv:2610.18242v1`, Section 5 (`\label{s:main}`): reference states (L1277–1300) and
  depressed-cubic root derivation inside Proposition 5.4 (`\label{p:area}`, `\label{e:eqs}`).

## Formalization notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

/-! ### Private analytic helpers -/

private lemma exp_one_sq_gt : (27 : ℝ) < 4 * Real.exp 1 ^ 2 := by
  nlinarith [Real.exp_one_gt_d9]

private def auxArg (z : ℝ) : ℝ := 1 - 27 * z ^ 2 / (2 * Real.exp 1 ^ 2)

private lemma auxArg_gt_neg_one {z : ℝ} (hz : |z| < 2 * Real.exp 1 / (3 * Real.sqrt 3)) :
    -1 < auxArg z := by
  have hsq : z ^ 2 < (2 * Real.exp 1 / (3 * Real.sqrt 3)) ^ 2 := by
    rw [← sq_abs z]; exact sq_lt_sq' (by linarith [abs_nonneg z]) hz
  have h3 : (3 * Real.sqrt 3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [div_pow, h3, lt_div_iff₀ (by norm_num : (0 : ℝ) < 27)] at hsq
  unfold auxArg
  linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.exp 1 ^ 2)).mpr (by nlinarith :
    27 * z ^ 2 < 2 * (2 * Real.exp 1 ^ 2))]

private lemma one_lt_auxLimit : (1 : ℝ) < 2 * Real.exp 1 / (3 * Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_lt_div (by positivity)]
  have hsq : (3 * Real.sqrt 3) ^ 2 < (2 * Real.exp 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow]; linarith [exp_one_sq_gt]
  nlinarith [Real.exp_pos 1]

private lemma auxArg_le_one (z : ℝ) : auxArg z ≤ 1 := by
  unfold auxArg; linarith [show 0 ≤ 27 * z ^ 2 / (2 * Real.exp 1 ^ 2) by positivity]

private lemma areaAuxS_mem_Ico_of_lt {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 2 * Real.exp 1 / (3 * Real.sqrt 3)) : areaAuxS z ∈ Ico 0 (1 / 2) := by
  have hgt : -1 < auxArg z := auxArg_gt_neg_one (by rwa [abs_of_nonneg hz0])
  have hle : auxArg z ≤ 1 := auxArg_le_one z
  have hnn : 0 ≤ Real.arccos (auxArg z) := Real.arccos_nonneg _
  have halt : Real.arccos (auxArg z) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hle⟩ hgt
  rw [areaAuxS_def]; change Real.sin (Real.arccos (auxArg z) / 6) ∈ Ico 0 (1 / 2)
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]), ?_⟩
  rw [← Real.sin_pi_div_six]
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)

private lemma areaAuxS_cubic_of_lt {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 2 * Real.exp 1 / (3 * Real.sqrt 3)) :
    3 * areaAuxS z - 4 * areaAuxS z ^ 3 = (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z := by
  have hgt : -1 < auxArg z := auxArg_gt_neg_one (by rwa [abs_of_nonneg hz0])
  have hle : auxArg z ≤ 1 := auxArg_le_one z
  have hnn : 0 ≤ Real.arccos (auxArg z) := Real.arccos_nonneg _
  have halt : Real.arccos (auxArg z) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hle⟩ hgt
  set φ := Real.arccos (auxArg z) / 6
  have hφ0 : 0 ≤ φ := div_nonneg hnn (by norm_num)
  have hφ_lt : φ < Real.pi / 6 := by dsimp [φ]; linarith
  have hs3_nn : 0 ≤ Real.sin (3 * φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos6 : Real.cos (6 * φ) = auxArg z := by
    rw [show 6 * φ = Real.arccos (auxArg z) by dsimp [φ]; ring, Real.cos_arccos hgt.le hle]
  have hcos_dbl : Real.cos (6 * φ) = 1 - 2 * Real.sin (3 * φ) ^ 2 := by
    rw [show 6 * φ = 2 * (3 * φ) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hsin_sq : Real.sin (3 * φ) ^ 2 = ((3 * Real.sqrt 3 / (2 * Real.exp 1)) * z) ^ 2 := by
    have h1 : 2 * Real.sin (3 * φ) ^ 2 = 27 * z ^ 2 / (2 * Real.exp 1 ^ 2) := by
      unfold auxArg at hcos6; linarith
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.exp_pos 1).ne'] at h1 ⊢; nlinarith
  have hsin3 : Real.sin (3 * φ) = (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z := by
    have : 0 ≤ (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z := by positivity
    nlinarith [sq_nonneg (Real.sin (3 * φ) - (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z)]
  have h3s : Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 := by
    rw [show 3 * φ = 2 * φ + φ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
    linear_combination (3 * Real.sin φ) * Real.cos_sq' φ
  rw [areaAuxS_def]; change 3 * Real.sin φ - 4 * Real.sin φ ^ 3 = _; linarith

/-! ### Shared dimensionless shock-curve helpers -/

/-- Dimensionless reduced shock profile $r \mapsto \sqrt{r} (1 - r)$ arising along
$\mathsf{BL}_1^{u_{*0}^+}$. -/
def shockReduced (r : ℝ) : ℝ :=
  Real.sqrt r * (1 - r)

theorem shockReduced_def (r : ℝ) : shockReduced r = Real.sqrt r * (1 - r) := by rfl

/-- The reduced shock profile `shockReduced` is strictly increasing on `[0, 1/3]`. -/
theorem shockReduced_strictMonoOn : StrictMonoOn shockReduced (Icc 0 (1 / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 3))
    (Real.continuous_sqrt.mul (continuous_const.sub continuous_id)).continuousOn
  intro r hr; rw [interior_Icc] at hr
  have h1 := Real.hasDerivAt_sqrt hr.1.ne'
  have h2 := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
  have hd : HasDerivAt shockReduced ((1 - 3 * r) / (2 * Real.sqrt r)) r := by
    have hm : HasDerivAt shockReduced (1 / (2 * Real.sqrt r) * (1 - r) + Real.sqrt r * (0 - 1)) r :=
      h1.mul h2
    refine hm.congr_deriv ?_
    have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.1.le
    field_simp; linarith
  change 0 < deriv shockReduced r
  rw [hd.deriv]; exact div_pos (by linarith [hr.2]) (mul_pos zero_lt_two (Real.sqrt_pos.mpr hr.1))

/-- Root identity `shockReduced ((4 / 3) * areaAuxS z ^ 2) = z / e` on `[0, 1]`. -/
theorem shockReduced_root_eq {z : ℝ} (hz : z ∈ Icc 0 1) :
    shockReduced ((4 / 3) * areaAuxS z ^ 2) = z / Real.exp 1 := by
  have hs := areaAuxS_mem_Ico_of_lt hz.1 (lt_of_le_of_lt hz.2 one_lt_auxLimit)
  have hcub := areaAuxS_cubic_of_lt hz.1 (lt_of_le_of_lt hz.2 one_lt_auxLimit)
  have hsqrt : Real.sqrt ((4 / 3) * areaAuxS z ^ 2) = (2 / Real.sqrt 3) * areaAuxS z := by
    have h1 : (4 / 3 : ℝ) * areaAuxS z ^ 2 = ((2 / Real.sqrt 3) * areaAuxS z) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h1, Real.sqrt_sq (mul_nonneg (by positivity) hs.1)]
  unfold shockReduced; rw [hsqrt]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [(Real.exp_pos 1).ne'] at hcub ⊢; nlinarith

/-- Least positive root of `shockReduced r = z / e` for `z ∈ (0, 1]`. -/
theorem shockReduced_root_isLeast {z : ℝ} (hz : z ∈ Ioc 0 1) :
    IsLeast {r : ℝ | 0 < r ∧ shockReduced r = z / Real.exp 1} ((4 / 3) * areaAuxS z ^ 2) := by
  have hcub := areaAuxS_cubic_of_lt hz.1.le (lt_of_le_of_lt hz.2 one_lt_auxLimit)
  have hs_mem := areaAuxS_mem_Ico_of_lt hz.1.le (lt_of_le_of_lt hz.2 one_lt_auxLimit)
  have hs_pos : 0 < areaAuxS z := by
    by_contra h; rw [le_antisymm (not_lt.mp h) hs_mem.1] at hcub
    linarith [mul_pos (by positivity : 0 < 3 * Real.sqrt 3 / (2 * Real.exp 1)) hz.1]
  have hr2_lt : (4 / 3) * areaAuxS z ^ 2 < 1 / 3 := by
    have := sq_lt_sq' (by linarith [hs_mem.1]) hs_mem.2; linarith
  refine ⟨⟨by positivity, shockReduced_root_eq ⟨hz.1.le, hz.2⟩⟩, fun r ⟨hr_pos, hr_eq⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hval := shockReduced_strictMonoOn ⟨hr_pos.le, by linarith⟩ ⟨by positivity, hr2_lt.le⟩ hlt
  rw [hr_eq, shockReduced_root_eq ⟨hz.1.le, hz.2⟩] at hval; exact lt_irrefl _ hval

/-- Power-law representation $a (\sqrt{\rho_o} \rho^{1/2} - \rho^{3/2} / \sqrt{\rho_o})$ of
the 1-shock curve through $(\rho_o, 0)$. -/
def shockCurveZero (a ρ₀ ρ : ℝ) : ℝ :=
  a * (Real.sqrt ρ₀ * ρ ^ ((1 : ℝ) / 2) - ρ ^ ((3 : ℝ) / 2) / Real.sqrt ρ₀)

theorem shockCurveZero_def (a ρ₀ ρ : ℝ) :
    shockCurveZero a ρ₀ ρ =
      a * (Real.sqrt ρ₀ * ρ ^ ((1 : ℝ) / 2) - ρ ^ ((3 : ℝ) / 2) / Real.sqrt ρ₀) := by rfl

/-- Continuity of `shockCurveZero a ρ₀` on `ℝ`. -/
theorem continuous_shockCurveZero (a ρ₀ : ℝ) : Continuous (shockCurveZero a ρ₀) := by
  unfold shockCurveZero
  exact continuous_const.mul
    ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).sub
      ((Real.continuous_rpow_const (by norm_num)).div_const _))

/-- On `(0, ρ₀)`, `backwardLaxCurve a 1 (ρ₀, 0)` equals `shockCurveZero a ρ₀`. -/
theorem backwardLaxCurve_uStarZeroPlus_eq_shockCurveZero {a ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (hlt : ρ < ρ₀) :
    backwardLaxCurve a 1 (ρ₀, 0) ρ = shockCurveZero a ρ₀ ρ := by
  rw [backwardLaxCurve_one, ite_eq_left hlt, shockCurve_def]
  simp only [velocity_mk, zero_div, zero_add, pow_one, neg_mul, one_mul]
  unfold shockCurveZero
  rw [show ρ ^ ((1 : ℝ) / 2) = Real.sqrt ρ by rw [← Real.sqrt_eq_rpow],
    show ρ ^ ((3 : ℝ) / 2) = ρ * Real.sqrt ρ by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hρ, Real.rpow_one,
        ← Real.sqrt_eq_rpow],
    Real.sqrt_div hρ.le, Real.sqrt_div hρ₀.le]
  have hsρ : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hs0 : Real.sqrt ρ₀ ≠ 0 := (Real.sqrt_pos.mpr hρ₀).ne'
  field_simp; rw [Real.sq_sqrt hρ.le]; ring

/-- Reduced-variable identity `backwardLaxCurve a 1 (ρ₀, 0) ρ = a * ρ₀ * shockReduced (ρ / ρ₀)`
on `(0, ρ₀)`. -/
theorem backwardLaxCurve_uStarZeroPlus_eq_reduced {a ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (hlt : ρ < ρ₀) :
    backwardLaxCurve a 1 (ρ₀, 0) ρ = a * ρ₀ * shockReduced (ρ / ρ₀) := by
  rw [backwardLaxCurve_one, ite_eq_left hlt, shockCurve_def]
  simp only [velocity_mk, zero_div, zero_add, pow_one, neg_mul, one_mul]
  unfold shockReduced; rw [Real.sqrt_div hρ.le, Real.sqrt_div hρ₀.le]
  have hsρ : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hs0 : Real.sqrt ρ₀ ≠ 0 := (Real.sqrt_pos.mpr hρ₀).ne'
  field_simp; rw [Real.sq_sqrt hρ.le, Real.sq_sqrt hρ₀.le]; ring

/-! ### Section 5: Reference states and depressed cubic roots -/

/-- The sonic upper-threshold state $u_{*a}^+ = (q_*^+ / a, q_*^+)$ lies in $\Omega$. -/
theorem uStarAPlus_mem_stateDomain {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    uStarAPlus a qStarPlus ∈ stateDomain := by
  rw [mem_stateDomain_iff, uStarAPlus_fst]; exact div_pos hq ha

/-- The sonic upper-threshold state $u_{*a}^+$ has velocity $a$. -/
theorem velocity_uStarAPlus {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    velocity (uStarAPlus a qStarPlus) = a := by
  rw [velocity_def, uStarAPlus_fst, uStarAPlus_snd]; field_simp [ha.ne', hq.ne']

/-- The zero-flow intersection of $\mathsf{BL}_1^{u_{*a}^+}$ with $\Omega$ is $\{e q_*^+ / a\}$. -/
theorem uStarZeroPlus_locus {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarAPlus a qStarPlus) ρ = 0} =
      {Real.exp 1 * qStarPlus / a} := by
  ext ρ; simp only [mem_ofPred_eq, mem_singleton_iff]
  have hρ₀ : 0 < qStarPlus / a := div_pos hq ha
  have hv : velocity (uStarAPlus a qStarPlus) = a := velocity_uStarAPlus ha hq
  constructor
  · rintro ⟨hρ, hzero⟩; rw [backwardLaxCurve_one, uStarAPlus_fst] at hzero
    by_cases hlt : ρ < qStarPlus / a
    · rw [ite_eq_left hlt, shockCurve_def, hv, uStarAPlus_fst] at hzero
      simp only [pow_one, neg_mul, one_mul] at hzero
      have hs1 : Real.sqrt (ρ / (qStarPlus / a)) < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hρ₀).mpr hlt)
      have hs2 : 1 < Real.sqrt ((qStarPlus / a) / ρ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hρ).mpr hlt)
      linarith [mul_pos (show 0 < a + -(a * (Real.sqrt (ρ / (qStarPlus / a)) -
        Real.sqrt ((qStarPlus / a) / ρ))) by nlinarith) hρ]
    · rw [ite_eq_right hlt, rarefactionCurve_def, hv, uStarAPlus_fst] at hzero
      simp only [pow_one, neg_mul, one_mul] at hzero
      have hlog : Real.log (ρ / (qStarPlus / a)) = 1 := by
        rcases mul_eq_zero.mp hzero with h1 | h2 <;> nlinarith
      have hdiv : ρ / (qStarPlus / a) = Real.exp 1 := by
        have := congr_arg Real.exp hlog; rwa [Real.exp_log (div_pos hρ hρ₀)] at this
      rw [(div_eq_iff hρ₀.ne').mp hdiv]; ring
  · rintro rfl
    have he1 : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hge : ¬ Real.exp 1 * qStarPlus / a < qStarPlus / a := by
      rw [not_lt, div_le_div_iff_of_pos_right ha]; nlinarith
    refine ⟨by positivity, ?_⟩
    rw [backwardLaxCurve_one, uStarAPlus_fst, ite_eq_right hge, rarefactionCurve_def, hv,
      uStarAPlus_fst]
    simp only [pow_one, neg_mul, one_mul]
    rw [show Real.exp 1 * qStarPlus / a / (qStarPlus / a) = Real.exp 1 by
      field_simp [ha.ne', hq.ne'], Real.log_exp]; ring

/-- Explicit formula $\rho_{*0}^+ = e q_*^+ / a$ for the density of $u_{*0}^+$. -/
theorem uStarZeroPlusRho_eq {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    uStarZeroPlusRho a qStarPlus = Real.exp 1 * qStarPlus / a := by
  rw [uStarZeroPlusRho_def, uStarZeroPlus_locus ha hq, csSup_singleton]

/-- The zero-flow reference state $u_{*0}^+$ lies on $\mathsf{BL}_1^{u_{*a}^+}$. -/
theorem uStarZeroPlus_mem_backwardLaxGraph {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    uStarZeroPlus a qStarPlus ∈ backwardLaxGraph a 1 (uStarAPlus a qStarPlus) := by
  rw [mem_backwardLaxGraph_iff, uStarZeroPlus_fst, uStarZeroPlus_snd, uStarZeroPlusRho_eq ha hq]
  have hmem : Real.exp 1 * qStarPlus / a ∈
      {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarAPlus a qStarPlus) ρ = 0} := by
    rw [uStarZeroPlus_locus ha hq]; exact mem_singleton _
  exact ⟨hmem.1, hmem.2.symm⟩

/-- Uniqueness of $u_{*0}^+$ as the element of $\mathsf{BL}_1^{u_{*a}^+}$ with zero momentum. -/
theorem uStarZeroPlus_unique {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus)
    {u : ℝ × ℝ} (hu : u ∈ backwardLaxGraph a 1 (uStarAPlus a qStarPlus)) (hq0 : u.2 = 0) :
    u = uStarZeroPlus a qStarPlus := by
  rw [mem_backwardLaxGraph_iff] at hu
  have hmem : u.1 ∈ {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarAPlus a qStarPlus) ρ = 0} :=
    ⟨hu.1, by linarith [hu.2, hq0]⟩
  rw [uStarZeroPlus_locus ha hq, mem_singleton_iff] at hmem
  exact Prod.ext (by rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hq, hmem])
    (by rw [uStarZeroPlus_snd, hq0])

/-- At $z = 0$, the auxiliary trigonometric factor satisfies $S(0) = 0$. -/
theorem areaAuxS_zero : areaAuxS 0 = 0 := by rw [areaAuxS_def]; norm_num [Real.arccos_one]

/-- On $[0, 1]$, the auxiliary factor satisfies $S(z) \in [0, 1/2)$. -/
theorem areaAuxS_mem_Ico {z : ℝ} (hz : z ∈ Icc 0 1) : areaAuxS z ∈ Ico 0 (1 / 2) :=
  areaAuxS_mem_Ico_of_lt hz.1 (lt_of_le_of_lt hz.2 one_lt_auxLimit)

/-- On $(0, 1]$, the auxiliary factor is strictly positive. -/
theorem areaAuxS_pos {z : ℝ} (hz : z ∈ Ioc 0 1) : 0 < areaAuxS z := by
  have hcub := areaAuxS_cubic_of_lt hz.1.le (lt_of_le_of_lt hz.2 one_lt_auxLimit)
  have hnn := (areaAuxS_mem_Ico ⟨hz.1.le, hz.2⟩).1
  by_contra h; rw [le_antisymm (not_lt.mp h) hnn] at hcub
  linarith [mul_pos (by positivity : 0 < 3 * Real.sqrt 3 / (2 * Real.exp 1)) hz.1]

/-- On $[0, 1]$, $S$ satisfies $3 S(z) - 4 S(z)^3 = \frac{3 \sqrt{3}}{2 e} z$. -/
theorem areaAuxS_cubic_identity {z : ℝ} (hz : z ∈ Icc 0 1) :
    3 * areaAuxS z - 4 * areaAuxS z ^ 3 = (3 * Real.sqrt 3 / (2 * Real.exp 1)) * z :=
  areaAuxS_cubic_of_lt hz.1 (lt_of_le_of_lt hz.2 one_lt_auxLimit)

/-- The auxiliary factor $S$ is strictly increasing on $[0, 1]$. -/
theorem areaAuxS_strictMonoOn : StrictMonoOn areaAuxS (Icc 0 1) := by
  intro x hx y hy hxy
  have hx' : auxArg x ∈ Icc (-1) 1 :=
    ⟨(auxArg_gt_neg_one (by rw [abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 one_lt_auxLimit)).le,
      auxArg_le_one x⟩
  have hy' : auxArg y ∈ Icc (-1) 1 :=
    ⟨(auxArg_gt_neg_one (by rw [abs_of_nonneg hy.1]; exact lt_of_le_of_lt hy.2 one_lt_auxLimit)).le,
      auxArg_le_one y⟩
  have harg_lt : auxArg y < auxArg x := by
    unfold auxArg
    have hsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1, hy.1]) hxy
    linarith [div_lt_div_of_pos_right (show 27 * x ^ 2 < 27 * y ^ 2 by linarith)
      (by positivity : 0 < 2 * Real.exp 1 ^ 2)]
  have hacos_lt := Real.strictAntiOn_arccos hy' hx' harg_lt
  rw [areaAuxS_def, areaAuxS_def]
  change Real.sin (Real.arccos (auxArg x) / 6) < Real.sin (Real.arccos (auxArg y) / 6)
  exact Real.strictMonoOn_sin
    ⟨by linarith [Real.arccos_nonneg (auxArg x), Real.pi_pos],
      by linarith [Real.arccos_le_pi (auxArg x), Real.pi_pos]⟩
    ⟨by linarith [Real.arccos_nonneg (auxArg y), Real.pi_pos],
      by linarith [Real.arccos_le_pi (auxArg y), Real.pi_pos]⟩ (by linarith)

/-- Trigonometric solution of $s^3 - \frac{1}{3} s + \frac{2}{27} - c^2 = 0$ for $c \in (0, 1/e)$,
yielding $s_2 < s_3 < s_1$ and $\frac{2}{3}(1 + \cos(\theta / 3 + 2\pi / 3)) =
\frac{4}{3} S(e c)^2$. -/
theorem depressedCubic_trigonometric_roots (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / Real.exp 1) :
    let θ := Real.arccos ((27 / 2) * c ^ 2 - 1)
    let s₁ := (2 / 3) * Real.cos (θ / 3)
    let s₂ := (2 / 3) * Real.cos (θ / 3 + 2 * Real.pi / 3)
    let s₃ := (2 / 3) * Real.cos (θ / 3 + 4 * Real.pi / 3)
    (s₁ ^ 3 - (1 / 3) * s₁ + 2 / 27 - c ^ 2 = 0) ∧
    (s₂ ^ 3 - (1 / 3) * s₂ + 2 / 27 - c ^ 2 = 0) ∧
    (s₃ ^ 3 - (1 / 3) * s₃ + 2 / 27 - c ^ 2 = 0) ∧
    (s₂ < s₃ ∧ s₃ < s₁) ∧
    (2 / 3) * (1 + Real.cos (θ / 3 + 2 * Real.pi / 3)) =
      (4 / 3) * areaAuxS (Real.exp 1 * c) ^ 2 := by
  intro θ s₁ s₂ s₃
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have harg_gt : -1 < (27 / 2) * c ^ 2 - 1 := by nlinarith
  have harg_lt : (27 / 2) * c ^ 2 - 1 < 1 := by
    have hc2 : c ^ 2 < 1 / Real.exp 1 ^ 2 := by simpa [div_pow] using sq_lt_sq' (by linarith) hc
    have hlt := mul_lt_mul_of_pos_left hc2 (by norm_num : (0 : ℝ) < 27)
    rw [mul_one_div] at hlt
    linarith [(div_lt_iff₀ (by positivity : 0 < Real.exp 1 ^ 2)).mpr exp_one_sq_gt]
  have hcosθ : Real.cos θ = (27 / 2) * c ^ 2 - 1 := Real.cos_arccos harg_gt.le harg_lt.le
  have hroot : ∀ ψ : ℝ, Real.cos (3 * ψ) = Real.cos θ →
      ((2 / 3) * Real.cos ψ) ^ 3 - (1 / 3) * ((2 / 3) * Real.cos ψ) + 2 / 27 - c ^ 2 = 0 := by
    intro ψ hψ
    have h3 : Real.cos (3 * ψ) = 4 * Real.cos ψ ^ 3 - 3 * Real.cos ψ := by
      rw [show 3 * ψ = 2 * ψ + ψ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (-2 * Real.cos ψ) * Real.sin_sq ψ
    rw [hψ, hcosθ] at h3; linarith
  have hθ_pos : 0 < θ := by
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨harg_gt.le, harg_lt.le⟩ ⟨by norm_num, le_rfl⟩ harg_lt
  have hθ_lt : θ < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨harg_gt.le, harg_lt.le⟩ harg_gt
  have hcos_s3 : Real.cos (θ / 3 + 4 * Real.pi / 3) = Real.cos (2 * Real.pi / 3 - θ / 3) := by
    rw [← Real.cos_neg (2 * Real.pi / 3 - θ / 3),
      show θ / 3 + 4 * Real.pi / 3 = -(2 * Real.pi / 3 - θ / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  refine ⟨hroot _ (by ring_nf),
    hroot _ (by rw [show 3 * (θ / 3 + 2 * Real.pi / 3) = θ + 2 * Real.pi by ring,
      Real.cos_add_two_pi]),
    hroot _ (by rw [show 3 * (θ / 3 + 4 * Real.pi / 3) = (θ + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]),
    ⟨?_, ?_⟩, ?_⟩
  · dsimp only [s₂, s₃]; rw [hcos_s3]
    linarith [Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : 2 * Real.pi / 3 - θ / 3 < θ / 3 + 2 * Real.pi / 3)]
  · dsimp only [s₃, s₁]; rw [hcos_s3]
    linarith [Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : θ / 3 < 2 * Real.pi / 3 - θ / 3)]
  · have hneg : (27 / 2) * c ^ 2 - 1 =
        -(1 - 27 * (Real.exp 1 * c) ^ 2 / (2 * Real.exp 1 ^ 2)) := by field_simp [he.ne']; ring
    set α := Real.arccos (1 - 27 * (Real.exp 1 * c) ^ 2 / (2 * Real.exp 1 ^ 2))
    have hθ_eq : θ = Real.pi - α := by dsimp only [θ]; rw [hneg, Real.arccos_neg]
    rw [hθ_eq, show (Real.pi - α) / 3 + 2 * Real.pi / 3 = Real.pi - α / 3 by ring,
      Real.cos_pi_sub, show α / 3 = 2 * (α / 6) by ring, Real.cos_two_mul', Real.cos_sq',
      areaAuxS_def]
    ring

/-- The Mach ratio $\kappa = v(u_{*a0}^+) / a$ satisfies $\kappa > 1$. -/
theorem kappaConst_gt_one : 1 < kappaConst := by
  have hs := areaAuxS_mem_Ico ⟨zero_le_one, le_rfl⟩
  have hs_pos : 0 < areaAuxS 1 := areaAuxS_pos ⟨zero_lt_one, le_rfl⟩
  have hr2_lt : (4 / 3 : ℝ) * areaAuxS 1 ^ 2 < 1 / 3 := by
    have := sq_lt_sq' (by linarith [hs.1]) hs.2; linarith
  rw [kappaConst_def, one_lt_div (by positivity)]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

/-- Smallest-density characterization of $\rho_{*a0}^-$. -/
theorem uStarA0MinusRho_isLeast {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hle : qStarMinus ≤ qStarPlus) :
    IsLeast {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ = qStarMinus}
      ((Real.exp 1 * qStarPlus / a) * ((4 / 3) * areaAuxS (qStarMinus / qStarPlus) ^ 2)) := by
  have hqp : 0 < qStarPlus := lt_of_lt_of_le hqm hle
  set ρ₀ := Real.exp 1 * qStarPlus / a
  have hρ₀ : 0 < ρ₀ := by positivity
  have hu0 : uStarZeroPlus a qStarPlus = (ρ₀, 0) :=
    Prod.ext (by rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hqp]) (by rw [uStarZeroPlus_snd])
  have hz : qStarMinus / qStarPlus ∈ Ioc 0 1 := ⟨div_pos hqm hqp, (div_le_one hqp).mpr hle⟩
  have hleast := shockReduced_root_isLeast hz
  have hs_mem := areaAuxS_mem_Ico ⟨hz.1.le, hz.2⟩
  have hr2_lt1 : (4 / 3) * areaAuxS (qStarMinus / qStarPlus) ^ 2 < 1 := by
    have := sq_lt_sq' (by linarith [hs_mem.1]) hs_mem.2; linarith
  have haρ₀ : a * ρ₀ = Real.exp 1 * qStarPlus := by dsimp [ρ₀]; field_simp [ha.ne']
  refine ⟨⟨mul_pos hρ₀ hleast.1.1, ?_⟩, fun ρ ⟨hρ_pos, hρ_eq⟩ ↦ ?_⟩
  · rw [hu0, backwardLaxCurve_uStarZeroPlus_eq_reduced hρ₀ (mul_pos hρ₀ hleast.1.1)
      (by nlinarith), mul_div_cancel_left₀ _ hρ₀.ne', hleast.1.2, haρ₀]
    field_simp [(Real.exp_pos 1).ne', hqp.ne']
  · rw [hu0] at hρ_eq
    have hρ_lt : ρ < ρ₀ := by
      by_contra hge; push Not at hge
      rw [backwardLaxCurve_one, ite_eq_right (not_lt.mpr hge), rarefactionCurve_def] at hρ_eq
      simp only [velocity_mk, zero_div, zero_add, pow_one, neg_mul, one_mul] at hρ_eq
      have hlog : 0 ≤ Real.log (ρ / ρ₀) := Real.log_nonneg ((one_le_div hρ₀).mpr hge)
      linarith [show 0 ≤ a * Real.log (ρ / ρ₀) * ρ by positivity]
    rw [backwardLaxCurve_uStarZeroPlus_eq_reduced hρ₀ hρ_pos hρ_lt, haρ₀] at hρ_eq
    have hred : shockReduced (ρ / ρ₀) = (qStarMinus / qStarPlus) / Real.exp 1 := by
      field_simp [(Real.exp_pos 1).ne', hqp.ne'] at hρ_eq ⊢; linarith
    linarith [(le_div_iff₀ hρ₀).mp (hleast.2 ⟨div_pos hρ_pos hρ₀, hred⟩)]

/-- Explicit formula for $\rho_{*a0}^-$ in terms of $S(q_*^- / q_*^+)$. -/
theorem uStarA0MinusRho_eq {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hle : qStarMinus ≤ qStarPlus) :
    uStarA0MinusRho a qStarMinus qStarPlus =
      (Real.exp 1 * qStarPlus / a) * ((4 / 3) * areaAuxS (qStarMinus / qStarPlus) ^ 2) := by
  rw [uStarA0MinusRho_def]; exact (uStarA0MinusRho_isLeast ha hqm hle).csInf_eq

/-- Explicit formula $\rho_{*a0}^+ = q_*^+ / (a \kappa)$ for the density of $u_{*a0}^+$. -/
theorem uStarA0PlusRho_eq {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    uStarA0PlusRho a qStarPlus = qStarPlus / (a * kappaConst) := by
  have hleast := uStarA0MinusRho_isLeast ha hq le_rfl
  rw [div_self hq.ne'] at hleast
  rw [uStarA0PlusRho_def, hleast.csInf_eq, kappaConst_def]
  have hs1 : areaAuxS 1 ≠ 0 := (areaAuxS_pos ⟨zero_lt_one, le_rfl⟩).ne'
  field_simp [(Real.exp_pos 1).ne', ha.ne']

/-- Smallest-density characterization of $\rho_{*a0}^+$. -/
theorem uStarA0PlusRho_isLeast {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    IsLeast {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ = qStarPlus}
      (uStarA0PlusRho a qStarPlus) := by
  have hleast := uStarA0MinusRho_isLeast ha hq le_rfl
  rw [div_self hq.ne'] at hleast
  rwa [show (Real.exp 1 * qStarPlus / a) * ((4 / 3) * areaAuxS 1 ^ 2) =
    uStarA0PlusRho a qStarPlus by rw [uStarA0PlusRho_def, hleast.csInf_eq]] at hleast

/-- The velocity at $u_{*a0}^+$ equals $a \kappa$, independent of $q_*^+$. -/
theorem velocity_uStarA0Plus {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    velocity (uStarA0Plus a qStarPlus) = a * kappaConst := by
  rw [velocity_def, uStarA0Plus_fst, uStarA0Plus_snd, uStarA0PlusRho_eq ha hq]
  have hk : kappaConst ≠ 0 := (lt_trans zero_lt_one kappaConst_gt_one).ne'
  field_simp [ha.ne', hq.ne']

/-- The reference state $u_{*a0}^+$ lies on $\mathsf{BL}_1^{u_{*0}^+}$. -/
theorem uStarA0Plus_mem_backwardLaxGraph {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    uStarA0Plus a qStarPlus ∈ backwardLaxGraph a 1 (uStarZeroPlus a qStarPlus) := by
  have h := (uStarA0PlusRho_isLeast ha hq).1
  rw [mem_backwardLaxGraph_iff, uStarA0Plus_fst, uStarA0Plus_snd]; exact ⟨h.1, h.2.symm⟩

/-- The reference state $u_{*a0}^-$ lies on $\mathsf{BL}_1^{u_{*0}^+}$. -/
theorem uStarA0Minus_mem_backwardLaxGraph {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hle : qStarMinus ≤ qStarPlus) :
    uStarA0Minus a qStarMinus qStarPlus ∈ backwardLaxGraph a 1 (uStarZeroPlus a qStarPlus) := by
  have h := (uStarA0MinusRho_isLeast ha hqm hle).1
  rw [mem_backwardLaxGraph_iff, uStarA0Minus_fst, uStarA0Minus_snd, uStarA0MinusRho_eq ha hqm hle]
  exact ⟨h.1, h.2.symm⟩

/-- When $0 < q_*^- < q_*^+$, the density coordinate satisfies $\rho_{*a0}^- < \rho_{*a0}^+$. -/
theorem uStarA0MinusRho_lt_uStarA0PlusRho {a qStarMinus qStarPlus : ℝ}
    (ha : 0 < a) (hqm : 0 < qStarMinus) (hlt : qStarMinus < qStarPlus) :
    uStarA0MinusRho a qStarMinus qStarPlus < uStarA0PlusRho a qStarPlus := by
  have hqp : 0 < qStarPlus := lt_trans hqm hlt
  rw [uStarA0MinusRho_eq ha hqm hlt.le, uStarA0PlusRho_eq ha hqp, kappaConst_def]
  have hs_lt := areaAuxS_strictMonoOn ⟨(div_pos hqm hqp).le, (div_le_one hqp).mpr hlt.le⟩
    ⟨zero_le_one, le_rfl⟩ ((div_lt_one hqp).mpr hlt)
  have hs_pos := areaAuxS_pos ⟨div_pos hqm hqp, (div_le_one hqp).mpr hlt.le⟩
  have hsq : areaAuxS (qStarMinus / qStarPlus) ^ 2 < areaAuxS 1 ^ 2 :=
    sq_lt_sq' (by linarith) hs_lt
  have hs1 : areaAuxS 1 ≠ 0 := (areaAuxS_pos ⟨zero_lt_one, le_rfl⟩).ne'
  rw [show qStarPlus / (a * (1 / (Real.exp 1 * ((4 / 3) * areaAuxS 1 ^ 2)))) =
    (Real.exp 1 * qStarPlus / a) * ((4 / 3) * areaAuxS 1 ^ 2) by
    field_simp [(Real.exp_pos 1).ne', ha.ne']]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- At $q_*^- = 0$, the open-valve incoherence slice $\mathsf{CH}_{\ell, 1}^\complement(0, q_*^+)$
is empty. -/
theorem incoherenceLeftOne_zero {a qStarPlus : ℝ} (ha : 0 < a) (hq : 0 < qStarPlus) :
    incoherenceLeftOne a 0 qStarPlus = ∅ := by
  set ρ₀ := Real.exp 1 * qStarPlus / a
  have hρ₀ : 0 < ρ₀ := by positivity
  have hu0 : uStarZeroPlus a qStarPlus = (ρ₀, 0) :=
    Prod.ext (by rw [uStarZeroPlus_fst, uStarZeroPlusRho_eq ha hq]) (by rw [uStarZeroPlus_snd])
  have hpos_on : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      0 < backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ := fun ρ hρ hlt ↦ by
    rw [hu0, backwardLaxCurve_uStarZeroPlus_eq_reduced hρ₀ hρ hlt]; unfold shockReduced
    exact mul_pos (by positivity) (mul_pos (Real.sqrt_pos.mpr (div_pos hρ hρ₀))
      (sub_pos.mpr ((div_lt_one hρ₀).mpr hlt)))
  have hlocus :
      {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 1 (uStarZeroPlus a qStarPlus) ρ = 0} = {ρ₀} := by
    ext ρ; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor
    · rintro ⟨hρ, hzero⟩
      rcases lt_trichotomy ρ ρ₀ with hlt | rfl | hgt
      · linarith [hpos_on ρ hρ hlt]
      · rfl
      · rw [hu0, backwardLaxCurve_one, ite_eq_right (not_lt.mpr hgt.le),
          rarefactionCurve_def] at hzero
        simp only [velocity_mk, zero_div, zero_add, pow_one, neg_mul, one_mul] at hzero
        have hlog : 0 < Real.log (ρ / ρ₀) := Real.log_pos ((one_lt_div hρ₀).mpr hgt)
        linarith [show 0 < a * Real.log (ρ / ρ₀) * ρ by positivity]
    · rintro rfl; refine ⟨hρ₀, ?_⟩
      rw [hu0, backwardLaxCurve_one, ite_eq_right (lt_irrefl _), rarefactionCurve_def]
      simp [div_self hρ₀.ne']
  have hrho0 : uStarA0MinusRho a 0 qStarPlus = ρ₀ := by
    rw [uStarA0MinusRho_def, hlocus, csInf_singleton]
  ext u; simp only [mem_incoherenceLeftOne_iff, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, h3, h4⟩; rw [hrho0] at h2; linarith [hpos_on u.1 h1 h2]

end Papers.arxiv_2610_18242

end
