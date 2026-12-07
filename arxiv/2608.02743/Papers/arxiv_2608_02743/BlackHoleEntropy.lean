module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Holographic Black Hole Entropy and JT Gravity Laplace Transform

Formalization of Section 4.3.1 of `arXiv:2608.02743v2`
(`erratic_draft_revised.tex`):

* AdS-Schwarzschild implicit horizon relation (`d ≥ 3`), strict monotonicity and bijection on
  `(0, ∞)`, high- and low-energy entropy asymptotics (`eqs 4.31-4.32`).
* Non-rotating BTZ black hole entropy density (`d = 2`, `eq 4.33`).
* Exact JT gravity disk partition function Laplace transform (`eq 4.38`).

## Source correspondence

* `erratic_draft_revised.tex`: `\label{gdso1}`, `\label{jtex}` (Sec. 4.3.1).
* Reference version: `arXiv:2608.02743v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 4.3.1: AdS-Schwarzschild (`d ≥ 3`) and BTZ (`d = 2`) Entropy -/

section BlackHoleEntropy

/-- AdS-Schwarzschild energy density `ε(r_s) = ((d - 1) / (4π)) (r_s^(d-2) + r_s^d)`
(`eq 4.31`). -/
noncomputable def adsSchwarzschildEnergy (d : ℕ) (r : ℝ) : ℝ :=
  ((d - 1 : ℝ) / (4 * Real.pi)) * (r ^ (d - 2) + r ^ d)

theorem adsSchwarzschildEnergy_def (d : ℕ) :
    adsSchwarzschildEnergy d = fun r ↦ ((d - 1 : ℝ) / (4 * Real.pi)) * (r ^ (d - 2) + r ^ d) :=
  by rfl

@[simp]
theorem adsSchwarzschildEnergy_apply (d : ℕ) (r : ℝ) :
    adsSchwarzschildEnergy d r = ((d - 1 : ℝ) / (4 * Real.pi)) * (r ^ (d - 2) + r ^ d) := by
  rfl

private lemma adsSchwarzschild_prefactor_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < (d - 1 : ℝ) / (4 * Real.pi) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact div_pos hd1 (by positivity)

/-- Positivity of `adsSchwarzschildEnergy d r` for `d ≥ 3` and `r > 0`. -/
theorem adsSchwarzschildEnergy_pos {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    0 < adsSchwarzschildEnergy d r :=
  mul_pos (adsSchwarzschild_prefactor_pos hd) (add_pos (pow_pos hr _) (pow_pos hr _))

/-- Strict monotonicity of `adsSchwarzschildEnergy d` on `(0, ∞)` for `d ≥ 3`. -/
theorem adsSchwarzschildEnergy_strictMonoOn {d : ℕ} (hd : 3 ≤ d) :
    StrictMonoOn (adsSchwarzschildEnergy d) (Ioi 0) := by
  intro x hx y hy hxy
  have h1 : x ^ (d - 2) < y ^ (d - 2) :=
    pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by omega)
  have h2 : x ^ d < y ^ d := pow_lt_pow_left₀ hxy (mem_Ioi.mp hx).le (by omega)
  exact mul_lt_mul_of_pos_left (add_lt_add h1 h2) (adsSchwarzschild_prefactor_pos hd)

/-- As `r → 0⁺`, `adsSchwarzschildEnergy d r → 0` for `d ≥ 3`. -/
theorem tendsto_adsSchwarzschildEnergy_nhdsGT_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (adsSchwarzschildEnergy d) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (adsSchwarzschildEnergy d) := by
    rw [adsSchwarzschildEnergy_def]; fun_prop
  have h0 : adsSchwarzschildEnergy d 0 = 0 := by
    simp [adsSchwarzschildEnergy_apply, zero_pow (by omega : d - 2 ≠ 0),
      zero_pow (by omega : d ≠ 0)]
  exact ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
    Tendsto (adsSchwarzschildEnergy d) (𝓝[>] 0) (𝓝 (adsSchwarzschildEnergy d 0))).trans_eq
    (congrArg 𝓝 h0)

/-- As `r → ∞`, `adsSchwarzschildEnergy d r → ∞` for `d ≥ 3`. -/
theorem tendsto_adsSchwarzschildEnergy_atTop {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (adsSchwarzschildEnergy d) atTop atTop := by
  have hpow : Tendsto (fun r : ℝ ↦ ((d - 1 : ℝ) / (4 * Real.pi)) * r ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega : d ≠ 0)).const_mul_atTop (adsSchwarzschild_prefactor_pos hd)
  rw [tendsto_atTop_atTop] at hpow ⊢
  intro B
  obtain ⟨R, hR⟩ := hpow B
  refine ⟨max R 0, fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := (le_max_right R 0).trans hr
  exact (hR r ((le_max_left R 0).trans hr)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hr0 _))
      (adsSchwarzschild_prefactor_pos hd).le)

/-- For `d ≥ 3`, `adsSchwarzschildEnergy d` is a bijection `(0, ∞) → (0, ∞)`. -/
theorem adsSchwarzschildEnergy_bijOn {d : ℕ} (hd : 3 ≤ d) :
    BijOn (adsSchwarzschildEnergy d) (Ioi 0) (Ioi 0) := by
  refine ⟨fun _ hr ↦ adsSchwarzschildEnergy_pos hd hr,
    (adsSchwarzschildEnergy_strictMonoOn hd).injOn, fun ε hε ↦ ?_⟩
  have hεpos : 0 < ε := mem_Ioi.mp hε
  have hlow : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) ∧ adsSchwarzschildEnergy d r < ε :=
    Eventually.and self_mem_nhdsWithin
      ((tendsto_adsSchwarzschildEnergy_nhdsGT_zero hd).eventually_lt_const hεpos)
  obtain ⟨a, ha0, haε⟩ := hlow.exists
  have hhigh : ∀ᶠ r in atTop, a ≤ r ∧ ε < adsSchwarzschildEnergy d r :=
    (eventually_ge_atTop a).and ((tendsto_adsSchwarzschildEnergy_atTop hd).eventually_gt_atTop ε)
  obtain ⟨b, hab, hbε⟩ := hhigh.exists
  have hcont : Continuous (adsSchwarzschildEnergy d) := by
    rw [adsSchwarzschildEnergy_def]; fun_prop
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨haε.le, hbε.le⟩
  exact ⟨r, lt_of_lt_of_le ha0 hr.1, hre⟩

/-- Implicit AdS-Schwarzschild horizon radius `r_s(ε)` solving `adsSchwarzschildEnergy d r_s = ε`
(`eq 4.31`). -/
noncomputable def adsSchwarzschildRadius (d : ℕ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ adsSchwarzschildEnergy d r ≤ ε}

theorem adsSchwarzschildRadius_def (d : ℕ) (ε : ℝ) :
    adsSchwarzschildRadius d ε = sSup {r : ℝ | 0 < r ∧ adsSchwarzschildEnergy d r ≤ ε} := by rfl

private lemma adsSchwarzschildRadius_set_eq {d : ℕ} (hd : 3 ≤ d) {ε r₀ : ℝ} (hr₀ : 0 < r₀)
    (hEq : adsSchwarzschildEnergy d r₀ = ε) :
    {r : ℝ | 0 < r ∧ adsSchwarzschildEnergy d r ≤ ε} = Ioc 0 r₀ := by
  ext r
  simp only [mem_ofPred_eq, mem_Ioc]
  refine ⟨fun ⟨hr, hle⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hle⟩ ↦ ⟨hr, ?_⟩⟩
  · exact ((adsSchwarzschildEnergy_strictMonoOn hd).le_iff_le hr hr₀).mp (hle.trans_eq hEq.symm)
  · exact ((adsSchwarzschildEnergy_strictMonoOn hd).monotoneOn hr hr₀ hle).trans_eq hEq

/-- For `d ≥ 3` and `ε > 0`, `adsSchwarzschildRadius d ε > 0`. -/
theorem adsSchwarzschildRadius_pos {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    0 < adsSchwarzschildRadius d ε := by
  obtain ⟨r₀, hr₀, hr₀Eq⟩ := (adsSchwarzschildEnergy_bijOn hd).surjOn hε
  rw [adsSchwarzschildRadius_def, adsSchwarzschildRadius_set_eq hd hr₀ hr₀Eq]
  exact lt_of_lt_of_le hr₀ (le_csSup bddAbove_Ioc (right_mem_Ioc.mpr hr₀))

/-- For `d ≥ 3` and `ε > 0`, `adsSchwarzschildRadius d ε` satisfies the horizon energy equation
(`eq 4.31`). -/
theorem adsSchwarzschildEnergy_radius {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    adsSchwarzschildEnergy d (adsSchwarzschildRadius d ε) = ε := by
  obtain ⟨r₀, hr₀, hr₀Eq⟩ := (adsSchwarzschildEnergy_bijOn hd).surjOn hε
  have hs : adsSchwarzschildRadius d ε = r₀ := by
    rw [adsSchwarzschildRadius_def, adsSchwarzschildRadius_set_eq hd hr₀ hr₀Eq]
    exact le_antisymm (csSup_le (nonempty_Ioc.mpr hr₀) fun _ h ↦ h.2)
      (le_csSup bddAbove_Ioc (right_mem_Ioc.mpr hr₀))
  rwa [hs]

/-- Inverse relation `adsSchwarzschildRadius d (adsSchwarzschildEnergy d r) = r` for `d ≥ 3`,
`r > 0`. -/
theorem adsSchwarzschildRadius_energy {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    adsSchwarzschildRadius d (adsSchwarzschildEnergy d r) = r := by
  have hε := adsSchwarzschildEnergy_pos hd hr
  exact (adsSchwarzschildEnergy_bijOn hd).injOn (adsSchwarzschildRadius_pos hd hε) hr
    (adsSchwarzschildEnergy_radius hd hε)

/-- Strict monotonicity of `adsSchwarzschildRadius d` on `(0, ∞)` for `d ≥ 3`. -/
theorem adsSchwarzschildRadius_strictMonoOn {d : ℕ} (hd : 3 ≤ d) :
    StrictMonoOn (adsSchwarzschildRadius d) (Ioi 0) := by
  intro ε₁ h₁ ε₂ h₂ hlt
  by_contra! hle
  have hle' := (adsSchwarzschildEnergy_strictMonoOn hd).monotoneOn
    (adsSchwarzschildRadius_pos hd h₂) (adsSchwarzschildRadius_pos hd h₁) hle
  rw [adsSchwarzschildEnergy_radius hd h₂, adsSchwarzschildEnergy_radius hd h₁] at hle'
  linarith

/-- As `ε → ∞`, `adsSchwarzschildRadius d ε → ∞`. -/
theorem tendsto_adsSchwarzschildRadius_atTop {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (adsSchwarzschildRadius d) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro R
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨adsSchwarzschildEnergy d M, fun ε hε ↦ ?_⟩
  have hE : 0 < adsSchwarzschildEnergy d M := adsSchwarzschildEnergy_pos hd hM
  have hle := (adsSchwarzschildRadius_strictMonoOn hd).monotoneOn hE (hE.trans_le hε) hε
  rw [adsSchwarzschildRadius_energy hd hM] at hle
  exact (le_max_left R 1).trans hle

/-- As `ε → 0⁺`, `adsSchwarzschildRadius d ε → 0⁺`. -/
theorem tendsto_adsSchwarzschildRadius_nhdsGT_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (adsSchwarzschildRadius d) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨adsSchwarzschildEnergy d δ, adsSchwarzschildEnergy_pos hd hδ, fun {ε} hε hdist ↦ ?_⟩
  have hε0 : 0 < ε := mem_Ioi.mp hε
  have hεlt : ε < adsSchwarzschildEnergy d δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist; exact hdist
  have hrpos : 0 < adsSchwarzschildRadius d ε := adsSchwarzschildRadius_pos hd hε0
  have hrlt : adsSchwarzschildRadius d ε < δ := by
    rw [← adsSchwarzschildRadius_energy hd hδ]
    exact adsSchwarzschildRadius_strictMonoOn hd hε0 (adsSchwarzschildEnergy_pos hd hδ) hεlt
  rw [Real.dist_eq, sub_zero, abs_of_pos hrpos]
  exact hrlt

/-- AdS-Schwarzschild Bekenstein-Hawking entropy density `s₀(ε) = r_s(ε)^(d-1)` (`eq 4.31`). -/
noncomputable def adsSchwarzschildEntropy (d : ℕ) (ε : ℝ) : ℝ :=
  (adsSchwarzschildRadius d ε) ^ (d - 1)

theorem adsSchwarzschildEntropy_def (d : ℕ) (ε : ℝ) :
    adsSchwarzschildEntropy d ε = (adsSchwarzschildRadius d ε) ^ (d - 1) := by rfl

@[simp]
theorem adsSchwarzschildEntropy_apply (d : ℕ) (ε : ℝ) :
    adsSchwarzschildEntropy d ε = (adsSchwarzschildRadius d ε) ^ (d - 1) := by rfl

/-- Strict monotonicity of `adsSchwarzschildEntropy d` on `(0, ∞)` for `d ≥ 3` (`eq 4.32`). -/
theorem adsSchwarzschildEntropy_strictMonoOn {d : ℕ} (hd : 3 ≤ d) :
    StrictMonoOn (adsSchwarzschildEntropy d) (Ioi 0) := by
  intro ε₁ h₁ ε₂ h₂ hlt
  exact pow_lt_pow_left₀ (adsSchwarzschildRadius_strictMonoOn hd h₁ h₂ hlt)
    (adsSchwarzschildRadius_pos hd h₁).le (by omega)

/-- High-energy asymptotic limit `s₀(ε) / (4π ε / (d - 1))^((d - 1) / d) → 1` as `ε → ∞`
(`eq 4.32`). -/
theorem tendsto_adsSchwarzschildEntropy_atTop {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ε ↦ adsSchwarzschildEntropy d ε /
        (4 * Real.pi * ε / (d - 1 : ℝ)) ^ (((d - 1 : ℝ) / (d : ℝ)))) atTop (𝓝 1) := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d - 1 : ℝ) ≠ 0 := by linarith
  have heq : ∀ᶠ ε in atTop, adsSchwarzschildEntropy d ε /
      (4 * Real.pi * ε / (d - 1 : ℝ)) ^ (((d - 1 : ℝ) / (d : ℝ))) =
      (1 + (adsSchwarzschildRadius d ε)⁻¹ ^ 2) ^ (-((d - 1 : ℝ) / (d : ℝ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    set r := adsSchwarzschildRadius d ε
    have hr : 0 < r := adsSchwarzschildRadius_pos hd hε
    have hE := adsSchwarzschildEnergy_radius hd hε
    have h4pi : 4 * Real.pi * ε / (d - 1 : ℝ) = r ^ d * (1 + r⁻¹ ^ 2) := by
      rw [← hE, adsSchwarzschildEnergy_apply]
      have hpow : r ^ (d - 2) = r ^ d * r⁻¹ ^ 2 := by
        rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 2 hr.ne'), ← pow_add,
          show d - 2 + 2 = d by omega]
      rw [hpow]
      field_simp [hd1, Real.pi_ne_zero]
      ring
    have hrp : (r ^ d) ^ ((d - 1 : ℝ) / (d : ℝ)) = r ^ (d - 1) := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hd0,
        show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast]
    rw [adsSchwarzschildEntropy_apply, h4pi, Real.mul_rpow (pow_nonneg hr.le d) (by positivity),
      hrp, div_mul_eq_div_div, div_self (pow_ne_zero _ hr.ne'), one_div,
      ← Real.rpow_neg (by positivity)]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hr_top := tendsto_adsSchwarzschildRadius_atTop hd
  have hbase : Tendsto (fun ε ↦ 1 + (adsSchwarzschildRadius d ε)⁻¹ ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hr_top).pow 2)
  simpa using (hbase.rpow_const (Or.inl (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)))

/-- Low-energy asymptotic limit `s₀(ε) / (4π ε / (d - 1))^((d - 1) / (d - 2)) → 1` as `ε → 0⁺`
(`eq 4.32`). -/
theorem tendsto_adsSchwarzschildEntropy_nhdsGT_zero {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ε ↦ adsSchwarzschildEntropy d ε /
        (4 * Real.pi * ε / (d - 1 : ℝ)) ^ (((d - 1 : ℝ) / (d - 2 : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d - 1 : ℝ) ≠ 0 := by linarith
  have hd2 : (d - 2 : ℝ) ≠ 0 := by linarith
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), adsSchwarzschildEntropy d ε /
      (4 * Real.pi * ε / (d - 1 : ℝ)) ^ (((d - 1 : ℝ) / (d - 2 : ℝ))) =
      (1 + (adsSchwarzschildRadius d ε) ^ 2) ^ (-((d - 1 : ℝ) / (d - 2 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := mem_Ioi.mp hε
    set r := adsSchwarzschildRadius d ε
    have hr : 0 < r := adsSchwarzschildRadius_pos hd hε0
    have hE := adsSchwarzschildEnergy_radius hd hε0
    have h4pi : 4 * Real.pi * ε / (d - 1 : ℝ) = r ^ (d - 2) * (1 + r ^ 2) := by
      rw [← hE, adsSchwarzschildEnergy_apply]
      have hpow : r ^ d = r ^ (d - 2) * r ^ 2 := by
        rw [← pow_add, show d - 2 + 2 = d by omega]
      rw [hpow]
      field_simp [hd1, Real.pi_ne_zero]
      ring
    have hrp : (r ^ (d - 2)) ^ ((d - 1 : ℝ) / (d - 2 : ℝ)) = r ^ (d - 1) := by
      rw [← Real.rpow_natCast r (d - 2), Nat.cast_sub (by omega), Nat.cast_ofNat,
        ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hd2,
        show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast]
    rw [adsSchwarzschildEntropy_apply, h4pi,
      Real.mul_rpow (pow_nonneg hr.le (d - 2)) (by positivity),
      hrp, div_mul_eq_div_div, div_self (pow_ne_zero _ hr.ne'), one_div,
      ← Real.rpow_neg (by positivity)]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hr0 := tendsto_adsSchwarzschildRadius_nhdsGT_zero hd
  have hbase : Tendsto (fun ε ↦ 1 + (adsSchwarzschildRadius d ε) ^ 2) (𝓝[>] 0) (𝓝 (1 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hr0.pow 2)
  simpa using (hbase.rpow_const (Or.inl (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)))

/-- Non-rotating BTZ black hole entropy density `s₀(ε) = (2π / √3) √(ε - 1 / 12)`
(`eq 4.33`). -/
noncomputable def btzEntropy (ε : ℝ) : ℝ :=
  (2 * Real.pi / Real.sqrt 3) * Real.sqrt (ε - 1 / 12)

theorem btzEntropy_def (ε : ℝ) :
    btzEntropy ε = (2 * Real.pi / Real.sqrt 3) * Real.sqrt (ε - 1 / 12) := by rfl

@[simp]
theorem btzEntropy_apply (ε : ℝ) :
    btzEntropy ε = (2 * Real.pi / Real.sqrt 3) * Real.sqrt (ε - 1 / 12) := by rfl

/-- Below and at the BTZ threshold `ε ≤ 1 / 12`, `btzEntropy ε = 0`. -/
theorem btzEntropy_eq_zero_of_le {ε : ℝ} (hε : ε ≤ 1 / 12) : btzEntropy ε = 0 := by
  rw [btzEntropy_apply, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hε), mul_zero]

/-- Above the BTZ threshold `1 / 12 < ε`, `btzEntropy ε > 0`. -/
theorem btzEntropy_pos {ε : ℝ} (hε : 1 / 12 < ε) : 0 < btzEntropy ε :=
  mul_pos (div_pos (by positivity) (by positivity)) (Real.sqrt_pos.mpr (sub_pos.mpr hε))

/-- Strict monotonicity of `btzEntropy` on `[1 / 12, ∞)` (`eq 4.33`). -/
theorem btzEntropy_strictMonoOn : StrictMonoOn btzEntropy (Ici (1 / 12)) := by
  intro ε₁ h₁ ε₂ h₂ hlt
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (sub_nonneg.mpr h₁) (sub_lt_sub_right hlt _))
    (div_pos (by positivity) (by positivity))

end BlackHoleEntropy

/-! ### Section 4.3.1 (cont.): JT Gravity Density of States and Laplace Transform -/

section JTLaplace

/-- JT gravity macroscopic density of states `ρ̄(E) = (e^N γ / (2π²)) sinh(2π √(2γ E))`
(`eq 4.38`). -/
noncomputable def jtDOS (N γ E : ℝ) : ℝ :=
  Real.exp N * γ / (2 * Real.pi ^ 2) * Real.sinh (2 * Real.pi * Real.sqrt (2 * γ * E))

theorem jtDOS_def (N γ E : ℝ) :
    jtDOS N γ E =
      Real.exp N * γ / (2 * Real.pi ^ 2) * Real.sinh (2 * Real.pi * Real.sqrt (2 * γ * E)) := by
  rfl

@[simp]
theorem jtDOS_apply (N γ E : ℝ) :
    jtDOS N γ E =
      Real.exp N * γ / (2 * Real.pi ^ 2) * Real.sinh (2 * Real.pi * Real.sqrt (2 * γ * E)) := by
  rfl

/-- JT gravity disk partition function `Z_GPI(β)` (`eq 4.38`). -/
noncomputable def jtPartition (N γ β : ℝ) : ℝ :=
  Real.exp N * γ ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * β ^ (3 / 2 : ℝ)) *
    Real.exp (2 * Real.pi ^ 2 * γ / β)

theorem jtPartition_def (N γ β : ℝ) :
    jtPartition N γ β =
      Real.exp N * γ ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * β ^ (3 / 2 : ℝ)) *
        Real.exp (2 * Real.pi ^ 2 * γ / β) := by rfl

@[simp]
theorem jtPartition_apply (N γ β : ℝ) :
    jtPartition N γ β =
      Real.exp N * γ ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * β ^ (3 / 2 : ℝ)) *
        Real.exp (2 * Real.pi ^ 2 * γ / β) := by rfl

private lemma integral_mul_exp_neg_mul_sq_add {a c : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2 + c * u)) ∧
      ∫ u : ℝ, u * Real.exp (-a * u ^ 2 + c * u) =
        (c / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (c ^ 2 / (4 * a)) := by
  let s : ℝ := c / (2 * a)
  have hrew : ∀ u : ℝ, u * Real.exp (-a * u ^ 2 + c * u) =
      Real.exp (c ^ 2 / (4 * a)) * (u * Real.exp (-a * (u - s) ^ 2)) := by
    intro u
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp only [s]
    field_simp [ha.ne']
    ring
  have hcomp : Integrable (fun u : ℝ ↦ u * Real.exp (-a * (u - s) ^ 2)) := by
    have h1 := (integrable_mul_exp_neg_mul_sq ha).comp_sub_right s
    have h2 := ((integrable_exp_neg_mul_sq ha).const_mul s).comp_sub_right s
    exact (h1.add h2).congr (ae_of_all _ fun u ↦ by dsimp; ring)
  refine ⟨(hcomp.const_mul _).congr (ae_of_all _ fun u ↦ (hrew u).symm), ?_⟩
  simp_rw [hrew, integral_const_mul]
  have hshift : ∫ u : ℝ, u * Real.exp (-a * (u - s) ^ 2) =
      ∫ v : ℝ, (v + s) * Real.exp (-a * v ^ 2) := by
    have := integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (u + s) * Real.exp (-a * u ^ 2)) s
    simpa [sub_add_cancel] using this
  have hodd : ∫ v : ℝ, v * Real.exp (-a * v ^ 2) = 0 := by
    have hneg : ∫ v : ℝ, (-v) * Real.exp (-a * (-v) ^ 2) =
        ∫ v : ℝ, v * Real.exp (-a * v ^ 2) :=
      integral_neg_eq_self (fun v : ℝ ↦ v * Real.exp (-a * v ^ 2)) volume
    have hneg2 : ∫ v : ℝ, (-v) * Real.exp (-a * (-v) ^ 2) =
        -(∫ v : ℝ, v * Real.exp (-a * v ^ 2)) := by
      simp_rw [neg_sq, neg_mul, integral_neg]
    linarith
  rw [hshift]
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (integrable_mul_exp_neg_mul_sq ha)
    ((integrable_exp_neg_mul_sq ha).const_mul s), hodd, zero_add,
    integral_const_mul, integral_gaussian a]
  dsimp only [s]
  ring

private lemma integral_Ioi_mul_exp_neg_mul_sq_mul_sinh {a c : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2) * Real.sinh (c * u)) (Ioi 0) ∧
      ∫ u in Ioi 0, u * Real.exp (-a * u ^ 2) * Real.sinh (c * u) =
        (1 / 2 : ℝ) * (c / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (c ^ 2 / (4 * a)) := by
  let f : ℝ → ℝ := fun u ↦ u * Real.exp (-a * u ^ 2) * Real.sinh (c * u)
  have hf_eq : ∀ u : ℝ, f u = (1 / 2 : ℝ) * (u * Real.exp (-a * u ^ 2 + c * u) -
      u * Real.exp (-a * u ^ 2 + (-c) * u)) := fun u ↦ by
    calc
      u * Real.exp (-a * u ^ 2) * Real.sinh (c * u)
        = (1 / 2 : ℝ) * (u * (Real.exp (-a * u ^ 2) * Real.exp (c * u)) -
            u * (Real.exp (-a * u ^ 2) * Real.exp (-(c * u)))) := by
          rw [Real.sinh_eq]; ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; simp_rw [neg_mul]
  obtain ⟨hint1, hval1⟩ := integral_mul_exp_neg_mul_sq_add (c := c) ha
  obtain ⟨hint2, hval2⟩ := integral_mul_exp_neg_mul_sq_add (c := -c) ha
  have hint_univ : Integrable f :=
    ((hint1.sub hint2).const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun u ↦ (hf_eq u).symm)
  have h_univ : ∫ u : ℝ, f u =
      (c / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (c ^ 2 / (4 * a)) := by
    simp_rw [hf_eq, integral_const_mul, integral_sub hint1 hint2, hval1, hval2]
    ring_nf
  have h_even : ∫ u in Iic (0 : ℝ), f u = ∫ u in Ioi (0 : ℝ), f u := by
    have hc := (integral_comp_neg_Ioi (0 : ℝ) f).symm
    rw [neg_zero] at hc
    rw [hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [f, Real.sinh_neg]
  have h_split := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_univ
  rw [compl_Ioi, h_even, h_univ] at h_split
  refine ⟨hint_univ.integrableOn, ?_⟩
  linarith

/-- Exact JT gravity Laplace transform (`eq 4.38`). -/
theorem jtPartition_eq_laplace {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (N : ℝ) :
    IntegrableOn (fun E : ℝ ↦ Real.exp (-β * E) * jtDOS N γ E) (Ioi 0) ∧
      ∫ E in Ioi 0, Real.exp (-β * E) * jtDOS N γ E = jtPartition N γ β := by
  let g : ℝ → ℝ := fun E ↦ Real.exp (-β * E) * jtDOS N γ E
  let h : ℝ → ℝ := fun u ↦ (Real.exp N / (2 * Real.pi ^ 2)) *
    (u * Real.exp (-(β / (2 * γ)) * u ^ 2) * Real.sinh (2 * Real.pi * u))
  have ha : 0 < β / (2 * γ) := div_pos hβ (by positivity)
  obtain ⟨hint_raw, hval_raw⟩ :=
    integral_Ioi_mul_exp_neg_mul_sq_mul_sinh (c := 2 * Real.pi) ha
  have hint_h : IntegrableOn h (Ioi 0) := hint_raw.const_mul _
  have hmatch : ∀ u ∈ Ioi (0 : ℝ),
      h u = ((2 : ℝ) * u ^ ((2 : ℝ) - 1)) • (fun y ↦ (2 * γ)⁻¹ * g ((2 * γ)⁻¹ * y)) (u ^ 2) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hsqrt : Real.sqrt (2 * γ * ((2 * γ)⁻¹ * u ^ 2)) = u := by
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Real.sqrt_sq hu0.le]
    simp only [h, smul_eq_mul, g, jtDOS_apply, hsqrt, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one]
    have hpow : -β * ((2 * γ)⁻¹ * u ^ 2) = -(β / (2 * γ)) * u ^ 2 := by ring
    rw [hpow]
    field_simp [hγ.ne', Real.pi_ne_zero]
  have hint_y : IntegrableOn (fun y ↦ (2 * γ)⁻¹ * g ((2 * γ)⁻¹ * y)) (Ioi 0) := by
    rw [← integrableOn_Ioi_comp_rpow_iff _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine hint_h.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    simpa [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using hmatch u hu
  have hint_g : IntegrableOn g (Ioi 0) := by
    have hmul : IntegrableOn (fun y ↦ g ((2 * γ)⁻¹ * y)) (Ioi 0) :=
      IntegrableOn.congr_fun (hint_y.const_mul (2 * γ))
        (fun y _ ↦ by field_simp [hγ.ne']) measurableSet_Ioi
    simpa only [mul_zero] using
      (integrableOn_Ioi_comp_mul_left_iff g 0 (inv_pos.mpr (by positivity : 0 < 2 * γ))).mp hmul
  have hval : ∫ E in Ioi 0, g E = ∫ u in Ioi 0, h u := by
    have h1 := integral_comp_mul_left_Ioi' g 0 (inv_pos.mpr (by positivity : 0 < 2 * γ))
    rw [mul_zero, smul_eq_mul, ← integral_const_mul] at h1
    rw [← h1]
    have h2 := integral_comp_rpow_Ioi_of_pos
      (g := fun y ↦ (2 * γ)⁻¹ * g ((2 * γ)⁻¹ * y)) (zero_lt_two : (0 : ℝ) < 2)
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simpa only [Real.rpow_two] using (hmatch u hu).symm
  refine ⟨hint_g, ?_⟩
  rw [hval]
  have hh_int : ∫ u in Ioi 0, h u =
      (Real.exp N / (2 * Real.pi ^ 2)) *
        ∫ u in Ioi 0, u * Real.exp (-(β / (2 * γ)) * u ^ 2) * Real.sinh (2 * Real.pi * u) := by
    dsimp only [h]
    exact integral_const_mul _ _
  rw [hh_int, hval_raw, jtPartition_apply]
  have hrpow : ∀ {x : ℝ}, 0 < x → x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    intro x hx
    rw [Real.sqrt_eq_rpow]
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    norm_num
  have hsqrt_div : Real.sqrt (Real.pi / (β / (2 * γ))) =
      Real.sqrt (2 * Real.pi) * Real.sqrt γ / Real.sqrt β := by
    rw [div_div_eq_mul_div, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two γ,
      Real.sqrt_mul zero_le_two Real.pi]
    ring
  have hexp : (2 * Real.pi) ^ 2 / (4 * (β / (2 * γ))) = 2 * Real.pi ^ 2 * γ / β := by
    field_simp [hγ.ne', hβ.ne']
    ring
  rw [hsqrt_div, hexp, ← hrpow hγ, ← hrpow hβ]
  have hpi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hb_ne : Real.sqrt β ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hβ.ne', hγ.ne', hpi_ne, hb_ne]
  nlinarith [hpi]

end JTLaplace

/-! ### Intended-Domain Non-Vacuity Checks -/

section NonVacuity

/-- Concrete AdS₅/AdS₄ (`d = 3`) horizon radius and entropy check at `ε = 1 / π`. -/
theorem witness_adsSchwarzschild_d3 :
    adsSchwarzschildEnergy 3 1 = 1 / Real.pi ∧
      adsSchwarzschildRadius 3 (1 / Real.pi) = 1 ∧
      adsSchwarzschildEntropy 3 (1 / Real.pi) = 1 := by
  have hE : adsSchwarzschildEnergy 3 1 = 1 / Real.pi := by
    rw [adsSchwarzschildEnergy_apply]
    norm_num; ring
  have hR : adsSchwarzschildRadius 3 (1 / Real.pi) = 1 := by
    rw [← hE]
    exact adsSchwarzschildRadius_energy (by norm_num) zero_lt_one
  refine ⟨hE, hR, ?_⟩
  rw [adsSchwarzschildEntropy_apply, hR]; norm_num

/-- Concrete BTZ (`d = 2`) entropy check above threshold. -/
theorem witness_btzEntropy : btzEntropy (1 / 12 + 3 / 4) = Real.pi := by
  rw [btzEntropy_apply, show (1 / 12 + 3 / 4 : ℝ) - 1 / 12 = (Real.sqrt 3 / 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    Real.sqrt_sq (by positivity)]
  field_simp

/-- Concrete JT Laplace transform witness at `β = 1`, `γ = 1 / 2`, `N = 0`. -/
theorem witness_jtLaplace :
    ∫ E in Ioi 0, Real.exp (-1 * E) * jtDOS 0 (1 / 2) E =
      (4 * Real.sqrt Real.pi)⁻¹ * Real.exp (Real.pi ^ 2) := by
  have h := (jtPartition_eq_laplace zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) 0).2
  refine h.trans ?_
  rw [jtPartition_apply, Real.exp_zero, Real.one_rpow, mul_one, one_mul,
    show (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = (2 * Real.sqrt 2)⁻¹ by
      rw [one_div, Real.inv_rpow zero_le_two, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow],
    Real.sqrt_mul zero_le_two Real.pi,
    show 2 * Real.pi ^ 2 * (1 / 2 : ℝ) / 1 = Real.pi ^ 2 by ring]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp [Real.pi_ne_zero]
  nlinarith [hsq2]

end NonVacuity

end Papers.arxiv_2608_02743
