module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2603_13720.DeformedPIT
public import Papers.arxiv_2603_13720.DeformedSeries
public import Papers.arxiv_2603_13720.Hyperbola

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weighted Mertens Formula (Section 6) and Hyperbola Proof of the Main Theorem (Section 7)

This module formalizes Section 6 (Proposition 6.1 `prop:mertens`, weighted Mertens formula and
integral representation of `β_{K,f,Σ}`) and Section 7's hyperbola derivation of `thm:main` from
`prop:deformed-pit`, `prop:mertens`, and `prop:hyperbola` of Diaz–Normanyo, *Dirichlet Series and
Stirling-Type Asymptotics for Generalized Legendre Factorials* (`arXiv:2603.13720v2`), using
standard Lean axioms.

## Main results

* `summatoryS_eq_hyperbolaSum`: identifies `summatoryS K S f` with `hyperbolaSum (weightH K S f)`
  using `incrementB_eq_sum_divisors`.
* `partial_summation_rpow` and `recipSumH_eq_summatoryH_div_add_integral`: partial summation for
  any `h : ℕ → ℝ` and `1 ≤ y`, yielding
  `recipSumH h y = summatoryH h y / y + ∫ t in (1 : ℝ)..y, summatoryH h t / t ^ 2`.
* `integrableOn_deformedPsi_err_div_sq` and `abs_integral_Ioi_deformedPsi_err_le`: improper
  integral convergence of `∫ t in Ioi 1, (Ψ_{K,f,Σ}(t) - t / c) / t ^ 2` and exponential-sqrt-log
  tail bound on `Ioi y` for `y ≥ 3`.
* `re_dirichletSeriesH_eq_mul_integral_Ioi` and `inv_add_integral_Ioi_deformedPsi_err_eq_constBeta`:
  identification `c⁻¹ + ∫ t in Ioi 1, (Ψ_{K,f,Σ}(t) - t / c) / t ^ 2 = constBeta_KFS_real K S f c`
  by letting `M → ∞` in partial summation for `σ ∈ (1, 2]` and then letting `σ → 1⁺` via
  dominated convergence and `prop_J_dirichletSeriesH_isBigO`.
* `prop_mertens`: Proposition 6.1 (`prop:mertens`),
  `recipSumH (weightH K S f) y = c⁻¹ * log y + β_{K,f,Σ} + O(exp(-a₂ √(log y)))`.
* `thm_main_via_hyperbola` and `thm_main_absNorm_via_hyperbola`: Section 7 derivation of
  `thm:main` via `prop_hyperbola`, `prop_deformed_pit`, `prop_mertens`, and
  `constC_KFS_real_eq_constBeta`.
-/

public section

namespace Papers.arxiv_2603_13720

open Filter Asymptotics MeasureTheory Set
open scoped NumberField Topology

/-! ### 1. Identification of `summatoryS` with `hyperbolaSum (weightH ...)` -/

/-- The summatory function `summatoryS K S f` equals `hyperbolaSum (weightH K S f)` via the
Dirichlet convolution identity `incrementB_eq_sum_divisors`. -/
theorem summatoryS_eq_hyperbolaSum (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ)
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_sub : HasFiniteSublevel K S f) (x : ℝ) :
    summatoryS K S f hf_pos hf_sub x = hyperbolaSum (weightH K S f) x := by
  rw [summatoryS_def, hyperbolaSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  exact incrementB_eq_sum_divisors K S f hf_pos hf_sub (Finset.mem_Icc.mp hn).1

/-! ### 2. Partial summation and improper integral convergence -/

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  suffices h : IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b ∧
      ∫ t in a..b, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t in a..b, g i t from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨IntervalIntegrable.zero, by simp⟩
  | @insert i s hi ih =>
    have hi_int : IntervalIntegrable (g i) volume a b := hg i (Finset.mem_insert_self i s)
    have hs_int : ∀ j ∈ s, IntervalIntegrable (g j) volume a b := fun j hj ↦
      hg j (Finset.mem_insert_of_mem hj)
    obtain ⟨hsum_int, hsum_eq⟩ := ih hs_int
    have hadd_int : IntervalIntegrable (fun t ↦ g i t + ∑ j ∈ s, g j t) volume a b :=
      hi_int.add hsum_int
    simp_rw [Finset.sum_insert hi]
    exact ⟨hadd_int, by rw [intervalIntegral.integral_add hi_int hsum_int, hsum_eq]⟩

private lemma partial_summation_step_integrable_and_eq (h : ℕ → ℝ) {σ y : ℝ}
    (hσ : σ ≠ 0) (hy : 1 ≤ y) {m : ℕ} (hm : m ∈ Finset.Icc 1 ⌊y⌋₊) :
    let g : ℝ → ℝ := fun t ↦ if (m : ℝ) ≤ t then h m * t ^ (-σ - 1) else 0
    IntervalIntegrable g volume 1 y ∧
      ∫ t in (1 : ℝ)..y, g t = (h m * (m : ℝ) ^ (-σ) - h m * y ^ (-σ)) / σ := by
  intro g
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hmy : (m : ℝ) ≤ y := by
    have hle : m ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hm).2
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
  have hae_zero : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (1 : ℝ) (m : ℝ) → g t = 0 := by
    rw [Set.uIoc_of_le hm1]
    have hsub : {t : ℝ | ¬ (t ∈ Set.Ioc (1 : ℝ) (m : ℝ) → g t = 0)} ⊆ {(m : ℝ)} := by
      intro t ht
      rw [Set.mem_ofPred_eq, not_imp] at ht
      have hmt : (m : ℝ) ≤ t := by
        by_contra hlt
        exact ht.2 (ite_eq_right fun hle ↦ absurd hle hlt)
      exact Set.mem_singleton_iff.mpr (le_antisymm ht.1.2 hmt)
    rw [ae_iff]
    exact measure_mono_null hsub Real.volume_singleton
  have hae_zero_restr : g =ᵐ[volume.restrict (Set.uIoc (1 : ℝ) (m : ℝ))] (0 : ℝ → ℝ) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hae_zero
  have hint1 : IntervalIntegrable g volume 1 (m : ℝ) :=
    (IntervalIntegrable.zero (a := (1 : ℝ)) (b := (m : ℝ))).congr_ae hae_zero_restr.symm
  have hcont2 : ContinuousOn (fun t : ℝ ↦ h m * t ^ (-σ - 1)) (Set.uIcc (m : ℝ) y) := by
    intro t ht
    rw [Set.uIcc_of_le hmy] at ht
    have ht_ne : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_const.mul
      (continuousAt_id.rpow continuousAt_const (Or.inl ht_ne))).continuousWithinAt
  have hint_fn2 : IntervalIntegrable (fun t : ℝ ↦ h m * t ^ (-σ - 1)) volume (m : ℝ) y :=
    hcont2.intervalIntegrable
  have hae_eq2 : g =ᵐ[volume.restrict (Set.uIoc (m : ℝ) y)] fun t ↦ h m * t ^ (-σ - 1) := by
    rw [Set.uIoc_of_le hmy]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ite_eq_left_iff.mpr fun hlt ↦ absurd ht.1.le hlt
  have hint2 : IntervalIntegrable g volume (m : ℝ) y := hint_fn2.congr_ae hae_eq2.symm
  refine ⟨hint1.trans hint2, ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hI1 : ∫ t in (1 : ℝ)..(m : ℝ), g t = 0 := by
    rw [intervalIntegral.integral_congr_ae hae_zero, intervalIntegral.integral_zero]
  have hI2 : ∫ t in (m : ℝ)..y, g t = (h m * (m : ℝ) ^ (-σ) - h m * y ^ (-σ)) / σ := by
    have heq : ∫ t in (m : ℝ)..y, g t = ∫ t in (m : ℝ)..y, h m * t ^ (-σ - 1) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hmy] at ht
      exact ite_eq_left_iff.mpr fun hlt ↦ absurd ht.1 hlt
    have h0_notMem : (0 : ℝ) ∉ Set.uIcc (m : ℝ) y := by
      rw [Set.uIcc_of_le hmy]
      intro h0
      linarith [h0.1]
    have hrpow : ∫ t in (m : ℝ)..y, t ^ (-σ - 1) = (y ^ (-σ) - (m : ℝ) ^ (-σ)) / (-σ) := by
      have hne : (-σ - 1 : ℝ) ≠ -1 := by
        intro heq_neg
        apply hσ
        linarith
      have hr := integral_rpow (a := (m : ℝ)) (b := y) (Or.inr ⟨hne, h0_notMem⟩)
      simpa [show (-σ - 1 + 1 : ℝ) = -σ by ring] using hr
    rw [heq, intervalIntegral.integral_const_mul, hrpow]
    field_simp [hσ]
    ring
  rw [← hsplit, hI1, hI2, zero_add]

/-- General partial summation with real power weight `t ^ (-σ - 1)` for `σ ≠ 0` and `1 ≤ y`:
`∑_{1 ≤ m ≤ ⌊y⌋} h(m) m^{-σ} = summatoryH h y * y^{-σ} + σ * ∫_{1}^{y} summatoryH h t * t^{-σ - 1}`.
-/
theorem partial_summation_rpow (h : ℕ → ℝ) {σ y : ℝ} (hσ : σ ≠ 0) (hy : 1 ≤ y) :
    ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, h m * (m : ℝ) ^ (-σ) =
      summatoryH h y * y ^ (-σ) +
        σ * ∫ t in (1 : ℝ)..y, summatoryH h t * t ^ (-σ - 1) := by
  classical
  let s : Finset ℕ := Finset.Icc 1 ⌊y⌋₊
  let g : ℕ → ℝ → ℝ := fun m t ↦ if (m : ℝ) ≤ t then h m * t ^ (-σ - 1) else 0
  have hsum_eq : ∀ t ∈ Set.uIcc (1 : ℝ) y,
      summatoryH h t * t ^ (-σ - 1) = ∑ m ∈ s, g m t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hfl_eq : Finset.Icc 1 ⌊t⌋₊ = s.filter (fun m : ℕ ↦ (m : ℝ) ≤ t) := by
      ext m
      simp only [s, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hm1, hmt⟩
        exact ⟨⟨hm1, hmt.trans (Nat.floor_mono ht.2)⟩, (Nat.le_floor_iff ht0).mp hmt⟩
      · rintro ⟨⟨hm1, _⟩, hmt⟩
        exact ⟨hm1, Nat.le_floor hmt⟩
    rw [summatoryH_def, hfl_eq, Finset.sum_mul, Finset.sum_filter]
  have hint_all : ∀ m ∈ s, IntervalIntegrable (g m) volume 1 y := fun m hm ↦
    (partial_summation_step_integrable_and_eq h hσ hy hm).1
  have hI_eq : ∀ m ∈ s,
      ∫ t in (1 : ℝ)..y, g m t = (h m * (m : ℝ) ^ (-σ) - h m * y ^ (-σ)) / σ := fun m hm ↦
    (partial_summation_step_integrable_and_eq h hσ hy hm).2
  have hswap : ∫ t in (1 : ℝ)..y, summatoryH h t * t ^ (-σ - 1) =
      ∑ m ∈ s, ∫ t in (1 : ℝ)..y, g m t := by
    rw [intervalIntegral.integral_congr hsum_eq]
    exact intervalIntegral_finset_sum s hint_all
  rw [hswap, Finset.sum_congr rfl hI_eq, Finset.mul_sum]
  have hcancel : ∑ m ∈ s, σ * ((h m * (m : ℝ) ^ (-σ) - h m * y ^ (-σ)) / σ) =
      ∑ m ∈ s, (h m * (m : ℝ) ^ (-σ) - h m * y ^ (-σ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hσ]
  rw [hcancel, Finset.sum_sub_distrib, ← Finset.sum_mul, ← summatoryH_def h y]
  ring

/-- Partial summation for `recipSumH`: for any `h : ℕ → ℝ` and `1 ≤ y`,
`recipSumH h y = summatoryH h y / y + ∫ t in (1 : ℝ)..y, summatoryH h t / t ^ 2`. -/
theorem recipSumH_eq_summatoryH_div_add_integral (h : ℕ → ℝ) {y : ℝ} (hy : 1 ≤ y) :
    recipSumH h y = summatoryH h y / y + ∫ t in (1 : ℝ)..y, summatoryH h t / t ^ 2 := by
  have hps := partial_summation_rpow h one_ne_zero hy
  have hlhs : ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, h m * (m : ℝ) ^ (-1 : ℝ) = recipSumH h y := by
    rw [recipSumH_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hrhs1 : summatoryH h y * y ^ (-1 : ℝ) = summatoryH h y / y := by
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hrhs2 : (1 : ℝ) * ∫ t in (1 : ℝ)..y, summatoryH h t * t ^ (-1 - 1 : ℝ) =
      ∫ t in (1 : ℝ)..y, summatoryH h t / t ^ 2 := by
    rw [one_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht0, Real.rpow_natCast,
      div_eq_mul_inv]
  rw [hlhs, hrhs1, hrhs2] at hps
  exact hps

private lemma u_pow_four_mul_exp_neg_le (b u : ℝ) (hb : 0 < b) (hu : 0 ≤ u) :
    u ^ 4 * Real.exp (-b * u) ≤ 24 / b ^ 4 := by
  have hbu : 0 ≤ b * u := mul_nonneg hb.le hu
  have hfact := Real.pow_div_factorial_le_exp (b * u) hbu 4
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
  rw [h24, mul_pow] at hfact
  have hexp_pos : 0 < Real.exp (b * u) := Real.exp_pos _
  have hb4 : 0 < b ^ 4 := pow_pos hb 4
  have h1 : b ^ 4 * u ^ 4 ≤ 24 * Real.exp (b * u) := by linarith
  have h2 : u ^ 4 ≤ (24 / b ^ 4) * Real.exp (b * u) := by
    calc u ^ 4 = (b ^ 4 * u ^ 4) / b ^ 4 := by field_simp [hb4.ne']
      _ ≤ (24 * Real.exp (b * u)) / b ^ 4 := div_le_div_of_nonneg_right h1 hb4.le
      _ = (24 / b ^ 4) * Real.exp (b * u) := by ring
  rw [show -b * u = -(b * u) by ring, Real.exp_neg]
  calc u ^ 4 * (Real.exp (b * u))⁻¹
      ≤ ((24 / b ^ 4) * Real.exp (b * u)) * (Real.exp (b * u))⁻¹ := by gcongr
    _ = 24 / b ^ 4 := by field_simp [hexp_pos.ne']

private lemma exists_abs_deformedPsi_err_div_sq_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a₁ C' : ℝ, 0 < a₁ ∧ 0 < C' ∧ ∀ t : ℝ, 3 ≤ t →
      |deformedPsi K (S : Set _) f t - t / c| / t ^ 2 ≤
        C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log t)) * (t⁻¹ / (Real.log t) ^ 2) := by
  obtain ⟨a₁, C, ha₁, hC, hbd⟩ := exists_abs_deformedPsi_sub_div_le K S f hf_pos hf_lin
  let b : ℝ := a₁ / 2
  have hb : 0 < b := half_pos ha₁
  let C' : ℝ := C * (24 / b ^ 4)
  have hC' : 0 < C' := by positivity
  refine ⟨a₁, C', ha₁, hC', fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hlog_ge1 : 1 ≤ Real.log t := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans ht)
  have hlog_pos : 0 < Real.log t := by linarith
  let u : ℝ := Real.sqrt (Real.log t)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
  have hu_sq : u ^ 2 = Real.log t := Real.sq_sqrt hlog_pos.le
  have hu4 : u ^ 4 = (Real.log t) ^ 2 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.log t) ^ 2 := by rw [hu_sq]
  have hsplit : Real.exp (-a₁ * u) = Real.exp (-b * u) * Real.exp (-b * u) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  have hupow := u_pow_four_mul_exp_neg_le b u hb hu_pos.le
  have h1 : |deformedPsi K (S : Set _) f t - t / c| / t ^ 2 ≤
      C * Real.exp (-b * u) * Real.exp (-b * u) * t⁻¹ := by
    calc |deformedPsi K (S : Set _) f t - t / c| / t ^ 2
        ≤ (C * t * Real.exp (-a₁ * u)) / t ^ 2 := by
          gcongr
          exact hbd t ht
      _ = C * Real.exp (-a₁ * u) * t⁻¹ := by field_simp [ht0.ne']
      _ = C * Real.exp (-b * u) * Real.exp (-b * u) * t⁻¹ := by rw [hsplit]; ring
  calc |deformedPsi K (S : Set _) f t - t / c| / t ^ 2
      ≤ C * Real.exp (-b * u) * Real.exp (-b * u) * t⁻¹ := h1
    _ = C * Real.exp (-b * u) * (u ^ 4 * Real.exp (-b * u)) * (t⁻¹ / u ^ 4) := by
        field_simp [hu_pos.ne']
    _ ≤ C * Real.exp (-b * u) * (24 / b ^ 4) * (t⁻¹ / u ^ 4) := by gcongr
    _ = C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log t)) * (t⁻¹ / (Real.log t) ^ 2) := by
        rw [hu4]
        dsimp [C', b, u]
        ring

private lemma measurable_deformedPsi (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) :
    Measurable (deformedPsi K S f) :=
  (deformedPsi_mono K S f).measurable

private lemma measurable_deformedPsi_err_div_sq (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) (c : ℝ) :
    Measurable (fun t : ℝ ↦ (deformedPsi K S f t - t / c) / t ^ 2) :=
  ((measurable_deformedPsi K S f).fun_sub (measurable_id.div_const c)).fun_div
    (measurable_id.pow_const 2)

private lemma integrableOn_deformedPsi_err_div_sq_Ioc (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2) (Ioc 1 3) := by
  have hmeas := measurable_deformedPsi_err_div_sq K (S : Set _) f c
  have hint_const : IntegrableOn (fun _ : ℝ ↦ deformedPsi K (S : Set _) f 3 + 3 / c)
      (Ioc 1 3) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hint_const.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 ≤ t := ht.1.le
  have ht3 : t ≤ 3 := ht.2
  have ht_sq : 1 ≤ t ^ 2 := by nlinarith
  have hpsi_nn : 0 ≤ deformedPsi K (S : Set _) f t := deformedPsi_nonneg K _ f t
  have hpsi_le : deformedPsi K (S : Set _) f t ≤ deformedPsi K (S : Set _) f 3 :=
    deformedPsi_mono K _ f ht3
  have htc_nn : 0 ≤ t / c := div_nonneg (by linarith) hc.le
  have htc_le : t / c ≤ 3 / c := div_le_div_of_nonneg_right ht3 hc.le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
  calc |deformedPsi K (S : Set _) f t - t / c| / t ^ 2
      ≤ |deformedPsi K (S : Set _) f t - t / c| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one ht_sq
    _ = |deformedPsi K (S : Set _) f t - t / c| := div_one _
    _ ≤ deformedPsi K (S : Set _) f 3 + 3 / c := by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩

private lemma integrableOn_deformedPsi_err_div_sq_Ioi (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    IntegrableOn (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2) (Ioi 3) := by
  have hmeas := measurable_deformedPsi_err_div_sq K (S : Set _) f c
  obtain ⟨a₁, C', _, hC', hbd3⟩ := exists_abs_deformedPsi_err_div_sq_le K S f hf_pos hf_lin
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C' * (t⁻¹ / (Real.log t) ^ 2)) (Ioi 3) :=
    (integrableOn_inv_div_log_sq_Ioi (by norm_num : (1 : ℝ) < 3)).const_mul C'
  refine hint_dom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht3 : 3 ≤ t := ht.le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
  have hexp_le1 : Real.exp (-(a₁ / 2) * Real.sqrt (Real.log t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hlog_pos : 0 ≤ t⁻¹ / (Real.log t) ^ 2 := by positivity
  calc |deformedPsi K (S : Set _) f t - t / c| / t ^ 2
      ≤ C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log t)) * (t⁻¹ / (Real.log t) ^ 2) :=
        hbd3 t ht3
    _ ≤ C' * 1 * (t⁻¹ / (Real.log t) ^ 2) := by
        have hC'nn : 0 ≤ C' := hC'.le
        gcongr
    _ = C' * (t⁻¹ / (Real.log t) ^ 2) := by ring

/-- Improper integral convergence: under `HasLinearPrimeGrowth`, the normalized error
`(Ψ_{K,f,Σ}(t) - t / c) / t ^ 2` is integrable on `Ioi 1`. -/
theorem integrableOn_deformedPsi_err_div_sq (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    IntegrableOn (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2) (Ioi 1) := by
  have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) 3 ∪ Ioi (3 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hunion]
  exact (integrableOn_deformedPsi_err_div_sq_Ioc K S f hf_lin.1).union
    (integrableOn_deformedPsi_err_div_sq_Ioi K S f hf_pos hf_lin)

/-- Tail bound for the improper integral of `(Ψ_{K,f,Σ}(t) - t / c) / t ^ 2` over `Ioi y`. -/
theorem abs_integral_Ioi_deformedPsi_err_le (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a₁ C'' : ℝ, 0 < a₁ ∧ 0 < C'' ∧ ∀ y : ℝ, 3 ≤ y →
      |∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2| ≤
        C'' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y)) := by
  obtain ⟨a₁, C', ha₁, hC', hbd⟩ := exists_abs_deformedPsi_err_div_sq_le K S f hf_pos hf_lin
  have hint_all := integrableOn_deformedPsi_err_div_sq K S f hf_pos hf_lin
  refine ⟨a₁, C', ha₁, hC', fun y hy ↦ ?_⟩
  have hy1 : (1 : ℝ) < y := by linarith
  have hy_pos : 0 < y := by linarith
  have hint_y : IntegrableOn (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2)
      (Ioi y) :=
    hint_all.mono_set (Ioi_subset_Ioi hy1.le)
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) *
        (t⁻¹ / (Real.log t) ^ 2)) (Ioi y) :=
    (integrableOn_inv_div_log_sq_Ioi hy1).const_mul _
  have hnorm_le :
      |∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2| ≤
        ∫ t in Ioi y, ‖(deformedPsi K (S : Set _) f t - t / c) / t ^ 2‖ := by
    have h := norm_integral_le_integral_norm
      (f := fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2)
      (μ := volume.restrict (Ioi y))
    rwa [Real.norm_eq_abs] at h
  have hpt : ∀ t ∈ Ioi y,
      ‖(deformedPsi K (S : Set _) f t - t / c) / t ^ 2‖ ≤
        (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) * (t⁻¹ / (Real.log t) ^ 2) := by
    intro t ht
    have ht_ge_y : y ≤ t := ht.le
    have ht3 : 3 ≤ t := hy.trans ht_ge_y
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
    have hexp_mono : Real.exp (-(a₁ / 2) * Real.sqrt (Real.log t)) ≤
        Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : Real.sqrt (Real.log y) ≤ Real.sqrt (Real.log t) :=
        Real.sqrt_le_sqrt (Real.log_le_log hy_pos ht_ge_y)
      nlinarith
    have hlog_nn : 0 ≤ t⁻¹ / (Real.log t) ^ 2 := by positivity
    calc |deformedPsi K (S : Set _) f t - t / c| / t ^ 2
        ≤ C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log t)) * (t⁻¹ / (Real.log t) ^ 2) :=
          hbd t ht3
      _ ≤ (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) * (t⁻¹ / (Real.log t) ^ 2) := by
          gcongr
  have hint_mono :
      ∫ t in Ioi y, ‖(deformedPsi K (S : Set _) f t - t / c) / t ^ 2‖ ≤
        ∫ t in Ioi y, (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) *
          (t⁻¹ / (Real.log t) ^ 2) :=
    setIntegral_mono_on hint_y.norm hdom_int measurableSet_Ioi hpt
  have hlog_y_ge1 : 1 ≤ Real.log y := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he3.trans hy)
  have hlog_inv_le1 : (Real.log y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog_y_ge1
  calc |∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2|
      ≤ ∫ t in Ioi y, ‖(deformedPsi K (S : Set _) f t - t / c) / t ^ 2‖ := hnorm_le
    _ ≤ ∫ t in Ioi y, (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) *
          (t⁻¹ / (Real.log t) ^ 2) := hint_mono
    _ = (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) *
          ∫ t in Ioi y, t⁻¹ / (Real.log t) ^ 2 := integral_const_mul _ _
    _ = (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) * (Real.log y)⁻¹ := by
        rw [integral_inv_div_log_sq_Ioi hy1]
    _ ≤ (C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y))) * 1 := by gcongr
    _ = C' * Real.exp (-(a₁ / 2) * Real.sqrt (Real.log y)) := mul_one _

/-! ### 3. Constant identification `c⁻¹ + ∫_{1}^{∞} E_f(t) / t^2 dt = β_{K,f,Σ}` -/

private lemma integrableOn_deformedPsi_mul_rpow (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ ↦ deformedPsi K (S : Set _) f t * t ^ (-σ - 1)) (Ioi 1) := by
  have hc : 0 < c := hf_lin.1
  obtain ⟨a₁, C, ha₁, _, hbd⟩ := exists_abs_deformedPsi_sub_div_le K S f hf_pos hf_lin
  let K₁ : ℝ := max (deformedPsi K (S : Set _) f 3) (c⁻¹ + C)
  have hK₁_nn : 0 ≤ K₁ := le_trans (deformedPsi_nonneg K _ f 3) (le_max_left _ _)
  have hpsi_le : ∀ t ∈ Ioi (1 : ℝ), deformedPsi K (S : Set _) f t ≤ K₁ * t := by
    intro t ht
    have ht1 : 1 ≤ t := ht.le
    rcases le_or_gt t 3 with ht3 | ht3
    · calc deformedPsi K (S : Set _) f t
          ≤ deformedPsi K (S : Set _) f 3 := deformedPsi_mono K _ f ht3
        _ ≤ K₁ := le_max_left _ _
        _ = K₁ * 1 := (mul_one K₁).symm
        _ ≤ K₁ * t := mul_le_mul_of_nonneg_left ht1 hK₁_nn
    · have hexp1 : Real.exp (-a₁ * Real.sqrt (Real.log t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
      have habs := (abs_le.mp (hbd t ht3.le)).2
      calc deformedPsi K (S : Set _) f t
          ≤ t / c + C * t * Real.exp (-a₁ * Real.sqrt (Real.log t)) := by linarith
        _ ≤ t / c + C * t * 1 := by gcongr
        _ = (c⁻¹ + C) * t := by ring
        _ ≤ K₁ * t := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hmeas : Measurable (fun t : ℝ ↦ deformedPsi K (S : Set _) f t * t ^ (-σ - 1)) :=
    (measurable_deformedPsi K (S : Set _) f).fun_mul (measurable_id.pow_const (-σ - 1))
  have hint_dom : IntegrableOn (fun t : ℝ ↦ K₁ * t ^ (-σ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one).const_mul K₁
  refine hint_dom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have hprod_nn : 0 ≤ deformedPsi K (S : Set _) f t * t ^ (-σ - 1) :=
    mul_nonneg (deformedPsi_nonneg K _ f t) (Real.rpow_nonneg ht_pos.le _)
  rw [Real.norm_of_nonneg hprod_nn]
  calc deformedPsi K (S : Set _) f t * t ^ (-σ - 1)
      ≤ (K₁ * t) * t ^ (-σ - 1) := mul_le_mul_of_nonneg_right (hpsi_le t ht)
        (Real.rpow_nonneg ht_pos.le _)
    _ = K₁ * (t ^ (1 : ℝ) * t ^ (-σ - 1)) := by rw [Real.rpow_one]; ring
    _ = K₁ * t ^ (-σ) := by
        rw [← Real.rpow_add ht_pos, show (1 : ℝ) + (-σ - 1) = -σ by ring]

private lemma tendsto_partial_recipSum_rpow_re (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) (hσ : 1 < σ) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, weightH K (S : Set _) f m * (m : ℝ) ^ (-σ))
      atTop (𝓝 (dirichletSeriesH K (S : Set _) f (σ : ℂ)).re) := by
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
  have hf_sum := hf_lin.summable_log_mul_rpow_neg hσ_re
  obtain ⟨hLS, hLeq⟩ := prop_dirichlet_weightH K (S : Set _) f hf_pos
    hf_lin.hasFiniteSublevel hσ_re hf_sum
  have hsum_nat :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
          LSeries.term (fun n ↦ (weightH K (S : Set _) f n : ℂ)) (σ : ℂ) m)
        atTop (𝓝 (dirichletSeriesH K (S : Set _) f (σ : ℂ))) := by
    rw [← hLeq, LSeries]
    exact hLS.hasSum.tendsto_sum_nat
  have hsum_succ := (Complex.continuous_re.continuousAt.tendsto.comp hsum_nat).comp
    (tendsto_add_atTop_nat 1)
  refine hsum_succ.congr fun M ↦ ?_
  simp only [Function.comp_apply, Complex.re_sum]
  have hsplit : ∑ m ∈ Finset.range (M + 1),
      (LSeries.term (fun n ↦ (weightH K (S : Set _) f n : ℂ)) (σ : ℂ) m).re =
      (LSeries.term (fun n ↦ (weightH K (S : Set _) f n : ℂ)) (σ : ℂ) 0).re +
        ∑ m ∈ Finset.Icc 1 M,
          (LSeries.term (fun n ↦ (weightH K (S : Set _) f n : ℂ)) (σ : ℂ) m).re := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M), ← Finset.Ico_succ_right_eq_Icc 1 M]
    rfl
  rw [hsplit, LSeries.term_zero, Complex.zero_re, zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
  rw [LSeries.term_of_ne_zero hm0]
  have hcp : (m : ℂ) ^ (σ : ℂ) = (((m : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg m)]
  rw [hcp]
  have hreal : (weightH K (S : Set _) f m : ℂ) / (((m : ℝ) ^ σ : ℝ) : ℂ) =
      ((weightH K (S : Set _) f m / (m : ℝ) ^ σ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg m)]

private lemma tendsto_deformedPsi_div_rpow_zero (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) (hσ : 1 < σ) :
    Tendsto (fun M : ℕ ↦ deformedPsi K (S : Set _) f M / (M : ℝ) ^ σ) atTop (𝓝 0) := by
  obtain ⟨a₁, C, ha₁, _, hbd⟩ := exists_abs_deformedPsi_sub_div_le K S f hf_pos hf_lin
  have htop_bd :
      Tendsto (fun M : ℕ ↦ (c⁻¹ + C) * (M : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
      tendsto_natCast_atTop_atTop).const_mul (c⁻¹ + C)
    rw [mul_zero] at h1
    refine h1.congr fun M ↦ ?_
    simp only [Function.comp_apply]
    rw [show -(σ - 1) = 1 - σ by ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_bd ?_ ?_
  · filter_upwards with M
    exact div_nonneg (deformedPsi_nonneg K _ f M) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  · filter_upwards [eventually_ge_atTop 3] with M hM
    have hMR : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    have hexp1 : Real.exp (-a₁ * Real.sqrt (Real.log M)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hpsi : deformedPsi K (S : Set _) f M ≤ (c⁻¹ + C) * (M : ℝ) := by
      have h1 := (abs_le.mp (hbd M hMR)).2
      calc deformedPsi K (S : Set _) f M
          ≤ (M : ℝ) / c + C * (M : ℝ) * Real.exp (-a₁ * Real.sqrt (Real.log M)) := by linarith
        _ ≤ (M : ℝ) / c + C * (M : ℝ) * 1 := by gcongr
        _ = (c⁻¹ + C) * (M : ℝ) := by ring
    calc deformedPsi K (S : Set _) f M / (M : ℝ) ^ σ
        ≤ ((c⁻¹ + C) * (M : ℝ)) / (M : ℝ) ^ σ :=
          div_le_div_of_nonneg_right hpsi (Real.rpow_nonneg hMpos.le _)
      _ = (c⁻¹ + C) * ((M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-σ)) := by
          rw [Real.rpow_one, Real.rpow_neg hMpos.le, div_eq_mul_inv]; ring
      _ = (c⁻¹ + C) * (M : ℝ) ^ (1 - σ) := by
          rw [← Real.rpow_add hMpos, sub_eq_add_neg]

/-- For real `σ > 1`, `(dirichletSeriesH K (S : Set _) f (σ : ℂ)).re` equals
`σ * ∫ t in Ioi 1, Ψ_{K,f,Σ}(t) * t ^ (-σ - 1)`. -/
theorem re_dirichletSeriesH_eq_mul_integral_Ioi (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) (hσ : 1 < σ) :
    (dirichletSeriesH K (S : Set _) f (σ : ℂ)).re =
      σ * ∫ t in Ioi (1 : ℝ), deformedPsi K (S : Set _) f t * t ^ (-σ - 1) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hlim_lhs := tendsto_partial_recipSum_rpow_re K S f hf_pos hf_lin hσ
  have hint := integrableOn_deformedPsi_mul_rpow K S f hf_pos hf_lin hσ
  have hlim_int :
      Tendsto (fun M : ℕ ↦ ∫ t in (1 : ℝ)..(M : ℝ),
          deformedPsi K (S : Set _) f t * t ^ (-σ - 1))
        atTop (𝓝 (∫ t in Ioi (1 : ℝ), deformedPsi K (S : Set _) f t * t ^ (-σ - 1))) :=
    intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_natCast_atTop_atTop
  have hlim_head := tendsto_deformedPsi_div_rpow_zero K S f hf_pos hf_lin hσ
  have hlim_rhs :
      Tendsto (fun M : ℕ ↦ deformedPsi K (S : Set _) f M / (M : ℝ) ^ σ +
          σ * ∫ t in (1 : ℝ)..(M : ℝ), deformedPsi K (S : Set _) f t * t ^ (-σ - 1))
        atTop (𝓝 (σ * ∫ t in Ioi (1 : ℝ), deformedPsi K (S : Set _) f t * t ^ (-σ - 1))) := by
    simpa using hlim_head.add (hlim_int.const_mul σ)
  have heq_seq : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Icc 1 M, weightH K (S : Set _) f m * (m : ℝ) ^ (-σ) =
        deformedPsi K (S : Set _) f M / (M : ℝ) ^ σ +
          σ * ∫ t in (1 : ℝ)..(M : ℝ), deformedPsi K (S : Set _) f t * t ^ (-σ - 1) := by
    intro M hM
    have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hps := partial_summation_rpow (weightH K (S : Set _) f) hσ0 hMR
    simp_rw [Nat.floor_natCast, ← deformedPsi_def] at hps
    rw [Real.rpow_neg (Nat.cast_nonneg M), ← div_eq_mul_inv] at hps
    exact hps
  have hlim_lhs' := hlim_lhs.congr' (eventually_atTop.mpr ⟨1, heq_seq⟩)
  exact tendsto_nhds_unique hlim_lhs' hlim_rhs

private lemma re_dirichletSeriesH_sub_eq_of_one_lt (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ σ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) (hσ : 1 < σ) :
    (dirichletSeriesH K (S : Set _) f (σ : ℂ)).re - c⁻¹ / (σ - 1) =
      c⁻¹ + σ * ∫ t in Ioi (1 : ℝ), (deformedPsi K (S : Set _) f t - t / c) * t ^ (-σ - 1) := by
  have hre := re_dirichletSeriesH_eq_mul_integral_Ioi K S f hf_pos hf_lin hσ
  have hint_psi := integrableOn_deformedPsi_mul_rpow K S f hf_pos hf_lin hσ
  have heq : EqOn (fun t : ℝ ↦ (t / c) * t ^ (-σ - 1)) (fun t : ℝ ↦ c⁻¹ * t ^ (-σ)) (Ioi 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    calc (t / c) * t ^ (-σ - 1) = c⁻¹ * (t ^ (1 : ℝ) * t ^ (-σ - 1)) := by
          rw [Real.rpow_one]; ring
      _ = c⁻¹ * t ^ (-σ) := by rw [← Real.rpow_add ht_pos, show (1 : ℝ) + (-σ - 1) = -σ by ring]
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ c⁻¹ * t ^ (-σ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one).const_mul c⁻¹
  have hint_lin : IntegrableOn (fun t : ℝ ↦ (t / c) * t ^ (-σ - 1)) (Ioi 1) :=
    hint_rpow.congr_fun heq.symm measurableSet_Ioi
  have hlin_val : σ * ∫ t in Ioi (1 : ℝ), (t / c) * t ^ (-σ - 1) = c⁻¹ / (σ - 1) + c⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one, Real.one_rpow]
    have hσ1 : σ - 1 ≠ 0 := by linarith
    have hneg_add : -σ + 1 ≠ 0 := by linarith
    field_simp [hσ1, hneg_add]
    ring
  have hsub_int :
      ∫ t in Ioi (1 : ℝ), (deformedPsi K (S : Set _) f t - t / c) * t ^ (-σ - 1) =
        (∫ t in Ioi (1 : ℝ), deformedPsi K (S : Set _) f t * t ^ (-σ - 1)) -
          ∫ t in Ioi (1 : ℝ), (t / c) * t ^ (-σ - 1) := by
    have hcongr : EqOn
        (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) * t ^ (-σ - 1))
        (fun t : ℝ ↦ deformedPsi K (S : Set _) f t * t ^ (-σ - 1) - (t / c) * t ^ (-σ - 1))
        (Ioi 1) := fun t _ ↦ sub_mul _ _ _
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_sub hint_psi hint_lin
  rw [hre, hsub_int, mul_sub, hlin_val]
  ring

private lemma tendsto_re_dirichletSeriesH_sub_nhdsGT (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    Tendsto (fun σ : ℝ ↦ (dirichletSeriesH K (S : Set _) f (σ : ℂ)).re - c⁻¹ / (σ - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (constBeta_KFS_real K S f c)) := by
  have hbig := prop_J_dirichletSeriesH_isBigO K S f hf_pos hf_lin
  have hsub0 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ)) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℂ ↦ s - 1) 1 := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hlimC : Tendsto (fun s : ℂ ↦ dirichletSeriesH K (S : Set _) f s -
      ((c : ℂ)⁻¹ / (s - 1) + constBeta_KFS K S f c))
      (𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ)) (𝓝 0) :=
    hbig.trans_tendsto hsub0
  have htend_cast : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝[{s : ℂ | 1 < s.re}] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simpa using hσ
  have hlimR : Tendsto (fun σ : ℝ ↦ (dirichletSeriesH K (S : Set _) f (σ : ℂ) -
      ((c : ℂ)⁻¹ / ((σ : ℂ) - 1) + constBeta_KFS K S f c)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h := (Complex.continuous_re.continuousAt.tendsto.comp (hlimC.comp htend_cast))
    rw [Complex.zero_re] at h
    exact h
  have hlim_add := hlimR.add_const (constBeta_KFS_real K S f c)
  rw [zero_add] at hlim_add
  refine hlim_add.congr fun σ ↦ ?_
  rw [← ofReal_constBeta_KFS_real]
  have hcast : ((c : ℂ)⁻¹ / ((σ : ℂ) - 1) + (constBeta_KFS_real K S f c : ℂ)) =
      ((c⁻¹ / (σ - 1) + constBeta_KFS_real K S f c : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [Complex.sub_re, hcast, Complex.ofReal_re]
  ring

/-- Identification of the Mertens constant:
`c⁻¹ + ∫ t in Ioi 1, (Ψ_{K,f,Σ}(t) - t / c) / t ^ 2 = constBeta_KFS_real K S f c`. -/
theorem inv_add_integral_Ioi_deformedPsi_err_eq_constBeta (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    c⁻¹ + ∫ t in Ioi (1 : ℝ), (deformedPsi K (S : Set _) f t - t / c) / t ^ 2 =
      constBeta_KFS_real K S f c := by
  have hlim_lhs := tendsto_re_dirichletSeriesH_sub_nhdsGT K S f hf_pos hf_lin
  have hint_err := integrableOn_deformedPsi_err_div_sq K S f hf_pos hf_lin
  have hlim_int :
      Tendsto (fun σ : ℝ ↦ ∫ t in Ioi (1 : ℝ),
          (deformedPsi K (S : Set _) f t - t / c) * t ^ (-σ - 1))
        (𝓝[>] (1 : ℝ))
        (𝓝 (∫ t in Ioi (1 : ℝ), (deformedPsi K (S : Set _) f t - t / c) / t ^ 2)) := by
    let bound : ℝ → ℝ := fun t ↦ ‖(deformedPsi K (S : Set _) f t - t / c) / t ^ 2‖
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hint_err.norm ?_
    · refine Filter.Eventually.of_forall fun σ ↦ ?_
      exact (((measurable_deformedPsi K (S : Set _) f).fun_sub
        (measurable_id.div_const c)).fun_mul (measurable_id.pow_const (-σ -
          1))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hrpow_le : t ^ (-σ - 1) ≤ t ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      have hsq_eq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
      have hrhs : bound t = |deformedPsi K (S : Set _) f t - t / c| * t ^ (-2 : ℝ) := by
        dsimp only [bound]
        rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 2),
          div_eq_mul_inv, hsq_eq]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), hrhs]
      exact mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hcont : ContinuousAt (fun σ : ℝ ↦
          (deformedPsi K (S : Set _) f t - t / c) * t ^ (-σ - 1)) 1 :=
        continuousAt_const.mul ((continuousAt_const.rpow
          (continuousAt_id.neg.sub continuousAt_const) (Or.inl ht_pos.ne')))
      have hval : (deformedPsi K (S : Set _) f t - t / c) * t ^ (-(1 : ℝ) - 1) =
          (deformedPsi K (S : Set _) f t - t / c) / t ^ 2 := by
        rw [show -(1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
          ← div_eq_mul_inv]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs :
      Tendsto (fun σ : ℝ ↦ c⁻¹ + σ * ∫ t in Ioi (1 : ℝ),
          (deformedPsi K (S : Set _) f t - t / c) * t ^ (-σ - 1))
        (𝓝[>] (1 : ℝ))
        (𝓝 (c⁻¹ + ∫ t in Ioi (1 : ℝ), (deformedPsi K (S : Set _) f t - t / c) / t ^ 2)) := by
    have hid : Tendsto (fun σ : ℝ ↦ σ) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (hid.mul hlim_int)
  have hlim_lhs' :
      Tendsto (fun σ : ℝ ↦ c⁻¹ + σ * ∫ t in Ioi (1 : ℝ),
          (deformedPsi K (S : Set _) f t - t / c) * t ^ (-σ - 1))
        (𝓝[>] (1 : ℝ)) (𝓝 (constBeta_KFS_real K S f c)) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact re_dirichletSeriesH_sub_eq_of_one_lt K S f hf_pos hf_lin hσ
  exact tendsto_nhds_unique hlim_rhs hlim_lhs'

/-! ### 4. Proposition 6.1 (`prop:mertens`, weighted Mertens formula) -/

/-- **Proposition 6.1 (`prop:mertens`, weighted Mertens formula)**:
there exists `a₂ > 0` such that
`∑_{m ≤ y} h_{K,f,Σ}(m) / m = c⁻¹ log y + β_{K,f,Σ} + O_{K,Σ,f}(exp(-a₂ √(log y)))`. -/
theorem prop_mertens (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a₂ : ℝ, 0 < a₂ ∧
      (fun y : ℝ ↦ recipSumH (weightH K (S : Set _) f) y -
          (c⁻¹ * Real.log y + constBeta_KFS_real K S f c))
        =O[atTop] (fun y : ℝ ↦ Real.exp (-a₂ * Real.sqrt (Real.log y))) := by
  obtain ⟨a₁, C, ha₁, hC, hbd⟩ := exists_abs_deformedPsi_sub_div_le K S f hf_pos hf_lin
  obtain ⟨a₁', C'', ha₁', hC'', htail⟩ := abs_integral_Ioi_deformedPsi_err_le K S f hf_pos hf_lin
  have hint_all := integrableOn_deformedPsi_err_div_sq K S f hf_pos hf_lin
  have hconst := inv_add_integral_Ioi_deformedPsi_err_eq_constBeta K S f hf_pos hf_lin
  let a₂ : ℝ := min (a₁ / 2) (a₁' / 2)
  have ha₂ : 0 < a₂ := by positivity
  refine ⟨a₂, ha₂, Asymptotics.IsBigO.of_bound (C + C'') ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with y hy
  have hy1 : 1 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hps := recipSumH_eq_summatoryH_div_add_integral (weightH K (S : Set _) f) hy1
  simp_rw [← deformedPsi_def] at hps
  have hlin_int : ∫ t in (1 : ℝ)..y, (t / c) / t ^ 2 = c⁻¹ * Real.log y := by
    have heq : ∀ t ∈ Set.uIcc (1 : ℝ) y, (t / c) / t ^ 2 = c⁻¹ * t⁻¹ := by
      intro t ht
      rw [Set.uIcc_of_le hy1] at ht
      have ht_ne : t ≠ 0 := by linarith [ht.1]
      field_simp [ht_ne]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one hy_pos, div_one]
  have herr_int :
      ∫ t in (1 : ℝ)..y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2 =
        (∫ t in Ioi (1 : ℝ), (deformedPsi K (S : Set _) f t - t / c) / t ^ 2) -
          ∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2 :=
    (intervalIntegral.integral_Ioi_sub_Ioi hint_all hy1).symm
  have hint_split :
      ∫ t in (1 : ℝ)..y, deformedPsi K (S : Set _) f t / t ^ 2 =
        c⁻¹ * Real.log y +
          ((∫ t in Ioi (1 : ℝ), (deformedPsi K (S : Set _) f t - t / c) / t ^ 2) -
            ∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2) := by
    have hlin_i : IntervalIntegrable (fun t : ℝ ↦ (t / c) / t ^ 2) volume 1 y := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hy1] at ht
      have ht_ne : t ≠ 0 := by linarith [ht.1]
      exact ((continuousAt_id.div_const c).div (continuousAt_id.pow 2)
        (pow_ne_zero 2 ht_ne)).continuousWithinAt
    have herr_i : IntervalIntegrable
        (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2) volume 1 y := by
      have hIoc : IntegrableOn (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2)
          (Ioc 1 y) := hint_all.mono_set Set.Ioc_subset_Ioi_self
      have hIcc : IntegrableOn (fun t : ℝ ↦ (deformedPsi K (S : Set _) f t - t / c) / t ^ 2)
          (Set.uIcc 1 y) := by
        rw [Set.uIcc_of_le hy1]
        exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm
      exact hIcc.intervalIntegrable
    have heq : ∀ t : ℝ, deformedPsi K (S : Set _) f t / t ^ 2 =
        (t / c) / t ^ 2 + (deformedPsi K (S : Set _) f t - t / c) / t ^ 2 := fun t ↦ by ring
    simp_rw [heq]
    rw [intervalIntegral.integral_add hlin_i herr_i, hlin_int, herr_int]
  have hhead : deformedPsi K (S : Set _) f y / y =
      c⁻¹ + (deformedPsi K (S : Set _) f y - y / c) / y := by
    field_simp [hy_pos.ne']
    ring
  have hdiff_id : recipSumH (weightH K (S : Set _) f) y -
      (c⁻¹ * Real.log y + constBeta_KFS_real K S f c) =
      (deformedPsi K (S : Set _) f y - y / c) / y -
        ∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2 := by
    rw [hps, hint_split, hhead, ← hconst]
    ring
  have hbd_head : |(deformedPsi K (S : Set _) f y - y / c) / y| ≤
      C * Real.exp (-a₂ * Real.sqrt (Real.log y)) := by
    have hexp1 : Real.exp (-a₁ * Real.sqrt (Real.log y)) ≤
        Real.exp (-a₂ * Real.sqrt (Real.log y)) := by
      refine Real.exp_le_exp.mpr ?_
      have ha_le : a₂ ≤ a₁ := (min_le_left _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right (neg_le_neg ha_le) (Real.sqrt_nonneg _)
    rw [abs_div, abs_of_pos hy_pos]
    calc |deformedPsi K (S : Set _) f y - y / c| / y
        ≤ (C * y * Real.exp (-a₁ * Real.sqrt (Real.log y))) / y := by gcongr; exact hbd y hy
      _ = C * Real.exp (-a₁ * Real.sqrt (Real.log y)) := by field_simp [hy_pos.ne']
      _ ≤ C * Real.exp (-a₂ * Real.sqrt (Real.log y)) := by gcongr
  have hbd_tail : |∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2| ≤
      C'' * Real.exp (-a₂ * Real.sqrt (Real.log y)) := by
    have hexp2 : Real.exp (-(a₁' / 2) * Real.sqrt (Real.log y)) ≤
        Real.exp (-a₂ * Real.sqrt (Real.log y)) := by
      refine Real.exp_le_exp.mpr ?_
      have ha_le : a₂ ≤ a₁' / 2 := min_le_right _ _
      exact mul_le_mul_of_nonneg_right (neg_le_neg ha_le) (Real.sqrt_nonneg _)
    exact (htail y hy).trans (mul_le_mul_of_nonneg_left hexp2 hC''.le)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, hdiff_id]
  calc |(deformedPsi K (S : Set _) f y - y / c) / y -
        ∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2|
      ≤ |(deformedPsi K (S : Set _) f y - y / c) / y| +
          |∫ t in Ioi y, (deformedPsi K (S : Set _) f t - t / c) / t ^ 2| := abs_sub _ _
    _ ≤ C * Real.exp (-a₂ * Real.sqrt (Real.log y)) +
          C'' * Real.exp (-a₂ * Real.sqrt (Real.log y)) := add_le_add hbd_head hbd_tail
    _ = (C + C'') * Real.exp (-a₂ * Real.sqrt (Real.log y)) := by ring

/-! ### 5. Section 7 derivation of `thm:main` via Dirichlet's hyperbola method -/

/-- **Theorem 1.1 (`thm:main`) via Dirichlet's hyperbola method**:
derived directly from `prop_deformed_pit`, `prop_mertens`, `prop_hyperbola`, and
`constC_KFS_real_eq_constBeta`. -/
theorem thm_main_via_hyperbola (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a : ℝ, 0 < a ∧
      (fun x : ℝ ↦
          summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x -
            (c⁻¹ * x * Real.log x + constC_KFS_real K S f c * x))
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-a * Real.sqrt (Real.log x))) := by
  obtain ⟨a₁, ha₁, hPsi⟩ := prop_deformed_pit K S f hf_pos hf_lin
  obtain ⟨a₂, ha₂, hMert⟩ := prop_mertens K S f hf_pos hf_lin
  have hPsi' : (fun x : ℝ ↦ summatoryH (weightH K (S : Set _) f) x - c⁻¹ * x) =O[atTop]
      (fun x : ℝ ↦ x * Real.exp (-a₁ * Real.sqrt (Real.log x))) := by
    refine hPsi.congr_left fun x ↦ ?_
    rw [← deformedPsi_def, div_eq_inv_mul]
  obtain ⟨a, ha, hHyp⟩ := prop_hyperbola (weightH K (S : Set _) f) (weightH_nonneg K (S : Set _) f)
    ha₁ ha₂ hPsi' hMert
  refine ⟨a, ha, hHyp.congr_left fun x ↦ ?_⟩
  rw [summatoryS_eq_hyperbolaSum, constC_KFS_real_eq_constBeta]
  ring

/-- Natural-number ideal-norm version of `thm_main_via_hyperbola`, derived via
`summatoryS_natCast_eq_log_absNorm`. -/
theorem thm_main_absNorm_via_hyperbola (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K (S : Set _) f c δ) :
    ∃ a : ℝ, 0 < a ∧
      (fun n : ℕ ↦
          Real.log (Ideal.absNorm (legendreFactorialIdeal K (S : Set _) f hf_pos
            hf_lin.hasFiniteSublevel n)) -
            (c⁻¹ * (n : ℝ) * Real.log n + constC_KFS_real K S f c * n))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.exp (-a * Real.sqrt (Real.log n))) := by
  obtain ⟨a, ha, hmain⟩ := thm_main_via_hyperbola K S f hf_pos hf_lin
  refine ⟨a, ha, (hmain.comp_tendsto tendsto_natCast_atTop_atTop).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards with n
  simp only [Function.comp_apply, summatoryS_natCast_eq_log_absNorm]

end Papers.arxiv_2603_13720

end
