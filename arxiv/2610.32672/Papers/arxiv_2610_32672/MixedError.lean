module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.MellinMoment

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.InghamZeroDensity
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Mixed Zero and Pole Error Bounds (§6.1, `Lemma \ref{lem:mixed}`)

Formalization of `Lemma \ref{lem:mixed}` (`(6.1)`--`(6.2)`) in Section 6.1 (`\label{sec:mixed}`)
of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a
uniform zeta-ratios conjecture* (`arXiv:2610.32672`), proved under standard Lean axioms:

- `Papers.«arxiv-2610.32672».mixedZero_integral_le`: `(6.1)`,
  `∫_0^∞ |g(t / T) Q_x(t) Z_x(t)| dt ≤ C x^{1 - Δ(ϑ) + ε}`.
- `Papers.«arxiv-2610.32672».mixedPole_integral_le`: `(6.2)`,
  `∫_0^∞ |g(t / T) Q_x(t) R_x(t)| dt ≤ C x^{-23/16}`.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 6.1,
  `Lemma \ref{lem:mixed}`, equations `(6.1)`--`(6.3)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32672

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval ComplexConjugate

/-! ### Section 1: The Mixed Pole Term (`Lemma \ref{lem:mixed}`, `(6.2)`) -/

private lemma continuous_poleResidueR {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {x : ℝ} (hx : 0 < x) :
    Continuous (poleResidueR W x) := by
  have heq : poleResidueR W x = fun t : ℝ ↦
      (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
    ext t; exact poleResidueR_def W x t
  rw [heq]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hx0)
  have h2 : Continuous fun t : ℝ ↦
      mellinTransform (fun u ↦ (W u : ℂ)) ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) :=
    (mellinTransform_smoothCompact_differentiable hh hW).continuous.comp (by fun_prop)
  exact h1.mul h2

/-- **`Lemma \ref{lem:mixed}`, `(6.2)`**: under `ZetaRatiosHypothesis ϑ ν`,
`∫_0^∞ |g(t / T) Q_x(t) R_x(t)| dt ≤ C x^{-23/16}` for `x` sufficiently large. -/
theorem mixedPole_integral_le {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar)
    (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4) (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let T : ℝ := 2 * Real.pi * x
      IntegrableOn (fun t : ℝ ↦ |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖)
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖ ≤
        C * x ^ (-(23 / 16 : ℝ)) := by
  obtain ⟨C_Q, hC_Q, hQ⟩ :=
    norm_contourRemainderQ_le hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW
  obtain ⟨C_R, hC_R, hR⟩ := norm_poleResidueR_le hh hW (M := 6) (by norm_num)
  have hg_cont : Continuous g := by
    rcases hg with rfl | rfl
    · exact (timeWeightPlus_contDiff h).continuous
    · exact (timeWeightMinus_contDiff h).continuous
  obtain ⟨C_g, hC_g, hg_sq⟩ := (by
    rcases hg with rfl | rfl
    · exact abs_timeWeightPlus_le_mul_sq h
    · exact abs_timeWeightMinus_le_mul_sq h : ∃ C > 0, ∀ t : ℝ, |g t| ≤ C * t ^ 2)
  let I_inv : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hI_inv_nn : 0 ≤ I_inv := integral_nonneg fun _ ↦ by positivity
  let C₀ : ℝ := C_g * C_Q * C_R * (2 * Real.pi)⁻¹ ^ 2
  refine ⟨C₀ * I_inv + 1, 2, by positivity, le_rfl, fun x hx ↦ ?_⟩
  intro T
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  let f : ℝ → ℝ := fun t ↦
    |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖poleResidueR W x t‖
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (((hg_cont.comp (continuous_id.div_const T)).abs).mul
      (continuous_contourRemainderQ hrat hh hW hx_pos).norm).mul
      (continuous_poleResidueR hh hW hx_pos).norm
  let A : ℝ := C₀ * x ^ (-(23 / 16 : ℝ))
  have hA_nn : 0 ≤ A := by dsimp only [A, C₀]; positivity
  have hdom : IntegrableOn (fun t : ℝ ↦ A * (1 + t ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul A).integrableOn
  have hf_le : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hf_nn : 0 ≤ f t := by dsimp only [f]; positivity
    rw [Real.norm_of_nonneg hf_nn]
    have h1 : |g (t / T)| ≤ C_g * (t ^ 2 / T ^ 2) :=
      (hg_sq (t / T)).trans_eq (by ring)
    have h2 : ‖contourRemainderQ W x t‖ ≤ C_Q * x ^ eta * (Real.log (2 + t)) ^ 2 := by
      simpa only [abs_of_pos ht_pos] using hQ x hx t
    have h3 : ‖poleResidueR W x t‖ ≤ C_R * x ^ (1 / 2 : ℝ) * (1 + t) ^ (-6 : ℝ) := by
      simpa only [abs_of_pos ht_pos] using hR x hx t
    have hlog_le : Real.log (2 + t) ≤ 1 + t := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + t)]
    have hlog_sq : (Real.log (2 + t)) ^ 2 ≤ (1 + t) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
    have ht_sq : t ^ 2 ≤ (1 + t) ^ 2 :=
      pow_le_pow_left₀ ht_pos.le (by linarith) 2
    have hpow_t : t ^ 2 * (Real.log (2 + t)) ^ 2 * (1 + t) ^ (-6 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      have h14 : t ^ 2 * (Real.log (2 + t)) ^ 2 ≤ (1 + t) ^ (4 : ℝ) := by
        calc t ^ 2 * (Real.log (2 + t)) ^ 2
            ≤ (1 + t) ^ 2 * (1 + t) ^ 2 := mul_le_mul ht_sq hlog_sq (sq_nonneg _) (by positivity)
          _ = (1 + t) ^ (4 : ℝ) := by norm_cast; ring
      have h46 : (1 + t) ^ (4 : ℝ) * (1 + t) ^ (-6 : ℝ) = (1 + t) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
      have h2_inv : (1 + t) ^ (-2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by linarith), Real.rpow_two]
        exact inv_anti₀ (by positivity) (by nlinarith)
      calc t ^ 2 * (Real.log (2 + t)) ^ 2 * (1 + t) ^ (-6 : ℝ)
          ≤ (1 + t) ^ (4 : ℝ) * (1 + t) ^ (-6 : ℝ) :=
            mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg (by linarith) _)
        _ = (1 + t) ^ (-2 : ℝ) := h46
        _ ≤ (1 + t ^ 2)⁻¹ := h2_inv
    have hpow_x : (1 / T ^ 2) * x ^ eta * x ^ (1 / 2 : ℝ) =
        (2 * Real.pi)⁻¹ ^ 2 * x ^ (-(23 / 16 : ℝ)) := by
      have hT_sq : 1 / T ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * x ^ (-2 : ℝ) := by
        dsimp only [T]
        rw [Real.rpow_neg hx_pos.le, Real.rpow_two, mul_pow, one_div, mul_inv,
          ← inv_pow]
      rw [hT_sq, mul_assoc, mul_assoc, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, eta_def]
      congr 2; norm_num
    calc f t
        ≤ (C_g * (t ^ 2 / T ^ 2)) * (C_Q * x ^ eta * (Real.log (2 + t)) ^ 2) *
            (C_R * x ^ (1 / 2 : ℝ) * (1 + t) ^ (-6 : ℝ)) := by
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
            (norm_nonneg _) (by positivity)
      _ = (C_g * C_Q * C_R) * ((1 / T ^ 2) * x ^ eta * x ^ (1 / 2 : ℝ)) *
            (t ^ 2 * (Real.log (2 + t)) ^ 2 * (1 + t) ^ (-6 : ℝ)) := by ring
      _ ≤ (C_g * C_Q * C_R) * ((2 * Real.pi)⁻¹ ^ 2 * x ^ (-(23 / 16 : ℝ))) * (1 + t ^ 2)⁻¹ := by
          rw [hpow_x]; gcongr
      _ = A * (1 + t ^ 2)⁻¹ := by dsimp only [A, C₀]; ring
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    hdom.mono' hf_cont.aestronglyMeasurable.restrict hf_le
  refine ⟨hf_int, ?_⟩
  have hint_le : ∫ t in Set.Ioi (0 : ℝ), f t ≤ ∫ t in Set.Ioi (0 : ℝ), A * (1 + t ^ 2)⁻¹ := by
    refine integral_mono_ae hf_int hdom ?_
    filter_upwards [hf_le] with t ht
    have hf_nn : 0 ≤ f t := by dsimp only [f]; positivity
    rwa [Real.norm_of_nonneg hf_nn] at ht
  have hfull : ∫ t in Set.Ioi (0 : ℝ), A * (1 + t ^ 2)⁻¹ ≤ A * I_inv := by
    have h1 := setIntegral_le_integral (s := Set.Ioi (0 : ℝ))
      (integrable_inv_one_add_sq.const_mul A)
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
    exact h1.trans_eq (integral_const_mul A _)
  have hx_nn : 0 ≤ x ^ (-(23 / 16 : ℝ)) := Real.rpow_nonneg hx_pos.le _
  calc ∫ t in Set.Ioi (0 : ℝ), f t
      ≤ A * I_inv := hint_le.trans hfull
    _ = (C₀ * I_inv) * x ^ (-(23 / 16 : ℝ)) := by dsimp only [A]; ring
    _ ≤ (C₀ * I_inv + 1) * x ^ (-(23 / 16 : ℝ)) := by gcongr; linarith

/-! ### Section 2: Nontrivial Zeros, Symmetry, Summability, and Continuity of `Z_x` -/

private abbrev ZSet := {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1}

private lemma countable_ZSet : Countable ZSet := by
  let S : Set ℂ := ⋃ n : ℕ, (RiemannZeta.zetaZerosInBox sigma0 (n : ℝ) : Set ℂ)
  have hsub : Set.Countable S := Set.countable_iUnion fun n ↦
    (RiemannZeta.zetaZerosInBox sigma0 (n : ℝ)).finite_toSet.countable
  let f : ZSet → S := fun ρ ↦ ⟨ρ.1, Set.mem_iUnion.mpr ⟨Nat.ceil |ρ.1.im|,
    Finset.mem_coe.mpr (RiemannZeta.mem_zetaZerosInBox.mpr
      ⟨ρ.2.1, ρ.2.2.1.le, ρ.2.2.2.le, Nat.le_ceil _⟩)⟩⟩
  have hinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun z : S ↦ z.1) hab)
  have : Countable S := hsub.to_subtype
  exact hinj.countable

open scoped ComplexOrder in
private lemma im_ne_zero_of_ZSet (ρ : ZSet) : ρ.1.im ≠ 0 := by
  intro him
  have hσ_lo : 0 < ρ.1.re := by
    have hs : (0 : ℝ) < sigma0 := by rw [sigma0_eq]; norm_num
    linarith [ρ.2.2.1]
  have hζ_lt := TauCeti.riemannZeta_lt_zero hσ_lo ρ.2.2.2
  have hcoe : (ρ.1.re : ℂ) = ρ.1 := Complex.ext rfl him.symm
  rw [hcoe, ρ.2.1] at hζ_lt
  exact lt_irrefl (0 : ℂ) hζ_lt

private noncomputable def conjZ (ρ : ZSet) : ZSet :=
  ⟨conj ρ.1, by
    have h1 : ρ.1 ≠ 1 := fun h ↦ by
      have hre : ρ.1.re = (1 : ℂ).re := congrArg Complex.re h
      rw [Complex.one_re] at hre
      linarith [ρ.2.2.2]
    refine ⟨?_, by simpa using ρ.2.2.1, by simpa using ρ.2.2.2⟩
    rw [ExplicitPrimeAbundancy.riemannZeta_conj h1, ρ.2.1, map_zero]⟩

private lemma conjZ_injective : Function.Injective conjZ := by
  intro a b hab
  have h1 : conj a.1 = conj b.1 := congrArg Subtype.val hab
  exact Subtype.ext (by simpa using congrArg conj h1)

private lemma zetaZeroOrder_conj (ρ : ℂ) :
    RiemannZeta.zetaZeroOrder (conj ρ) = RiemannZeta.zetaZeroOrder ρ := by
  let n : ℕ := RiemannZeta.zetaZeroOrder ρ
  let m : ℕ := RiemannZeta.zetaZeroOrder (conj ρ)
  change m = n
  have hord_eq : ∀ z : ℂ, analyticOrderNatAt riemannZeta₁ z = RiemannZeta.zetaZeroOrder z := by
    intro z
    have h1 := RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq z
    have h2 := (RiemannZeta.analyticAt_riemannZeta₁ z).meromorphicOrderAt_eq
    have h3 := Nat.cast_analyticOrderNatAt (RiemannZeta.analyticOrderAt_riemannZeta₁_ne_top z)
    rw [← h3, ENat.map_natCast] at h2
    rw [h2] at h1
    simpa using h1
  obtain ⟨g, hg_an, hg0, hg_eq⟩ :=
    (RiemannZeta.analyticAt_riemannZeta₁ ρ).analyticOrderAt_ne_top.mp
      (RiemannZeta.analyticOrderAt_riemannZeta₁_ne_top ρ)
  obtain ⟨h, hh_an, hh0, hh_eq⟩ :=
    (RiemannZeta.analyticAt_riemannZeta₁ (conj ρ)).analyticOrderAt_ne_top.mp
      (RiemannZeta.analyticOrderAt_riemannZeta₁_ne_top (conj ρ))
  let w : ℕ → ℂ := fun k ↦ conj ρ + (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)
  have hw_tend : Tendsto w atTop (𝓝 (conj ρ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Tendsto (fun k : ℕ ↦ (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      by
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
    simpa only [w, add_zero] using tendsto_const_nhds.add hc
  have hcw_tend : Tendsto (fun k : ℕ ↦ conj (w k)) atTop (𝓝 ρ) := by
    rw [← Complex.conj_conj ρ]
    exact Complex.continuous_conj.continuousAt.tendsto.comp hw_tend
  have h_eq_ev : ∀ᶠ k : ℕ in atTop,
      ((1 : ℝ) / ((k : ℝ) + 1)) ^ m * ‖h (w k)‖ =
        ((1 : ℝ) / ((k : ℝ) + 1)) ^ n * ‖g (conj (w k))‖ := by
    filter_upwards [hw_tend.eventually hh_eq, hcw_tend.eventually hg_eq] with k hk1 hk2
    rw [hord_eq] at hk1 hk2
    have hk_pos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hnorm1 : ‖riemannZeta₁ (w k)‖ = ((1 : ℝ) / ((k : ℝ) + 1)) ^ m * ‖h (w k)‖ := by
      rw [hk1, smul_eq_mul, norm_mul, norm_pow]
      have hsub : w k - conj ρ = (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
        dsimp only [w]; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
    have hnorm2 : ‖riemannZeta₁ (conj (w k))‖ =
        ((1 : ℝ) / ((k : ℝ) + 1)) ^ n * ‖g (conj (w k))‖ := by
      rw [hk2, smul_eq_mul, norm_mul, norm_pow]
      have hsub : conj (w k) - ρ = (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
        dsimp only [w]; rw [map_add, Complex.conj_conj, Complex.conj_ofReal]; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
    rw [← hnorm1, ← hnorm2, ExplicitPrimeAbundancy.riemannZeta₁_conj, Complex.norm_conj]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · have hh_tend : Tendsto (fun k : ℕ ↦ ‖h (w k)‖) atTop (𝓝 ‖h (conj ρ)‖) :=
      (hh_an.continuousAt.norm.tendsto).comp hw_tend
    have hg_tend : Tendsto (fun k : ℕ ↦ ‖g (conj (w k))‖) atTop (𝓝 ‖g ρ‖) :=
      (hg_an.continuousAt.norm.tendsto).comp hcw_tend
    have hpow0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ (n - m))
        atTop (𝓝 (0 : ℝ)) := by
      rw [← zero_pow (Nat.sub_pos_of_lt hmn).ne']
      exact tendsto_one_div_add_atTop_nhds_zero_nat.pow (n - m)
    have h0_tend : Tendsto (fun k : ℕ ↦
        ((1 : ℝ) / ((k : ℝ) + 1)) ^ (n - m) * ‖g (conj (w k))‖) atTop (𝓝 (0 * ‖g ρ‖)) :=
      hpow0.mul hg_tend
    have h_ev2 : ∀ᶠ k : ℕ in atTop,
        ‖h (w k)‖ = ((1 : ℝ) / ((k : ℝ) + 1)) ^ (n - m) * ‖g (conj (w k))‖ := by
      filter_upwards [h_eq_ev] with k hk
      have hk_ne : ((1 : ℝ) / ((k : ℝ) + 1)) ^ m ≠ 0 := by positivity
      have hsplit : ((1 : ℝ) / ((k : ℝ) + 1)) ^ n =
          ((1 : ℝ) / ((k : ℝ) + 1)) ^ m * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmn.le]
      rw [hsplit, mul_assoc] at hk
      exact mul_left_cancel₀ hk_ne hk
    have heq0 : ‖h (conj ρ)‖ = 0 := by
      have h1 := hh_tend.congr' h_ev2
      simpa only [zero_mul] using tendsto_nhds_unique h1 h0_tend
    exact hh0 (norm_eq_zero.mp heq0)
  · have hh_tend : Tendsto (fun k : ℕ ↦ ‖h (w k)‖) atTop (𝓝 ‖h (conj ρ)‖) :=
      (hh_an.continuousAt.norm.tendsto).comp hw_tend
    have hg_tend : Tendsto (fun k : ℕ ↦ ‖g (conj (w k))‖) atTop (𝓝 ‖g ρ‖) :=
      (hg_an.continuousAt.norm.tendsto).comp hcw_tend
    have hpow0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ (m - n))
        atTop (𝓝 (0 : ℝ)) := by
      rw [← zero_pow (Nat.sub_pos_of_lt hnm).ne']
      exact tendsto_one_div_add_atTop_nhds_zero_nat.pow (m - n)
    have h0_tend : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ (m - n) * ‖h (w k)‖)
        atTop (𝓝 (0 * ‖h (conj ρ)‖)) := hpow0.mul hh_tend
    have h_ev2 : ∀ᶠ k : ℕ in atTop,
        ‖g (conj (w k))‖ = ((1 : ℝ) / ((k : ℝ) + 1)) ^ (m - n) * ‖h (w k)‖ := by
      filter_upwards [h_eq_ev] with k hk
      have hk_ne : ((1 : ℝ) / ((k : ℝ) + 1)) ^ n ≠ 0 := by positivity
      have hsplit : ((1 : ℝ) / ((k : ℝ) + 1)) ^ m =
          ((1 : ℝ) / ((k : ℝ) + 1)) ^ n * ((1 : ℝ) / ((k : ℝ) + 1)) ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_of_le hnm.le]
      rw [hsplit, mul_assoc] at hk
      exact mul_left_cancel₀ hk_ne hk.symm
    have heq0 : ‖g ρ‖ = 0 := by
      have h1 := hg_tend.congr' h_ev2
      simpa only [zero_mul] using tendsto_nhds_unique h1 h0_tend
    exact hg0 (norm_eq_zero.mp heq0)

private lemma summable_zeroOrder_mul_rpow {M : ℝ} (hM : 3 ≤ M) :
    Summable fun ρ : ZSet ↦ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * (1 + |ρ.1.im|) ^ (-M) := by
  obtain ⟨C_I, hC_I, hI⟩ := RiemannZeta.exists_ingham_zero_density
  let C_bnd : ℝ := C_I * 14 ^ 7 * 3 ^ (3 / 2 : ℝ)
  have hsum_nat : Summable fun k : ℕ ↦ C_bnd * ((k : ℝ) + 1) ^ (3 / 2 - M) := by
    have hs : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (3 / 2 - M) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
    exact hs.mul_left C_bnd
  let bucket : ZSet → ℕ := fun ρ ↦ Nat.floor |ρ.1.im|
  have hfin : ∀ (k : ℕ) (F : Finset ZSet), (∀ ρ ∈ F, bucket ρ = k) →
      ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * ((k : ℝ) + 1) ^ (-M) ≤
        C_bnd * ((k : ℝ) + 1) ^ (3 / 2 - M) := by
    intro k F hF
    let V : ℝ := (k : ℝ) + 3
    have hV3 : 3 ≤ V := by dsimp only [V]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsub : F.image Subtype.val ⊆ RiemannZeta.zetaZerosInBox (1 / 2) V := by
      intro z hz
      obtain ⟨ρ, hρF, rfl⟩ := Finset.mem_image.mp hz
      rw [RiemannZeta.mem_zetaZerosInBox]
      have hfl : |ρ.1.im| < (k : ℝ) + 1 := by
        rw [← hF ρ hρF]; exact Nat.lt_floor_add_one _
      have hs0 : (1 / 2 : ℝ) ≤ sigma0 := by rw [sigma0_eq]; norm_num
      exact ⟨ρ.2.1, hs0.trans ρ.2.2.1.le, ρ.2.2.2.le, by dsimp only [V]; linarith⟩
    have hord : ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) ≤
        (RiemannZeta.zetaZeroCount (1 / 2) V : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le, ← Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact Finset.sum_le_sum_of_subset hsub
    have hing := hI V hV3 (1 / 2) le_rfl (by norm_num)
    have hexp : 3 * (1 - (1 / 2 : ℝ)) / (2 - (1 / 2 : ℝ)) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hing
    have hlogV : Real.log V ≤ 14 * V ^ (1 / 14 : ℝ) := by
      have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ V)
        (by norm_num : (0 : ℝ) < 1 / 14)
      rwa [div_eq_mul_inv, show ((1 / 14 : ℝ))⁻¹ = 14 by norm_num, mul_comm] at h1
    have hlog7 : (Real.log V) ^ 7 ≤ 14 ^ 7 * V ^ (1 / 2 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogV 7
      rw [mul_pow, ← Real.rpow_natCast (V ^ (1 / 14 : ℝ)) 7,
        ← Real.rpow_mul (by positivity)] at h1
      simpa only [Nat.cast_ofNat, show (1 / 14 : ℝ) * 7 = 1 / 2 by norm_num] using h1
    have hV_pow : V * (Real.log V) ^ 7 ≤ 14 ^ 7 * V ^ (3 / 2 : ℝ) := by
      calc V * (Real.log V) ^ 7
          ≤ V * (14 ^ 7 * V ^ (1 / 2 : ℝ)) := by gcongr
        _ = 14 ^ 7 * (V ^ (1 : ℝ) * V ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 14 ^ 7 * V ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; norm_num
    have hV_le : V ≤ 3 * ((k : ℝ) + 1) := by
      dsimp only [V]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hV32 : V ^ (3 / 2 : ℝ) ≤ 3 ^ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
      calc V ^ (3 / 2 : ℝ)
          ≤ (3 * ((k : ℝ) + 1)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hV_le (by norm_num)
        _ = 3 ^ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
    have hsum_le : ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) ≤
        C_bnd * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
      calc ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)
          ≤ (RiemannZeta.zetaZeroCount (1 / 2) V : ℝ) := hord
        _ ≤ C_I * V * (Real.log V) ^ 7 := hing.trans_eq (by ring)
        _ = C_I * (V * (Real.log V) ^ 7) := by ring
        _ ≤ C_I * (14 ^ 7 * V ^ (3 / 2 : ℝ)) := by gcongr
        _ ≤ C_I * (14 ^ 7 * (3 ^ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ (3 / 2 : ℝ))) := by gcongr
        _ = C_bnd * ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by dsimp only [C_bnd]; ring
    rw [← Finset.sum_mul]
    calc (∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)) * ((k : ℝ) + 1) ^ (-M)
        ≤ (C_bnd * ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) * ((k : ℝ) + 1) ^ (-M) := by
          gcongr
      _ = C_bnd * (((k : ℝ) + 1) ^ (3 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-M)) := by ring
      _ = C_bnd * ((k : ℝ) + 1) ^ (3 / 2 - M) := by
          rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
  refine summable_of_sum_le (c := ∑' k : ℕ, C_bnd * ((k : ℝ) + 1) ^ (3 / 2 - M))
    (fun _ ↦ by positivity) fun F ↦ ?_
  calc ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * (1 + |ρ.1.im|) ^ (-M)
      ≤ ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * ((bucket ρ : ℝ) + 1) ^ (-M) := by
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        have hfl : (bucket ρ : ℝ) + 1 ≤ 1 + |ρ.1.im| := by
          linarith [Nat.floor_le (abs_nonneg ρ.1.im)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hfl (by linarith)) (Nat.cast_nonneg _)
    _ = ∑ k ∈ F.image bucket, ∑ ρ ∈ F.filter (fun ρ ↦ bucket ρ = k),
          (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * ((k : ℝ) + 1) ^ (-M) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := F.image bucket)
          (fun ρ hρ ↦ Finset.mem_image_of_mem bucket hρ)]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ρ hρ ↦ ?_
        rw [(Finset.mem_filter.mp hρ).2]
    _ ≤ ∑ k ∈ F.image bucket, C_bnd * ((k : ℝ) + 1) ^ (3 / 2 - M) :=
        Finset.sum_le_sum fun k _ ↦ hfin k _ fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2
    _ ≤ ∑' k : ℕ, C_bnd * ((k : ℝ) + 1) ^ (3 / 2 - M) :=
        hsum_nat.sum_le_tsum (F.image bucket) fun _ _ ↦ by positivity

private lemma continuous_zeroResidueZ {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {x : ℝ} (hx : 2 ≤ x) :
    Continuous (zeroResidueZ W x) := by
  obtain ⟨C_W, hC_W, hdec⟩ :=
    mellinTransform_smoothCompact_rpow_decay hh hW (sigma0 - 1 / 2) (1 / 2) 4
  have hx_pos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hW_cont := (mellinTransform_smoothCompact_differentiable hh hW).continuous
  have hsum_base := summable_zeroOrder_mul_rpow (M := 4) (by norm_num)
  let F : ZSet → ℝ → ℂ := fun ρ t ↦
    (RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
      mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)
  have hZ_eq : zeroResidueZ W x = fun t : ℝ ↦ ∑' ρ : ZSet, F ρ t := by
    ext t; exact zeroResidueZ_def W x t
  rw [hZ_eq, continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  have hR_nn : 0 ≤ R := by positivity
  let u : ZSet → ℝ := fun ρ ↦
    (C_W * (1 + R) ^ (4 : ℝ) * x ^ (1 / 2 : ℝ)) *
      ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * (1 + |ρ.1.im|) ^ (-4 : ℝ))
  have hu_sum : Summable u := hsum_base.mul_left _
  have hF_cont : ∀ ρ : ZSet, ContinuousOn (F ρ) (Set.Icc (-R) R) := fun ρ ↦ by
    refine Continuous.continuousOn ?_
    dsimp only [F]
    exact (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hx0))).mul
      (hW_cont.comp (by fun_prop))
  have hF_bd : ∀ ρ : ZSet, ∀ t ∈ Set.Icc (-R) R, ‖F ρ t‖ ≤ u ρ := by
    intro ρ t ht
    have ht_R : |t| ≤ R := abs_le.mpr ht
    dsimp only [F, u]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I).re = ρ.1.re - 1 / 2 := by simp
    have him : |(ρ.1 - 1 / 2 - (t : ℂ) * Complex.I).im| = |t - ρ.1.im| := by
      simp [abs_sub_comm]
    rw [hre]
    have hmel := hdec (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)
      (by linarith [ρ.2.2.1]) (by linarith [ρ.2.2.2])
    rw [him] at hmel
    have hx_le : x ^ (ρ.1.re - 1 / 2) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [ρ.2.2.2])
    have him_le : 1 + |ρ.1.im| ≤ (1 + R) * (1 + |t - ρ.1.im|) := by
      have htri : |ρ.1.im| ≤ |t| + |t - ρ.1.im| := by
        have := abs_sub_le 0 t ρ.1.im; simp at this; linarith [abs_sub_comm t ρ.1.im]
      nlinarith [abs_nonneg (t - ρ.1.im), hR_nn]
    have hpow_le : (1 + |t - ρ.1.im|) ^ (-4 : ℝ) ≤
        (1 + R) ^ (4 : ℝ) * (1 + |ρ.1.im|) ^ (-4 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg ρ.1.im]) him_le
        (by norm_num : (-4 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by linarith) (by linarith [abs_nonneg (t - ρ.1.im)]),
        Real.rpow_neg (by linarith)] at h1
      exact (inv_mul_le_iff₀ (by positivity)).mp h1
    calc (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)‖
        ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (1 / 2 : ℝ) *
            (C_W * (1 + |t - ρ.1.im|) ^ (-4 : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg _)) hmel
            (norm_nonneg _) (by positivity)
      _ ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (1 / 2 : ℝ) *
            (C_W * ((1 + R) ^ (4 : ℝ) * (1 + |ρ.1.im|) ^ (-4 : ℝ))) := by gcongr
      _ = _ := by ring
  have hcont_on := continuousOn_tsum hF_cont hu_sum hF_bd
  have hnhds : Set.Icc (-R) R ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by dsimp only [R]; linarith [le_abs_self t₀, neg_abs_le t₀])
      (by dsimp only [R]; linarith [le_abs_self t₀])
  exact hcont_on.continuousAt hnhds

/-! ### Section 3: Density Exponent `d(b)` and Uniform Zero-Count Estimate -/

private noncomputable def dExp (ϑ b : ℝ) : ℝ :=
  min ϑ (3 * (1 - b) / (2 - b))

private noncomputable def bStar (ϑ : ℝ) : ℝ :=
  (3 - 2 * ϑ) / (3 - ϑ)

private lemma bStar_bounds {ϑ : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar) :
    sigma0 < bStar ϑ ∧ bStar ϑ < 1 := by
  have h3_pos : 0 < 3 - ϑ := by linarith [thetaStar_lt_one]
  have hts : thetaStar < 21 / 23 := by
    rw [thetaStar_def]
    have hsq : 13 < Real.sqrt 177 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hϑ_lt : ϑ < 21 / 23 := hϑ_hi.trans hts
  dsimp only [bStar]
  refine ⟨?_, ?_⟩
  · rw [sigma0_eq, lt_div_iff₀ h3_pos]; linarith
  · rw [div_lt_one h3_pos]; linarith

private lemma add_dExp_le {ϑ : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar)
    {b : ℝ} (hb_lo : sigma0 ≤ b) (hb_hi : b ≤ 1) :
    b + dExp ϑ b ≤ bStar ϑ + ϑ := by
  obtain ⟨hb_star_lo, _⟩ := bStar_bounds hϑ_lo hϑ_hi
  have h3_pos : 0 < 3 - ϑ := by linarith [thetaStar_lt_one]
  rcases le_or_gt b (bStar ϑ) with hle | hgt
  · exact add_le_add hle (min_le_left _ _)
  · have hmin : dExp ϑ b ≤ 3 * (1 - b) / (2 - b) := min_le_right _ _
    have h2b : 0 < 2 - b := by linarith
    have h2bs : 0 < 2 - bStar ϑ := by
      dsimp only [bStar]; rw [sub_pos, div_lt_iff₀ h3_pos]; linarith
    have hϑ_eq : ϑ = 3 * (1 - bStar ϑ) / (2 - bStar ϑ) := by
      dsimp only [bStar]; field_simp [h3_pos.ne']; ring
    have hdiff : (b + 3 * (1 - b) / (2 - b)) - (bStar ϑ + 3 * (1 - bStar ϑ) / (2 - bStar ϑ)) =
        (b - bStar ϑ) * (1 - 3 / ((2 - b) * (2 - bStar ϑ))) := by
      field_simp [h2b.ne', h2bs.ne']; ring
    have hprod_lt : (2 - b) * (2 - bStar ϑ) < 3 := by
      have h1 : 2 - b ≤ 23 / 16 := by rw [sigma0_eq] at hb_lo; linarith
      have h2 : 2 - bStar ϑ < 23 / 16 := by rw [sigma0_eq] at hb_star_lo; linarith
      nlinarith [show (23 / 16 : ℝ) * (23 / 16 : ℝ) < 3 by norm_num]
    have hfac_neg : 1 - 3 / ((2 - b) * (2 - bStar ϑ)) < 0 := by
      rw [sub_neg, one_lt_div (mul_pos h2b h2bs)]; exact hprod_lt
    have hnonpos : (b - bStar ϑ) * (1 - 3 / ((2 - b) * (2 - bStar ϑ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac_neg.le
    linarith [hmin, hdiff, hnonpos, hϑ_eq]

private lemma eta_sub_half_add_bStar_add {ϑ : ℝ} (hϑ : ϑ < 1) :
    eta - 1 / 2 + (bStar ϑ + ϑ) = 1 - delta ϑ := by
  have h3 : 3 - ϑ ≠ 0 := by linarith
  rw [eta_def, delta_def]
  dsimp only [bStar]
  field_simp [h3]
  ring

private lemma sum_zetaZeroOrder_filter_le_of_conj (F : Finset ZSet) {V : ℝ}
    (hV : ∀ ρ ∈ F, |ρ.1.im| ≤ V) :
    ∑ ρ ∈ F, RiemannZeta.zetaZeroOrder ρ.1 ≤ 2 * zeroCountAbove sigma0 V := by
  let F_pos := F.filter (fun ρ : ZSet ↦ 0 < ρ.1.im)
  let F_neg := F.filter (fun ρ : ZSet ↦ ρ.1.im < 0)
  have hsplit : ∑ ρ ∈ F, RiemannZeta.zetaZeroOrder ρ.1 =
      (∑ ρ ∈ F_pos, RiemannZeta.zetaZeroOrder ρ.1) +
        ∑ ρ ∈ F_neg, RiemannZeta.zetaZeroOrder ρ.1 := by
    have hneg : F_neg = F.filter (fun ρ : ZSet ↦ ¬ (0 < ρ.1.im)) := by
      ext ρ; simp only [F_neg, Finset.mem_filter, not_lt, and_congr_right_iff]
      intro _; constructor <;> intro h
      · exact h.le
      · exact lt_of_le_of_ne h (im_ne_zero_of_ZSet ρ)
    rw [hneg]
    exact (Finset.sum_filter_add_sum_filter_not F (fun ρ : ZSet ↦ 0 < ρ.1.im)
      (fun ρ ↦ RiemannZeta.zetaZeroOrder ρ.1)).symm
  have hpos_le : ∑ ρ ∈ F_pos, RiemannZeta.zetaZeroOrder ρ.1 ≤ zeroCountAbove sigma0 V := by
    calc ∑ ρ ∈ F_pos, RiemannZeta.zetaZeroOrder ρ.1
        = ∑ z ∈ F_pos.image Subtype.val, RiemannZeta.zetaZeroOrder z :=
          (Finset.sum_image (f := RiemannZeta.zetaZeroOrder) (g := Subtype.val)
            (fun _ _ _ _ h ↦ Subtype.ext h)).symm
      _ ≤ zeroCountAbove sigma0 V := by
          rw [zeroCountAbove_def]
          refine Finset.sum_le_sum_of_subset fun z hz ↦ ?_
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
          rw [Finset.mem_filter] at hρ
          rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox]
          exact ⟨⟨ρ.2.1, ρ.2.2.1.le, ρ.2.2.2.le, hV ρ hρ.1⟩, ρ.2.2.1, hρ.2⟩
  have hneg_le : ∑ ρ ∈ F_neg, RiemannZeta.zetaZeroOrder ρ.1 ≤ zeroCountAbove sigma0 V := by
    have hconj_eq : ∑ ρ ∈ F_neg, RiemannZeta.zetaZeroOrder ρ.1 =
        ∑ z ∈ F_neg.image (fun ρ ↦ (conjZ ρ).1), RiemannZeta.zetaZeroOrder z := by
      rw [Finset.sum_image (fun a _ b _ h ↦ conjZ_injective (Subtype.ext h))]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      exact (zetaZeroOrder_conj ρ.1).symm
    rw [hconj_eq, zeroCountAbove_def]
    refine Finset.sum_le_sum_of_subset fun z hz ↦ ?_
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_filter] at hρ
    rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox]
    have him_pos : 0 < (conjZ ρ).1.im := by
      change 0 < (conj ρ.1).im; simpa using hρ.2
    have him_le : |(conjZ ρ).1.im| ≤ V := by
      change |(-ρ.1.im)| ≤ V; rw [abs_neg]; exact hV ρ hρ.1
    exact ⟨⟨(conjZ ρ).2.1, (conjZ ρ).2.2.1.le, (conjZ ρ).2.2.2.le, him_le⟩,
      (conjZ ρ).2.2.1, him_pos⟩
  omega

private lemma sum_zetaZeroOrder_filter_le_zetaZeroCount (F : Finset ZSet) {b V : ℝ}
    (hb : ∀ ρ ∈ F, b < ρ.1.re) (hV : ∀ ρ ∈ F, |ρ.1.im| ≤ V) :
    ∑ ρ ∈ F, RiemannZeta.zetaZeroOrder ρ.1 ≤ RiemannZeta.zetaZeroCount b V := by
  calc ∑ ρ ∈ F, RiemannZeta.zetaZeroOrder ρ.1
      = ∑ z ∈ F.image Subtype.val, RiemannZeta.zetaZeroOrder z :=
        (Finset.sum_image (f := RiemannZeta.zetaZeroOrder) (g := Subtype.val)
          (fun _ _ _ _ h ↦ Subtype.ext h)).symm
    _ ≤ RiemannZeta.zetaZeroCount b V := by
        have hsub : F.image Subtype.val ⊆ RiemannZeta.zetaZerosInBox b V := by
          intro z hz
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
          rw [RiemannZeta.mem_zetaZerosInBox]
          exact ⟨ρ.2.1, (hb ρ hρ).le, ρ.2.2.2.le, hV ρ hρ⟩
        exact Finset.sum_le_sum_of_subset hsub

private lemma exists_uniform_zeroCount_bound {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hν_lo : 0 < ν) (hrat : ZetaRatiosHypothesis ϑ ν) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C : ℝ, 0 < C ∧ ∀ (b V : ℝ), sigma0 ≤ b → b ≤ 1 → 3 ≤ V → ∀ F : Finset ZSet,
      (∀ ρ ∈ F, b < ρ.1.re ∧ |ρ.1.im| ≤ V) →
      ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) ≤ C * V ^ (dExp ϑ b + ε') := by
  obtain ⟨C_R, hC_R, hR⟩ :=
    exists_zeroCountAbove_sigma0_le (by linarith : 0 ≤ ϑ) hν_lo hrat hε'
  obtain ⟨C_I, hC_I, hI⟩ := RiemannZeta.exists_ingham_zero_density
  let C : ℝ := max (2 * C_R) (C_I * (7 / ε') ^ 7)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun b V hb_lo hb_hi hV F hF ↦ ?_⟩
  have hV_pos : 0 < V := by linarith
  have hV2 : 2 ≤ V := by linarith
  have hσ_half : (1 / 2 : ℝ) ≤ b := by
    have : (1 / 2 : ℝ) ≤ sigma0 := by rw [sigma0_eq]; norm_num
    linarith
  dsimp only [dExp]
  rcases le_total ϑ (3 * (1 - b) / (2 - b)) with hmin | hmin
  · rw [min_eq_left hmin]
    have h1 : (∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)) ≤
        2 * (zeroCountAbove sigma0 V : ℝ) := by
      exact_mod_cast sum_zetaZeroOrder_filter_le_of_conj F fun ρ hρ ↦ (hF ρ hρ).2
    have h2 : (zeroCountAbove sigma0 V : ℝ) ≤ C_R * V ^ (ϑ + ε') := hR V hV2
    calc ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)
        ≤ 2 * (C_R * V ^ (ϑ + ε')) := by linarith
      _ = (2 * C_R) * V ^ (ϑ + ε') := by ring
      _ ≤ C * V ^ (ϑ + ε') := by gcongr; exact le_max_left _ _
  · rw [min_eq_right hmin]
    have h1 : (∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)) ≤
        (RiemannZeta.zetaZeroCount b V : ℝ) := by
      exact_mod_cast sum_zetaZeroOrder_filter_le_zetaZeroCount F
        (fun ρ hρ ↦ (hF ρ hρ).1) (fun ρ hρ ↦ (hF ρ hρ).2)
    have h2 := hI V hV b hσ_half hb_hi
    have hlogV : Real.log V ≤ (7 / ε') * V ^ (ε' / 7) := by
      have h := Real.log_le_rpow_div hV_pos.le (by positivity : 0 < ε' / 7)
      rwa [div_eq_mul_inv, inv_div, mul_comm] at h
    have hlog7 : (Real.log V) ^ 7 ≤ (7 / ε') ^ 7 * V ^ ε' := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogV 7
      rw [mul_pow, ← Real.rpow_natCast (V ^ (ε' / 7)) 7, ← Real.rpow_mul hV_pos.le] at h
      simpa only [Nat.cast_ofNat, show (ε' / 7) * 7 = ε' by field_simp] using h
    have hpow_comb : V ^ (3 * (1 - b) / (2 - b)) * V ^ ε' = V ^ (3 * (1 - b) / (2 - b) + ε') :=
      (Real.rpow_add hV_pos _ _).symm
    calc ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)
        ≤ (RiemannZeta.zetaZeroCount b V : ℝ) := h1
      _ ≤ C_I * V ^ (3 * (1 - b) / (2 - b)) * (Real.log V) ^ 7 := h2
      _ ≤ C_I * V ^ (3 * (1 - b) / (2 - b)) * ((7 / ε') ^ 7 * V ^ ε') := by gcongr
      _ = (C_I * (7 / ε') ^ 7) * (V ^ (3 * (1 - b) / (2 - b)) * V ^ ε') := by ring
      _ = (C_I * (7 / ε') ^ 7) * V ^ (3 * (1 - b) / (2 - b) + ε') := by rw [hpow_comb]
      _ ≤ C * V ^ (3 * (1 - b) / (2 - b) + ε') := by gcongr; exact le_max_right _ _

/-! ### Section 4: Convolution Estimate (`(6.3)`) -/

private lemma abs_timeWeight_rpow_neg_four {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, |g u| ≤ C * (1 + |u|) ^ (-4 : ℝ) := by
  obtain ⟨C₀, _, h0⟩ := (by
    rcases hg with rfl | rfl
    · exact timeWeightPlus_rapid_decay h 0
    · exact timeWeightMinus_rapid_decay h 0 : ∃ C > 0, ∀ t : ℝ, |t| ^ 0 * |g t| ≤ C)
  obtain ⟨C₄, _, h4⟩ := (by
    rcases hg with rfl | rfl
    · exact timeWeightPlus_rapid_decay h 4
    · exact timeWeightMinus_rapid_decay h 4 : ∃ C > 0, ∀ t : ℝ, |t| ^ 4 * |g t| ≤ C)
  refine ⟨16 * (C₀ + C₄) + 1, by positivity, fun u ↦ ?_⟩
  have hu1 : 0 < 1 + |u| := by linarith [abs_nonneg u]
  have h1 : (1 + |u|) ^ (4 : ℝ) ≤ 16 * (1 + |u| ^ 4) := by
    norm_cast
    rcases le_or_gt |u| 1 with hu | hu
    · have := pow_le_pow_left₀ (by linarith [abs_nonneg u]) (by linarith : 1 + |u| ≤ 2) 4
      nlinarith [pow_nonneg (abs_nonneg u) 4]
    · have := pow_le_pow_left₀ (by linarith [abs_nonneg u]) (by linarith : 1 + |u| ≤ 2 * |u|) 4
      rw [mul_pow] at this; nlinarith
  have h0' : |g u| ≤ C₀ := by simpa using h0 u
  have h4' : |u| ^ 4 * |g u| ≤ C₄ := h4 u
  have hprod : (1 + |u|) ^ (4 : ℝ) * |g u| ≤ 16 * (C₀ + C₄) + 1 := by
    calc (1 + |u|) ^ (4 : ℝ) * |g u|
        ≤ 16 * (1 + |u| ^ 4) * |g u| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = 16 * (|g u| + |u| ^ 4 * |g u|) := by ring
      _ ≤ 16 * (C₀ + C₄) := by linarith
      _ ≤ 16 * (C₀ + C₄) + 1 := by linarith
  rw [Real.rpow_neg hu1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu1 4), mul_comm]
  exact hprod

private lemma convolution_bound_g_log_sq {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    ∃ C_conv : ℝ, 0 < C_conv ∧ ∀ T : ℝ, 1 ≤ T → ∀ γ : ℝ,
      IntegrableOn
        (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 2 * (1 + |t - γ|) ^ (-8 : ℝ))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ),
          |g (t / T)| * (Real.log (2 + t)) ^ 2 * (1 + |t - γ|) ^ (-8 : ℝ) ≤
        C_conv * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) ^ (-3 : ℝ) := by
  have hg_cont : Continuous g := by
    rcases hg with rfl | rfl
    · exact (timeWeightPlus_contDiff h).continuous
    · exact (timeWeightMinus_contDiff h).continuous
  obtain ⟨C_g, hC_g, hg_dec⟩ := abs_timeWeight_rpow_neg_four hg
  let I_inv : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hI_inv_nn : 0 ≤ I_inv := integral_nonneg fun _ ↦ by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_log : ℝ := (1 / Real.log 2) * (1 + 2 / Real.log 2)
  let C_conv : ℝ := C_g * C_log ^ 2 * 2 * I_inv + 1
  refine ⟨C_conv, by positivity, fun T hT γ ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  let f : ℝ → ℝ := fun t ↦
    |g (t / T)| * (Real.log (2 + t)) ^ 2 * (1 + |t - γ|) ^ (-8 : ℝ)
  have hf_contOn : ContinuousOn f (Set.Ioi 0) := by
    dsimp only [f]
    refine (((hg_cont.comp (continuous_id.div_const T)).abs).continuousOn.mul ?_).mul ?_
    · refine (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun t ht ↦ ne_of_gt (by dsimp; linarith [Set.mem_Ioi.mp ht])).pow 2
    · refine ContinuousOn.rpow_const
        (continuous_const.add (continuous_id.sub continuous_const).abs).continuousOn
        fun t _ ↦ Or.inl (ne_of_gt (by linarith [abs_nonneg (t - γ)]))
  let B : ℝ := C_g * C_log ^ 2 * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) ^ (-3 : ℝ) * 2
  have hB_nn : 0 ≤ B := by dsimp only [B, C_log]; positivity
  have hdom_full : Integrable (fun t : ℝ ↦ B * (1 + (t - γ) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_right γ).const_mul B
  have hdom : IntegrableOn (fun t : ℝ ↦ B * (1 + (t - γ) ^ 2)⁻¹) (Set.Ioi 0) :=
    hdom_full.integrableOn
  have hf_le : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖f t‖ ≤ B * (1 + (t - γ) ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hf_nn : 0 ≤ f t := by dsimp only [f]; positivity
    rw [Real.norm_of_nonneg hf_nn]
    have hu_pos : 0 < 1 + |γ| / T := by positivity
    have h1 : 1 + |γ| / T ≤ (1 + t / T) * (1 + |t - γ|) := by
      have htri : |γ| ≤ t + |t - γ| := by
        have hsub := abs_sub_le 0 t γ
        rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos ht_pos] at hsub
        linarith [abs_sub_comm t γ]
      have hdiv : |γ| / T ≤ t / T + |t - γ| := by
        calc |γ| / T ≤ (t + |t - γ|) / T := div_le_div_of_nonneg_right htri hT_pos.le
          _ = t / T + |t - γ| / T := add_div _ _ _
          _ ≤ t / T + |t - γ| := by gcongr; exact div_le_self (abs_nonneg _) hT
      nlinarith [div_nonneg ht_pos.le hT_pos.le, abs_nonneg (t - γ)]
    have h1_neg4 : (1 + t / T) ^ (-4 : ℝ) * (1 + |t - γ|) ^ (-4 : ℝ) ≤
        (1 + |γ| / T) ^ (-4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hu_pos h1 (by norm_num)
    have h2_sum : 2 + t ≤ (2 + T + |γ|) * (1 + |t - γ|) := by
      have htri : t ≤ |γ| + |t - γ| := by linarith [le_abs_self γ, le_abs_self (t - γ)]
      have hmul : |t - γ| ≤ (2 + T + |γ|) * |t - γ| :=
        le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg γ])
      linarith [abs_nonneg γ]
    have h2_log1 : Real.log (2 + t) ≤
        (1 / Real.log 2) * Real.log (2 + T + |γ|) * (1 + |t - γ|) := by
      have hlog_mul : Real.log (2 + t) ≤ Real.log (2 + T + |γ|) + Real.log (1 + |t - γ|) := by
        calc Real.log (2 + t)
            ≤ Real.log ((2 + T + |γ|) * (1 + |t - γ|)) :=
              Real.log_le_log (by linarith) h2_sum
          _ = Real.log (2 + T + |γ|) + Real.log (1 + |t - γ|) :=
              Real.log_mul (by linarith [abs_nonneg γ]) (by linarith [abs_nonneg (t - γ)])
      have hlog_y : Real.log (1 + |t - γ|) ≤ |t - γ| := by
        linarith [Real.log_le_sub_one_of_pos (by linarith [abs_nonneg (t - γ)] : 0 < 1 + |t - γ|)]
      have hlog_big : Real.log 2 ≤ Real.log (2 + T + |γ|) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg γ])
      have h1_le : 1 ≤ (1 / Real.log 2) * Real.log (2 + T + |γ|) := by
        rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlog_big
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h_a : Real.log (2 + T + |γ|) ≤ (1 / Real.log 2) * Real.log (2 + T + |γ|) * 1 := by
        rw [mul_one]
        exact le_mul_of_one_le_left (Real.log_nonneg (by linarith [abs_nonneg γ]))
          ((one_le_div hlog2_pos).mpr hlog2_le1)
      have h_b : |t - γ| ≤ (1 / Real.log 2) * Real.log (2 + T + |γ|) * |t - γ| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (abs_nonneg _)
      linarith [show (1 / Real.log 2) * Real.log (2 + T + |γ|) * (1 + |t - γ|) =
        (1 / Real.log 2) * Real.log (2 + T + |γ|) * 1 +
          (1 / Real.log 2) * Real.log (2 + T + |γ|) * |t - γ| by ring]
    have hT_big : 2 + T + |γ| ≤ (2 + T) * (1 + |γ| / T) := by
      have hmul : (2 + T) * (1 + |γ| / T) = 2 + T + 2 * (|γ| / T) + |γ| := by
        field_simp [hT_pos.ne']; ring
      rw [hmul]
      linarith [div_nonneg (abs_nonneg γ) hT_pos.le]
    have hlog_Tbig : Real.log (2 + T + |γ|) ≤
        (1 + 2 / Real.log 2) * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) := by
      have hlm : Real.log (2 + T + |γ|) ≤ Real.log (2 + T) + Real.log (1 + |γ| / T) := by
        calc Real.log (2 + T + |γ|)
            ≤ Real.log ((2 + T) * (1 + |γ| / T)) :=
              Real.log_le_log (by linarith [abs_nonneg γ]) hT_big
          _ = Real.log (2 + T) + Real.log (1 + |γ| / T) := Real.log_mul (by linarith) hu_pos.ne'
      have hlog_u : Real.log (1 + |γ| / T) ≤ 2 * (1 + |γ| / T) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_rpow_div hu_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have hu_ge1 : 1 ≤ (1 + |γ| / T) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [div_nonneg (abs_nonneg γ) hT_pos.le]) (by norm_num)
      have hlogT_ge : Real.log 2 ≤ Real.log (2 + T) := Real.log_le_log (by norm_num) (by linarith)
      have h1_leT : 1 ≤ (1 / Real.log 2) * Real.log (2 + T) := by
        rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlogT_ge
      have h1' : Real.log (2 + T) ≤ Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) :=
        le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hu_ge1
      have h2' : 2 * (1 + |γ| / T) ^ (1 / 2 : ℝ) ≤
          (2 / Real.log 2) * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) := by
        calc 2 * (1 + |γ| / T) ^ (1 / 2 : ℝ)
            = (2 * 1) * (1 + |γ| / T) ^ (1 / 2 : ℝ) := by ring
          _ ≤ (2 * ((1 / Real.log 2) * Real.log (2 + T))) * (1 + |γ| / T) ^ (1 / 2 : ℝ) := by
              gcongr
          _ = (2 / Real.log 2) * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) := by ring
      linarith [show (1 + 2 / Real.log 2) * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) =
        Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) +
          (2 / Real.log 2) * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) by ring]
    have hlog_sq : (Real.log (2 + t)) ^ 2 ≤
        C_log ^ 2 * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) * (1 + |t - γ|) ^ 2 := by
      have hcomb : Real.log (2 + t) ≤
          C_log * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) * (1 + |t - γ|) := by
        calc Real.log (2 + t)
            ≤ (1 / Real.log 2) * Real.log (2 + T + |γ|) * (1 + |t - γ|) := h2_log1
          _ ≤ (1 / Real.log 2) * ((1 + 2 / Real.log 2) * Real.log (2 + T) *
                (1 + |γ| / T) ^ (1 / 2 : ℝ)) * (1 + |t - γ|) := by gcongr
          _ = C_log * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) * (1 + |t - γ|) := by
              dsimp only [C_log]; ring
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hcomb 2
      have hu_sq : ((1 + |γ| / T) ^ (1 / 2 : ℝ)) ^ 2 = 1 + |γ| / T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      calc (Real.log (2 + t)) ^ 2
          ≤ (C_log * Real.log (2 + T) * (1 + |γ| / T) ^ (1 / 2 : ℝ) * (1 + |t - γ|)) ^ 2 := hsq
        _ = C_log ^ 2 * (Real.log (2 + T)) ^ 2 * ((1 + |γ| / T) ^ (1 / 2 : ℝ)) ^ 2 *
              (1 + |t - γ|) ^ 2 := by ring
        _ = C_log ^ 2 * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) * (1 + |t - γ|) ^ 2 := by
            rw [hu_sq]
    have hg_bd : |g (t / T)| ≤ C_g * (1 + t / T) ^ (-4 : ℝ) := by
      simpa only [abs_of_pos (div_pos ht_pos hT_pos)] using hg_dec (t / T)
    have hpow_dt : (1 + |t - γ|) ^ 2 * (1 + |t - γ|) ^ (-8 : ℝ) =
        (1 + |t - γ|) ^ (-4 : ℝ) * (1 + |t - γ|) ^ (-2 : ℝ) := by
      have hpos : 0 < 1 + |t - γ| := by linarith [abs_nonneg (t - γ)]
      rw [← Real.rpow_natCast (1 + |t - γ|) 2, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
      congr 1; norm_num
    have hpow_u : (1 + |γ| / T) * (1 + |γ| / T) ^ (-4 : ℝ) = (1 + |γ| / T) ^ (-3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (1 + |γ| / T)]
      rw [← Real.rpow_add hu_pos]; congr 1; norm_num
    have hinv_sq : (1 + |t - γ|) ^ (-2 : ℝ) ≤ 2 * (1 + (t - γ) ^ 2)⁻¹ := by
      have hpos : 0 < 1 + |t - γ| := by linarith [abs_nonneg (t - γ)]
      rw [Real.rpow_neg hpos.le, Real.rpow_two, ← one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      nlinarith [abs_nonneg (t - γ), sq_abs (t - γ)]
    calc f t
        ≤ (C_g * (1 + t / T) ^ (-4 : ℝ)) *
            (C_log ^ 2 * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) * (1 + |t - γ|) ^ 2) *
            (1 + |t - γ|) ^ (-8 : ℝ) := by
          exact mul_le_mul (mul_le_mul hg_bd hlog_sq (sq_nonneg _) (by positivity)) le_rfl
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = C_g * C_log ^ 2 * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) *
            (1 + t / T) ^ (-4 : ℝ) * ((1 + |t - γ|) ^ 2 * (1 + |t - γ|) ^ (-8 : ℝ)) := by ring
      _ = C_g * C_log ^ 2 * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) *
            ((1 + t / T) ^ (-4 : ℝ) * (1 + |t - γ|) ^ (-4 : ℝ)) * (1 + |t - γ|) ^ (-2 : ℝ) := by
          rw [hpow_dt]; ring
      _ ≤ C_g * C_log ^ 2 * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) *
            (1 + |γ| / T) ^ (-4 : ℝ) * (2 * (1 + (t - γ) ^ 2)⁻¹) := by
          gcongr
      _ = B * (1 + (t - γ) ^ 2)⁻¹ := by
          rw [mul_assoc _ (1 + |γ| / T), hpow_u]; dsimp only [B]; ring
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    hdom.mono' (hf_contOn.aestronglyMeasurable measurableSet_Ioi) hf_le
  refine ⟨hf_int, ?_⟩
  have hint_le :
      ∫ t in Set.Ioi (0 : ℝ), f t ≤ ∫ t in Set.Ioi (0 : ℝ), B * (1 + (t - γ) ^ 2)⁻¹ := by
    refine integral_mono_ae hf_int hdom ?_
    filter_upwards [hf_le] with t ht
    have hf_nn : 0 ≤ f t := by dsimp only [f]; positivity
    rwa [Real.norm_of_nonneg hf_nn] at ht
  have hfull : ∫ t in Set.Ioi (0 : ℝ), B * (1 + (t - γ) ^ 2)⁻¹ ≤ B * I_inv := by
    have h1 := setIntegral_le_integral (s := Set.Ioi (0 : ℝ))
      hdom_full (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have h2 : ∫ t : ℝ, B * (1 + (t - γ) ^ 2)⁻¹ = B * I_inv := by
      rw [integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) γ
    exact h1.trans_eq h2
  have hfac_nn : 0 ≤ (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) ^ (-3 : ℝ) := by positivity
  calc ∫ t in Set.Ioi (0 : ℝ), f t
      ≤ B * I_inv := hint_le.trans hfull
    _ = (C_g * C_log ^ 2 * 2 * I_inv) * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) ^ (-3 : ℝ) := by
        dsimp only [B]; ring
    _ ≤ C_conv * (Real.log (2 + T)) ^ 2 * (1 + |γ| / T) ^ (-3 : ℝ) := by
        dsimp only [C_conv]
        have hle : C_g * C_log ^ 2 * 2 * I_inv ≤ C_g * C_log ^ 2 * 2 * I_inv + 1 := by linarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle hfac_nn

/-! ### Section 5: Dyadic Sum Over Zeros and Proof of `mixedZero_integral_le` (`(6.1)`) -/

private lemma zeroResidue_dyadic_sum_bound {ϑ : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar)
    {C_cnt ε' : ℝ} (hC_cnt : 0 < C_cnt) (hε'_lo : 0 < ε') (hε'_hi : ε' ≤ 1 / 4)
    (hcnt : ∀ (b V : ℝ), sigma0 ≤ b → b ≤ 1 → 3 ≤ V → ∀ F : Finset ZSet,
      (∀ ρ ∈ F, b < ρ.1.re ∧ |ρ.1.im| ≤ V) →
      ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) ≤ C_cnt * V ^ (dExp ϑ b + ε'))
    {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 2 ≤ x) :
    let δ : ℝ := (1 - sigma0) / (N : ℝ)
    let T : ℝ := 2 * Real.pi * x
    let C_sum : ℝ := (N : ℝ) * C_cnt * (2 * Real.pi) ^ 2 * 9
    Summable (fun ρ : ZSet ↦
      (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
        (1 + |ρ.1.im| / T) ^ (-3 : ℝ)) ∧
    ∑' ρ : ZSet,
      (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
        (1 + |ρ.1.im| / T) ^ (-3 : ℝ) ≤
        C_sum * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by
  intro δ T C_sum
  have hx_pos : 0 < x := by linarith
  have hT3 : 3 ≤ T := by dsimp only [T]; nlinarith [Real.pi_gt_three]
  have hT_pos : 0 < T := by linarith
  have h2pi_ge1 : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - sigma0 := by rw [sigma0_eq]; norm_num
    have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [δ]; positivity
  let b : ℕ → ℝ := fun k ↦ sigma0 + (k : ℝ) * δ
  have hb_lo : ∀ k : ℕ, sigma0 ≤ b k := fun k ↦ by
    dsimp only [b]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ_pos.le]
  have hb_hi : ∀ k ∈ Finset.range N, b k ≤ 1 := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    dsimp only [b, δ]
    have hmul : (k : ℝ) * ((1 - sigma0) / (N : ℝ)) ≤ (N : ℝ) * ((1 - sigma0) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_le (by positivity)
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [mul_div_cancel₀ _ hN0] at hmul
    linarith
  have hb_add : ∀ k : ℕ, b (k + 1) = b k + δ := fun k ↦ by
    dsimp only [b]; push_cast; ring
  have hk_mem : ∀ ρ : ZSet, ∃ k ∈ Finset.range N, b k < ρ.1.re ∧ ρ.1.re ≤ b (k + 1) := by
    intro ρ
    let q : ℝ := (ρ.1.re - sigma0) / δ
    have hq_pos : 0 < q := div_pos (sub_pos.mpr ρ.2.2.1) hδ_pos
    have hq_lt : q < (N : ℝ) := by
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      dsimp only [q, δ]
      rw [div_lt_iff₀ hδ_pos]
      have hmul : (N : ℝ) * ((1 - sigma0) / (N : ℝ)) = 1 - sigma0 := mul_div_cancel₀ _ hN0
      linarith [ρ.2.2.2]
    let m : ℕ := Nat.ceil q
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hq_pos
    have hm_le : m ≤ N := Nat.ceil_le.mpr hq_lt.le
    refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · have hlt : ((m - 1 : ℕ) : ℝ) < q := Nat.lt_ceil.mp (Nat.sub_lt hm_pos Nat.one_pos)
      dsimp only [b, q] at hlt ⊢
      rw [lt_div_iff₀ hδ_pos] at hlt
      linarith
    · have hle : q ≤ (m : ℝ) := Nat.le_ceil q
      have hm_eq : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm_pos
      dsimp only [b, q]
      rw [hm_eq]
      rw [div_le_iff₀ hδ_pos] at hle
      linarith
  let gterm : ZSet → ℝ := fun ρ ↦
    (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) * (1 + |ρ.1.im| / T) ^ (-3 : ℝ)
  have hgterm_nn : ∀ ρ, 0 ≤ gterm ρ := fun ρ ↦ by dsimp only [gterm]; positivity
  have hfin_bound : ∀ F : Finset ZSet,
      ∑ ρ ∈ F, gterm ρ ≤ C_sum * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by
    intro F
    let bucket_k : ZSet → ℕ := fun ρ ↦ Classical.choose (hk_mem ρ)
    have hbucket_k : ∀ ρ : ZSet, bucket_k ρ ∈ Finset.range N ∧
        b (bucket_k ρ) < ρ.1.re ∧ ρ.1.re ≤ b (bucket_k ρ + 1) :=
      fun ρ ↦ Classical.choose_spec (hk_mem ρ)
    have hpart_k : ∑ ρ ∈ F, gterm ρ =
        ∑ k ∈ Finset.range N, ∑ ρ ∈ F.filter (fun ρ ↦ bucket_k ρ = k), gterm ρ := by
      have heq : ∑ ρ ∈ F, gterm ρ =
          ∑ k ∈ F.image bucket_k, ∑ ρ ∈ F.filter (fun ρ ↦ bucket_k ρ = k), gterm ρ :=
        (Finset.sum_fiberwise_of_maps_to
          (fun ρ hρ ↦ Finset.mem_image_of_mem bucket_k hρ) gterm).symm
      rw [heq]
      refine Finset.sum_subset (fun k hk ↦ by
        obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hk; exact (hbucket_k ρ).1) fun k _ hknot ↦ ?_
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      exfalso; apply hknot
      rw [Finset.mem_filter] at hρ
      exact Finset.mem_image.mpr ⟨ρ, hρ.1, hρ.2⟩
    have h_k_bound : ∀ k ∈ Finset.range N,
        ∑ ρ ∈ F.filter (fun ρ ↦ bucket_k ρ = k), gterm ρ ≤
          C_cnt * (2 * Real.pi) ^ 2 * 9 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by
      intro k hk
      let Fk := F.filter (fun ρ ↦ bucket_k ρ = k)
      have hFk_re : ∀ ρ ∈ Fk, b k < ρ.1.re ∧ ρ.1.re ≤ b k + δ := fun ρ hρ ↦ by
        have hmem := (Finset.mem_filter.mp hρ).2
        have hb := hbucket_k ρ
        rw [hmem, hb_add k] at hb
        exact ⟨hb.2.1, hb.2.2⟩
      have hd_hi : dExp ϑ (b k) + ε' ≤ 2 := by
        have h1 : dExp ϑ (b k) ≤ ϑ := min_le_left _ _
        linarith [thetaStar_lt_one]
      have hd_nn : 0 ≤ dExp ϑ (b k) + ε' := by
        dsimp only [dExp]
        have h1 : 0 ≤ 3 * (1 - b k) / (2 - b k) := by
          have := hb_hi k hk
          have : (0 : ℝ) < 2 - b k := by linarith
          positivity
        have h2 : 0 ≤ min ϑ (3 * (1 - b k) / (2 - b k)) := le_min (by linarith) h1
        linarith
      have hT_pow : T ^ (dExp ϑ (b k) + ε') ≤ (2 * Real.pi) ^ 2 * x ^ (dExp ϑ (b k) + ε') := by
        dsimp only [T]
        rw [Real.mul_rpow (by positivity) hx_pos.le]
        have h2pi_pow : (2 * Real.pi) ^ (dExp ϑ (b k) + ε') ≤ (2 * Real.pi) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2pi_ge1 hd_hi
        rw [show ((2 * Real.pi) ^ (2 : ℝ)) = (2 * Real.pi) ^ 2 by norm_cast] at h2pi_pow
        exact mul_le_mul_of_nonneg_right h2pi_pow (Real.rpow_nonneg hx_pos.le _)
      have hx_pow_comb : x ^ (b k + δ - 1 / 2) * x ^ (dExp ϑ (b k) + ε') ≤
          x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by
        rw [← Real.rpow_add hx_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have hbd := add_dExp_le hϑ_lo hϑ_hi (hb_lo k) (hb_hi k hk)
        linarith
      let M_im : ℝ := ∑ ρ ∈ Fk, |ρ.1.im|
      let J : ℕ := Nat.ceil (M_im / T) + 1
      let band : ZSet → ℕ := fun ρ ↦
        if |ρ.1.im| ≤ T then 0 else Nat.clog 2 (Nat.ceil (|ρ.1.im| / T))
      have hband_mem : ∀ ρ ∈ Fk,
          (band ρ = 0 ∧ |ρ.1.im| ≤ T) ∨
          (∃ j ∈ Finset.range J, band ρ = j + 1 ∧
            (2 : ℝ) ^ j * T < |ρ.1.im| ∧ |ρ.1.im| ≤ (2 : ℝ) ^ (j + 1) * T) := by
        intro ρ hρ
        by_cases him : |ρ.1.im| ≤ T
        · exact Or.inl ⟨ite_eq_left_iff.mpr fun h ↦ absurd him h, him⟩
        · push Not at him
          have hq_gt1 : 1 < |ρ.1.im| / T := (one_lt_div hT_pos).mpr him
          let c : ℕ := Nat.ceil (|ρ.1.im| / T)
          have hc_gt1 : 1 < c := by
            by_contra hc_le
            push Not at hc_le
            have hle1 : |ρ.1.im| / T ≤ (c : ℝ) := Nat.le_ceil _
            have hle1' : (c : ℝ) ≤ 1 := by exact_mod_cast hc_le
            linarith
          let m : ℕ := Nat.clog 2 c
          have hm_pos : 1 ≤ m := Nat.clog_pos (by norm_num) hc_gt1
          have hband_eq : band ρ = m := by simp [band, him.not_ge, m, c]
          let j : ℕ := m - 1
          have hm_eq : j + 1 = m := Nat.sub_add_cancel hm_pos
          have hc_le_M : c ≤ Nat.ceil (M_im / T) := by
            have hle_M : |ρ.1.im| ≤ M_im :=
              Finset.single_le_sum (f := fun ρ : ZSet ↦ |ρ.1.im|)
                (fun _ _ ↦ abs_nonneg _) hρ
            exact Nat.ceil_mono (div_le_div_of_nonneg_right hle_M hT_pos.le)
          have hc_le_J : c ≤ 2 ^ J := by
            have h2 : Nat.ceil (M_im / T) < 2 ^ J := by
              calc Nat.ceil (M_im / T) < Nat.ceil (M_im / T) + 1 := Nat.lt_succ_self _
                _ = J := rfl
                _ < 2 ^ J := Nat.lt_two_pow_self
            exact hc_le_M.trans h2.le
          have hm_le_J : m ≤ J := Nat.clog_le_of_le_pow hc_le_J
          have hj_lt : j < J := by omega
          have hpow_lo : (2 : ℝ) ^ j * T < |ρ.1.im| := by
            have hlt_nat : 2 ^ j < c := Nat.pow_pred_clog_lt_self 2 hc_gt1
            have hlt_real : ((2 ^ j : ℕ) : ℝ) < |ρ.1.im| / T := Nat.lt_ceil.mp hlt_nat
            rw [Nat.cast_pow, Nat.cast_ofNat] at hlt_real
            exact (lt_div_iff₀ hT_pos).mp hlt_real
          have hpow_hi : |ρ.1.im| ≤ (2 : ℝ) ^ (j + 1) * T := by
            have hle_nat : c ≤ 2 ^ (j + 1) := by
              rw [hm_eq]; exact Nat.le_pow_clog (by norm_num) c
            have hle_real : |ρ.1.im| / T ≤ (2 : ℝ) ^ (j + 1) := by
              calc |ρ.1.im| / T ≤ (c : ℝ) := Nat.le_ceil _
                _ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hle_nat
                _ = (2 : ℝ) ^ (j + 1) := by push_cast; ring
            exact (div_le_iff₀ hT_pos).mp hle_real
          exact Or.inr ⟨j, Finset.mem_range.mpr hj_lt, hband_eq.trans hm_eq.symm,
            hpow_lo, hpow_hi⟩
      have hpart_band : ∑ ρ ∈ Fk, gterm ρ =
          (∑ ρ ∈ Fk.filter (fun ρ ↦ band ρ = 0), gterm ρ) +
            ∑ j ∈ Finset.range J, ∑ ρ ∈ Fk.filter (fun ρ ↦ band ρ = j + 1), gterm ρ := by
        have hmaps : ∀ ρ ∈ Fk, band ρ ∈ Finset.range (J + 1) := fun ρ hρ ↦ by
          rcases hband_mem ρ hρ with ⟨h0, _⟩ | ⟨j, hj, hj1, _⟩
          · rw [h0]; exact Finset.mem_range.mpr (Nat.zero_lt_succ J)
          · rw [hj1]; exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj))
        rw [← Finset.sum_fiberwise_of_maps_to hmaps gterm, Finset.sum_range_succ', add_comm]
      have hband0 : ∑ ρ ∈ Fk.filter (fun ρ ↦ band ρ = 0), gterm ρ ≤
          C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by
        let Fk0 := Fk.filter (fun ρ ↦ band ρ = 0)
        have hFk0_prop : ∀ ρ ∈ Fk0, b k < ρ.1.re ∧ |ρ.1.im| ≤ T := fun ρ hρ ↦ by
          obtain ⟨hρFk, hρ0⟩ := Finset.mem_filter.mp hρ
          rcases hband_mem ρ hρFk with ⟨_, him⟩ | ⟨j, _, hj1, _⟩
          · exact ⟨(hFk_re ρ hρFk).1, him⟩
          · omega
        have hterm0 : ∀ ρ ∈ Fk0,
            gterm ρ ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (b k + δ - 1 / 2) := by
          intro ρ hρ
          obtain ⟨hρFk, _⟩ := Finset.mem_filter.mp hρ
          have hx_le : x ^ (ρ.1.re - 1 / 2) ≤ x ^ (b k + δ - 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(hFk_re ρ hρFk).2])
          have hinv_le : (1 + |ρ.1.im| / T) ^ (-3 : ℝ) ≤ 1 := by
            have hge1 : 1 ≤ 1 + |ρ.1.im| / T := by
              linarith [div_nonneg (abs_nonneg ρ.1.im) hT_pos.le]
            simpa only [Real.one_rpow] using
              Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by norm_num : (-3 : ℝ) ≤ 0)
          dsimp only [gterm]
          calc (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
                (1 + |ρ.1.im| / T) ^ (-3 : ℝ)
              ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (b k + δ - 1 / 2) * 1 := by
                gcongr
            _ = (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (b k + δ - 1 / 2) := mul_one _
        calc ∑ ρ ∈ Fk0, gterm ρ
            ≤ ∑ ρ ∈ Fk0, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (b k + δ - 1 / 2) :=
              Finset.sum_le_sum hterm0
          _ = (∑ ρ ∈ Fk0, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)) * x ^ (b k + δ - 1 / 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (C_cnt * T ^ (dExp ϑ (b k) + ε')) * x ^ (b k + δ - 1 / 2) := by
              gcongr; exact hcnt (b k) T (hb_lo k) (hb_hi k hk) hT3 Fk0 hFk0_prop
          _ ≤ (C_cnt * ((2 * Real.pi) ^ 2 * x ^ (dExp ϑ (b k) + ε'))) *
                x ^ (b k + δ - 1 / 2) := by gcongr
          _ = C_cnt * (2 * Real.pi) ^ 2 *
                (x ^ (b k + δ - 1 / 2) * x ^ (dExp ϑ (b k) + ε')) := by ring
          _ ≤ C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by gcongr
      have hband_j : ∀ j ∈ Finset.range J,
          ∑ ρ ∈ Fk.filter (fun ρ ↦ band ρ = j + 1), gterm ρ ≤
            C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') * 4 *
              (1 / 2 : ℝ) ^ j := by
        intro j _
        let Fkj := Fk.filter (fun ρ ↦ band ρ = j + 1)
        let Vj : ℝ := (2 : ℝ) ^ (j + 1) * T
        have hVj_ge3 : 3 ≤ Vj := by
          have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
          dsimp only [Vj]; nlinarith
        have hFkj_prop : ∀ ρ ∈ Fkj, b k < ρ.1.re ∧ |ρ.1.im| ≤ Vj := fun ρ hρ ↦ by
          obtain ⟨hρFk, hρj⟩ := Finset.mem_filter.mp hρ
          rcases hband_mem ρ hρFk with ⟨h0, _⟩ | ⟨j', _, hj1, _, hhi⟩
          · omega
          · have hjj : j' = j := by omega
            subst hjj; exact ⟨(hFk_re ρ hρFk).1, hhi⟩
        have htermj : ∀ ρ ∈ Fkj,
            gterm ρ ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) *
              (x ^ (b k + δ - 1 / 2) * (1 / 8 : ℝ) ^ j) := by
          intro ρ hρ
          obtain ⟨hρFk, hρj⟩ := Finset.mem_filter.mp hρ
          have hlo : (2 : ℝ) ^ j * T < |ρ.1.im| := by
            rcases hband_mem ρ hρFk with ⟨h0, _⟩ | ⟨j', _, hj1, hlo, _⟩
            · omega
            · have hjj : j' = j := by omega
              subst hjj; exact hlo
          have hx_le : x ^ (ρ.1.re - 1 / 2) ≤ x ^ (b k + δ - 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [(hFk_re ρ hρFk).2])
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have h2j_le : (2 : ℝ) ^ j ≤ 1 + |ρ.1.im| / T := by
            have hdiv : (2 : ℝ) ^ j < |ρ.1.im| / T := (lt_div_iff₀ hT_pos).mpr hlo
            linarith
          have hpow_neg3 : ((2 : ℝ) ^ j) ^ (-3 : ℝ) = (1 / 8 : ℝ) ^ j := by
            rw [Real.rpow_neg h2j_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, ← pow_mul, mul_comm j 3, pow_mul, ← inv_pow]
            norm_num
          have hinv_le : (1 + |ρ.1.im| / T) ^ (-3 : ℝ) ≤ (1 / 8 : ℝ) ^ j := by
            calc (1 + |ρ.1.im| / T) ^ (-3 : ℝ)
                ≤ ((2 : ℝ) ^ j) ^ (-3 : ℝ) :=
                  Real.rpow_le_rpow_of_nonpos h2j_pos h2j_le (by norm_num)
              _ = (1 / 8 : ℝ) ^ j := hpow_neg3
          dsimp only [gterm]
          calc (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
                (1 + |ρ.1.im| / T) ^ (-3 : ℝ)
              ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (b k + δ - 1 / 2) *
                  (1 / 8 : ℝ) ^ j := by
                gcongr
            _ = (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) *
                  (x ^ (b k + δ - 1 / 2) * (1 / 8 : ℝ) ^ j) := by ring
        have hVj_pow : Vj ^ (dExp ϑ (b k) + ε') ≤
            (4 * (4 : ℝ) ^ j) * ((2 * Real.pi) ^ 2 * x ^ (dExp ϑ (b k) + ε')) := by
          have h2j1_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
          have h2j1_pow : ((2 : ℝ) ^ (j + 1)) ^ (dExp ϑ (b k) + ε') ≤ 4 * (4 : ℝ) ^ j := by
            calc ((2 : ℝ) ^ (j + 1)) ^ (dExp ϑ (b k) + ε')
                ≤ ((2 : ℝ) ^ (j + 1)) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h2j1_ge1 hd_hi
              _ = ((2 : ℝ) ^ (j + 1)) ^ 2 := by norm_cast
              _ = 4 * (4 : ℝ) ^ j := by
                rw [← pow_mul, add_mul, pow_add, mul_comm j 2, pow_mul]; norm_num; ring
          calc Vj ^ (dExp ϑ (b k) + ε')
              = ((2 : ℝ) ^ (j + 1)) ^ (dExp ϑ (b k) + ε') * T ^ (dExp ϑ (b k) + ε') := by
                dsimp only [Vj]; exact Real.mul_rpow (by positivity) hT_pos.le
            _ ≤ (4 * (4 : ℝ) ^ j) * ((2 * Real.pi) ^ 2 * x ^ (dExp ϑ (b k) + ε')) :=
                mul_le_mul h2j1_pow hT_pow (Real.rpow_nonneg hT_pos.le _) (by positivity)
        have h4_8 : (4 * (4 : ℝ) ^ j) * (1 / 8 : ℝ) ^ j = 4 * (1 / 2 : ℝ) ^ j := by
          calc (4 * (4 : ℝ) ^ j) * (1 / 8 : ℝ) ^ j
              = 4 * ((4 : ℝ) * (1 / 8 : ℝ)) ^ j := by rw [mul_assoc, ← mul_pow]
            _ = 4 * (1 / 2 : ℝ) ^ j := by norm_num
        calc ∑ ρ ∈ Fkj, gterm ρ
            ≤ ∑ ρ ∈ Fkj, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) *
                (x ^ (b k + δ - 1 / 2) * (1 / 8 : ℝ) ^ j) := Finset.sum_le_sum htermj
          _ = (∑ ρ ∈ Fkj, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ)) *
                (x ^ (b k + δ - 1 / 2) * (1 / 8 : ℝ) ^ j) := (Finset.sum_mul _ _ _).symm
          _ ≤ (C_cnt * Vj ^ (dExp ϑ (b k) + ε')) *
                (x ^ (b k + δ - 1 / 2) * (1 / 8 : ℝ) ^ j) := by
              gcongr; exact hcnt (b k) Vj (hb_lo k) (hb_hi k hk) hVj_ge3 Fkj hFkj_prop
          _ ≤ (C_cnt * ((4 * (4 : ℝ) ^ j) * ((2 * Real.pi) ^ 2 * x ^ (dExp ϑ (b k) + ε')))) *
                (x ^ (b k + δ - 1 / 2) * (1 / 8 : ℝ) ^ j) := by gcongr
          _ = C_cnt * (2 * Real.pi) ^ 2 *
                (x ^ (b k + δ - 1 / 2) * x ^ (dExp ϑ (b k) + ε')) *
                ((4 * (4 : ℝ) ^ j) * (1 / 8 : ℝ) ^ j) := by ring
          _ = C_cnt * (2 * Real.pi) ^ 2 *
                (x ^ (b k + δ - 1 / 2) * x ^ (dExp ϑ (b k) + ε')) *
                (4 * (1 / 2 : ℝ) ^ j) := by rw [h4_8]
          _ ≤ C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') * 4 *
                (1 / 2 : ℝ) ^ j := by
              have hle : C_cnt * (2 * Real.pi) ^ 2 *
                  (x ^ (b k + δ - 1 / 2) * x ^ (dExp ϑ (b k) + ε')) *
                  (4 * (1 / 2 : ℝ) ^ j) ≤
                  C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') *
                  (4 * (1 / 2 : ℝ) ^ j) := by gcongr
              exact hle.trans_eq (by ring)
      have hband_tail :
          ∑ j ∈ Finset.range J, ∑ ρ ∈ Fk.filter (fun ρ ↦ band ρ = j + 1), gterm ρ ≤
            C_cnt * (2 * Real.pi) ^ 2 * 8 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by
        calc ∑ j ∈ Finset.range J, ∑ ρ ∈ Fk.filter (fun ρ ↦ band ρ = j + 1), gterm ρ
            ≤ ∑ j ∈ Finset.range J,
                C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') * 4 *
                  (1 / 2 : ℝ) ^ j := Finset.sum_le_sum hband_j
          _ = C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') * 4 *
                ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
          _ ≤ C_cnt * (2 * Real.pi) ^ 2 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') * 4 * 2 := by
                gcongr; exact sum_geometric_two_le J
          _ = C_cnt * (2 * Real.pi) ^ 2 * 8 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by ring
      rw [show (∑ ρ ∈ F.filter (fun ρ ↦ bucket_k ρ = k), gterm ρ) = ∑ ρ ∈ Fk, gterm ρ from rfl,
        hpart_band]
      linarith
    calc ∑ ρ ∈ F, gterm ρ
        = ∑ k ∈ Finset.range N, ∑ ρ ∈ F.filter (fun ρ ↦ bucket_k ρ = k), gterm ρ := hpart_k
      _ ≤ ∑ _k ∈ Finset.range N,
            C_cnt * (2 * Real.pi) ^ 2 * 9 * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') :=
          Finset.sum_le_sum h_k_bound
      _ = C_sum * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [C_sum]; ring
  exact ⟨summable_of_sum_le hgterm_nn hfin_bound, Real.tsum_le_of_sum_le hgterm_nn hfin_bound⟩

/-- **`Lemma \ref{lem:mixed}`, `(6.1)`**: under `ZetaRatiosHypothesis ϑ ν`,
`∫_0^∞ |g(t / T) Q_x(t) Z_x(t)| dt ≤ C x^{1 - Δ(ϑ) + ε}` for all `ε > 0` and `x` large. -/
theorem mixedZero_integral_le {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar)
    (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4) (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {ε : ℝ} (hε_lo : 0 < ε) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let T : ℝ := 2 * Real.pi * x
      IntegrableOn
        (fun t : ℝ ↦ |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖)
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ),
          |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖ ≤
        C * x ^ (1 - delta ϑ + ε) := by
  let ε' : ℝ := min (ε / 4) (1 / 4)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_le_eps : ε' ≤ ε / 4 := min_le_left _ _
  have hε'_le_qtr : ε' ≤ 1 / 4 := min_le_right _ _
  let N : ℕ := Nat.ceil ((1 - sigma0) / ε') + 1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
  let δ : ℝ := (1 - sigma0) / (N : ℝ)
  have h1_sub_s0 : 0 < 1 - sigma0 := by rw [sigma0_eq]; norm_num
  have hδ_le_eps : δ ≤ ε / 4 := by
    have hceil : (1 - sigma0) / ε' ≤ (N : ℝ) := by
      calc (1 - sigma0) / ε' ≤ (Nat.ceil ((1 - sigma0) / ε') : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    have hδ_le_ε' : δ ≤ ε' := by
      dsimp only [δ]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
      rw [div_le_iff₀ hε'_pos] at hceil
      linarith
    exact hδ_le_ε'.trans hε'_le_eps
  obtain ⟨C_Q, hC_Q, hQ⟩ :=
    norm_contourRemainderQ_le hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW
  obtain ⟨C_Z, hC_Z, hZ⟩ := norm_zeroResidueZ_le hh hW (M := 8) (by norm_num)
  obtain ⟨C_conv, hC_conv, hconv⟩ := convolution_bound_g_log_sq hg
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ :=
    exists_uniform_zeroCount_bound hϑ_lo hν_lo hrat hε'_pos
  have hg_cont : Continuous g := by
    rcases hg with rfl | rfl
    · exact (timeWeightPlus_contDiff h).continuous
    · exact (timeWeightMinus_contDiff h).continuous
  let C_sum : ℝ := (N : ℝ) * C_cnt * (2 * Real.pi) ^ 2 * 9
  let C : ℝ := C_Q * C_Z * C_conv * C_sum * (20 / ε) ^ 2
  have hC_pos : 0 < C := by dsimp only [C, C_sum]; positivity
  refine ⟨C, 2, hC_pos, le_rfl, fun x hx ↦ ?_⟩
  intro T
  have hx_pos : 0 < x := by linarith
  have hT1 : 1 ≤ T := by dsimp only [T]; nlinarith [Real.pi_gt_three]
  have hdyad := zeroResidue_dyadic_sum_bound hϑ_lo hϑ_hi hC_cnt hε'_pos hε'_le_qtr hcnt hN_pos hx
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : ℝ → ℝ := fun t ↦ |g (t / T)| * ‖contourRemainderQ W x t‖ * ‖zeroResidueZ W x t‖
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ by dsimp only [f]; positivity
  have hf_cont : Continuous f := by
    dsimp only [f]
    exact (((hg_cont.comp (continuous_id.div_const T)).abs).mul
      (continuous_contourRemainderQ hrat hh hW hx_pos).norm).mul
      (continuous_zeroResidueZ hh hW hx).norm
  let K : ℝ := C_Q * C_Z * x ^ eta
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let F : ZSet → ℝ → ℝ := fun ρ t ↦
    K * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2)) *
      (|g (t / T)| * (Real.log (2 + t)) ^ 2 * (1 + |t - ρ.1.im|) ^ (-8 : ℝ))
  have hF_nn : ∀ ρ t, 0 ≤ F ρ t := fun ρ t ↦ by
    dsimp only [F]; exact mul_nonneg (by positivity) (by positivity)
  have hF_int : ∀ ρ : ZSet, Integrable (F ρ) μ := fun ρ ↦
    (hconv T hT1 ρ.1.im).1.const_mul
      (K * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2)))
  have hF_meas : ∀ ρ : ZSet, AEMeasurable (fun t ↦ ENNReal.ofReal (F ρ t)) μ := fun ρ ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hF_int ρ).1.aemeasurable
  let G : ZSet → ℝ := fun ρ ↦
    (K * C_conv * (Real.log (2 + T)) ^ 2) *
      ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
        (1 + |ρ.1.im| / T) ^ (-3 : ℝ))
  have hG_sum : Summable G := hdyad.1.mul_left _
  have hInt_le_G : ∀ ρ : ZSet, ∫ t, F ρ t ∂μ ≤ G ρ := fun ρ ↦ by
    have hmul : ∫ t, F ρ t ∂μ =
        K * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2)) *
          ∫ t in Set.Ioi (0 : ℝ),
            |g (t / T)| * (Real.log (2 + t)) ^ 2 * (1 + |t - ρ.1.im|) ^ (-8 : ℝ) :=
      integral_const_mul _ _
    rw [hmul]
    calc K * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2)) *
          ∫ t in Set.Ioi (0 : ℝ),
            |g (t / T)| * (Real.log (2 + t)) ^ 2 * (1 + |t - ρ.1.im|) ^ (-8 : ℝ)
        ≤ K * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2)) *
            (C_conv * (Real.log (2 + T)) ^ 2 * (1 + |ρ.1.im| / T) ^ (-3 : ℝ)) := by
          gcongr; exact (hconv T hT1 ρ.1.im).2
      _ = G ρ := by dsimp only [G]; ring
  have hsum_int : Summable (fun ρ : ZSet ↦ ∫ t, F ρ t ∂μ) :=
    Summable.of_nonneg_of_le (fun ρ ↦ integral_nonneg (hF_nn ρ)) hInt_le_G hG_sum
  have hlogT_sq : (Real.log (2 + T)) ^ 2 ≤ (20 / ε) ^ 2 * x ^ (ε / 2) := by
    have hT_bd : 2 + T ≤ x ^ 5 := by
      have h2pi_lt : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
      have hx4 : (9 : ℝ) ≤ x ^ 4 := by
        have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
        linarith
      dsimp only [T]
      nlinarith
    have hlog_x : Real.log (2 + T) ≤ 5 * Real.log x := by
      calc Real.log (2 + T)
          ≤ Real.log (x ^ 5) := Real.log_le_log (by linarith) hT_bd
        _ = 5 * Real.log x := by rw [Real.log_pow]; norm_num
    have hlogx_bd : Real.log x ≤ (4 / ε) * x ^ (ε / 4) := by
      have h1 := Real.log_le_rpow_div hx_pos.le (by positivity : 0 < ε / 4)
      exact h1.trans_eq (by ring)
    have hcomb : Real.log (2 + T) ≤ (20 / ε) * x ^ (ε / 4) := by
      calc Real.log (2 + T)
          ≤ 5 * ((4 / ε) * x ^ (ε / 4)) := by linarith
        _ = (20 / ε) * x ^ (ε / 4) := by ring
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hcomb 2
    have hx_sq : (x ^ (ε / 4)) ^ 2 = x ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; ring
    calc (Real.log (2 + T)) ^ 2
        ≤ ((20 / ε) * x ^ (ε / 4)) ^ 2 := hsq
      _ = (20 / ε) ^ 2 * (x ^ (ε / 4)) ^ 2 := by ring
      _ = (20 / ε) ^ 2 * x ^ (ε / 2) := by rw [hx_sq]
  have hsum_bound : ∑' ρ : ZSet, ∫ t, F ρ t ∂μ ≤ C * x ^ (1 - delta ϑ + ε) := by
    have hexp_le : eta + (bStar ϑ + ϑ - 1 / 2 + δ + ε') + ε / 2 ≤ 1 - delta ϑ + ε := by
      have heq := eta_sub_half_add_bStar_add (hϑ_hi.trans thetaStar_lt_one)
      linarith
    have hx_comb : x ^ eta * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') * x ^ (ε / 2) ≤
        x ^ (1 - delta ϑ + ε) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    calc ∑' ρ : ZSet, ∫ t, F ρ t ∂μ
        ≤ ∑' ρ : ZSet, G ρ := hsum_int.tsum_le_tsum hInt_le_G hG_sum
      _ = (K * C_conv * (Real.log (2 + T)) ^ 2) *
            ∑' ρ : ZSet, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
              (1 + |ρ.1.im| / T) ^ (-3 : ℝ) := tsum_mul_left
      _ ≤ (K * C_conv * (Real.log (2 + T)) ^ 2) *
            (C_sum * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε')) := by gcongr; exact hdyad.2
      _ ≤ (K * C_conv * ((20 / ε) ^ 2 * x ^ (ε / 2))) *
            (C_sum * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε')) := by gcongr
      _ = (C_Q * C_Z * C_conv * C_sum * (20 / ε) ^ 2) *
            (x ^ eta * x ^ (bStar ϑ + ϑ - 1 / 2 + δ + ε') * x ^ (ε / 2)) := by
          dsimp only [K]; ring
      _ ≤ C * x ^ (1 - delta ϑ + ε) := by dsimp only [C]; gcongr
  have hf_le_tsum : ∀ᵐ t ∂μ, ENNReal.ofReal (f t) ≤ ∑' ρ : ZSet, ENNReal.ofReal (F ρ t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hQt : ‖contourRemainderQ W x t‖ ≤ C_Q * x ^ eta * (Real.log (2 + t)) ^ 2 := by
      simpa only [abs_of_pos ht_pos] using hQ x hx t
    have hZt := hZ x hx t
    have hf_real : f t ≤ ∑' ρ : ZSet, F ρ t := by
      have hmul_sum :
          (K * (|g (t / T)| * (Real.log (2 + t)) ^ 2)) *
            ∑' ρ : ZSet, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
              (1 + |t - ρ.1.im|) ^ (-8 : ℝ) = ∑' ρ : ZSet, F ρ t := by
        rw [← tsum_mul_left]
        refine tsum_congr fun ρ ↦ ?_
        dsimp only [F]; ring
      calc f t
          ≤ |g (t / T)| * (C_Q * x ^ eta * (Real.log (2 + t)) ^ 2) *
              (C_Z * ∑' ρ : ZSet, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) *
                x ^ (ρ.1.re - 1 / 2) * (1 + |t - ρ.1.im|) ^ (-8 : ℝ)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hQt (abs_nonneg _)) hZt
              (norm_nonneg _) (by positivity)
        _ = (K * (|g (t / T)| * (Real.log (2 + t)) ^ 2)) *
              ∑' ρ : ZSet, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
                (1 + |t - ρ.1.im|) ^ (-8 : ℝ) := by dsimp only [K]; ring
        _ = ∑' ρ : ZSet, F ρ t := hmul_sum
    have hofReal_tsum : ENNReal.ofReal (∑' ρ : ZSet, F ρ t) ≤
        ∑' ρ : ZSet, ENNReal.ofReal (F ρ t) := by
      by_cases hs : Summable fun ρ : ZSet ↦ F ρ t
      · rw [ENNReal.ofReal_tsum_of_nonneg (fun ρ ↦ hF_nn ρ t) hs]
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
        exact zero_le
    exact (ENNReal.ofReal_le_ofReal hf_real).trans hofReal_tsum
  have : Countable ZSet := countable_ZSet
  have hlin : ∫⁻ t, ENNReal.ofReal (f t) ∂μ ≤ ENNReal.ofReal (C * x ^ (1 - delta ϑ + ε)) :=
    calc ∫⁻ t, ENNReal.ofReal (f t) ∂μ
        ≤ ∫⁻ t, ∑' ρ : ZSet, ENNReal.ofReal (F ρ t) ∂μ := lintegral_mono_ae hf_le_tsum
      _ = ∑' ρ : ZSet, ∫⁻ t, ENNReal.ofReal (F ρ t) ∂μ := lintegral_tsum hF_meas
      _ = ∑' ρ : ZSet, ENNReal.ofReal (∫ t, F ρ t ∂μ) :=
          tsum_congr fun ρ ↦ (ofReal_integral_eq_lintegral_ofReal (hF_int ρ)
            (Filter.Eventually.of_forall (hF_nn ρ))).symm
      _ = ENNReal.ofReal (∑' ρ : ZSet, ∫ t, F ρ t ∂μ) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun ρ ↦ integral_nonneg (hF_nn ρ)) hsum_int).symm
      _ ≤ ENNReal.ofReal (C * x ^ (1 - delta ϑ + ε)) := ENNReal.ofReal_le_ofReal hsum_bound
  have hf_fin : HasFiniteIntegral f μ := by
    rw [HasFiniteIntegral, lintegral_eNorm_of_nonneg hf_nn]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hf_int : IntegrableOn f (Set.Ioi 0) := ⟨hf_cont.aestronglyMeasurable.restrict, hf_fin⟩
  refine ⟨hf_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)]
  exact hlin

end Papers.arxiv_2610_32672
