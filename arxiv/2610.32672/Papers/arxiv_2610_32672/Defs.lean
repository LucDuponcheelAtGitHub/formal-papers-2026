module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672v2, https://arxiv.org/abs/2610.32672v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.LSeries.ZetaRatiosConjecture
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Core Definitions for Hardy--Littlewood Prime-Pair Asymptotics from Uniform Zeta Ratios

This module defines the standing constants, arithmetic counting functions, integral transforms,
Euler products, the uniform two-over-two zeta-ratios hypothesis (`Hypothesis 2.1`),
and the zero-counting function `N_>(σ, T)` from SeungJu Lee, *The Hardy--Littlewood asymptotic for
prime pairs of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672v2`).

## Main declarations

- `Papers.arxiv_2610_32672.kappa`, `thetaStar`, `delta`, `eta`, `sigma0`: standing parameters
  `κ_h = 1 + 1/(25 h)`, `ϑ_* = (39 - √177)/32`, `Δ(ϑ) = 7/16 - ϑ + ϑ/(3 - ϑ)`, `η = 1/16`,
  and `σ_0 = 9/16`.
- `Papers.arxiv_2610_32672.twinPrimeConst`, `singularSeries`: the twin-prime constant `C_2` and
  Hardy--Littlewood singular series `𝔖(k)`.
- `Papers.arxiv_2610_32672.primePairVonMangoldtSum`, `primePairLogSum`, `primePairCount`,
  `primePairWeightedSeries`: prime-pair correlation sums `∑_{n ≤ x} Λ(n) Λ(n + h)`, `A_h(x)`,
  `π_h(x)`, and `B_h(x)`.
- `Papers.arxiv_2610_32672.IsSmoothCompactWeight`: predicate for real smooth weights
  `W ∈ C_c^∞((1, κ_h))`.
- `Papers.arxiv_2610_32672.fourierTransform`, `mellinTransform`: Fourier and Mellin transforms.
- `Papers.arxiv_2610_32672.invRiemannZetaCont`, `ratioEulerProduct`, `ratioMainFactor`,
  `ZetaRatiosHypothesis`: the two-over-two ratios Euler product `𝒜`, main factor `𝒴`, and
  uniform ratios conjecture (`Hypothesis 2.1`).
- `Papers.arxiv_2610_32672.zeroCountAbove`: nontrivial zero count `N_>(σ, T)` with `Re ρ > σ`
  and `0 < Im ρ ≤ T`.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 1
  (`(1.1)`--`(1.2)`, `(1.8)`) and Section 2 (`(2.1)`--`(2.5)`).

## Formalization notes

None.
-/

public section

open Complex Real Filter Set MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace Papers.arxiv_2610_32672

/-! ### Standing Parameters (§1 and §2) -/

/-- The upper support endpoint `κ_h = 1 + 1 / (25 * h)` for a positive even integer `h`. -/
@[expose] noncomputable def kappa (h : ℕ) : ℝ :=
  1 + 1 / (25 * (h : ℝ))

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (h : ℕ) : kappa h = 1 + 1 / (25 * (h : ℝ)) := rfl

/-- For `1 ≤ h`, `1 < kappa h`. -/
theorem one_lt_kappa {h : ℕ} (hh : 1 ≤ h) : 1 < kappa h := by
  rw [kappa_def]
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  linarith [div_pos one_pos (by positivity : (0 : ℝ) < 25 * (h : ℝ))]

/-- The critical ratios exponent threshold `ϑ_* = (39 - √177) / 32`. -/
@[expose] noncomputable def thetaStar : ℝ :=
  (39 - Real.sqrt 177) / 32

/-- Definitional unfolding of `thetaStar`. -/
theorem thetaStar_def : thetaStar = (39 - Real.sqrt 177) / 32 := rfl

/-- `1/2 < thetaStar`. -/
theorem half_lt_thetaStar : (1 / 2 : ℝ) < thetaStar := by
  rw [thetaStar_def]
  have hsq : Real.sqrt 177 < 14 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- `thetaStar < 1`. -/
theorem thetaStar_lt_one : thetaStar < 1 := by
  rw [thetaStar_def]
  have hsq : 13 < Real.sqrt 177 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- The saving exponent `Δ(ϑ) = 7 / 16 - ϑ + ϑ / (3 - ϑ)`. -/
@[expose] noncomputable def delta (ϑ : ℝ) : ℝ :=
  7 / 16 - ϑ + ϑ / (3 - ϑ)

/-- Definitional unfolding of `delta`. -/
theorem delta_def (ϑ : ℝ) : delta ϑ = 7 / 16 - ϑ + ϑ / (3 - ϑ) := rfl

/-- In the parameter range `ϑ < thetaStar`, `0 < delta ϑ`. -/
theorem delta_pos {ϑ : ℝ} (hhi : ϑ < thetaStar) :
    0 < delta ϑ := by
  rw [delta_def]
  have h3 : 0 < 3 - ϑ := by linarith [thetaStar_lt_one]
  rw [thetaStar_def] at hhi
  have hsqrt_nn : 0 ≤ Real.sqrt 177 := Real.sqrt_nonneg 177
  have hsqrt_sq : Real.sqrt 177 ^ 2 = 177 := Real.sq_sqrt (by norm_num)
  have hquad : 16 * ϑ ^ 2 - 39 * ϑ + 21 > 0 := by
    have h2 : Real.sqrt 177 < 39 - 32 * ϑ := by linarith
    have h3' : 177 < (39 - 32 * ϑ) ^ 2 := by
      calc 177 = Real.sqrt 177 ^ 2 := hsqrt_sq.symm
        _ < (39 - 32 * ϑ) ^ 2 := pow_lt_pow_left₀ h2 hsqrt_nn two_ne_zero
    nlinarith
  have hnum : 0 < 7 * (3 - ϑ) - 16 * ϑ * (3 - ϑ) + 16 * ϑ := by linarith
  have heq : 7 / 16 - ϑ + ϑ / (3 - ϑ) =
      (7 * (3 - ϑ) - 16 * ϑ * (3 - ϑ) + 16 * ϑ) / (16 * (3 - ϑ)) := by
    field_simp [h3.ne']
  rw [heq]
  exact div_pos hnum (by positivity)

/-- In the parameter range `ϑ < thetaStar`, `delta ϑ < 7 / 8 - ϑ`. -/
theorem delta_lt_seven_eighths_sub {ϑ : ℝ} (hhi : ϑ < thetaStar) :
    delta ϑ < 7 / 8 - ϑ := by
  rw [delta_def]
  have h3 : 0 < 3 - ϑ := by linarith [thetaStar_lt_one]
  have hts : thetaStar < 21 / 23 := by
    rw [thetaStar_def]
    have hsq : 13 < Real.sqrt 177 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hϑ_lt : ϑ < 21 / 23 := hhi.trans hts
  have hdiv : ϑ / (3 - ϑ) < 7 / 16 := by
    rw [div_lt_iff₀ h3]
    linarith
  linarith

/-- The Mellin contour shift abscissa `η = 1 / 16`. -/
@[expose] noncomputable def eta : ℝ :=
  1 / 16

/-- Definitional unfolding of `eta`. -/
theorem eta_def : eta = 1 / 16 := rfl

/-- The abscissa `σ_0 = 1 / 2 + η = 9 / 16`. -/
@[expose] noncomputable def sigma0 : ℝ :=
  1 / 2 + eta

/-- Definitional unfolding of `sigma0`. -/
theorem sigma0_def : sigma0 = 1 / 2 + eta := rfl

/-- Numerical value `sigma0 = 9 / 16`. -/
@[simp]
theorem sigma0_eq : sigma0 = 9 / 16 := by
  rw [sigma0_def, eta_def]; norm_num

/-! ### Twin-Prime Constant and Singular Series (§1 and §5) -/

/-- Local Euler factor of the twin-prime constant `C_2` at a prime `p : Nat.Primes`:
`1` at `p = 2` and `1 - 1 / (p - 1)^2` for odd primes `p > 2`. -/
@[expose] noncomputable def twinPrimeEulerFactor (p : Nat.Primes) : ℝ :=
  if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1

/-- Definitional unfolding of `twinPrimeEulerFactor`. -/
theorem twinPrimeEulerFactor_def (p : Nat.Primes) :
    twinPrimeEulerFactor p =
      if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1 := rfl

/-- The twin-prime constant `C_2 = ∏_{p > 2} (1 - 1 / (p - 1)^2)`. -/
@[expose] noncomputable def twinPrimeConst : ℝ :=
  ∏' p : Nat.Primes, twinPrimeEulerFactor p

/-- Definitional unfolding of `twinPrimeConst`. -/
theorem twinPrimeConst_def :
    twinPrimeConst = ∏' p : Nat.Primes, twinPrimeEulerFactor p := rfl

/-- The Hardy--Littlewood singular series `𝔖(k)` for a positive integer `k`
(`2 C_2 ∏_{p ∣ k, p > 2} (p - 1) / (p - 2)` when `k` is positive and even, and `0` otherwise). -/
@[expose] noncomputable def singularSeries (k : ℕ) : ℝ :=
  if 0 < k ∧ Even k then
    2 * twinPrimeConst *
      ∏ p ∈ k.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 0

/-- Definitional unfolding of `singularSeries`. -/
theorem singularSeries_def (k : ℕ) :
    singularSeries k =
      if 0 < k ∧ Even k then
        2 * twinPrimeConst *
          ∏ p ∈ k.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      else 0 := rfl

/-- `singularSeries k = 0` when `k` is odd. -/
@[simp]
theorem singularSeries_of_odd {k : ℕ} (hk : Odd k) : singularSeries k = 0 := by
  rw [singularSeries_def, ite_eq_right]
  intro ⟨_, hev⟩
  exact absurd hev (Nat.not_even_iff_odd.mpr hk)

/-- `singularSeries 0 = 0`. -/
@[simp]
theorem singularSeries_zero : singularSeries 0 = 0 := by
  simp [singularSeries_def]

/-! ### Prime-Pair Counting Functions and Smooth Weights (§1 and §7) -/

/-- The von Mangoldt pair correlation sum `∑_{1 ≤ n ≤ x} Λ(n) Λ(n + h)`. -/
@[expose] noncomputable def primePairVonMangoldtSum (h : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), Λ n * Λ (n + h)

/-- Definitional unfolding of `primePairVonMangoldtSum`. -/
theorem primePairVonMangoldtSum_def (h : ℕ) (x : ℝ) :
    primePairVonMangoldtSum h x =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), Λ n * Λ (n + h) := rfl

/-- The prime-pair logarithmic sum `A_h(x) = ∑_{p ≤ x, p + h prime} log p log(p + h)`. -/
@[expose] noncomputable def primePairLogSum (h : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h)),
    Real.log n * Real.log (n + h)

/-- Definitional unfolding of `primePairLogSum`. -/
theorem primePairLogSum_def (h : ℕ) (x : ℝ) :
    primePairLogSum h x =
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h)),
        Real.log n * Real.log (n + h) := rfl

/-- The prime-pair counting function `π_h(x) = #{p ≤ x : p and p + h prime}`. -/
@[expose] noncomputable def primePairCount (h : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 (Nat.floor x)).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h))).card

/-- Definitional unfolding of `primePairCount`. -/
theorem primePairCount_def (h : ℕ) (x : ℝ) :
    primePairCount h x =
      ((Finset.Icc 1 (Nat.floor x)).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h))).card := rfl

/-- The weighted prime-pair sum `B_h(x) = ∑_{p + h ≤ x} log p log(p + h) (1 / (p + h) - 1 / x)`. -/
@[expose] noncomputable def primePairWeightedSeries (h : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter
      (fun n ↦ n + h ≤ Nat.floor x ∧ Nat.Prime n ∧ Nat.Prime (n + h)),
    Real.log n * Real.log (n + h) * (1 / ((n : ℝ) + (h : ℝ)) - 1 / x)

/-- Definitional unfolding of `primePairWeightedSeries`. -/
theorem primePairWeightedSeries_def (h : ℕ) (x : ℝ) :
    primePairWeightedSeries h x =
      ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter
          (fun n ↦ n + h ≤ Nat.floor x ∧ Nat.Prime n ∧ Nat.Prime (n + h)),
        Real.log n * Real.log (n + h) * (1 / ((n : ℝ) + (h : ℝ)) - 1 / x) := rfl

/-- Predicate `W ∈ C_c^∞((1, κ_h))` for a real-valued test function `W : ℝ → ℝ`. -/
@[expose] def IsSmoothCompactWeight (h : ℕ) (W : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioo 1 (kappa h)

/-- Unfolding characterization of `IsSmoothCompactWeight`. -/
@[simp, grind =]
theorem isSmoothCompactWeight_iff (h : ℕ) (W : ℝ → ℝ) :
    IsSmoothCompactWeight h W ↔
      ContDiff ℝ (⊤ : ℕ∞) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioo 1 (kappa h) :=
  Iff.rfl

/-! ### Fourier and Mellin Transforms (§3 and §4) -/

/-- The Fourier transform `\widehat{f}(v) = ∫_ℝ f(t) e^{-2π i v t} dt`. -/
@[expose] noncomputable def fourierTransform (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))

/-- Definitional unfolding of `fourierTransform`. -/
theorem fourierTransform_def (f : ℝ → ℂ) (v : ℝ) :
    fourierTransform f v =
      ∫ t : ℝ, f t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) := rfl

/-- The Mellin transform `\widetilde{f}(s) = ∫_0^∞ f(u) u^{s - 1} du`. -/
@[expose] noncomputable def mellinTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), f u * (u : ℂ) ^ (s - 1)

/-- Definitional unfolding of `mellinTransform`. -/
theorem mellinTransform_def (f : ℝ → ℂ) (s : ℂ) :
    mellinTransform f s = ∫ u in Set.Ioi (0 : ℝ), f u * (u : ℂ) ^ (s - 1) := rfl

/-! ### Uniform Two-Over-Two Zeta-Ratios Conjecture (§2) -/

/-- Analytic continuation of `1 / ζ(s)` across the simple pole `s = 1`, defined via
`riemannZeta₁ s = (s - 1) * riemannZeta s` as `(s - 1) / riemannZeta₁ s` (taking value `0` at
`s = 1` and `(riemannZeta s)⁻¹` everywhere else). -/
public noncomputable abbrev invRiemannZetaCont : ℂ → ℂ :=
  RiemannZeta.invRiemannZetaCont

/-- Definitional unfolding of `invRiemannZetaCont`. -/
theorem invRiemannZetaCont_def (s : ℂ) :
    invRiemannZetaCont s = (s - 1) / riemannZeta₁ s := rfl

/-- Value of `invRiemannZetaCont` at `s = 1`. -/
theorem invRiemannZetaCont_one : invRiemannZetaCont 1 = 0 :=
  RiemannZeta.invRiemannZetaCont_one

/-- Away from `s = 1`, `invRiemannZetaCont s` equals `(riemannZeta s)⁻¹`. -/
theorem invRiemannZetaCont_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    invRiemannZetaCont s = (riemannZeta s)⁻¹ :=
  RiemannZeta.invRiemannZetaCont_of_ne_one hs

/-- Local Euler factor at prime `p` of `𝒜(α, β; γ, δ)`. -/
public noncomputable abbrev ratioEulerFactor : ℂ → ℂ → ℂ → ℂ → Nat.Primes → ℂ :=
  RiemannZeta.ratioEulerFactor

/-- The arithmetic Euler product `𝒜(α, β; γ, δ)` in `(2.1)`. -/
public noncomputable abbrev ratioEulerProduct : ℂ → ℂ → ℂ → ℂ → ℂ :=
  RiemannZeta.ratioEulerProduct

/-- Definitional unfolding of `ratioEulerProduct`. -/
theorem ratioEulerProduct_def (α β γ δ : ℂ) :
    ratioEulerProduct α β γ δ = ∏' p : Nat.Primes, ratioEulerFactor α β γ δ p := rfl

/-- The explicit main factor `𝒴(α, β; γ, δ)` in `(2.2)`, with removable singularities at
`1 + α + δ = 1` or `1 + β + γ = 1` filled by `invRiemannZetaCont`. -/
public noncomputable abbrev ratioMainFactor : ℂ → ℂ → ℂ → ℂ → ℂ :=
  RiemannZeta.ratioMainFactor

/-- Definitional unfolding of `ratioMainFactor`. -/
theorem ratioMainFactor_def (α β γ δ : ℂ) :
    ratioMainFactor α β γ δ =
      riemannZeta (1 + α + β) * riemannZeta (1 + γ + δ) *
        invRiemannZetaCont (1 + α + δ) * invRiemannZetaCont (1 + β + γ) *
        ratioEulerProduct α β γ δ := rfl

/-- The integrand `(ζ(1/2 + α + i t) ζ(1/2 + β - i t)) / (ζ(1/2 + γ + i t) ζ(1/2 + δ - i t))`
of the two-over-two zeta-ratios mean `(2.3)`. -/
public noncomputable abbrev zetaRatioIntegrand : ℂ → ℂ → ℂ → ℂ → ℝ → ℂ :=
  RiemannZeta.zetaRatioIntegrand

/-- **Hypothesis 2.1 (Uniform two-over-two ratios formula)**: open conjecture of Conrey--Snaith
(Hypothesis 2.1), formalized canonically as `RiemannZeta.ZetaRatiosConjecture ϑ ν`. -/
public abbrev ZetaRatiosHypothesis :=
  RiemannZeta.ZetaRatiosConjecture

/-- Unfolding characterization of `ZetaRatiosHypothesis`. -/
theorem zetaRatiosHypothesis_def (ϑ ν : ℝ) :
    ZetaRatiosHypothesis ϑ ν = RiemannZeta.ZetaRatiosConjecture ϑ ν :=
  rfl

/-! ### Nontrivial Zero Counting Function `N_>(σ, T)` (§2) -/

/-- The zero-counting function `N_>(σ, T)` counting nontrivial zeros `ρ = β + i γ` of
`riemannZeta` with `β > σ` and `0 < γ ≤ T`, including multiplicities (`0 < σ`). -/
@[expose] noncomputable def zeroCountAbove (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ (RiemannZeta.zetaZerosInBox σ T).filter (fun ρ ↦ σ < ρ.re ∧ 0 < ρ.im),
    RiemannZeta.zetaZeroOrder ρ

/-- Definitional unfolding of `zeroCountAbove`. -/
theorem zeroCountAbove_def (σ T : ℝ) :
    zeroCountAbove σ T =
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox σ T).filter (fun ρ ↦ σ < ρ.re ∧ 0 < ρ.im),
        RiemannZeta.zetaZeroOrder ρ := rfl

/-- `zeroCountAbove σ T ≤ RiemannZeta.zetaZeroCount σ T`. -/
theorem zeroCountAbove_le_zetaZeroCount (σ T : ℝ) :
    zeroCountAbove σ T ≤ RiemannZeta.zetaZeroCount σ T := by
  rw [zeroCountAbove_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- `zeroCountAbove σ T` is monotone in `T`. -/
theorem zeroCountAbove_mono_right {σ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zeroCountAbove σ T₁ ≤ zeroCountAbove σ T₂ := by
  rw [zeroCountAbove_def, zeroCountAbove_def]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ ⊢
  exact ⟨⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.1, hρ.1.2.2.2.trans hT⟩, hρ.2⟩

/-- `zeroCountAbove σ T` is antitone in `σ`. -/
theorem zeroCountAbove_anti_left {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zeroCountAbove σ₂ T ≤ zeroCountAbove σ₁ T := by
  rw [zeroCountAbove_def, zeroCountAbove_def]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ ⊢
  exact ⟨⟨hρ.1.1, hσ.trans hρ.1.2.1, hρ.1.2.2.1, hρ.1.2.2.2⟩, ⟨lt_of_le_of_lt hσ hρ.2.1, hρ.2.2⟩⟩

end Papers.arxiv_2610_32672
