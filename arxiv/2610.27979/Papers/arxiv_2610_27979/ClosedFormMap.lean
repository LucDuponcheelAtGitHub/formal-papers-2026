module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Bagnasacco, Daniel Burgarth,
   Vittorio Giovannetti, Kazuya Yuasa, "Fer expansion of driven spins: closed-form recursion and
   no-go theorems for termination", arXiv:2610.27979 (v2), https://arxiv.org/abs/2610.27979.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FerExpansion
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2610_27979.Su2Algebra

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/-!
# Closed-Form $\mathfrak{su}(2)$ Fer Map, Series Resummation, and Time Derivatives

This module formalizes the closed-form $\mathfrak{su}(2)$ Fer recursion map on curves in
$\mathbb{R}^3$, its two independent derivations (via nested-commutator power series resummation
and via the Rodrigues rotation formula in the Duhamel double integral), its real-analyticity
preservation, and its time-derivative projection identity (Section III and Appendices B--C of
Bagnasacco, Burgarth, Giovannetti, and Yuasa, `arXiv:2610.27979v2`).

## Main declarations

* `Papers.arxiv_2610_27979.ferAlphaCoeff`, `Papers.arxiv_2610_27979.ferBetaCoeff`,
  `Papers.arxiv_2610_27979.ferAlphaEven`, `Papers.arxiv_2610_27979.ferBetaEven`,
  `Papers.arxiv_2610_27979.ferAlpha`, `Papers.arxiv_2610_27979.ferBeta`: entire even power
  series defining the scalar weights $\alpha(x)$ and $\beta(x)$ with removable singularities at
  $x = 0$ ($\alpha(0) = -1$, $\beta(0) = -4/3$), closed-form trigonometric expressions for
  $x \neq 0$, global real-analyticity (`AnalyticOnNhd ℝ · Set.univ`), and unconditional norm-squared
  chain rules (`hasDerivAt_ferAlpha_norm`, `hasDerivAt_ferBeta_norm`).
* `Papers.arxiv_2610_27979.ferPrimitive`, `Papers.arxiv_2610_27979.ferAuxP`,
  `Papers.arxiv_2610_27979.ferAuxQ`, `Papers.arxiv_2610_27979.su2FerMap`,
  `Papers.arxiv_2610_27979.su2FerSeq`, `Papers.arxiv_2610_27979.ferDrive`: the integrated
  drive $\mathbf{f}(t) = \int_0^t \mathbf{h}(s)\,\mathrm{d}s$, auxiliary orthogonal plane vectors
  $\mathbf{p}(t) = \mathbf{f}(t) \times \mathbf{h}(t)$ and
  $\mathbf{q}(t) = \mathbf{p}(t) \times \mathbf{f}(t)$, the closed-form $\mathfrak{su}(2)$ Fer
  step $\mathcal{F}[\mathbf{h}](t) = \alpha(\|\mathbf{f}(t)\|)\mathbf{p}(t) +
  \beta(\|\mathbf{f}(t)\|)\mathbf{q}(t)$, and its $0$-indexed and $1$-indexed iterates.
* `Papers.arxiv_2610_27979.su2FerMap_eq_tsum`,
  `Papers.arxiv_2610_27979.ferStep_su2Comb_eq`,
  `Papers.arxiv_2610_27979.ferHamiltonian_su2Comb_eq`: equivalence between the Banach-algebra
  Fer recursion on $\mathbf{h}(t) \cdot \mathbf{T}$ and the vector recursion `su2FerMap` in
  any nontrivial Hermitian $\mathfrak{su}(2)$ representation.
* `Papers.arxiv_2610_27979.su2FerMap_eq_rodrigues_integral`: independent derivation of the
  closed-form Fer map by substituting the Rodrigues rotation formula into the Duhamel double
  integral for $\mathbf{f}(t) \neq \mathbf{0}$.
* `Papers.arxiv_2610_27979.inner_ferPrimitive_su2FerMap`,
  `Papers.arxiv_2610_27979.su2FerMap_at_zero`, `Papers.arxiv_2610_27979.ferDrive_at_zero`,
  `Papers.arxiv_2610_27979.analyticOnNhd_su2FerMap`,
  `Papers.arxiv_2610_27979.hasDerivAt_su2FerMap`,
  `Papers.arxiv_2610_27979.inner_ferPrimitive_deriv_su2FerMap`: orthogonality to $\mathbf{f}(t)$,
  vanishing at $t = 0$, preservation of global real-analyticity, and the differentiated inner
  product $\mathbf{f}(t) \cdot \dot{\mathbf{h}}_{j+1}(t) =
  -\beta(\|\mathbf{f}(t)\|) \|\mathbf{f}(t) \times \mathbf{h}(t)\|^2$.

## Source correspondence

* Section II, Eq. (2.8) and Section III, Eqs. (3.2)--(3.3), (3.6)--(3.12): `ferPrimitive`,
  `ferAuxP`, `ferAuxQ`, `su2FerMap`, `su2FerSeq`, `ferDrive`, `su2FerMap_eq_tsum`,
  `ferStep_su2Comb_eq`, `ferHamiltonian_su2Comb_eq`, `ferAlpha_of_ne_zero`,
  `ferBeta_of_ne_zero`, `inner_ferPrimitive_su2FerMap`, `su2FerMap_at_zero`, `ferDrive_at_zero`.
* Section IV, Eq. (4.6) and analyticity remarks: `ferAlpha_zero`, `ferBeta_zero`,
  `analyticOnNhd_ferAlphaEven`, `analyticOnNhd_ferBetaEven`, `analyticOnNhd_ferPrimitive`,
  `analyticOnNhd_su2FerMap`, `analyticOnNhd_su2FerSeq`, `analyticOnNhd_ferDrive`.
* Appendix B.1, Eqs. (B5)--(B6): `ferAlpha_eq_tsum`, `ferBeta_eq_tsum`, `su2FerMap_eq_tsum`.
* Appendix B.2, Eqs. (B7)--(B9): `su2FerMap_eq_rodrigues_integral`.
* Appendix C, Eqs. (C2)--(C4): `hasDerivAt_ferAuxP`, `hasDerivAt_ferAuxQ`,
  `hasDerivAt_ferAlpha_norm`, `hasDerivAt_ferBeta_norm`, `hasDerivAt_su2FerMap`,
  `inner_ferPrimitive_deriv_su2FerMap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27979

open Filter MeasureTheory intervalIntegral
open scoped Topology Nat

/-! ### Even Entire Power Series and Scalar Weights -/

section ScalarWeights

/-- Coefficient `(-2 * (-4)^m) / ((2m + 2) * (2m)!)` of the even power series for `ferAlpha`. -/
def ferAlphaCoeff (m : ℕ) : ℝ :=
  (-2 * (-4 : ℝ) ^ m) / (((2 * m + 2) * (2 * m).factorial : ℕ) : ℝ)

/-- Definitional expansion of `ferAlphaCoeff`. -/
theorem ferAlphaCoeff_def (m : ℕ) :
    ferAlphaCoeff m = (-2 * (-4 : ℝ) ^ m) / (((2 * m + 2) * (2 * m).factorial : ℕ) : ℝ) :=
  rfl

/-- Coefficient `(-4 * (-4)^m) / ((2m + 3) * (2m + 1)!)` of the even power series for `ferBeta`. -/
def ferBetaCoeff (m : ℕ) : ℝ :=
  (-4 * (-4 : ℝ) ^ m) / (((2 * m + 3) * (2 * m + 1).factorial : ℕ) : ℝ)

/-- Definitional expansion of `ferBetaCoeff`. -/
theorem ferBetaCoeff_def (m : ℕ) :
    ferBetaCoeff m = (-4 * (-4 : ℝ) ^ m) / (((2 * m + 3) * (2 * m + 1).factorial : ℕ) : ℝ) :=
  rfl

/-- Entire even-part function `u ↦ ∑' m, ferAlphaCoeff m * u ^ m`. -/
def ferAlphaEven (u : ℝ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum ferAlphaCoeff u

/-- Definitional expansion of `ferAlphaEven`. -/
theorem ferAlphaEven_def (u : ℝ) :
    ferAlphaEven u = FormalMultilinearSeries.ofScalarsSum ferAlphaCoeff u :=
  rfl

/-- Entire even-part function `u ↦ ∑' m, ferBetaCoeff m * u ^ m`. -/
def ferBetaEven (u : ℝ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum ferBetaCoeff u

/-- Definitional expansion of `ferBetaEven`. -/
theorem ferBetaEven_def (u : ℝ) :
    ferBetaEven u = FormalMultilinearSeries.ofScalarsSum ferBetaCoeff u :=
  rfl

/-- Scalar weight `α(x) = ferAlphaEven (x ^ 2)` in the closed-form $\mathfrak{su}(2)$ Fer map. -/
def ferAlpha (x : ℝ) : ℝ :=
  ferAlphaEven (x ^ 2)

/-- Definitional expansion of `ferAlpha`. -/
theorem ferAlpha_def (x : ℝ) : ferAlpha x = ferAlphaEven (x ^ 2) :=
  rfl

/-- Scalar weight `β(x) = ferBetaEven (x ^ 2)` in the closed-form $\mathfrak{su}(2)$ Fer map. -/
def ferBeta (x : ℝ) : ℝ :=
  ferBetaEven (x ^ 2)

/-- Definitional expansion of `ferBeta`. -/
theorem ferBeta_def (x : ℝ) : ferBeta x = ferBetaEven (x ^ 2) :=
  rfl

@[simp]
theorem ferAlphaCoeff_zero : ferAlphaCoeff 0 = -1 := by
  norm_num [ferAlphaCoeff_def]

@[simp]
theorem ferBetaCoeff_zero : ferBetaCoeff 0 = -4 / 3 := by
  norm_num [ferBetaCoeff_def]

@[simp]
theorem ferAlphaEven_zero : ferAlphaEven 0 = -1 := by
  simp [ferAlphaEven_def]

@[simp]
theorem ferBetaEven_zero : ferBetaEven 0 = -4 / 3 := by
  simp [ferBetaEven_def]

/-- Value of `ferAlpha` at the origin, `ferAlpha 0 = -1`. -/
@[simp]
theorem ferAlpha_zero : ferAlpha 0 = -1 := by
  simp [ferAlpha_def]

/-- Value of `ferBeta` at the origin, `ferBeta 0 = -4 / 3`. -/
@[simp]
theorem ferBeta_zero : ferBeta 0 = -4 / 3 := by
  simp [ferBeta_def]

/-- `ferAlpha` is an even function on `ℝ`. -/
@[simp]
theorem ferAlpha_neg (x : ℝ) : ferAlpha (-x) = ferAlpha x := by
  simp [ferAlpha_def]

/-- `ferBeta` is an even function on `ℝ`. -/
@[simp]
theorem ferBeta_neg (x : ℝ) : ferBeta (-x) = ferBeta x := by
  simp [ferBeta_def]

private lemma ferAlphaCoeff_ne_zero (m : ℕ) : ferAlphaCoeff m ≠ 0 := by
  rw [ferAlphaCoeff_def]
  have hnum : (-2 : ℝ) * (-4 : ℝ) ^ m ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero m (by norm_num))
  have hden : (((2 * m + 2) * (2 * m).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)
  exact div_ne_zero hnum hden

private lemma ferBetaCoeff_ne_zero (m : ℕ) : ferBetaCoeff m ≠ 0 := by
  rw [ferBetaCoeff_def]
  have hnum : (-4 : ℝ) * (-4 : ℝ) ^ m ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero m (by norm_num))
  have hden : (((2 * m + 3) * (2 * m + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)
  exact div_ne_zero hnum hden

private lemma radius_ofScalars_ferAlphaCoeff :
    (FormalMultilinearSeries.ofScalars ℝ ferAlphaCoeff).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ ferAlphaCoeff
    (Eventually.of_forall ferAlphaCoeff_ne_zero) ?_
  have hlim : Tendsto (fun m : ℕ ↦ (4 : ℝ) / ((2 * (m : ℝ) + 4) * (2 * (m : ℝ) + 1)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.Tendsto.atTop_mul_atTop₀ ?_ ?_
    · exact tendsto_atTop_add_const_right atTop 4
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    · exact tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  refine hlim.congr' (Eventually.of_forall fun m ↦ ?_)
  have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  have hm4 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
  have hfac : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_step : ((2 * (m + 1)).factorial : ℝ) =
      (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
    have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  simp only [ferAlphaCoeff_def, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    show |(2 : ℝ)| = 2 by norm_num, abs_pow, show |(4 : ℝ)| = 4 by norm_num, Nat.abs_cast]
  push_cast
  rw [hfac_step, pow_succ]
  field_simp
  ring

private lemma radius_ofScalars_ferBetaCoeff :
    (FormalMultilinearSeries.ofScalars ℝ ferBetaCoeff).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ ferBetaCoeff
    (Eventually.of_forall ferBetaCoeff_ne_zero) ?_
  have hlim : Tendsto (fun m : ℕ ↦ (4 : ℝ) / ((2 * (m : ℝ) + 5) * (2 * (m : ℝ) + 2)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.Tendsto.atTop_mul_atTop₀ ?_ ?_
    · exact tendsto_atTop_add_const_right atTop 5
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    · exact tendsto_atTop_add_const_right atTop 2
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  refine hlim.congr' (Eventually.of_forall fun m ↦ ?_)
  have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  have hm3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hm5 : (2 * (m : ℝ) + 5) ≠ 0 := by positivity
  have hfac : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_step : ((2 * (m + 1) + 1).factorial : ℝ) =
      (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
    have hidx : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    rw [hidx, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  simp only [ferBetaCoeff_def, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    show |(4 : ℝ)| = 4 by norm_num, abs_pow, Nat.abs_cast]
  push_cast
  rw [hfac_step, pow_succ]
  field_simp
  ring

private lemma hasFPowerSeriesOnBall_ferAlphaEven :
    HasFPowerSeriesOnBall ferAlphaEven
      (FormalMultilinearSeries.ofScalars ℝ ferAlphaCoeff) 0 ⊤ := by
  have hrad := radius_ofScalars_ferAlphaCoeff
  have hfun : ferAlphaEven = FormalMultilinearSeries.ofScalarsSum ferAlphaCoeff := rfl
  rw [hfun, ← hrad]
  exact (FormalMultilinearSeries.ofScalars ℝ ferAlphaCoeff).hasFPowerSeriesOnBall
    (hrad ▸ WithTop.top_pos)

private lemma hasFPowerSeriesOnBall_ferBetaEven :
    HasFPowerSeriesOnBall ferBetaEven
      (FormalMultilinearSeries.ofScalars ℝ ferBetaCoeff) 0 ⊤ := by
  have hrad := radius_ofScalars_ferBetaCoeff
  have hfun : ferBetaEven = FormalMultilinearSeries.ofScalarsSum ferBetaCoeff := rfl
  rw [hfun, ← hrad]
  exact (FormalMultilinearSeries.ofScalars ℝ ferBetaCoeff).hasFPowerSeriesOnBall
    (hrad ▸ WithTop.top_pos)

/-- Summability of the power series defining `ferAlphaEven` at every `u : ℝ`. -/
theorem summable_ferAlphaEven (u : ℝ) : Summable (fun m : ℕ ↦ ferAlphaCoeff m * u ^ m) := by
  have hsum := (FormalMultilinearSeries.ofScalars ℝ ferAlphaCoeff).summable (x := u)
    (by simp [radius_ofScalars_ferAlphaCoeff])
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum

/-- Summability of the power series defining `ferBetaEven` at every `u : ℝ`. -/
theorem summable_ferBetaEven (u : ℝ) : Summable (fun m : ℕ ↦ ferBetaCoeff m * u ^ m) := by
  have hsum := (FormalMultilinearSeries.ofScalars ℝ ferBetaCoeff).summable (x := u)
    (by simp [radius_ofScalars_ferBetaCoeff])
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum

/-- Power-series expansion of `ferAlphaEven`. -/
theorem ferAlphaEven_eq_tsum (u : ℝ) :
    ferAlphaEven u = ∑' m : ℕ, ferAlphaCoeff m * u ^ m := by
  rw [ferAlphaEven_def, FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]

/-- Power-series expansion of `ferBetaEven`. -/
theorem ferBetaEven_eq_tsum (u : ℝ) :
    ferBetaEven u = ∑' m : ℕ, ferBetaCoeff m * u ^ m := by
  rw [ferBetaEven_def, FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]

private lemma neg_four_pow (m : ℕ) : (-4 : ℝ) ^ m = (4 : ℝ) ^ m * (-1 : ℝ) ^ m := by
  rw [← mul_pow]
  congr 1
  norm_num

private lemma neg_sq_pow (x : ℝ) (m : ℕ) : (-x ^ 2) ^ m = (-1 : ℝ) ^ m * (x ^ 2) ^ m := by
  rw [show -x ^ 2 = (-1 : ℝ) * x ^ 2 by ring, mul_pow]

/-- Even power-series representation of `ferAlpha x`. -/
theorem ferAlpha_eq_tsum (x : ℝ) :
    ferAlpha x =
      ∑' m : ℕ,
        ((-2 : ℝ) ^ (2 * m + 1) / (((2 * m + 2) * (2 * m).factorial : ℕ) : ℝ)) *
          (-x ^ 2) ^ m := by
  rw [ferAlpha_def, ferAlphaEven_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [ferAlphaCoeff_def, neg_sq_pow, neg_four_pow]
  have hpow2 : (-2 : ℝ) ^ (2 * m + 1) = (-2 : ℝ) * (4 : ℝ) ^ m := by
    rw [pow_succ', pow_mul]
    norm_num
  rw [hpow2]
  ring

/-- Even power-series representation of `ferBeta x`. -/
theorem ferBeta_eq_tsum (x : ℝ) :
    ferBeta x =
      -∑' m : ℕ,
        ((-2 : ℝ) ^ (2 * m + 2) / (((2 * m + 3) * (2 * m + 1).factorial : ℕ) : ℝ)) *
          (-x ^ 2) ^ m := by
  rw [ferBeta_def, ferBetaEven_eq_tsum, ← tsum_neg]
  refine tsum_congr fun m ↦ ?_
  rw [ferBetaCoeff_def, neg_sq_pow, neg_four_pow]
  have hpow2 : (-2 : ℝ) ^ (2 * m + 2) = (4 : ℝ) * (4 : ℝ) ^ m := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [hpow2]
  ring

private lemma two_mul_sq_mul_ferAlpha (x : ℝ) :
    2 * x ^ 2 * ferAlpha x = 1 - Real.cos (2 * x) - 2 * x * Real.sin (2 * x) := by
  have hcos : HasSum
      (fun m : ℕ ↦ (-1 : ℝ) ^ m * (2 * x) ^ (2 * m + 2) / (((2 * m + 2).factorial : ℕ) : ℝ))
      (1 - Real.cos (2 * x)) := by
    have h0 := (hasSum_nat_add_iff' 1
      (f := fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 * x) ^ (2 * k) / (((2 * k).factorial : ℕ) : ℝ))).mpr
      (Real.hasSum_cos (2 * x))
    simp only [Finset.sum_range_one, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul] at h0
    have hshift :
        (fun m : ℕ ↦ -((-1 : ℝ) ^ (m + 1) * (2 * x) ^ (2 * (m + 1)) /
          (((2 * (m + 1)).factorial : ℕ) : ℝ))) =
        (fun m : ℕ ↦ (-1 : ℝ) ^ m * (2 * x) ^ (2 * m + 2) /
          (((2 * m + 2).factorial : ℕ) : ℝ)) := by
      ext m
      have hpow : -((-1 : ℝ) ^ (m + 1)) = (-1 : ℝ) ^ m := by
        rw [pow_succ, mul_neg_one, neg_neg]
      have hidx : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [hidx, ← hpow]
      ring
    rw [← hshift, show 1 - Real.cos (2 * x) = -(Real.cos (2 * x) - 1) by ring]
    exact h0.neg
  have hsin : HasSum
      (fun m : ℕ ↦ (-1 : ℝ) ^ m * (2 * x) ^ (2 * m + 2) / (((2 * m + 1).factorial : ℕ) : ℝ))
      (2 * x * Real.sin (2 * x)) := by
    have h0 := (Real.hasSum_sin (2 * x)).mul_left (2 * x)
    refine h0.congr_fun fun m ↦ ?_
    rw [pow_succ (2 * x) (2 * m + 1)]
    ring
  have hdiff := hcos.sub hsin
  have halpha : HasSum (fun m : ℕ ↦ (2 * x ^ 2) * (ferAlphaCoeff m * (x ^ 2) ^ m))
      (2 * x ^ 2 * ferAlpha x) := by
    rw [ferAlpha_def, ferAlphaEven_eq_tsum]
    exact (summable_ferAlphaEven (x ^ 2)).hasSum.mul_left (2 * x ^ 2)
  have hterm :
      (fun m : ℕ ↦
        (-1 : ℝ) ^ m * (2 * x) ^ (2 * m + 2) / (((2 * m + 2).factorial : ℕ) : ℝ) -
          (-1 : ℝ) ^ m * (2 * x) ^ (2 * m + 2) / (((2 * m + 1).factorial : ℕ) : ℝ)) =
      (fun m : ℕ ↦ (2 * x ^ 2) * (ferAlphaCoeff m * (x ^ 2) ^ m)) := by
    ext m
    rw [ferAlphaCoeff_def, neg_four_pow]
    have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hfac : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac1 : ((2 * m + 1).factorial : ℝ) =
        (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : ((2 * m + 2).factorial : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpow2x : (2 * x) ^ (2 * m + 2) = (4 * x ^ 2) * ((4 : ℝ) ^ m * (x ^ 2) ^ m) := by
      rw [pow_add, pow_mul]
      have hsq : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
      rw [hsq, mul_pow]
      ring
    rw [hfac2, hfac1, hpow2x]
    push_cast
    field_simp
    ring
  rw [hterm] at hdiff
  exact halpha.unique hdiff

private lemma two_mul_pow_three_mul_ferBeta (x : ℝ) :
    2 * x ^ 3 * ferBeta x = 2 * x * Real.cos (2 * x) - Real.sin (2 * x) := by
  have hcos : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 * x) ^ (2 * k + 1) / (((2 * k).factorial : ℕ) : ℝ))
      (2 * x * Real.cos (2 * x)) := by
    have h0 := (Real.hasSum_cos (2 * x)).mul_left (2 * x)
    refine h0.congr_fun fun k ↦ ?_
    rw [pow_succ (2 * x) (2 * k)]
    ring
  have hdiff0 := hcos.sub (Real.hasSum_sin (2 * x))
  have hdiff := (hasSum_nat_add_iff' 1
    (f := fun k : ℕ ↦
      (-1 : ℝ) ^ k * (2 * x) ^ (2 * k + 1) / (((2 * k).factorial : ℕ) : ℝ) -
        (-1 : ℝ) ^ k * (2 * x) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℝ))).mpr hdiff0
  simp only [Finset.sum_range_one, pow_zero, mul_zero, zero_add, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, sub_self,
    sub_zero] at hdiff
  have hbeta : HasSum (fun m : ℕ ↦ (2 * x ^ 3) * (ferBetaCoeff m * (x ^ 2) ^ m))
      (2 * x ^ 3 * ferBeta x) := by
    rw [ferBeta_def, ferBetaEven_eq_tsum]
    exact (summable_ferBetaEven (x ^ 2)).hasSum.mul_left (2 * x ^ 3)
  have hterm :
      (fun m : ℕ ↦
        (-1 : ℝ) ^ (m + 1) * (2 * x) ^ (2 * (m + 1) + 1) /
          (((2 * (m + 1)).factorial : ℕ) : ℝ) -
          (-1 : ℝ) ^ (m + 1) * (2 * x) ^ (2 * (m + 1) + 1) /
            (((2 * (m + 1) + 1).factorial : ℕ) : ℝ)) =
      (fun m : ℕ ↦ (2 * x ^ 3) * (ferBetaCoeff m * (x ^ 2) ^ m)) := by
    ext m
    rw [ferBetaCoeff_def, neg_four_pow]
    have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have hm3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have hfac : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
        (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
      have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hidx, Nat.factorial_succ]
      push_cast
      ring
    have hfac3 : ((2 * (m + 1) + 1).factorial : ℝ) =
        (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
      have hidx : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [hidx, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpow2x : (2 * x) ^ (2 * (m + 1) + 1) =
        (8 * x ^ 3) * ((4 : ℝ) ^ m * (x ^ 2) ^ m) := by
      have hidx : 2 * (m + 1) + 1 = 3 + 2 * m := by omega
      rw [hidx, pow_add, pow_mul]
      have hcube : (2 * x) ^ 3 = 8 * x ^ 3 := by ring
      have hsq : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
      rw [hcube, hsq, mul_pow]
    rw [hfac2, hfac3, hpow2x, pow_succ]
    push_cast
    field_simp
    ring
  rw [hterm] at hdiff
  exact hbeta.unique hdiff

/-- Closed-form trigonometric expression for `ferAlpha x` when `x ≠ 0`. -/
theorem ferAlpha_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ferAlpha x = (1 - Real.cos (2 * x)) / (2 * x ^ 2) - Real.sin (2 * x) / x := by
  have h := two_mul_sq_mul_ferAlpha x
  field_simp [hx]
  linarith

/-- Closed-form trigonometric expression for `ferBeta x` when `x ≠ 0`. -/
theorem ferBeta_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ferBeta x = Real.cos (2 * x) / x ^ 2 - Real.sin (2 * x) / (2 * x ^ 3) := by
  have h := two_mul_pow_three_mul_ferBeta x
  field_simp [hx] at h ⊢
  linarith

/-- Global real-analyticity of `ferAlphaEven` on `ℝ`. -/
theorem analyticOnNhd_ferAlphaEven : AnalyticOnNhd ℝ ferAlphaEven Set.univ :=
  fun u _ ↦ hasFPowerSeriesOnBall_ferAlphaEven.analyticAt_of_mem (by simp)

/-- Global real-analyticity of `ferBetaEven` on `ℝ`. -/
theorem analyticOnNhd_ferBetaEven : AnalyticOnNhd ℝ ferBetaEven Set.univ :=
  fun u _ ↦ hasFPowerSeriesOnBall_ferBetaEven.analyticAt_of_mem (by simp)

/-- Global real-analyticity of `ferAlpha` on `ℝ`. -/
theorem analyticOnNhd_ferAlpha : AnalyticOnNhd ℝ ferAlpha Set.univ := by
  intro x _
  have hsq : AnalyticAt ℝ (fun y : ℝ ↦ y ^ 2) x := (analyticAt_id (𝕜 := ℝ) (z := x)).pow 2
  exact AnalyticAt.comp (f := fun y : ℝ ↦ y ^ 2)
    (analyticOnNhd_ferAlphaEven (x ^ 2) (Set.mem_univ _)) hsq

/-- Global real-analyticity of `ferBeta` on `ℝ`. -/
theorem analyticOnNhd_ferBeta : AnalyticOnNhd ℝ ferBeta Set.univ := by
  intro x _
  have hsq : AnalyticAt ℝ (fun y : ℝ ↦ y ^ 2) x := (analyticAt_id (𝕜 := ℝ) (z := x)).pow 2
  exact AnalyticAt.comp (f := fun y : ℝ ↦ y ^ 2)
    (analyticOnNhd_ferBetaEven (x ^ 2) (Set.mem_univ _)) hsq

/-- Negative sign of `ferAlpha x` on the interval `0 < x`, `x ^ 2 ≤ 3 / 4`. -/
theorem ferAlpha_neg_of_pos_of_sq_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ^ 2 ≤ 3 / 4) :
    ferAlpha x < 0 := by
  rw [ferAlpha_of_ne_zero hx0.ne']
  have hcos : 1 - (2 * x) ^ 2 / 2 ≤ Real.cos (2 * x) := Real.one_sub_sq_div_two_le_cos
  have hsin : 2 * x - (2 * x) ^ 3 / 6 < Real.sin (2 * x) :=
    Real.sin_gt_sub_cube (by positivity)
  have hterm1 : (1 - Real.cos (2 * x)) / (2 * x ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hterm2 : 2 - (4 / 3) * x ^ 2 < Real.sin (2 * x) / x := by
    have hdiv := div_lt_div_of_pos_right hsin hx0
    have heq : (2 * x - (2 * x) ^ 3 / 6) / x = 2 - (4 / 3) * x ^ 2 := by
      field_simp [hx0.ne']
      ring
    linarith
  linarith

/-- Global real-analyticity of `t ↦ ferAlpha ‖f t‖` along any real-analytic vector curve `f`,
valid even where `f t = 0`. -/
theorem analyticOnNhd_ferAlpha_norm {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun t ↦ ferAlpha ‖f t‖) Set.univ := by
  have hnorm_sq : AnalyticOnNhd ℝ (fun t ↦ inner ℝ (f t) (f t)) Set.univ :=
    analyticOnNhd_inner hf hf
  have heq : (fun t ↦ ferAlpha ‖f t‖) = fun t ↦ ferAlphaEven (inner ℝ (f t) (f t)) := by
    ext t
    rw [ferAlpha_def, real_inner_self_eq_norm_sq]
  intro t _
  rw [heq]
  exact AnalyticAt.comp (f := fun s : ℝ ↦ inner ℝ (f s) (f s))
    (analyticOnNhd_ferAlphaEven _ (Set.mem_univ _)) (hnorm_sq t (Set.mem_univ t))

/-- Global real-analyticity of `t ↦ ferBeta ‖f t‖` along any real-analytic vector curve `f`,
valid even where `f t = 0`. -/
theorem analyticOnNhd_ferBeta_norm {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun t ↦ ferBeta ‖f t‖) Set.univ := by
  have hnorm_sq : AnalyticOnNhd ℝ (fun t ↦ inner ℝ (f t) (f t)) Set.univ :=
    analyticOnNhd_inner hf hf
  have heq : (fun t ↦ ferBeta ‖f t‖) = fun t ↦ ferBetaEven (inner ℝ (f t) (f t)) := by
    ext t
    rw [ferBeta_def, real_inner_self_eq_norm_sq]
  intro t _
  rw [heq]
  exact AnalyticAt.comp (f := fun s : ℝ ↦ inner ℝ (f s) (f s))
    (analyticOnNhd_ferBetaEven _ (Set.mem_univ _)) (hnorm_sq t (Set.mem_univ t))

/-- Unconditional chain rule for `t ↦ ferAlpha ‖f t‖` along any differentiable vector curve,
valid even where `f t = 0`. -/
theorem hasDerivAt_ferAlpha_norm {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ferAlpha ‖f s‖)
      (2 * deriv ferAlphaEven (‖f t‖ ^ 2) * inner ℝ (f t) f') t := by
  have houter : HasDerivAt ferAlphaEven (deriv ferAlphaEven (‖f t‖ ^ 2)) (‖f t‖ ^ 2) :=
    (analyticOnNhd_ferAlphaEven (‖f t‖ ^ 2) (Set.mem_univ _)).hasStrictDerivAt.hasDerivAt
  have hcomp := houter.comp t hf.norm_sq
  refine hcomp.congr_deriv ?_
  ring

/-- Unconditional chain rule for `t ↦ ferBeta ‖f t‖` along any differentiable vector curve,
valid even where `f t = 0`. -/
theorem hasDerivAt_ferBeta_norm {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ferBeta ‖f s‖)
      (2 * deriv ferBetaEven (‖f t‖ ^ 2) * inner ℝ (f t) f') t := by
  have houter : HasDerivAt ferBetaEven (deriv ferBetaEven (‖f t‖ ^ 2)) (‖f t‖ ^ 2) :=
    (analyticOnNhd_ferBetaEven (‖f t‖ ^ 2) (Set.mem_univ _)).hasStrictDerivAt.hasDerivAt
  have hcomp := houter.comp t hf.norm_sq
  refine hcomp.congr_deriv ?_
  ring

end ScalarWeights

/-! ### Closed-Form $\mathfrak{su}(2)$ Fer Map and Iterated Chains -/

section FerMap

/-- Time-integrated drive vector `f(t) = ∫₀ᵗ h(s) ds` in `EuclideanSpace ℝ (Fin 3)`. -/
def ferPrimitive (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ s in (0 : ℝ)..t, h s

/-- Definitional expansion of `ferPrimitive`. -/
theorem ferPrimitive_def (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ferPrimitive h t = ∫ s in (0 : ℝ)..t, h s :=
  rfl

/-- First auxiliary plane vector `p(t) = f(t) × h(t)` orthogonal to `f(t)`. -/
def ferAuxP (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cross3 (ferPrimitive h t) (h t)

/-- Definitional expansion of `ferAuxP`. -/
theorem ferAuxP_def (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ferAuxP h t = cross3 (ferPrimitive h t) (h t) :=
  rfl

/-- Second auxiliary plane vector `q(t) = p(t) × f(t)` lying in the plane orthogonal to `f(t)`. -/
def ferAuxQ (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cross3 (ferAuxP h t) (ferPrimitive h t)

/-- Definitional expansion of `ferAuxQ`. -/
theorem ferAuxQ_def (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ferAuxQ h t = cross3 (ferAuxP h t) (ferPrimitive h t) :=
  rfl

/-- Closed-form $\mathfrak{su}(2)$ Fer step map on curves in `EuclideanSpace ℝ (Fin 3)`:
`F[h](t) = α(‖f(t)‖) • p(t) + β(‖f(t)‖) • q(t)`. -/
def su2FerMap (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ferAlpha ‖ferPrimitive h t‖ • ferAuxP h t + ferBeta ‖ferPrimitive h t‖ • ferAuxQ h t

/-- Definitional expansion of `su2FerMap`. -/
theorem su2FerMap_def (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    su2FerMap h t =
      ferAlpha ‖ferPrimitive h t‖ • ferAuxP h t + ferBeta ‖ferPrimitive h t‖ • ferAuxQ h t :=
  rfl

/-- Zero-indexed sequence of $\mathfrak{su}(2)$ Fer drive vectors starting at `h₁`. -/
def su2FerSeq (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℕ → ℝ → EuclideanSpace ℝ (Fin 3)
  | 0 => h₁
  | k + 1 => su2FerMap (su2FerSeq h₁ k)

/-- Definitional expansion of `su2FerSeq` in `Nat.rec` form. -/
theorem su2FerSeq_def (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    su2FerSeq h₁ k = Nat.rec h₁ (fun _ ih ↦ su2FerMap ih) k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change su2FerMap (su2FerSeq h₁ m) = su2FerMap (Nat.rec h₁ (fun _ ih ↦ su2FerMap ih) m)
    rw [ih]

/-- Zero-th iterate of `su2FerSeq` is the initial drive `h₁`. -/
@[simp]
theorem su2FerSeq_zero (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    su2FerSeq h₁ 0 = h₁ :=
  rfl

/-- Step relation for `su2FerSeq`. -/
@[simp]
theorem su2FerSeq_succ (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    su2FerSeq h₁ (k + 1) = su2FerMap (su2FerSeq h₁ k) :=
  rfl

/-- One-indexed drive sequence `h_j` (`j ≥ 1`) generated by iterating `su2FerMap` from `h₁`. -/
def ferDrive (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (j : ℕ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  su2FerSeq h₁ (j - 1)

/-- Definitional expansion of `ferDrive`. -/
theorem ferDrive_def (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    ferDrive h₁ j = su2FerSeq h₁ (j - 1) :=
  rfl

/-- First drive `ferDrive h₁ 1` is `h₁`. -/
@[simp]
theorem ferDrive_one (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ferDrive h₁ 1 = h₁ :=
  rfl

/-- Step relation `ferDrive h₁ (j + 1) = su2FerMap (ferDrive h₁ j)` for `1 ≤ j`. -/
theorem ferDrive_succ (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) {j : ℕ} (hj : 1 ≤ j) :
    ferDrive h₁ (j + 1) = su2FerMap (ferDrive h₁ j) := by
  simp only [ferDrive_def]
  rw [show j + 1 - 1 = (j - 1) + 1 by omega, su2FerSeq_succ]

/-- At `t = 0`, the integrated drive `ferPrimitive h 0` vanishes. -/
@[simp]
theorem ferPrimitive_zero (h : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ferPrimitive h 0 = 0 := by
  simp [ferPrimitive_def]

/-- Fundamental theorem of calculus for `ferPrimitive h` when `h` is continuous. -/
theorem hasDerivAt_ferPrimitive {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) (t : ℝ) :
    HasDerivAt (ferPrimitive h) (h t) t :=
  (hh.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Continuity of `ferPrimitive h` for a continuous drive `h`. -/
theorem continuous_ferPrimitive {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) :
    Continuous (ferPrimitive h) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hh.intervalIntegrable a b) 0

/-- Continuity of `ferAuxP h` for a continuous drive `h`. -/
theorem continuous_ferAuxP {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) :
    Continuous (ferAuxP h) :=
  continuous_cross3 (continuous_ferPrimitive hh) hh

/-- Continuity of `ferAuxQ h` for a continuous drive `h`. -/
theorem continuous_ferAuxQ {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) :
    Continuous (ferAuxQ h) :=
  continuous_cross3 (continuous_ferAuxP hh) (continuous_ferPrimitive hh)

/-- Continuity of `su2FerMap h` for a continuous drive `h`. -/
theorem continuous_su2FerMap {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) :
    Continuous (su2FerMap h) := by
  have hα_cont : Continuous ferAlpha :=
    continuous_iff_continuousAt.mpr fun x ↦ (analyticOnNhd_ferAlpha x (Set.mem_univ x)).continuousAt
  have hβ_cont : Continuous ferBeta :=
    continuous_iff_continuousAt.mpr fun x ↦ (analyticOnNhd_ferBeta x (Set.mem_univ x)).continuousAt
  have hnorm_cont : Continuous (fun t ↦ ‖ferPrimitive h t‖) :=
    continuous_norm.comp (continuous_ferPrimitive hh)
  exact ((hα_cont.comp hnorm_cont).smul (continuous_ferAuxP hh)).add
    ((hβ_cont.comp hnorm_cont).smul (continuous_ferAuxQ hh))

/-- Continuity of every `su2FerSeq h₁ k` for a continuous initial drive `h₁`. -/
theorem continuous_su2FerSeq {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : Continuous h₁) (k : ℕ) :
    Continuous (su2FerSeq h₁ k) := by
  induction k with
  | zero => exact hh₁
  | succ m ih => exact continuous_su2FerMap ih

/-- Continuity of every `ferDrive h₁ j` for a continuous initial drive `h₁`. -/
theorem continuous_ferDrive {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : Continuous h₁) (j : ℕ) :
    Continuous (ferDrive h₁ j) :=
  continuous_su2FerSeq hh₁ (j - 1)

/-- Summability of the nested-cross-product series for `su2FerMap h t`. -/
theorem summable_su2FerMap_term (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Summable fun n : ℕ ↦
      ((-2 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
        cross3Iter (ferPrimitive h t) (n + 1) (h t) := by
  set y := ferPrimitive h t
  set x := h t
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (2 * ‖y‖)).mul_left (2 * ‖y‖ * ‖x‖)) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
    Nat.abs_cast]
  have hfac : (n.factorial : ℝ) ≤ (((n + 2) * n.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left n.factorial (by omega)
  have hdiv : (1 : ℝ) / (((n + 2) * n.factorial : ℕ) : ℝ) ≤ 1 / (n.factorial : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfac
  calc
    2 ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ) * ‖cross3Iter y (n + 1) x‖
      ≤ (1 / (n.factorial : ℝ)) * (2 ^ (n + 1) * (‖y‖ ^ (n + 1) * ‖x‖)) := by
        have h1 : 2 ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ) ≤
            2 ^ (n + 1) * (1 / (n.factorial : ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
        calc
          2 ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ) * ‖cross3Iter y (n + 1) x‖
            ≤ (2 ^ (n + 1) * (1 / (n.factorial : ℝ))) * (‖y‖ ^ (n + 1) * ‖x‖) :=
              mul_le_mul h1 (norm_cross3Iter_le y (n + 1) x) (norm_nonneg _) (by positivity)
          _ = (1 / (n.factorial : ℝ)) * (2 ^ (n + 1) * (‖y‖ ^ (n + 1) * ‖x‖)) := by ring
    _ = 2 * ‖y‖ * ‖x‖ * ((2 * ‖y‖) ^ n / (n.factorial : ℝ)) := by
        rw [pow_succ', pow_succ', mul_pow]
        ring

/-- Nested-cross-product power series representation of `su2FerMap h t`. -/
theorem su2FerMap_eq_tsum (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    su2FerMap h t =
      ∑' n : ℕ,
        ((-2 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
          cross3Iter (ferPrimitive h t) (n + 1) (h t) := by
  set y := ferPrimitive h t
  set x := h t
  set g : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦
    ((-2 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) • cross3Iter y (n + 1) x
  have hsum_even_scalar :
      Summable fun m : ℕ ↦
        ((-2 : ℝ) ^ (2 * m + 1) / (((2 * m + 2) * (2 * m).factorial : ℕ) : ℝ)) *
          (-‖y‖ ^ 2) ^ m := by
    refine (summable_ferAlphaEven (‖y‖ ^ 2)).congr fun m ↦ ?_
    rw [ferAlphaCoeff_def, neg_sq_pow, neg_four_pow]
    have hpow2 : (-2 : ℝ) ^ (2 * m + 1) = (-2 : ℝ) * (4 : ℝ) ^ m := by
      rw [pow_succ', pow_mul]
      norm_num
    rw [hpow2]
    ring
  have hsum_odd_scalar :
      Summable fun m : ℕ ↦
        -(((-2 : ℝ) ^ (2 * m + 2) / (((2 * m + 3) * (2 * m + 1).factorial : ℕ) : ℝ)) *
          (-‖y‖ ^ 2) ^ m) := by
    refine (summable_ferBetaEven (‖y‖ ^ 2)).congr fun m ↦ ?_
    rw [ferBetaCoeff_def, neg_sq_pow, neg_four_pow]
    have hpow2 : (-2 : ℝ) ^ (2 * m + 2) = (4 : ℝ) * (4 : ℝ) ^ m := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [hpow2]
    ring
  have heven : HasSum (fun m : ℕ ↦ g (2 * m)) (ferAlpha ‖y‖ • ferAuxP h t) := by
    have h1 := hsum_even_scalar.hasSum.smul_const (ferAuxP h t)
    have hval :
        (∑' m : ℕ,
          ((-2 : ℝ) ^ (2 * m + 1) / (((2 * m + 2) * (2 * m).factorial : ℕ) : ℝ)) *
            (-‖y‖ ^ 2) ^ m) = ferAlpha ‖y‖ := by
      rw [ferAlpha_eq_tsum]
    rw [hval] at h1
    refine h1.congr_fun fun m ↦ ?_
    dsimp only [g]
    rw [cross3Iter_two_mul_add_one, smul_smul, ferAuxP_def]
  have hodd : HasSum (fun m : ℕ ↦ g (2 * m + 1)) (ferBeta ‖y‖ • ferAuxQ h t) := by
    have h1 := hsum_odd_scalar.hasSum.smul_const (ferAuxQ h t)
    have hval :
        (∑' m : ℕ,
          -(((-2 : ℝ) ^ (2 * m + 2) / (((2 * m + 3) * (2 * m + 1).factorial : ℕ) : ℝ)) *
            (-‖y‖ ^ 2) ^ m)) = ferBeta ‖y‖ := by
      rw [tsum_neg, ferBeta_eq_tsum]
    rw [hval] at h1
    refine h1.congr_fun fun m ↦ ?_
    dsimp only [g]
    have hidx : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [hidx, cross3Iter_two_mul_add_two_eq_neg_cross3, smul_neg, smul_smul, ← neg_smul,
      ferAuxQ_def, ferAuxP_def]
  have htotal : HasSum g (ferAlpha ‖y‖ • ferAuxP h t + ferBeta ‖y‖ • ferAuxQ h t) :=
    heven.even_add_odd hodd
  rw [su2FerMap_def, ← htotal.tsum_eq]

private lemma ferExponentOf_su2Comb_eq
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (T : Fin 3 → R) {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) (t : ℝ) :
    TauCeti.ferExponentOf (fun s ↦ su2Comb T (h s)) t =
      (-Complex.I) • su2Comb T (ferPrimitive h t) := by
  rw [TauCeti.ferExponentOf_def, ferPrimitive_def]
  congr 1
  exact (su2CombCLM T).intervalIntegral_comp_comm (μ := volume) (hh.intervalIntegrable 0 t)

private lemma continuousCommutator_pow_su2Comb
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    (y x : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    ((TauCeti.Lie.continuousCommutator ℝ ((-Complex.I) • su2Comb T y)) ^ k) (su2Comb T x) =
      su2Comb T ((2 : ℝ) ^ k • cross3Iter y k x) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, TauCeti.Lie.continuousCommutator_apply]
    set z : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) ^ k • cross3Iter y k x
    have hcomm :
        ((-Complex.I) • su2Comb T y) * su2Comb T z -
          su2Comb T z * ((-Complex.I) • su2Comb T y) =
        (-Complex.I) • (su2Comb T y * su2Comb T z - su2Comb T z * su2Comb T y) := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [hcomm, su2Comb_comm T y z, smul_smul]
    have hI : (-Complex.I) * (2 * Complex.I) = ((2 : ℝ) : ℂ) := by
      calc
        (-Complex.I) * (2 * Complex.I) = -(2 * Complex.I ^ 2) := by ring
        _ = ((2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]
          norm_num
    have h2c : ((2 : ℝ) : ℂ) • su2Comb T (cross3 y z) = (2 : ℝ) • su2Comb T (cross3 y z) :=
      (su2Comb_smul_complex T 2 (cross3 y z)).symm.trans (su2Comb_smul_tower T 2 (cross3 y z))
    rw [hI, h2c, ← su2Comb_smul_tower T (2 : ℝ)]
    congr 1
    dsimp only [z]
    rw [map_smul, smul_smul, ← pow_succ', cross3Iter_succ]

/-- Identification of the Banach-algebra Fer step `TauCeti.ferStep` on `su2Comb T (h s)` with
`su2Comb T (su2FerMap h t)` for any nontrivial Hermitian $\mathfrak{su}(2)$ representation `T`. -/
theorem ferStep_su2Comb_eq
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : Continuous h) (t : ℝ) :
    TauCeti.ferStep (fun s ↦ su2Comb T (h s)) t = su2Comb T (su2FerMap h t) := by
  have htsum :
      su2Comb T (∑' n : ℕ,
        ((-2 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
          cross3Iter (ferPrimitive h t) (n + 1) (h t)) =
      ∑' n : ℕ,
        (su2CombCLM T) (((-2 : ℝ) ^ (n + 1) / (((n + 2) * n.factorial : ℕ) : ℝ)) •
          cross3Iter (ferPrimitive h t) (n + 1) (h t)) :=
    (su2CombCLM T).map_tsum (summable_su2FerMap_term h t)
  rw [TauCeti.ferStep_eq_tsum, ferExponentOf_su2Comb_eq T hh t, su2FerMap_eq_tsum h t, htsum]
  refine tsum_congr fun n ↦ ?_
  rw [continuousCommutator_pow_su2Comb T (ferPrimitive h t) (h t) (n + 1),
    su2CombCLM_apply, ← su2Comb_smul_tower T, smul_smul]
  congr 2
  have hpow : (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = (-2 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]
    ring_nf
  rw [div_mul_eq_mul_div, hpow]

/-- Identification of the `k`-th Banach-algebra Fer Hamiltonian `TauCeti.ferHamiltonian` on
`su2Comb T (h₁ s)` with `su2Comb T (su2FerSeq h₁ k t)`. -/
theorem ferHamiltonian_su2Comb_eq
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : Continuous h₁) (k : ℕ) (t : ℝ) :
    TauCeti.ferHamiltonian (fun s ↦ su2Comb T (h₁ s)) k t =
      su2Comb T (su2FerSeq h₁ k t) := by
  induction k generalizing t with
  | zero => rfl
  | succ m ih =>
    have hfun : TauCeti.ferHamiltonian (fun s ↦ su2Comb T (h₁ s)) m =
        fun s ↦ su2Comb T (su2FerSeq h₁ m s) := funext ih
    rw [TauCeti.ferHamiltonian_succ, hfun,
      ferStep_su2Comb_eq T (continuous_su2FerSeq hh₁ m) t, su2FerSeq_succ]

/-- Identification of `TauCeti.ferHamiltonian` at index `j - 1` with the `1`-indexed drive
`ferDrive h₁ j`. -/
theorem ferHamiltonian_ferDrive_eq
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)} (hh₁ : Continuous h₁) (j : ℕ) (t : ℝ) :
    TauCeti.ferHamiltonian (fun s ↦ su2Comb T (h₁ s)) (j - 1) t =
      su2Comb T (ferDrive h₁ j t) :=
  ferHamiltonian_su2Comb_eq T hh₁ (j - 1) t

/-! ### Independent Rodrigues Double-Integral Verification -/

private lemma continuousSMul_real {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] :
    ContinuousSMul ℝ R := by
  have : IsBoundedSMul ℝ R :=
    IsBoundedSMul.of_norm_smul_le fun r x ↦ NormedAlgebra.norm_smul_le r x
  exact inferInstance

private theorem normedSpace_eq_complexToReal {B : Type*} [NormedAddCommGroup B]
    [instR : NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] :
    instR = NormedSpace.complexToReal := by
  ext r x
  change r • x = (r : ℂ) • x
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

private theorem normedSpace_real_eq_complexToReal {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [NormedAlgebra ℂ B] [IsScalarTower ℝ ℂ B] :
    (NormedAlgebra.toNormedSpace B : NormedSpace ℝ B) = NormedSpace.complexToReal :=
  @normedSpace_eq_complexToReal B _ (NormedAlgebra.toNormedSpace B) _ _

private lemma intervalIntegral_complexToReal_eq {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [NormedAlgebra ℂ B] [IsScalarTower ℝ ℂ B]
    (f : ℝ → B) (a b : ℝ) :
    (@intervalIntegral B _ NormedSpace.complexToReal f a b volume) =
      (@intervalIntegral B _ (NormedAlgebra.toNormedSpace B) f a b volume) := by
  have heq : ∀ (instR : NormedSpace ℝ B),
      (@intervalIntegral B _ instR f a b volume) =
        (@intervalIntegral B _ (NormedAlgebra.toNormedSpace B) f a b volume) := by
    intro instR
    have hinst : instR = NormedAlgebra.toNormedSpace B :=
      normedSpace_eq_complexToReal.trans normedSpace_real_eq_complexToReal.symm
    subst hinst
    rfl
  exact heq NormedSpace.complexToReal

private lemma integral_smul_const_real {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (f : ℝ → ℝ) (c : R) (a b : ℝ) :
    (∫ x in a..b, f x • c) = (∫ x in a..b, f x) • c :=
  intervalIntegral.integral_smul_const f c

private lemma integral_smul_const_tower {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [NormedAlgebra ℂ R] [IsScalarTower ℝ ℂ R] [CompleteSpace R]
    (f : ℝ → ℝ) (c : R) (a b : ℝ) :
    (∫ x in a..b, f x • c) = (∫ x in a..b, f x) • c := by
  rw [intervalIntegral_complexToReal_eq]
  exact integral_smul_const_real f c a b

private lemma double_integral_cos_rodrigues {r : ℝ} (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..x, (-2 * Real.cos (2 * (1 - u) * r))) = ferAlpha r := by
  let F₁ : ℝ → ℝ := fun u ↦ Real.sin (2 * (1 - u) * r) / r
  have hinner : ∀ x : ℝ,
      (∫ u in (0 : ℝ)..x, (-2 * Real.cos (2 * (1 - u) * r))) =
        Real.sin (2 * (1 - x) * r) / r - Real.sin (2 * r) / r := fun x ↦ by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt F₁ (-2 * Real.cos (2 * (1 - u) * r)) u := fun u _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) * r) (-2 * r) u := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        exact ((h1.const_mul 2).mul_const r).congr_deriv (by ring)
      have hsin := ((Real.hasDerivAt_sin (2 * (1 - u) * r)).comp u harg).div_const r
      refine hsin.congr_deriv ?_
      field_simp [hr]
    have hint : IntervalIntegrable (fun u : ℝ ↦ -2 * Real.cos (2 * (1 - u) * r)) volume 0 x :=
      (by fun_prop : Continuous fun u : ℝ ↦ -2 * Real.cos (2 * (1 - u) * r)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F₁]
    simp only [sub_zero, mul_one]
  let G₁ : ℝ → ℝ := fun x ↦
    Real.cos (2 * (1 - x) * r) / (2 * r ^ 2) - x * (Real.sin (2 * r) / r)
  have houter_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G₁ (Real.sin (2 * (1 - x) * r) / r - Real.sin (2 * r) / r) x := fun x _ ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) * r) (-2 * r) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact ((h1.const_mul 2).mul_const r).congr_deriv (by ring)
    have hcos := ((Real.hasDerivAt_cos (2 * (1 - x) * r)).comp x harg).div_const (2 * r ^ 2)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * (Real.sin (2 * r) / r)) (Real.sin (2 * r) / r) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.sin (2 * r) / r)
    refine (hcos.sub hlin).congr_deriv ?_
    field_simp [hr]
  have houter_int :
      IntervalIntegrable (fun x : ℝ ↦ Real.sin (2 * (1 - x) * r) / r - Real.sin (2 * r) / r)
        volume 0 1 := by
    have hcont : Continuous
        (fun x : ℝ ↦ Real.sin (2 * (1 - x) * r) / r - Real.sin (2 * r) / r) := by fun_prop
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr fun x _ ↦ hinner x,
    intervalIntegral.integral_eq_sub_of_hasDerivAt houter_deriv houter_int,
    ferAlpha_of_ne_zero hr]
  dsimp only [G₁]
  simp only [sub_self, mul_zero, zero_mul, Real.cos_zero, one_mul, sub_zero, mul_one]
  ring

private lemma double_integral_sin_rodrigues {r : ℝ} (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..x, (-2 * (Real.sin (2 * (1 - u) * r) / r))) =
      ferBeta r := by
  let F₂ : ℝ → ℝ := fun u ↦ -Real.cos (2 * (1 - u) * r) / r ^ 2
  have hinner : ∀ x : ℝ,
      (∫ u in (0 : ℝ)..x, (-2 * (Real.sin (2 * (1 - u) * r) / r))) =
        Real.cos (2 * r) / r ^ 2 - Real.cos (2 * (1 - x) * r) / r ^ 2 := fun x ↦ by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt F₂ (-2 * (Real.sin (2 * (1 - u) * r) / r)) u := fun u _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) * r) (-2 * r) u := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        exact ((h1.const_mul 2).mul_const r).congr_deriv (by ring)
      have hcos := (((Real.hasDerivAt_cos (2 * (1 - u) * r)).comp u harg).neg).div_const (r ^ 2)
      refine hcos.congr_deriv ?_
      field_simp [hr]
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ -2 * (Real.sin (2 * (1 - u) * r) / r)) volume 0 x :=
      (by fun_prop :
        Continuous fun u : ℝ ↦ -2 * (Real.sin (2 * (1 - u) * r) / r)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F₂]
    simp only [sub_zero, mul_one]
    ring
  let G₂ : ℝ → ℝ := fun x ↦
    x * (Real.cos (2 * r) / r ^ 2) + Real.sin (2 * (1 - x) * r) / (2 * r ^ 3)
  have houter_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G₂ (Real.cos (2 * r) / r ^ 2 - Real.cos (2 * (1 - x) * r) / r ^ 2) x :=
    fun x _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) * r) (-2 * r) x := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        exact ((h1.const_mul 2).mul_const r).congr_deriv (by ring)
      have hsin := ((Real.hasDerivAt_sin (2 * (1 - x) * r)).comp x harg).div_const (2 * r ^ 3)
      have hlin : HasDerivAt (fun s : ℝ ↦ s * (Real.cos (2 * r) / r ^ 2))
          (Real.cos (2 * r) / r ^ 2) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.cos (2 * r) / r ^ 2)
      refine (hlin.add hsin).congr_deriv ?_
      field_simp [hr]
      ring
  have houter_int :
      IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * r) / r ^ 2 - Real.cos (2 * (1 - x) * r) / r ^ 2)
        volume 0 1 := by
    have hcont : Continuous
        (fun x : ℝ ↦ Real.cos (2 * r) / r ^ 2 - Real.cos (2 * (1 - x) * r) / r ^ 2) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr fun x _ ↦ hinner x,
    intervalIntegral.integral_eq_sub_of_hasDerivAt houter_deriv houter_int,
    ferBeta_of_ne_zero hr]
  dsimp only [G₂]
  simp only [sub_self, mul_zero, zero_mul, Real.sin_zero, zero_div, add_zero, one_mul,
    sub_zero, mul_one]
  ring

/-- Independent Rodrigues double-integral verification of the closed-form $\mathfrak{su}(2)$
Fer map when `ferPrimitive h t ≠ 0`: evaluating the Duhamel double integral of the
Rodrigues-rotated commutator yields `su2Comb T (su2FerMap h t)`. -/
theorem su2FerMap_eq_rodrigues_integral
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℂ R]
    [IsScalarTower ℝ ℂ R] [CompleteSpace R] [StarRing R]
    (T : Fin 3 → R) [IsSu2Representation T]
    (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hf : ferPrimitive h t ≠ 0) :
    (∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..x,
      NormedSpace.exp (-((1 - u) • ((-Complex.I) • su2Comb T (ferPrimitive h t)))) *
        (su2Comb T (h t) * ((-Complex.I) • su2Comb T (ferPrimitive h t)) -
          ((-Complex.I) • su2Comb T (ferPrimitive h t)) * su2Comb T (h t)) *
        NormedSpace.exp ((1 - u) • ((-Complex.I) • su2Comb T (ferPrimitive h t)))) =
      su2Comb T (su2FerMap h t) := by
  have hcont_smul : ContinuousSMul ℝ R := continuousSMul_real
  set f : EuclideanSpace ℝ (Fin 3) := ferPrimitive h t
  set v : EuclideanSpace ℝ (Fin 3) := h t
  set p : EuclideanSpace ℝ (Fin 3) := ferAuxP h t
  set q : EuclideanSpace ℝ (Fin 3) := ferAuxQ h t
  have hr : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hcomm :
      su2Comb T v * ((-Complex.I) • su2Comb T f) -
        ((-Complex.I) • su2Comb T f) * su2Comb T v =
      su2Comb T ((-2 : ℝ) • p) := by
    have h1 :
        su2Comb T v * ((-Complex.I) • su2Comb T f) -
          ((-Complex.I) • su2Comb T f) * su2Comb T v =
        (-Complex.I) • (su2Comb T v * su2Comb T f - su2Comb T f * su2Comb T v) := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [h1, su2Comb_comm T v f, smul_smul]
    have hI : (-Complex.I) * (2 * Complex.I) = ((2 : ℝ) : ℂ) := by
      calc
        (-Complex.I) * (2 * Complex.I) = -(2 * Complex.I ^ 2) := by ring
        _ = ((2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]
          norm_num
    have h2c : ((2 : ℝ) : ℂ) • su2Comb T (cross3 v f) = (2 : ℝ) • su2Comb T (cross3 v f) :=
      (su2Comb_smul_complex T 2 (cross3 v f)).symm.trans (su2Comb_smul_tower T 2 (cross3 v f))
    rw [hI, h2c, ← su2Comb_smul_tower T (2 : ℝ)]
    congr 1
    rw [cross3_anticomm v f, smul_neg, neg_smul]
    rfl
  have hintegrand : ∀ u : ℝ,
      NormedSpace.exp (-((1 - u) • ((-Complex.I) • su2Comb T f))) *
        (su2Comb T v * ((-Complex.I) • su2Comb T f) -
          ((-Complex.I) • su2Comb T f) * su2Comb T v) *
        NormedSpace.exp ((1 - u) • ((-Complex.I) • su2Comb T f)) =
      (-2 * Real.cos (2 * (1 - u) * ‖f‖)) • su2Comb T p +
        (-2 * (Real.sin (2 * (1 - u) * ‖f‖) / ‖f‖)) • su2Comb T q := fun u ↦ by
    have hexp_pos :
        -((1 - u) • ((-Complex.I) • su2Comb T f)) =
          (((1 - u : ℝ) : ℂ) * Complex.I) • su2Comb T f := by
      rw [← smul_assoc, ← neg_smul]
      congr 1
      change -(((1 - u : ℝ) : ℂ) * (-Complex.I)) = ((1 - u : ℝ) : ℂ) * Complex.I
      ring
    have hexp_neg :
        (1 - u) • ((-Complex.I) • su2Comb T f) =
          -((((1 - u : ℝ) : ℂ) * Complex.I) • su2Comb T f) := by
      rw [← neg_neg ((1 - u) • ((-Complex.I) • su2Comb T f)), hexp_pos]
    rw [hexp_pos, hexp_neg, hcomm,
      exp_smul_I_su2Comb_conj_eq_rodrigues T (1 - u) ((-2 : ℝ) • p) f hf]
    have hinner0 : inner ℝ ((-2 : ℝ) • p) f = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real]
      have hp0 : inner ℝ p f = 0 := inner_cross3_left_self f v
      rw [hp0, mul_zero]
    have hcross_pf : cross3 ((-2 : ℝ) • p) f = (-2 : ℝ) • q := by
      rw [map_smul]
      rfl
    rw [hinner0, mul_zero, zero_smul, add_zero, hcross_pf, smul_smul, smul_smul,
      su2Comb_add, su2Comb_smul_tower, su2Comb_smul_tower]
    congr 2
    · ring
    · ring
  have hc1_cont : Continuous (fun u : ℝ ↦ -2 * Real.cos (2 * (1 - u) * ‖f‖)) := by fun_prop
  have hc2_cont : Continuous (fun u : ℝ ↦ -2 * (Real.sin (2 * (1 - u) * ‖f‖) / ‖f‖)) := by
    fun_prop
  have hinner_int : ∀ x : ℝ,
      (∫ u in (0 : ℝ)..x,
        NormedSpace.exp (-((1 - u) • ((-Complex.I) • su2Comb T f))) *
          (su2Comb T v * ((-Complex.I) • su2Comb T f) -
            ((-Complex.I) • su2Comb T f) * su2Comb T v) *
          NormedSpace.exp ((1 - u) • ((-Complex.I) • su2Comb T f))) =
      (∫ u in (0 : ℝ)..x, (-2 * Real.cos (2 * (1 - u) * ‖f‖))) • su2Comb T p +
        (∫ u in (0 : ℝ)..x, (-2 * (Real.sin (2 * (1 - u) * ‖f‖) / ‖f‖))) • su2Comb T q := fun x ↦ by
    have hc1 : Continuous (fun u : ℝ ↦ (-2 * Real.cos (2 * (1 - u) * ‖f‖)) • su2Comb T p) :=
      hc1_cont.smul continuous_const
    have hc2 : Continuous
        (fun u : ℝ ↦ (-2 * (Real.sin (2 * (1 - u) * ‖f‖) / ‖f‖)) • su2Comb T q) :=
      hc2_cont.smul continuous_const
    rw [intervalIntegral.integral_congr fun u _ ↦ hintegrand u,
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 x) (hc2.intervalIntegrable 0 x),
      integral_smul_const_tower, integral_smul_const_tower]
  rw [intervalIntegral.integral_congr fun x _ ↦ hinner_int x]
  have houter1 : Continuous
      (fun x : ℝ ↦ (∫ u in (0 : ℝ)..x, (-2 * Real.cos (2 * (1 - u) * ‖f‖))) • su2Comb T p) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hc1_cont.intervalIntegrable a b) 0).smul
      continuous_const
  have houter2 : Continuous
      (fun x : ℝ ↦
        (∫ u in (0 : ℝ)..x, (-2 * (Real.sin (2 * (1 - u) * ‖f‖) / ‖f‖))) • su2Comb T q) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hc2_cont.intervalIntegrable a b) 0).smul
      continuous_const
  rw [intervalIntegral.integral_add (houter1.intervalIntegrable 0 1)
      (houter2.intervalIntegrable 0 1),
    integral_smul_const_tower, integral_smul_const_tower,
    double_integral_cos_rodrigues hr, double_integral_sin_rodrigues hr,
    su2FerMap_def, su2Comb_add, su2Comb_smul_tower, su2Comb_smul_tower]

/-! ### Orthogonality, Vanishing at Origin, Real-Analyticity, and Time Derivative -/

/-- Orthogonality of the Fer output `su2FerMap h t` to the integrated drive `ferPrimitive h t`. -/
@[simp]
theorem inner_ferPrimitive_su2FerMap (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    inner ℝ (ferPrimitive h t) (su2FerMap h t) = 0 := by
  rw [su2FerMap_def, inner_add_right, inner_smul_right, inner_smul_right,
    ferAuxP_def, ferAuxQ_def, inner_self_cross3, inner_cross3_self]
  ring

/-- Projection of `su2FerMap h t` onto the first auxiliary vector `ferAuxP h t`. -/
theorem inner_ferAuxP_su2FerMap (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    inner ℝ (ferAuxP h t) (su2FerMap h t) =
      ferAlpha ‖ferPrimitive h t‖ * ‖ferAuxP h t‖ ^ 2 := by
  rw [su2FerMap_def, inner_add_right, inner_smul_right, inner_smul_right,
    ferAuxQ_def, inner_self_cross3, real_inner_self_eq_norm_sq]
  ring

/-- Projection of `su2FerMap h t` onto the second auxiliary vector `ferAuxQ h t`. -/
theorem inner_ferAuxQ_su2FerMap (h : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    inner ℝ (ferAuxQ h t) (su2FerMap h t) =
      ferBeta ‖ferPrimitive h t‖ * ‖ferAuxQ h t‖ ^ 2 := by
  rw [su2FerMap_def, inner_add_right, inner_smul_right, inner_smul_right,
    ferAuxQ_def, inner_cross3_left_self, real_inner_self_eq_norm_sq]
  ring

/-- Vanishing of `su2FerMap h t` whenever `ferPrimitive h t` and `h t` are collinear. -/
theorem su2FerMap_eq_zero_of_cross3_eq_zero {h : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hcross : cross3 (ferPrimitive h t) (h t) = 0) :
    su2FerMap h t = 0 := by
  have hp : ferAuxP h t = 0 := hcross
  have hq : ferAuxQ h t = 0 := by
    rw [ferAuxQ_def, hp, map_zero, zero_apply]
  rw [su2FerMap_def, hp, hq, smul_zero, smul_zero, add_zero]

/-- Vanishing of `su2FerMap h` at the initial time `t = 0`. -/
@[simp]
theorem su2FerMap_at_zero (h : ℝ → EuclideanSpace ℝ (Fin 3)) :
    su2FerMap h 0 = 0 := by
  simp [su2FerMap_def, ferAuxP_def, ferAuxQ_def]

/-- Vanishing of `su2FerSeq h₁ (k + 1)` at `t = 0`. -/
theorem su2FerSeq_at_zero (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    su2FerSeq h₁ (k + 1) 0 = 0 :=
  su2FerMap_at_zero (su2FerSeq h₁ k)

/-- Vanishing of every higher-order Fer drive `ferDrive h₁ j` (`1 < j`) at `t = 0`. -/
theorem ferDrive_at_zero (h₁ : ℝ → EuclideanSpace ℝ (Fin 3)) {j : ℕ} (hj : 1 < j) :
    ferDrive h₁ j 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  rw [ferDrive_def]
  change su2FerSeq h₁ (k + 1) 0 = 0
  exact su2FerSeq_at_zero h₁ k

private lemma analyticAt_ferPrimitive_of_analyticOnNhd
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : AnalyticOnNhd ℝ h Set.univ) (t₀ : ℝ) :
    AnalyticAt ℝ (ferPrimitive h) t₀ := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun u ↦ u • ContinuousLinearMap.id ℝ ℝ
  have hL_meas : AEStronglyMeasurable L (volume.restrict (Set.uIoc 0 1)) :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hL_norm : ∀ᵐ u, u ∈ Set.uIoc (0 : ℝ) 1 → ‖L u‖ ≤ 1 := by
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    simp only [L, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id]
    calc
      |u| * (1 : ℝ) ≤ |u| * 1 := le_rfl
      _ = |u| := mul_one _
      _ ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have havg : AnalyticAt ℝ (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, h (t₀ + L u (t - t₀))) t₀ :=
    (hh t₀ (Set.mem_univ t₀)).intervalIntegral_comp hL_meas hL_norm
  have hsub : AnalyticAt ℝ (fun t : ℝ ↦ t - t₀) t₀ := analyticAt_id.sub analyticAt_const
  have haff := (analyticAt_const (v := ∫ s in (0 : ℝ)..t₀, h s) (x := t₀)).add
    (hsub.fun_smul havg)
  refine haff.congr (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply]
  have hh_cont : Continuous h := hh.continuous
  have hsplit : ferPrimitive h t = (∫ s in (0 : ℝ)..t₀, h s) + ∫ s in t₀..t, h s := by
    rw [ferPrimitive_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 t₀) (hh_cont.intervalIntegrable t₀ t)).symm
  rw [hsplit]
  congr 1
  by_cases ht : t = t₀
  · subst ht
    simp only [sub_self, intervalIntegral.integral_same]
    exact zero_smul ℝ _
  · have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    have hcomp := intervalIntegral.integral_comp_add_mul h hne t₀ (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
    have hL_eq : (fun u : ℝ ↦ h (t₀ + L u (t - t₀))) = fun u : ℝ ↦ h (t₀ + (t - t₀) * u) := by
      ext u
      simp [L, smul_eq_mul, mul_comm]
    rw [hL_eq, hcomp, smul_inv_smul₀ hne]

/-- Global real-analyticity of `ferPrimitive h` when `h` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_ferPrimitive {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    AnalyticOnNhd ℝ (ferPrimitive h) Set.univ :=
  fun t₀ _ ↦ analyticAt_ferPrimitive_of_analyticOnNhd hh t₀

/-- Global real-analyticity of `ferAuxP h` when `h` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_ferAuxP {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    AnalyticOnNhd ℝ (ferAuxP h) Set.univ :=
  analyticOnNhd_cross3 (analyticOnNhd_ferPrimitive hh) hh

/-- Global real-analyticity of `ferAuxQ h` when `h` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_ferAuxQ {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    AnalyticOnNhd ℝ (ferAuxQ h) Set.univ :=
  analyticOnNhd_cross3 (analyticOnNhd_ferAuxP hh) (analyticOnNhd_ferPrimitive hh)

/-- Global real-analyticity of `su2FerMap h` when `h` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_su2FerMap {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    AnalyticOnNhd ℝ (su2FerMap h) Set.univ := by
  have hα := analyticOnNhd_ferAlpha_norm (analyticOnNhd_ferPrimitive hh)
  have hβ := analyticOnNhd_ferBeta_norm (analyticOnNhd_ferPrimitive hh)
  have hp := analyticOnNhd_ferAuxP hh
  have hq := analyticOnNhd_ferAuxQ hh
  intro t _
  exact ((hα t (Set.mem_univ t)).smul (hp t (Set.mem_univ t))).add
    ((hβ t (Set.mem_univ t)).smul (hq t (Set.mem_univ t)))

/-- Global real-analyticity of every `su2FerSeq h₁ k` when `h₁` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_su2FerSeq {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ) (k : ℕ) :
    AnalyticOnNhd ℝ (su2FerSeq h₁ k) Set.univ := by
  induction k with
  | zero => exact hh₁
  | succ m ih => exact analyticOnNhd_su2FerMap ih

/-- Global real-analyticity of every `ferDrive h₁ j` when `h₁` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_ferDrive {h₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : AnalyticOnNhd ℝ h₁ Set.univ) (j : ℕ) :
    AnalyticOnNhd ℝ (ferDrive h₁ j) Set.univ :=
  analyticOnNhd_su2FerSeq hh₁ (j - 1)

/-- Time derivative of the first auxiliary vector `ferAuxP h` when `h` is continuous and
differentiable at `t`. -/
theorem hasDerivAt_ferAuxP {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    {h' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hh_cont : Continuous h) (hh_deriv : HasDerivAt h h' t) :
    HasDerivAt (ferAuxP h) (cross3 (ferPrimitive h t) h') t := by
  have hc := hasDerivAt_cross3 (hasDerivAt_ferPrimitive hh_cont t) hh_deriv
  refine hc.congr_deriv ?_
  rw [cross3_self, zero_add]

/-- Time derivative of the second auxiliary vector `ferAuxQ h` when `h` is continuous and
differentiable at `t`. -/
theorem hasDerivAt_ferAuxQ {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    {h' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hh_cont : Continuous h) (hh_deriv : HasDerivAt h h' t) :
    HasDerivAt (ferAuxQ h)
      (cross3 (cross3 (ferPrimitive h t) h') (ferPrimitive h t) +
        cross3 (ferAuxP h t) (h t)) t :=
  hasDerivAt_cross3 (hasDerivAt_ferAuxP hh_cont hh_deriv) (hasDerivAt_ferPrimitive hh_cont t)

/-- Time derivative of the closed-form $\mathfrak{su}(2)$ Fer output `su2FerMap h` when `h` is
continuous and differentiable at `t`, written without singularities at `ferPrimitive h t = 0`. -/
theorem hasDerivAt_su2FerMap {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    {h' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hh_cont : Continuous h) (hh_deriv : HasDerivAt h h' t) :
    HasDerivAt (su2FerMap h)
      (ferAlpha ‖ferPrimitive h t‖ • cross3 (ferPrimitive h t) h' +
        (2 * deriv ferAlphaEven (‖ferPrimitive h t‖ ^ 2) * inner ℝ (ferPrimitive h t) (h t)) •
          ferAuxP h t +
        (ferBeta ‖ferPrimitive h t‖ •
          (cross3 (cross3 (ferPrimitive h t) h') (ferPrimitive h t) +
            cross3 (ferAuxP h t) (h t)) +
        (2 * deriv ferBetaEven (‖ferPrimitive h t‖ ^ 2) * inner ℝ (ferPrimitive h t) (h t)) •
          ferAuxQ h t)) t := by
  have hf := hasDerivAt_ferPrimitive hh_cont t
  have hα := (hasDerivAt_ferAlpha_norm hf).fun_smul (hasDerivAt_ferAuxP hh_cont hh_deriv)
  have hβ := (hasDerivAt_ferBeta_norm hf).fun_smul (hasDerivAt_ferAuxQ hh_cont hh_deriv)
  exact hα.add hβ

/-- Projection of the time derivative of `su2FerMap h` onto `ferPrimitive h t`:
`inner ℝ (ferPrimitive h t) (deriv (su2FerMap h) t) =
  -(ferBeta ‖ferPrimitive h t‖ * ‖cross3 (ferPrimitive h t) (h t)‖ ^ 2)`. -/
theorem inner_ferPrimitive_deriv_su2FerMap {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    {h' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hh_cont : Continuous h) (hh_deriv : HasDerivAt h h' t) :
    inner ℝ (ferPrimitive h t) (deriv (su2FerMap h) t) =
      -(ferBeta ‖ferPrimitive h t‖ * ‖cross3 (ferPrimitive h t) (h t)‖ ^ 2) := by
  rw [(hasDerivAt_su2FerMap hh_cont hh_deriv).deriv, inner_add_right, inner_add_right,
    inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_add_right, inner_self_cross3, inner_cross3_self]
  have hp0 : inner ℝ (ferPrimitive h t) (ferAuxP h t) = 0 := by
    rw [ferAuxP_def, inner_self_cross3]
  have hq0 : inner ℝ (ferPrimitive h t) (ferAuxQ h t) = 0 := by
    rw [ferAuxQ_def, inner_cross3_self]
  have htriple :
      inner ℝ (ferPrimitive h t) (cross3 (ferAuxP h t) (h t)) =
        -‖cross3 (ferPrimitive h t) (h t)‖ ^ 2 := by
    rw [ferAuxP_def]
    exact inner_self_cross3_cross3_eq_neg_norm_sq (ferPrimitive h t) (h t)
  rw [hp0, hq0, htriple]
  ring

end FerMap

/-! ### Qubit Benchmark Witnesses -/

section Witnesses

open scoped Matrix Matrix.Norms.Operator

/-- On any static drive `s ↦ v`, the closed-form $\mathfrak{su}(2)$ Fer map vanishes identically. -/
theorem su2FerMap_const (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    su2FerMap (fun _ ↦ v) t = 0 := by
  refine su2FerMap_eq_zero_of_cross3_eq_zero ?_
  have hprim : ferPrimitive (fun _ ↦ v) t = t • v := by
    rw [ferPrimitive_def, intervalIntegral.integral_const, sub_zero]
  rw [hprim, map_smul, smul_apply, cross3_self, smul_zero]

/-- On a static qubit Hamiltonian `s ↦ su2Comb pauliGenerators v`, the Banach-algebra Fer step
vanishes identically. -/
theorem ferStep_pauliGenerators_const (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TauCeti.ferStep (fun s ↦ su2Comb pauliGenerators ((fun _ ↦ v) s)) t = 0 := by
  rw [ferStep_su2Comb_eq pauliGenerators continuous_const t, su2FerMap_const, su2Comb_zero]

/-- Non-vanishing of `su2FerMap` at `t = 1 / 2` on the non-commuting linear drive
`s ↦ e₂ + s • e₀`. -/
theorem su2FerMap_noncomm_ne_zero :
    su2FerMap (fun s : ℝ ↦ EuclideanSpace.single 2 1 + s • EuclideanSpace.single 0 1) (1 / 2) ≠
      0 := by
  set h : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ EuclideanSpace.single 2 1 + s • EuclideanSpace.single 0 1
  have hprim : ferPrimitive h (1 / 2) =
      (1 / 2 : ℝ) • EuclideanSpace.single 2 1 + (1 / 8 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [ferPrimitive_def]
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (EuclideanSpace.single 2 1 :
        EuclideanSpace ℝ (Fin 3))) volume 0 (1 / 2) := continuous_const.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun s : ℝ ↦ s • (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 3))) volume 0 (1 / 2) :=
      (continuous_id.smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const, sub_zero,
      intervalIntegral.integral_smul_const, integral_id]
    norm_num
  have hp1 : ferAuxP h (1 / 2) 1 = 1 / 8 := by
    rw [ferAuxP_def, cross3_apply_one, hprim]
    simp [h]
    norm_num
  have hp_ne : ferAuxP h (1 / 2) ≠ 0 := by
    intro hp0
    have h1 : ferAuxP h (1 / 2) 1 = 0 := by
      rw [hp0]
      rfl
    rw [hp1] at h1
    norm_num at h1
  have hf_sq : ‖ferPrimitive h (1 / 2)‖ ^ 2 = 17 / 64 := by
    rw [hprim, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, EuclideanSpace.single]
    norm_num
  have hf_pos : 0 < ‖ferPrimitive h (1 / 2)‖ := by
    rw [norm_pos_iff]
    intro hf0
    rw [hf0, norm_zero] at hf_sq
    norm_num at hf_sq
  have hα_neg : ferAlpha ‖ferPrimitive h (1 / 2)‖ < 0 :=
    ferAlpha_neg_of_pos_of_sq_le hf_pos (by linarith)
  have hinner_neg : inner ℝ (ferAuxP h (1 / 2)) (su2FerMap h (1 / 2)) < 0 := by
    rw [inner_ferAuxP_su2FerMap]
    exact mul_neg_of_neg_of_pos hα_neg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp_ne))
  intro hzero
  rw [hzero, inner_zero_right] at hinner_neg
  exact lt_irrefl 0 hinner_neg

/-- Non-vanishing of the qubit Banach-algebra Fer step `TauCeti.ferStep` at `t = 1 / 2` on the
non-commuting drive `s ↦ (e₂ + s • e₀) · σ`. -/
theorem ferStep_pauliGenerators_noncomm_ne_zero :
    TauCeti.ferStep
      (fun s : ℝ ↦ su2Comb pauliGenerators
        (EuclideanSpace.single 2 1 + s • EuclideanSpace.single 0 1)) (1 / 2) ≠ 0 := by
  have hh : Continuous (fun s : ℝ ↦
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single 0 1) :=
    continuous_const.add (continuous_id.smul continuous_const)
  rw [ferStep_su2Comb_eq pauliGenerators hh (1 / 2), ne_eq, su2Comb_eq_zero_iff pauliGenerators]
  exact su2FerMap_noncomm_ne_zero

end Witnesses

end Papers.arxiv_2610_27979

end
