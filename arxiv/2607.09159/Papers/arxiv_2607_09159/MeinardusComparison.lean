module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2607_09159.MainResults
public import Papers.arxiv_2607_09159.Multipartitions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2607_09159.EtaMomentBounds
import Papers.arxiv_2607_09159.SaddlePoint

/-!
# Meinardus Comparison, Riemann Zeta Special Values, and Non-Vacuity Witnesses

This module formalizes the comparison between Corollary 1.4 and Meinardus's asymptotic formula
for $D(s) = t \zeta(s)$, verifies the exact Riemann zeta special values
$\zeta(0) = -1/2$, $\zeta'(0) = -\frac{1}{2}\log(2\pi)$, $\zeta(2) = \pi^2 / 6$, proves that
matching Meinardus's formula to Corollary 1.4 uniquely determines those values, and supplies
concrete intended-domain non-vacuity checks for the main theorems and corollaries in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2607_09159.meinardusDirichlet`,
  `Papers.arxiv_2607_09159.meinardusParamMain`,
  `Papers.arxiv_2607_09159.meinardusMainTerm`,
  `Papers.arxiv_2607_09159.meinardusMainTerm_eq`,
  `Papers.arxiv_2607_09159.exists_multipartitionCount_meinardus_relError`,
  `Papers.arxiv_2607_09159.multipartitionCount_meinardus_isBigO`: Meinardus's Dirichlet series
  $t \zeta(s)$, parametric and evaluated main terms, exact equality with `murtyMain`, and
  Meinardus's asymptotic formula for $p_t(N)$.
* `Papers.arxiv_2607_09159.riemannZeta_special_values`,
  `Papers.arxiv_2607_09159.zeta_values_of_meinardus_match`: special values of $\zeta(s)$ and
  their unique determination from matching Meinardus's asymptotic to Corollary 1.4.
* `Papers.arxiv_2607_09159.nonvacuity_theorem_1_1_witness`,
  `Papers.arxiv_2607_09159.nonvacuity_theorem_1_2_witness`,
  `Papers.arxiv_2607_09159.nonvacuity_theorem_1_2_atTop_witness`,
  `Papers.arxiv_2607_09159.nonvacuity_corollary_1_3_witness`,
  `Papers.arxiv_2607_09159.nonvacuity_corollary_1_4_witness`,
  `Papers.arxiv_2607_09159.tendsto_multipartitionCount_div_meinardusParamMain`: intended-domain
  non-vacuity witnesses for Theorems 1.1–1.2, Corollaries 1.3–1.4, and the Meinardus comparison.

## Source correspondence

Corresponds to `VERSION-4.tex` (`arXiv:2607.09159`):
* Meinardus comparison and special values of $\zeta(s)$ (lines 178–187):
  `meinardusDirichlet`, `meinardusParamMain`, `meinardusMainTerm`, `meinardusMainTerm_eq`,
  `exists_multipartitionCount_meinardus_relError`, `multipartitionCount_meinardus_isBigO`,
  `riemannZeta_special_values`, `zeta_values_of_meinardus_match`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Real Topology Asymptotics

namespace Papers.arxiv_2607_09159

/-! ### 1. Comparison with Meinardus's formula and special values of `ζ(s)` -/

/-- The Dirichlet series $D(s) = t \zeta(s)$ appearing in Meinardus's formula for $p_t(N)$. -/
noncomputable def meinardusDirichlet (t : ℕ) (s : ℂ) : ℂ :=
  (t : ℂ) * riemannZeta s

/-- Definitional unfolding of `meinardusDirichlet`. -/
theorem meinardusDirichlet_def (t : ℕ) (s : ℂ) :
    meinardusDirichlet t s = (t : ℂ) * riemannZeta s := by
  rfl

/-- Parametric Meinardus main term with real candidate values `(z₀, zp₀, z₂)` substituting for
`(ζ(0), ζ'(0), ζ(2))` and `Γ(2) = 1`. -/
noncomputable def meinardusParamMain (t : ℕ) (z₀ zp₀ z₂ : ℝ) (N : ℕ) : ℝ :=
  Real.exp ((t : ℝ) * zp₀) *
    ((t : ℝ) * 1 * z₂) ^ ((1 - 2 * (t : ℝ) * z₀) / 4) *
    Real.exp (2 * Real.sqrt ((N : ℝ) * t * 1 * z₂)) /
    (Real.sqrt (4 * Real.pi) * (N : ℝ) ^ ((3 - 2 * (t : ℝ) * z₀) / 4))

/-- Definitional unfolding of `meinardusParamMain`. -/
theorem meinardusParamMain_def (t : ℕ) (z₀ zp₀ z₂ : ℝ) (N : ℕ) :
    meinardusParamMain t z₀ zp₀ z₂ N =
      Real.exp ((t : ℝ) * zp₀) *
        ((t : ℝ) * 1 * z₂) ^ ((1 - 2 * (t : ℝ) * z₀) / 4) *
        Real.exp (2 * Real.sqrt ((N : ℝ) * t * 1 * z₂)) /
        (Real.sqrt (4 * Real.pi) * (N : ℝ) ^ ((3 - 2 * (t : ℝ) * z₀) / 4)) := by
  rfl

/-- Positivity of `meinardusParamMain` when `0 < t`, `0 < z₂`, and `0 < N`. -/
theorem meinardusParamMain_pos {t N : ℕ} {z₀ zp₀ z₂ : ℝ}
    (ht : 0 < t) (hz₂ : 0 < z₂) (hN : 0 < N) :
    0 < meinardusParamMain t z₀ zp₀ z₂ N := by
  rw [meinardusParamMain_def]
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  positivity

/-- Exact Meinardus asymptotic main term evaluated at `D(s) = t * riemannZeta s`. -/
noncomputable def meinardusMainTerm (t N : ℕ) : ℝ :=
  Real.exp (deriv (meinardusDirichlet t) 0).re *
    ((t : ℝ) * (Complex.Gamma 2).re * (riemannZeta 2).re) ^
      ((1 - 2 * (meinardusDirichlet t 0).re) / 4) *
    Real.exp (2 * Real.sqrt ((N : ℝ) * t * (Complex.Gamma 2).re * (riemannZeta 2).re)) /
    (Real.sqrt (4 * Real.pi) *
      (N : ℝ) ^ ((3 - 2 * (meinardusDirichlet t 0).re) / 4))

/-- Definitional unfolding of `meinardusMainTerm`. -/
theorem meinardusMainTerm_def (t N : ℕ) :
    meinardusMainTerm t N =
      Real.exp (deriv (meinardusDirichlet t) 0).re *
        ((t : ℝ) * (Complex.Gamma 2).re * (riemannZeta 2).re) ^
          ((1 - 2 * (meinardusDirichlet t 0).re) / 4) *
        Real.exp (2 * Real.sqrt ((N : ℝ) * t * (Complex.Gamma 2).re * (riemannZeta 2).re)) /
        (Real.sqrt (4 * Real.pi) *
          (N : ℝ) ^ ((3 - 2 * (meinardusDirichlet t 0).re) / 4)) := by
  rfl

/-- Exact Riemann zeta special values used in the Meinardus comparison:
`ζ(0) = -1/2`, `ζ'(0) = -(1/2) log(2π)`, and `ζ(2) = π^2 / 6`. -/
theorem riemannZeta_special_values :
    riemannZeta 0 = -(1 / 2 : ℂ) ∧
      deriv riemannZeta 0 = -((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) ∧
      riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  refine ⟨by rw [riemannZeta_zero]; ring, ?_, riemannZeta_two⟩
  rw [deriv_riemannZeta_zero]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_log h2pi_pos.le]
  push_cast
  ring

private lemma meinardusParamMain_exact {t N : ℕ} (ht : 0 < t) :
    meinardusParamMain t (-(1 / 2)) (-(Real.log (2 * Real.pi) / 2)) (Real.pi ^ 2 / 6) N =
      murtyMain t N := by
  rw [meinardusParamMain_def, murtyMain_def]
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have h1 : (1 - 2 * (t : ℝ) * (-(1 / 2))) / 4 = ((t : ℝ) + 1) / 4 := by ring
  have h2 : (3 - 2 * (t : ℝ) * (-(1 / 2))) / 4 = ((t : ℝ) + 3) / 4 := by ring
  have hsqrt_exp : 2 * Real.sqrt ((N : ℝ) * t * 1 * (Real.pi ^ 2 / 6)) =
      (2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t) := by
    rw [mul_one, show (N : ℝ) * t * (Real.pi ^ 2 / 6) =
        ((N : ℝ) * t) * (Real.pi ^ 2 / 6) by ring,
      Real.sqrt_mul (by positivity),
      Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
    ring
  have hpow_pref : Real.exp ((t : ℝ) * -(Real.log (2 * Real.pi) / 2)) *
      ((t : ℝ) * 1 * (Real.pi ^ 2 / 6)) ^ (((t : ℝ) + 1) / 4) / Real.sqrt (4 * Real.pi) =
      ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) / Real.sqrt 2 := by
    have h4pi2 : ((t : ℝ) * 1 * (Real.pi ^ 2 / 6)) = ((t : ℝ) / 24) * (2 * Real.pi) ^ 2 := by
      ring
    have hpow2pi : ((2 * Real.pi) ^ 2) ^ (((t : ℝ) + 1) / 4) =
        (2 * Real.pi) ^ (((t : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hexp_log : Real.exp ((t : ℝ) * -(Real.log (2 * Real.pi) / 2)) =
        (2 * Real.pi) ^ (-(t : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1; ring
    have hsqrt4pi : Real.sqrt (4 * Real.pi) = Real.sqrt 2 * (2 * Real.pi) ^ (1 / 2 : ℝ) := by
      rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.sqrt_mul zero_le_two,
        Real.sqrt_eq_rpow (2 * Real.pi)]
    rw [h4pi2, Real.mul_rpow (by positivity) (by positivity), hpow2pi, hexp_log, hsqrt4pi]
    have hpow_sum : (2 * Real.pi) ^ (-(t : ℝ) / 2) * (2 * Real.pi) ^ (((t : ℝ) + 1) / 2) =
        (2 * Real.pi) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    have hp_ne : (2 * Real.pi) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc (2 * Real.pi) ^ (-(t : ℝ) / 2) *
          (((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) * (2 * Real.pi) ^ (((t : ℝ) + 1) / 2)) /
          (Real.sqrt 2 * (2 * Real.pi) ^ (1 / 2 : ℝ))
        = ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
            ((2 * Real.pi) ^ (-(t : ℝ) / 2) * (2 * Real.pi) ^ (((t : ℝ) + 1) / 2)) /
            (Real.sqrt 2 * (2 * Real.pi) ^ (1 / 2 : ℝ)) := by ring
      _ = ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) * (2 * Real.pi) ^ (1 / 2 : ℝ) /
            (Real.sqrt 2 * (2 * Real.pi) ^ (1 / 2 : ℝ)) := by rw [hpow_sum]
      _ = ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) / Real.sqrt 2 := by field_simp [hp_ne]
  rw [h1, h2, hsqrt_exp]
  calc Real.exp ((t : ℝ) * -(Real.log (2 * Real.pi) / 2)) *
        ((t : ℝ) * 1 * (Real.pi ^ 2 / 6)) ^ (((t : ℝ) + 1) / 4) *
        Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) /
        (Real.sqrt (4 * Real.pi) * (N : ℝ) ^ (((t : ℝ) + 3) / 4))
      = (Real.exp ((t : ℝ) * -(Real.log (2 * Real.pi) / 2)) *
          ((t : ℝ) * 1 * (Real.pi ^ 2 / 6)) ^ (((t : ℝ) + 1) / 4) / Real.sqrt (4 * Real.pi)) *
          Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) /
          (N : ℝ) ^ (((t : ℝ) + 3) / 4) := by ring
    _ = (((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) / Real.sqrt 2) *
          Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) /
          (N : ℝ) ^ (((t : ℝ) + 3) / 4) := by rw [hpow_pref]
    _ = ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
          Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt ((N : ℝ) * t)) /
          (Real.sqrt 2 * (N : ℝ) ^ (((t : ℝ) + 3) / 4)) := by ring

/-- Identity between `meinardusMainTerm t N` and `murtyMain t N` for all `0 < t`. -/
theorem meinardusMainTerm_eq {t : ℕ} (ht : 0 < t) (N : ℕ) :
    meinardusMainTerm t N = murtyMain t N := by
  have hdiff : DifferentiableAt ℂ riemannZeta 0 := differentiableAt_riemannZeta (by norm_num)
  obtain ⟨hz0, hzp0, hz2⟩ := riemannZeta_special_values
  have hD0 : (meinardusDirichlet t 0).re = (t : ℝ) * (-(1 / 2)) := by
    rw [meinardusDirichlet_def, hz0]
    have hc : (t : ℂ) * -(1 / 2 : ℂ) = (((t : ℝ) * -(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_re]
  have hDp0 : (deriv (meinardusDirichlet t) 0).re = (t : ℝ) * -(Real.log (2 * Real.pi) / 2) := by
    have hfun : meinardusDirichlet t = fun s : ℂ ↦ (t : ℂ) * riemannZeta s := funext fun s ↦ rfl
    rw [hfun, deriv_const_mul (t : ℂ) hdiff, hzp0]
    have hc : (t : ℂ) * -((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) =
        (((t : ℝ) * -(Real.log (2 * Real.pi) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  have hG2 : (Complex.Gamma 2).re = 1 := by
    have hg : Complex.Gamma 2 = (1 : ℂ) := by
      rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num
    rw [hg, Complex.one_re]
  have hz2_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [hz2]
    have hc : (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_re]
  rw [meinardusMainTerm_def, hD0, hDp0, hG2, hz2_re, ← mul_assoc (2 : ℝ),
    ← meinardusParamMain_def]
  exact meinardusParamMain_exact ht

/-- Meinardus's asymptotic formula for $p_t(N)$ with $D(s) = t\zeta(s)$ in relative-error form for
fixed $t \ge 1$. -/
theorem exists_multipartitionCount_meinardus_relError {t : ℕ} (ht : 0 < t) :
    ∃ K > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N →
      |(multipartitionCount t N : ℝ) / meinardusMainTerm t N - 1| ≤
        K * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  simpa only [meinardusMainTerm_eq ht] using exists_multipartitionCount_fixed_relError ht

/-- `Asymptotics.IsBigO` formulation of Meinardus's asymptotic formula for fixed `t ≥ 1`. -/
theorem multipartitionCount_meinardus_isBigO {t : ℕ} (ht : 0 < t) :
    (fun N : ℕ ↦ (multipartitionCount t N : ℝ) / meinardusMainTerm t N - 1)
      =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
  simpa only [meinardusMainTerm_eq ht] using multipartitionCount_fixed_isBigO ht

/-- Uniqueness of the special values `ζ(2) = π^2 / 6`, `ζ(0) = -1/2`, and
`ζ'(0) = -(1/2) log(2π)` obtained by matching the parametric Meinardus formula to Murty's
asymptotic as `N → ∞` for a fixed `t ≥ 1`. -/
theorem zeta_values_of_meinardus_match {t : ℕ} (ht : 0 < t) {z₀ zp₀ z₂ : ℝ} (hz₂ : 0 < z₂)
    (hmatch : Filter.Tendsto
      (fun N : ℕ ↦ (multipartitionCount t N : ℝ) / meinardusParamMain t z₀ zp₀ z₂ N)
      Filter.atTop (𝓝 1)) :
    z₂ = Real.pi ^ 2 / 6 ∧ z₀ = -(1 / 2) ∧ zp₀ = -(1 / 2) * Real.log (2 * Real.pi) := by
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hmurty_lim : Filter.Tendsto
      (fun N : ℕ ↦ (multipartitionCount t N : ℝ) / murtyMain t N) Filter.atTop (𝓝 1) := by
    obtain ⟨K, _, hK⟩ := exists_multipartitionCount_fixed_relError ht
    have hrpow0 : Filter.Tendsto (fun N : ℕ ↦ K * (N : ℝ) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hrpow0
    have hrpow_neg0 : Filter.Tendsto (fun N : ℕ ↦ -(K * (N : ℝ) ^ (-(1 / 2 : ℝ))))
        Filter.atTop (𝓝 0) := by
      simpa only [neg_zero] using hrpow0.neg
    have hsub0 : Filter.Tendsto
        (fun N : ℕ ↦ (multipartitionCount t N : ℝ) / murtyMain t N - 1) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hrpow_neg0 hrpow0
        (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (abs_le.mp (hK hN)).1⟩)
        (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (abs_le.mp (hK hN)).2⟩)
    simpa only [sub_add_cancel, zero_add] using hsub0.add_const 1
  have hratio_lim : Filter.Tendsto
      (fun N : ℕ ↦ meinardusParamMain t z₀ zp₀ z₂ N / murtyMain t N) Filter.atTop (𝓝 1) := by
    have hdiv := hmurty_lim.div hmatch one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    rw [Pi.div_apply]
    have hpt_ne : (multipartitionCount t N : ℝ) ≠ 0 := by
      exact_mod_cast (multipartitionCount_pos ht N).ne'
    have hm_ne : murtyMain t N ≠ 0 := (murtyMain_pos ht hN).ne'
    have hp_ne : meinardusParamMain t z₀ zp₀ z₂ N ≠ 0 :=
      (meinardusParamMain_pos ht hz₂ hN).ne'
    field_simp [hpt_ne, hm_ne, hp_ne]
  have hlog_lim : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (meinardusParamMain t z₀ zp₀ z₂ N / murtyMain t N))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_lim
  let A : ℝ := 2 * Real.sqrt ((t : ℝ) * z₂) - (2 * Real.pi / Real.sqrt 6) * Real.sqrt t
  let B : ℝ := ((t : ℝ) + 3) / 4 - (3 - 2 * (t : ℝ) * z₀) / 4
  let C : ℝ := (t : ℝ) * zp₀ + ((1 - 2 * (t : ℝ) * z₀) / 4) * Real.log ((t : ℝ) * 1 * z₂) -
    Real.log (Real.sqrt (4 * Real.pi)) -
    ((((t : ℝ) + 1) / 4) * Real.log ((t : ℝ) / 24) - Real.log (Real.sqrt 2))
  have hlog_eq : ∀ {N : ℕ}, 1 ≤ N →
      Real.log (meinardusParamMain t z₀ zp₀ z₂ N / murtyMain t N) =
        A * Real.sqrt N + B * Real.log N + C := by
    intro N hN
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
    rw [Real.log_div (meinardusParamMain_pos ht hz₂ hN).ne' (murtyMain_pos ht hN).ne']
    have hl1 : Real.log (meinardusParamMain t z₀ zp₀ z₂ N) =
        (t : ℝ) * zp₀ + ((1 - 2 * (t : ℝ) * z₀) / 4) * Real.log ((t : ℝ) * 1 * z₂) +
          2 * Real.sqrt ((t : ℝ) * z₂) * Real.sqrt N -
          (Real.log (Real.sqrt (4 * Real.pi)) + ((3 - 2 * (t : ℝ) * z₀) / 4) * Real.log N) := by
      rw [meinardusParamMain_def,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_exp, Real.log_rpow (by positivity), Real.log_rpow hN_pos]
      have hsq : Real.sqrt ((N : ℝ) * t * 1 * z₂) = Real.sqrt ((t : ℝ) * z₂) * Real.sqrt N := by
        rw [show (N : ℝ) * t * 1 * z₂ = ((t : ℝ) * z₂) * N by ring,
          Real.sqrt_mul (by positivity)]
      rw [hsq]
      ring
    have hl2 : Real.log (murtyMain t N) =
        (((t : ℝ) + 1) / 4) * Real.log ((t : ℝ) / 24) +
          (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt N -
          (Real.log (Real.sqrt 2) + (((t : ℝ) + 3) / 4) * Real.log N) := by
      rw [murtyMain_def,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_rpow (by positivity), Real.log_rpow hN_pos]
      have hsq : Real.sqrt ((N : ℝ) * t) = Real.sqrt t * Real.sqrt N := by
        rw [mul_comm, Real.sqrt_mul ht_pos.le]
      rw [hsq]
      ring
    rw [hl1, hl2]
    dsimp [A, B, C]
    ring
  have hsqrt_inf : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt N) Filter.atTop Filter.atTop := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hA_zero : A = 0 := by
    have hdiv_sqrt : Filter.Tendsto
        (fun N : ℕ ↦ (A * Real.sqrt N + B * Real.log N + C) / Real.sqrt N)
        Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto
          (fun N : ℕ ↦ Real.log (meinardusParamMain t z₀ zp₀ z₂ N / murtyMain t N) / Real.sqrt N)
          Filter.atTop (𝓝 0) := by
        simpa only [zero_div] using hlog_lim.div_atTop hsqrt_inf
      refine h0.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      rw [hlog_eq hN]
    have hlog_div : Filter.Tendsto (fun N : ℕ ↦ Real.log N / Real.sqrt N) Filter.atTop (𝓝 0) := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      simpa only [Function.comp_def, Real.sqrt_eq_rpow] using ho.comp tendsto_natCast_atTop_atTop
    have hC_div : Filter.Tendsto (fun N : ℕ ↦ C / Real.sqrt N) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_inf
    have hlim_A : Filter.Tendsto
        (fun N : ℕ ↦ (A * Real.sqrt N + B * Real.log N + C) / Real.sqrt N)
        Filter.atTop (𝓝 A) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ A + B * (Real.log N / Real.sqrt N) + C / Real.sqrt N)
          Filter.atTop (𝓝 (A + B * 0 + 0)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_div)).add hC_div
      rw [mul_zero, add_zero, add_zero] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      have hs_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
      field_simp [hs_ne]
    exact tendsto_nhds_unique hlim_A hdiv_sqrt
  have hz₂_eq : z₂ = Real.pi ^ 2 / 6 := by
    have hsq_eq : 2 * Real.sqrt ((t : ℝ) * z₂) = (2 * Real.pi / Real.sqrt 6) * Real.sqrt t := by
      dsimp [A] at hA_zero; linarith
    have hsq := congrArg (· ^ 2) hsq_eq
    simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ) * z₂),
      Real.sq_sqrt ht_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hsq
    field_simp [ht_pos.ne'] at hsq ⊢
    linarith
  have hB_zero : B = 0 := by
    have hlog_inf : Filter.Tendsto (fun N : ℕ ↦ Real.log N) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv_log : Filter.Tendsto (fun N : ℕ ↦ (B * Real.log N + C) / Real.log N)
        Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto
          (fun N : ℕ ↦ Real.log (meinardusParamMain t z₀ zp₀ z₂ N / murtyMain t N) / Real.log N)
          Filter.atTop (𝓝 0) := by
        simpa only [zero_div] using hlog_lim.div_atTop hlog_inf
      refine h0.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      rw [hlog_eq hN, hA_zero, zero_mul, zero_add]
    have hC_div : Filter.Tendsto (fun N : ℕ ↦ C / Real.log N) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_inf
    have hlim_B : Filter.Tendsto (fun N : ℕ ↦ (B * Real.log N + C) / Real.log N)
        Filter.atTop (𝓝 B) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ B + C / Real.log N) Filter.atTop (𝓝 (B + 0)) :=
        tendsto_const_nhds.add hC_div
      rw [add_zero] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
      have hl_ne : Real.log N ≠ 0 := by
        have h1N : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        exact (Real.log_pos h1N).ne'
      field_simp [hl_ne]
    exact tendsto_nhds_unique hlim_B hdiv_log
  have hz₀_eq : z₀ = -(1 / 2) := by
    have hB' : (t : ℝ) * (1 + 2 * z₀) = 0 := by
      dsimp [B] at hB_zero; linarith
    rcases mul_eq_zero.mp hB' with ht0 | hz
    · exact False.elim (ht_pos.ne' ht0)
    · linarith
  have hC_zero : C = 0 := by
    have hC_lim : Filter.Tendsto (fun _ : ℕ ↦ C) Filter.atTop (𝓝 0) := by
      refine hlog_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      rw [hlog_eq hN, hA_zero, hB_zero, zero_mul, zero_mul, zero_add, zero_add]
    exact tendsto_nhds_unique tendsto_const_nhds hC_lim
  have hzp₀_eq : zp₀ = -(1 / 2) * Real.log (2 * Real.pi) := by
    dsimp [C] at hC_zero
    rw [hz₂_eq, hz₀_eq] at hC_zero
    have h1 : (1 - 2 * (t : ℝ) * -(1 / 2)) / 4 = ((t : ℝ) + 1) / 4 := by ring
    have h2 : (t : ℝ) * 1 * (Real.pi ^ 2 / 6) = ((t : ℝ) / 24) * (2 * Real.pi) ^ 2 := by ring
    have h3 : Real.log (((t : ℝ) / 24) * (2 * Real.pi) ^ 2) =
        Real.log ((t : ℝ) / 24) + 2 * Real.log (2 * Real.pi) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    have h4 : Real.log (Real.sqrt (4 * Real.pi)) - Real.log (Real.sqrt 2) =
        (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
      rw [← Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne'
          (Real.sqrt_pos.mpr (by norm_num)).ne',
        ← Real.sqrt_div (by positivity),
        show 4 * Real.pi / 2 = 2 * Real.pi by ring, Real.sqrt_eq_rpow,
        Real.log_rpow (by positivity)]
    rw [h1, h2, h3] at hC_zero
    have hC' : (t : ℝ) * (zp₀ + (1 / 2) * Real.log (2 * Real.pi)) = 0 := by linarith
    rcases mul_eq_zero.mp hC' with ht0 | hz
    · exact False.elim (ht_pos.ne' ht0)
    · linarith
  exact ⟨hz₂_eq, hz₀_eq, hzp₀_eq⟩

/-! ### 2. Joint intended-domain non-vacuity checks -/

/-- Non-vacuity witness for the saddle-point asymptotic on `(t, N) = (2, 3)` (`p_2(3) = 10`). -/
theorem nonvacuity_theorem_1_1_witness :
    ∃ C > (0 : ℝ), 0 < (2 : ℕ) ∧ (2 : ℕ) < 3 ∧
      multipartitionCount 2 3 = 10 ∧
      0 < saddlePoint 2 3 ∧ saddlePoint 2 3 < 9 / 50 ∧
      |(multipartitionCount 2 3 : ℝ) /
          ((saddlePoint 2 3) ^ ((3 : ℝ) / 2) *
            Real.exp (2 * Real.pi * shiftedWeight 2 3 * saddlePoint 2 3) *
            (aCoeff 2 (Complex.I * saddlePoint 2 3)).re /
            Real.sqrt ((2 : ℝ) * (mu 2 (Complex.I * saddlePoint 2 3)).re)) - 1| ≤
        C * (saddlePoint 2 3 / (2 : ℝ)) := by
  obtain ⟨C, hC, hrel⟩ := exists_multipartitionCount_saddlePoint_relError
  exact ⟨C, hC, by omega, by omega, multipartitionCount_two_three,
    saddlePoint_pos (by omega) (by omega), saddlePoint_lt_nine_fiftieths (by omega) (by omega),
    hrel (by omega) (by omega)⟩

/-- Non-vacuity witness for the explicit asymptotic of `p_t(N)` on `ε = 1 / 2`, `C₀ = 1`,
`(t, N) = (1, 4)`. -/
theorem nonvacuity_theorem_1_2_witness :
    ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ),
      0 < (1 : ℕ) ∧ (1 : ℕ) < 4 ∧
      ((1 : ℕ) : ℝ) ≤ 1 * ((4 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) ∧
      ∃ E₁ E₂ : ℝ,
        |E₁| ≤ K₁ * (((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt 4) ∧
        |E₂| ≤ K₂ / Real.sqrt ((4 : ℝ) * 1) ∧
        (multipartitionCount 1 4 : ℝ) = multipartitionMain 1 4 * Real.exp E₁ * (1 + E₂) := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hasym⟩ :=
    exists_multipartitionCount_asymptotic_of_lt (ε := 1 / 2) (C₀ := 1) (by norm_num) one_pos
  have hcond : ((1 : ℕ) : ℝ) ≤ 1 * ((4 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) := by norm_num
  obtain ⟨E₁, E₂, hE₁, hE₂, heq⟩ := hasym (t := 1) (N := 4) Nat.one_pos (by omega) hcond
  refine ⟨K₁, hK₁, K₂, hK₂, Nat.one_pos, by omega, hcond, E₁, E₂, ?_, ?_, heq⟩
  · simpa using hE₁
  · simpa using hE₂

/-- Non-vacuity witness for Rademacher's asymptotic for `p(N)` at `N = 1`. -/
theorem nonvacuity_corollary_1_3_witness :
    ∃ K > (0 : ℝ),
      |(Fintype.card (Nat.Partition 1) : ℝ) / rademacherMain 1 - 1| ≤
        K * (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hrel⟩ := exists_partition_rademacher_relError
  exact ⟨K, hK, by simpa using hrel le_rfl⟩

/-- Non-vacuity witness for the large-`N` asymptotic of `p_t(N)`
(`ε = 1 / 2`, `C₀ = 1`, `t = 1`). -/
theorem nonvacuity_theorem_1_2_atTop_witness :
    ∃ N₀ : ℕ, ∃ K₁ > (0 : ℝ), ∃ K₂ > (0 : ℝ), ∃ N ≥ N₀,
      ((1 : ℕ) : ℝ) ≤ 1 * (N : ℝ) ^ (1 - (1 / 2 : ℝ)) ∧
      ∃ E₁ E₂ : ℝ,
        |E₁| ≤ K₁ * (((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) ∧
        |E₂| ≤ K₂ / Real.sqrt ((N : ℝ) * 1) ∧
        (multipartitionCount 1 N : ℝ) = multipartitionMain 1 N * Real.exp E₁ * (1 + E₂) := by
  obtain ⟨N₀, K₁, hK₁, K₂, hK₂, hasym⟩ :=
    exists_multipartitionCount_asymptotic (ε := 1 / 2) (C₀ := 1) (by norm_num) one_pos
  let N : ℕ := max N₀ 1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 1
  have hcond : ((1 : ℕ) : ℝ) ≤ 1 * (N : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
    have hpow := Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
    simpa using hpow
  obtain ⟨E₁, E₂, hE₁, hE₂, heq⟩ := hasym (le_max_left N₀ 1) Nat.one_pos hcond
  refine ⟨N₀, K₁, hK₁, K₂, hK₂, N, le_max_left N₀ 1, hcond, E₁, E₂, hE₁, ?_, heq⟩
  simpa [N] using hE₂

/-- Non-vacuity witness for Murty's asymptotic for `p_t(N)` at `(t, N) = (2, 3)`. -/
theorem nonvacuity_corollary_1_4_witness :
    ∃ K > (0 : ℝ),
      |(multipartitionCount 2 3 : ℝ) / murtyMain 2 3 - 1| ≤
        K * (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hrel⟩ := exists_multipartitionCount_fixed_relError (t := 2) (by omega)
  have h := hrel (N := 3) (by omega)
  norm_num at h
  exact ⟨K, hK, h⟩

/-- Non-vacuity witness for Meinardus's asymptotic for `p_t(N)` at `(t, N) = (2, 3)`. -/
theorem nonvacuity_meinardus_witness :
    ∃ K > (0 : ℝ),
      |(multipartitionCount 2 3 : ℝ) / meinardusMainTerm 2 3 - 1| ≤
        K * (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hrel⟩ := exists_multipartitionCount_meinardus_relError (t := 2) (by omega)
  have h := hrel (N := 3) (by omega)
  norm_num at h
  exact ⟨K, hK, h⟩

/-- Inhabitation of `zeta_values_of_meinardus_match`'s hypothesis at the true Riemann zeta special
values for every fixed `t ≥ 1`. -/
theorem tendsto_multipartitionCount_div_meinardusParamMain {t : ℕ} (ht : 0 < t) :
    Filter.Tendsto
      (fun N : ℕ ↦ (multipartitionCount t N : ℝ) /
        meinardusParamMain t (-(1 / 2)) (-(1 / 2) * Real.log (2 * Real.pi)) (Real.pi ^ 2 / 6) N)
      Filter.atTop (𝓝 1) := by
  obtain ⟨K, _, hK⟩ := exists_multipartitionCount_fixed_relError ht
  have hrpow0 : Filter.Tendsto (fun N : ℕ ↦ K * (N : ℝ) ^ (-(1 / 2 : ℝ)))
      Filter.atTop (𝓝 (K * 0)) :=
    tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hrpow0
  have hrpow_neg0 : Filter.Tendsto (fun N : ℕ ↦ -(K * (N : ℝ) ^ (-(1 / 2 : ℝ))))
      Filter.atTop (𝓝 0) := by
    simpa only [neg_zero] using hrpow0.neg
  have hsub0 : Filter.Tendsto
      (fun N : ℕ ↦ (multipartitionCount t N : ℝ) / murtyMain t N - 1) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hrpow_neg0 hrpow0
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (abs_le.mp (hK hN)).1⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (abs_le.mp (hK hN)).2⟩)
  have hmurty : Filter.Tendsto
      (fun N : ℕ ↦ (multipartitionCount t N : ℝ) / murtyMain t N) Filter.atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hsub0.add_const 1
  refine hmurty.congr fun N ↦ ?_
  have hmatch :
      meinardusParamMain t (-(1 / 2)) (-(1 / 2) * Real.log (2 * Real.pi)) (Real.pi ^ 2 / 6) N =
        murtyMain t N := by
    rw [show -(1 / 2 : ℝ) * Real.log (2 * Real.pi) = -(Real.log (2 * Real.pi) / 2) by ring]
    exact meinardusParamMain_exact ht
  rw [hmatch]

end Papers.arxiv_2607_09159
