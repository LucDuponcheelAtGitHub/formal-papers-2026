/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and wander from
   Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the
   Fermat-Wiles theorem", arXiv:2610.37723, https://arxiv.org/abs/2610.37723. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CriticalLineMoments.BalasubramanianMoment
public import PaperLib.NumberTheory.CriticalLineMoments.SecondMomentOmega
public import Mathlib.NumberTheory.FLT.Basic
public import Papers.arxiv_2610_37723.JacobsLadder

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Hardy–Littlewood Evolution, Formulas 1–4, and the First $\zeta$-Functional

This module formalizes Section 3 (together with eqs. (2.6) and (2.13) of Property 2) of Jan
Moser's preprint `arXiv:2610.37723` (`JL83.tex`) without extra paper-level assumptions on
canonical `Mathlib` and `PaperLib` carriers (`RiemannZeta.zetaMeanSq`,
`RiemannZeta.jacobsLadder`, `RiemannZeta.jacobsLadderRevIter`,
`RiemannZeta.riemannZeta_balasubramanian_secondMoment`, `RiemannZeta.good_secondMoment_omega`, and
`FermatLastTheorem`).

## Main declarations

* `Papers.arxiv_2610_37723.hardyLittlewood_1918_asymp`,
  `Papers.arxiv_2610_37723.not_littlewood_1922_omitted_euler_term`,
  `Papers.arxiv_2610_37723.ingham_1926_secondMoment`,
  `Papers.arxiv_2610_37723.titchmarsh_1934_secondMoment`,
  `Papers.arxiv_2610_37723.balasubramanian_1978_secondMoment`,
  `Papers.arxiv_2610_37723.hardyLittlewoodRemainder`,
  `Papers.arxiv_2610_37723.good_1977_secondMoment_omega`: Section 3.1 evolution eqs.
  (3.1)–(3.6) and Formula 1 (`mydef91`).
* `Papers.arxiv_2610_37723.formula2_almost_exact_representation`,
  `Papers.arxiv_2610_37723.formula3_complementary_primeCounting`,
  `Papers.arxiv_2610_37723.formula3_jacobsLadder_add_primeCounting`,
  `Papers.arxiv_2610_37723.riemannZeta_eq_exp_integral_primeCounting`,
  `Papers.arxiv_2610_37723.eq_3_20_of_remainder_isBigO`,
  `Papers.arxiv_2610_37723.eq_3_21_corrected`,
  `Papers.arxiv_2610_37723.not_eq_3_21_printed_sign`,
  `Papers.arxiv_2610_37723.almostLinearIncrements_of_remainder_isBigO`,
  `Papers.arxiv_2610_37723.formula4_almostLinearIncrements`: Formulas 2–4 (`mydef92`–`mydef94`,
  eqs. (3.12)–(3.21)), Titchmarsh's prime-counting Euler-integral representation (eq. (3.16)),
  and almost linear increments (eq. (2.6)).
* `Papers.arxiv_2610_37723.revIter_piece_integral_isEquivalent`,
  `Papers.arxiv_2610_37723.revIter_piece_integral_isEquivalent_base`,
  `Papers.arxiv_2610_37723.jacobsLadder_property2_asymptotic_equal`: Property 2 asymptotic
  equality of integral increments (`mydef82`, eq. (2.13)).
* `Papers.arxiv_2610_37723.eq_3_22_first_zeta_functional`,
  `Papers.arxiv_2610_37723.fermatRational`,
  `Papers.arxiv_2610_37723.FirstZetaFermatWilesCondition`,
  `Papers.arxiv_2610_37723.eq_3_23_first_zeta_fermatWiles_equiv`: first $\zeta$-functional and
  $\zeta$-equivalent of Fermat's Last Theorem (eqs. (3.22)–(3.23)).

## Source correspondence

* Section 2 (eq. (2.6) and Property 2 eq. (2.13)) and Section 3 (eqs. (3.1)–(3.23),
  Formulas 1–4 `mydef91`–`mydef94`).

## Formalization notes

* Equation (3.2) (`JL83.tex:468`): Littlewood's formula omits the $-2cT$ linear term (as noted by
  the author in the immediately following Remark); `not_littlewood_1922_omitted_euler_term`
  formally disproves the displayed formula as written.
* Equation (3.21) (`JL83.tex:603`): sign slip writing $-(c - \ln 2\pi)\overset{r-1}{T}$ instead
  of $+(c - \ln 2\pi)\overset{r-1}{T}$; `not_eq_3_21_printed_sign` disproves the printed sign,
  and `eq_3_21_corrected` establishes the corrected identity matching Formula 2 (3.12).
-/

open Asymptotics Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_37723

public section

private lemma intervalIntegrable_zetaCriticalNormSq' (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      volume a b :=
  RiemannZeta.continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable a b

private lemma isEquivalent_const_mul' {u v : ℝ → ℝ} {l : Filter ℝ} (c : ℝ)
    (h : u ~[l] v) :
    (fun T : ℝ ↦ c * u T) ~[l] (fun T : ℝ ↦ c * v T) :=
  Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl h

private lemma isBigO_rpow_comp_of_isEquivalent_id {f : ℝ → ℝ}
    (hf : f ~[atTop] fun T : ℝ ↦ T) (θ : ℝ) :
    (fun T : ℝ ↦ f T ^ θ) =O[atTop] fun T : ℝ ↦ T ^ θ := by
  have hdiv : Tendsto (fun T : ℝ ↦ f T / T) atTop (nhds 1) :=
    tendsto_div_id_of_isEquivalent_id hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨max (2 ^ θ) ((1 / 2 : ℝ) ^ θ), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hdiv.eventually
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with
    T hT hratio
  have hlo : (1 / 2 : ℝ) * T ≤ f T := (le_div_iff₀ hT).mp hratio.1.le
  have hhi : f T ≤ 2 * T := (div_le_iff₀ hT).mp hratio.2.le
  have hf_pos : 0 < f T := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hf_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)]
  rcases le_total 0 θ with hθ | hθ
  · calc
      f T ^ θ ≤ (2 * T) ^ θ := Real.rpow_le_rpow hf_pos.le hhi hθ
      _ = 2 ^ θ * T ^ θ := Real.mul_rpow (by norm_num) hT.le
      _ ≤ max (2 ^ θ) ((1 / 2 : ℝ) ^ θ) * T ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT.le _)
  · calc
      f T ^ θ ≤ ((1 / 2 : ℝ) * T) ^ θ :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlo hθ
      _ = (1 / 2 : ℝ) ^ θ * T ^ θ := Real.mul_rpow (by norm_num) hT.le
      _ ≤ max (2 ^ θ) ((1 / 2 : ℝ) ^ θ) * T ^ θ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT.le _)

private lemma log_div_id_isLittleO_one :
    (fun T : ℝ ↦ Real.log T / T) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
  have h2 : (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) / T) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]
    refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hT, Real.rpow_one]
  have hratio : (fun T : ℝ ↦ Real.log T / T) =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) / T := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [h1 (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (1 : ℝ)] with T hT hT1
    have hTpos : 0 < T := zero_lt_one.trans_le hT1
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hT1) hTpos.le),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hTpos.le _) hTpos.le), one_mul]
    rw [Real.norm_of_nonneg (Real.log_nonneg hT1),
      Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _), one_mul] at hT
    exact div_le_div_of_nonneg_right hT hTpos.le
  exact hratio.trans_isLittleO h2

private lemma log_div_id_isBigO_rpow_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) :
    (fun T : ℝ ↦ Real.log T / T) =O[atTop] fun T : ℝ ↦ T ^ θ := by
  have h1_rpow : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun T : ℝ ↦ T ^ θ := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
    rw [Real.norm_of_nonneg zero_le_one,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hT1).le _), one_mul]
    exact Real.one_le_rpow hT1 hθ
  exact log_div_id_isLittleO_one.isBigO.trans h1_rpow

/-! ### 1. Section 3: Evolution of the Hardy–Littlewood integral and Formulas 1–4 -/

/-- Equation (3.1): Hardy–Littlewood (1918) second-moment asymptotic
$\int_0^T \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt \sim T \ln T$ as $T \to \infty$. -/
theorem hardyLittlewood_1918_asymp :
    RiemannZeta.zetaMeanSq ~[atTop] fun T : ℝ ↦ T * Real.log T :=
  RiemannZeta.zetaMeanSq_isEquivalent

/-- Erratum for Equation (3.2) (`JL83.tex:468`): because Littlewood's historical formula omitted
the $-2cT$ term (noted in the author's Remark at `JL83.tex:476`), it is false for every
exponent $\frac{1}{4} + \delta < 1$. -/
theorem not_littlewood_1922_omitted_euler_term {δ : ℝ} (hδ : δ < 3 / 4) :
    ¬ ((fun T : ℝ ↦
        RiemannZeta.zetaMeanSq T - (T * Real.log T - (1 + Real.log (2 * Real.pi)) * T)) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 4 : ℝ) + δ)) := by
  intro hO
  have hIng := RiemannZeta.hardyLittlewood_ingham_secondMoment
  have hdiff_id : ∀ T : ℝ,
      (RiemannZeta.zetaMeanSq T - (T * Real.log T - (1 + Real.log (2 * Real.pi)) * T)) -
        (RiemannZeta.zetaMeanSq T - RiemannZeta.hardyLittlewoodMain T) =
      2 * Real.eulerMascheroniConstant * T := by
    intro T
    rw [RiemannZeta.hardyLittlewoodMain_def]
    ring
  have hIng_dom : (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T) =o[atTop] fun T : ℝ ↦ T := by
    have hlog := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    have h1 : (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T) =o[atTop]
        fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) :=
      (isBigO_refl (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) atTop).mul_isLittleO hlog
    have h2 : (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ)) =o[atTop] fun T : ℝ ↦ T := by
      refine isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
        exact absurd h0 hT.ne'
      · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [← Real.rpow_add hT, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num,
          show -(1 / 4 : ℝ) = (3 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub hT, Real.rpow_one]
    exact h1.trans h2
  have hO_dom : (fun T : ℝ ↦ T ^ ((1 / 4 : ℝ) + δ)) =o[atTop] fun T : ℝ ↦ T := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
      exact absurd h0 hT.ne'
    · refine (tendsto_rpow_neg_atTop (by linarith : 0 < 3 / 4 - δ)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [show -(3 / 4 - δ) = (1 / 4 + δ) - 1 by ring, Real.rpow_sub hT, Real.rpow_one]
  have hcomb : (fun T : ℝ ↦ 2 * Real.eulerMascheroniConstant * T) =o[atTop] fun T : ℝ ↦ T := by
    have hsub := (hO.trans_isLittleO hO_dom).sub (hIng.trans_isLittleO hIng_dom)
    exact hsub.congr' (Eventually.of_forall hdiff_id) (EventuallyEq.refl _ _)
  have hc_pos : 0 < 2 * Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  obtain ⟨T, hTb, hT_pos⟩ :=
    ((hcomb.bound (half_pos hc_pos)).and (eventually_gt_atTop (0 : ℝ))).exists
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hT_pos.le,
    abs_of_pos (mul_pos hc_pos hT_pos)] at hTb
  nlinarith

/-- Equation (3.3): Ingham's formula (1926),
$\int_0^T \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt =
T \ln T - (1 + \ln 2\pi - 2c) T + \mathcal{O}(T^{1/2 + \delta})$ for every $\delta > 0$. -/
theorem ingham_1926_secondMoment {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
        RiemannZeta.zetaMeanSq T -
          (T * Real.log T - (1 + Real.log (2 * Real.pi) - 2 * Real.eulerMascheroniConstant) * T))
      =O[atTop] fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + δ) := by
  have hIng := RiemannZeta.hardyLittlewood_ingham_secondMoment
  have hlog : (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 2 : ℝ) + δ) := by
    have h1 := (isBigO_refl (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) atTop).mul_isLittleO
      (isLittleO_log_rpow_atTop hδ)
    refine h1.isBigO.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (Real.rpow_add hT _ _).symm
  refine (hIng.trans hlog).congr' ?_ (EventuallyEq.refl _ _)
  refine Eventually.of_forall fun T ↦ ?_
  dsimp only
  rw [RiemannZeta.hardyLittlewoodMain_def]
  ring

/-- Equation (3.4), Titchmarsh's exponent $5/12 + \delta$. -/
theorem titchmarsh_1934_secondMoment {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦ RiemannZeta.zetaMeanSq T - RiemannZeta.hardyLittlewoodMain T) =O[atTop]
      fun T : ℝ ↦ T ^ ((5 / 12 : ℝ) + δ) :=
  RiemannZeta.zetaMeanSq_sub_hardyLittlewoodMain_isBigO_of_ge (by norm_num) hδ

/-- Equation (3.4), Balasubramanian's exponent $1/3 + \delta$. -/
theorem balasubramanian_1978_secondMoment {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦ RiemannZeta.zetaMeanSq T - RiemannZeta.hardyLittlewoodMain T) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) :=
  RiemannZeta.riemannZeta_balasubramanian_secondMoment hδ

/-- **Formula 1** (`mydef91`, eq. (3.5)): the Hardy–Littlewood–Ingham remainder term
$R(T) := \int_0^T \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt -
(T \ln T - (1 + \ln 2\pi - 2c) T)$. -/
noncomputable def hardyLittlewoodRemainder (T : ℝ) : ℝ :=
  RiemannZeta.zetaMeanSq T - RiemannZeta.hardyLittlewoodMain T

/-- Defining formula for `hardyLittlewoodRemainder`. -/
theorem hardyLittlewoodRemainder_def (T : ℝ) :
    hardyLittlewoodRemainder T = RiemannZeta.zetaMeanSq T - RiemannZeta.hardyLittlewoodMain T := by
  rw [hardyLittlewoodRemainder]

/-- Equation (3.5): Hardy–Littlewood–Ingham identity with remainder `hardyLittlewoodRemainder`. -/
theorem zetaMeanSq_eq_hardyLittlewoodMain_add_remainder (T : ℝ) :
    RiemannZeta.zetaMeanSq T =
      T * Real.log T - (1 + Real.log (2 * Real.pi) - 2 * Real.eulerMascheroniConstant) * T +
        hardyLittlewoodRemainder T := by
  rw [hardyLittlewoodRemainder_def, RiemannZeta.hardyLittlewoodMain_def]
  ring

/-- Equation (3.6): Good's (1977) $\Omega$-theorem $R(T) = \Omega(T^{1/4})$ as $T \to \infty$
(i.e., `hardyLittlewoodRemainder` is not $o(T^{1/4})$). -/
theorem good_1977_secondMoment_omega :
    ¬ (hardyLittlewoodRemainder =o[atTop] fun T : ℝ ↦ T ^ (1 / 4 : ℝ)) := by
  intro hlo
  apply RiemannZeta.good_secondMoment_omega
  exact hlo.congr' (Eventually.of_forall hardyLittlewoodRemainder_def) (EventuallyEq.refl _ _)

/-- Explicit frequency witness form of eq. (3.6): there exists $c > 0$ such that
$|R(T)| \ge c T^{1/4}$ for arbitrarily large $T$. -/
theorem good_1977_secondMoment_omega_exists :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ T : ℝ in atTop, c * T ^ (1 / 4 : ℝ) ≤ |hardyLittlewoodRemainder T| := by
  obtain ⟨c, hc_pos, hfreq⟩ :=
    RiemannZeta.exists_pos_frequently_le_abs_zetaMeanSq_sub_hardyLittlewoodMain
  refine ⟨c, hc_pos, hfreq.mono fun T hT ↦ ?_⟩
  rwa [hardyLittlewoodRemainder_def]

/-- Exact terminal property of Good's exponent $1/4$ (eq. (3.6)): $R(T)$ is not
$\mathcal{O}(T^\theta)$ for any exponent $\theta < 1/4$. -/
theorem not_hardyLittlewoodRemainder_isBigO_of_lt_quarter {θ : ℝ} (hθ : θ < 1 / 4) :
    ¬ (hardyLittlewoodRemainder =O[atTop] fun T : ℝ ↦ T ^ θ) := by
  intro hO
  apply RiemannZeta.not_zetaMeanSq_sub_hardyLittlewoodMain_isBigO_of_lt_quarter hθ
  exact hO.congr' (Eventually.of_forall hardyLittlewoodRemainder_def) (EventuallyEq.refl _ _)

/-- **Formula 2** (`mydef92`, eq. (3.12)):
$\int_0^T \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt =
\varphi_1(T) \ln \varphi_1(T) + (c - \ln 2\pi)\varphi_1(T) + c_0 + \mathcal{O}(\ln T / T)$. -/
theorem formula2_almost_exact_representation {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
        RiemannZeta.zetaMeanSq T -
          (RiemannZeta.jacobsLadder μ T * Real.log (RiemannZeta.jacobsLadder μ T) +
            (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
              RiemannZeta.jacobsLadder μ T +
            RiemannZeta.koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T := by
  refine (RiemannZeta.zetaMeanSq_sub_atkinsonMain_jacobsLadder_isBigO hμ).congr' ?_
    (EventuallyEq.refl _ _)
  refine Eventually.of_forall fun T ↦ ?_
  dsimp only
  rw [RiemannZeta.atkinsonMain_def]

/-- **Formula 3** (`mydef93`, eq. (3.13)):
$T - \varphi_1(T) \sim (1 - c) \pi(\lfloor T \rfloor)$ as $T \to \infty$. -/
theorem formula3_complementary_primeCounting {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦ T - RiemannZeta.jacobsLadder μ T) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ) :=
  RiemannZeta.id_sub_jacobsLadder_isEquivalent_primeCounting hμ

/-- **Formula 3** (`mydef93`, eq. (3.14)):
$\varphi_1(T) + (1 - c) \pi(\lfloor T \rfloor) \sim T$ as $T \to \infty$. -/
theorem formula3_jacobsLadder_add_primeCounting {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦ RiemannZeta.jacobsLadder μ T +
        (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ)) ~[atTop]
      fun T : ℝ ↦ T := by
  have h1 := (formula3_complementary_primeCounting hμ).isLittleO
  have hdiv : (fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (T / Real.log T)) =o[atTop]
      fun T : ℝ ↦ T := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
      exact absurd h0 hT.ne'
    · refine ((tendsto_const_nhds (x := 1 - Real.eulerMascheroniConstant)).div_atTop
        Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hTpos : 0 < T := zero_lt_one.trans hT
      have hlogne : Real.log T ≠ 0 := (Real.log_pos hT).ne'
      field_simp [hTpos.ne', hlogne]
  have hdom : (fun T : ℝ ↦ T - RiemannZeta.jacobsLadder μ T) =o[atTop] fun T : ℝ ↦ T :=
    (RiemannZeta.id_sub_jacobsLadder_isEquivalent_div_log hμ).isBigO.trans_isLittleO hdiv
  have h2 := (h1.trans_isBigO (formula3_complementary_primeCounting hμ).symm.isBigO).trans hdom
  rw [Asymptotics.IsEquivalent]
  refine h2.neg_left.congr' (Eventually.of_forall fun T ↦ ?_) (EventuallyEq.refl _ _)
  dsimp only [Pi.neg_apply, Pi.sub_apply]
  ring

/-- Equation (3.16) (`JL83.tex:570`, after Titchmarsh): for every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 1$,
$\zeta(s) = \exp\bigl(s \int_0^{+\infty} \frac{\pi(\lfloor x \rfloor)}{x(x^s - 1)} \, dx\bigr)$,
proved under standard Lean axioms from the Euler product for `riemannZeta`. -/
theorem riemannZeta_eq_exp_integral_primeCounting {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = Complex.exp (s * ∫ x in Set.Ioi (0 : ℝ),
      ((Nat.primeCounting ⌊x⌋₊ : ℂ) / ((x : ℂ) * ((x : ℂ) ^ s - 1)))) := by
  let f : ℝ → ℂ := fun x ↦ ((x : ℂ) * ((x : ℂ) ^ s - 1))⁻¹
  let F : Nat.Primes → ℝ → ℂ := fun p ↦ Set.indicator (Set.Ici ((p : ℕ) : ℝ)) f
  have hs_pos : 0 < s.re := by linarith
  have hnorm_bound : ∀ {x : ℝ}, 2 ≤ x → ‖f x‖ ≤ 2 * x ^ (-(1 + s.re)) := by
    intro x hx2
    have hx_pos : 0 < x := by linarith
    have hx_re : (2 : ℝ) ≤ x ^ s.re :=
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
        _ ≤ x ^ s.re := Real.rpow_le_rpow (by norm_num) hx2 hs_pos.le
    have hnorm_cpow : ‖(x : ℂ) ^ s‖ = x ^ s.re := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hsub : (1 / 2 : ℝ) * x ^ s.re ≤ ‖(x : ℂ) ^ s - 1‖ := by
      have htri := norm_sub_norm_le ((x : ℂ) ^ s) 1
      rw [norm_one, hnorm_cpow] at htri
      linarith
    have hden_pos : 0 < x * ((1 / 2 : ℝ) * x ^ s.re) := by positivity
    have hnorm_eq : ‖f x‖ = (x * ‖(x : ℂ) ^ s - 1‖)⁻¹ := by
      dsimp only [f]
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    rw [hnorm_eq]
    calc
      (x * ‖(x : ℂ) ^ s - 1‖)⁻¹ ≤ (x * ((1 / 2 : ℝ) * x ^ s.re))⁻¹ :=
        inv_anti₀ hden_pos (mul_le_mul_of_nonneg_left hsub hx_pos.le)
      _ = 2 * (x ^ ((1 : ℝ) + s.re))⁻¹ := by
        rw [Real.rpow_add hx_pos, Real.rpow_one]
        ring
      _ = 2 * x ^ (-(1 + s.re)) := by rw [← Real.rpow_neg hx_pos.le]
  have hf_on : ∀ p : Nat.Primes, IntegrableOn f (Set.Ici ((p : ℕ) : ℝ)) := by
    intro p
    have hq2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    let q : ℝ := (p : ℕ)
    have hq_pos : 0 < q := by linarith
    have hdom_on : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-(1 + s.re))) (Set.Ici q) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s.re) < -1) hq_pos).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul 2
    have hcont : ContinuousOn f (Set.Ici q) := by
      intro x hx
      have hx2 : 2 ≤ x := hq2.trans hx
      have hx_pos : 0 < x := by linarith
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hcp_ne : (x : ℂ) ^ s - 1 ≠ 0 := by
        intro h0
        have hnorm1 : ‖(x : ℂ) ^ s‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos] at hnorm1
        have hgt1 : 1 < x ^ s.re := Real.one_lt_rpow (by linarith : 1 < x) hs_pos
        linarith
      refine ContinuousAt.continuousWithinAt ?_
      exact (((Complex.continuous_ofReal.continuousAt.mul
        ((Complex.continuousAt_ofReal_cpow_const x s (Or.inl hs_pos)).sub
          continuousAt_const))).inv₀ (mul_ne_zero hx_ne hcp_ne))
    refine hdom_on.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact hnorm_bound (hq2.trans hx)
  have hF_int : ∀ p : Nat.Primes, Integrable (F p) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun p ↦ ((hf_on p).integrable_indicator measurableSet_Ici).restrict
  have hF_sum : Summable fun p : Nat.Primes ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F p x‖ := by
    have hmaj : Summable fun p : Nat.Primes ↦ (2 / s.re) * ((p : ℕ) : ℝ) ^ (-s.re) :=
      (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) hmaj
    have hq2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    let q : ℝ := (p : ℕ)
    have hq_pos : 0 < q := by linarith
    have hdom_on : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-(1 + s.re))) (Set.Ici q) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s.re) < -1) hq_pos).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul 2
    have hsub : Set.Ici q ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hq_pos.trans_le hx
    have hnorm_eq : ∫ x in Set.Ioi (0 : ℝ), ‖F p x‖ = ∫ x in Set.Ici q, ‖f x‖ := by
      have hnorm_ind :
          (fun x : ℝ ↦ ‖F p x‖) = Set.indicator (Set.Ici q) (fun x ↦ ‖f x‖) := by
        ext x
        by_cases hx : x ∈ Set.Ici q <;> simp [F, q, hx]
      rw [hnorm_ind, setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr hsub]
    calc
      ∫ x in Set.Ioi (0 : ℝ), ‖F p x‖
        = ∫ x in Set.Ici q, ‖f x‖ := hnorm_eq
      _ ≤ ∫ x in Set.Ici q, 2 * x ^ (-(1 + s.re)) := by
          refine setIntegral_mono_on (hf_on p).norm hdom_on measurableSet_Ici fun x hx ↦ ?_
          exact hnorm_bound (hq2.trans hx)
      _ = 2 * ∫ x in Set.Ioi q, x ^ (-(1 + s.re)) := by
          rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_const_mul]
      _ = (2 / s.re) * q ^ (-s.re) := by
          rw [integral_Ioi_rpow_of_lt (by linarith : -(1 + s.re) < -1) hq_pos]
          have hsr_ne : s.re ≠ 0 := hs_pos.ne'
          rw [show -(1 + s.re) + 1 = -s.re by ring]
          field_simp [hsr_ne]
  have htsum_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ∑' p : Nat.Primes, F p x =
        (Nat.primeCounting ⌊x⌋₊ : ℂ) / ((x : ℂ) * ((x : ℂ) ^ s - 1)) := by
    intro x hx
    have hx_nn : 0 ≤ x := le_of_lt hx
    let S : Finset Nat.Primes :=
      (Nat.primesLE ⌊x⌋₊).attach.map
        { toFun := fun n : {n : ℕ // n ∈ Nat.primesLE ⌊x⌋₊} ↦
            (⟨n.1, (Nat.mem_primesLE.mp n.2).2⟩ : Nat.Primes)
          inj' := fun a b h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h) }
    have hmem : ∀ p : Nat.Primes, p ∈ S ↔ ((p : ℕ) : ℝ) ≤ x := by
      intro p
      constructor
      · intro hp
        rcases Finset.mem_map.mp hp with ⟨⟨n, hn⟩, _, hnp⟩
        have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_nn).mp (Nat.mem_primesLE.mp hn).1
        have hp_val : (p : ℕ) = n := congrArg (fun q : Nat.Primes ↦ (q : ℕ)) hnp.symm
        simpa only [hp_val] using hn_le
      · intro hle
        refine Finset.mem_map.mpr ?_
        have hmem_le : (p : ℕ) ∈ Nat.primesLE ⌊x⌋₊ :=
          Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx_nn).mpr hle, p.prop⟩
        exact ⟨⟨(p : ℕ), hmem_le⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hts : ∑' p : Nat.Primes, F p x = ∑ p ∈ S, F p x := by
      refine tsum_eq_sum fun p hp ↦ ?_
      have hnp : ¬ (((p : ℕ) : ℝ) ≤ x) := fun h ↦ hp ((hmem p).mpr h)
      simp [F, Set.mem_Ici, hnp]
    rw [hts]
    have hterm : ∀ p ∈ S, F p x = f x := fun p hp ↦ Set.indicator_of_mem ((hmem p).mp hp) f
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : S.card = Nat.primeCounting ⌊x⌋₊ := by
      rw [Finset.card_map, Finset.card_attach, Nat.primesLE_card_eq_primeCounting]
    rw [hcard]
    simp [f, div_eq_mul_inv]
  have h_eval : ∀ p : Nat.Primes,
      s * ∫ x in Set.Ioi (0 : ℝ), F p x = -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) := by
    intro p
    have hq2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    let q : ℝ := (p : ℕ)
    have hq_pos : 0 < q := by linarith
    let g : ℝ → ℂ := fun x ↦ -Complex.log (1 - (x : ℂ) ^ (-s))
    have hslit : ∀ x : ℝ, 1 < x → 1 - (x : ℂ) ^ (-s) ∈ Complex.slitPlane := by
      intro x hx1
      have hx_pos : 0 < x := by linarith
      have hnorm_neg : ‖(x : ℂ) ^ (-s)‖ < 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        exact Real.rpow_lt_one_of_one_lt_of_neg hx1 (by simp; linarith)
      rw [Complex.slitPlane_eq_union]
      left
      change 0 < (1 - (x : ℂ) ^ (-s)).re
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm ((x : ℂ) ^ (-s))]
    have hderiv : ∀ x ∈ Set.Ici q, HasDerivAt g (-s * f x) x := by
      intro x hx
      have hx1 : 1 < x := by linarith [hq2.trans hx]
      have hx_pos : 0 < x := by linarith
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hcpow_eq : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ^ (-s) = Complex.exp (-s * (Real.log y : ℂ)) := by
        filter_upwards [eventually_gt_nhds hx_pos] with y hy
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          Complex.ofReal_log hy.le]
        ring_nf
      have hcpow_d : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s))
          ((-s * (x : ℂ)⁻¹) * (x : ℂ) ^ (-s)) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ Complex.exp (-s * (Real.log y : ℂ)))
            ((-s * (x : ℂ)⁻¹) * Complex.exp (-s * (Real.log x : ℂ))) x := by
          have hl := (Real.hasDerivAt_log hx_pos.ne').ofReal_comp.const_mul (-s)
          simpa [mul_comm] using hl.cexp
        have h1' := h1.congr_of_eventuallyEq hcpow_eq
        rwa [Complex.ofReal_log hx_pos.le,
          show -s * Complex.log (x : ℂ) = Complex.log (x : ℂ) * (-s) by ring,
          ← Complex.cpow_def_of_ne_zero hx_ne] at h1'
      have hsub_d : HasDerivAt (fun y : ℝ ↦ 1 - (y : ℂ) ^ (-s))
          ((s * (x : ℂ)⁻¹) * (x : ℂ) ^ (-s)) x := by
        simpa only [zero_sub, neg_mul, neg_neg] using hcpow_d.const_sub (1 : ℂ)
      have hlog_d := (Complex.hasDerivAt_log (hslit x hx1)).comp x hsub_d
      refine hlog_d.neg.congr_deriv ?_
      have hmul_cpow : (x : ℂ) ^ (-s) * (x : ℂ) ^ s = 1 := by
        rw [← Complex.cpow_add _ _ hx_ne, neg_add_cancel, Complex.cpow_zero]
      have h1_ne : 1 - (x : ℂ) ^ (-s) ≠ 0 := Complex.slitPlane_ne_zero (hslit x hx1)
      dsimp only [f]
      have hident : (x : ℂ) ^ (-s) * (1 - (x : ℂ) ^ (-s))⁻¹ = ((x : ℂ) ^ s - 1)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        calc
          ((x : ℂ) ^ (-s) * (1 - (x : ℂ) ^ (-s))⁻¹) * ((x : ℂ) ^ s - 1)
            = (((x : ℂ) ^ (-s) * (x : ℂ) ^ s) - (x : ℂ) ^ (-s)) *
                (1 - (x : ℂ) ^ (-s))⁻¹ := by ring
          _ = (1 - (x : ℂ) ^ (-s)) * (1 - (x : ℂ) ^ (-s))⁻¹ := by rw [hmul_cpow]
          _ = 1 := mul_inv_cancel₀ h1_ne
      calc
        -((1 - (x : ℂ) ^ (-s))⁻¹ * ((s * (x : ℂ)⁻¹) * (x : ℂ) ^ (-s)))
          = -s * ((x : ℂ)⁻¹ * ((x : ℂ) ^ (-s) * (1 - (x : ℂ) ^ (-s))⁻¹)) := by ring
        _ = -s * ((x : ℂ)⁻¹ * ((x : ℂ) ^ s - 1)⁻¹) := by rw [hident]
        _ = -s * ((x : ℂ) * ((x : ℂ) ^ s - 1))⁻¹ := by rw [mul_inv_rev, mul_comm ((x : ℂ)⁻¹)]
    have htend : Tendsto g atTop (nhds 0) := by
      have hnorm0 : Tendsto (fun x : ℝ ↦ ‖(x : ℂ) ^ (-s)‖) atTop (nhds 0) := by
        refine (tendsto_rpow_neg_atTop hs_pos).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
      have h0 : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-s)) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
      have h1 : Tendsto (fun x : ℝ ↦ 1 - (x : ℂ) ^ (-s)) atTop (nhds 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      have hlog1 : Tendsto (fun x : ℝ ↦ -Complex.log (1 - (x : ℂ) ^ (-s))) atTop
          (nhds (-Complex.log 1)) :=
        ((Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.neg).tendsto.comp h1
      simpa only [Complex.log_one, neg_zero] using hlog1
    have hf_Ioi : IntegrableOn (fun x : ℝ ↦ -s * f x) (Set.Ioi q) :=
      ((hf_on p).mono_set Set.Ioi_subset_Ici_self).const_mul (-s)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_Ioi htend
    have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), F p x = ∫ x in Set.Ioi q, f x := by
      have hsub : Set.Ici q ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hq_pos.trans_le hx
      have hF_ind : F p = Set.indicator (Set.Ici q) f := rfl
      rw [hF_ind, setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr hsub,
        setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    rw [hIoi_eq]
    rw [integral_const_mul] at hftc
    calc
      s * ∫ x in Set.Ioi q, f x = -((-s) * ∫ x in Set.Ioi q, f x) := by ring
      _ = -(0 - g q) := by rw [hftc]
      _ = -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) := by simp [g, q]
  have hsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hint_eq : ∫ x in Set.Ioi (0 : ℝ), (∑' p : Nat.Primes, F p x) =
      ∫ x in Set.Ioi (0 : ℝ),
        ((Nat.primeCounting ⌊x⌋₊ : ℂ) / ((x : ℂ) * ((x : ℂ) ^ s - 1))) :=
    setIntegral_congr_fun measurableSet_Ioi htsum_pt
  have hsumm_eval : Summable fun p : Nat.Primes ↦ ∫ x in Set.Ioi (0 : ℝ), F p x :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ norm_integral_le_integral_norm _) hF_sum)
  calc
    riemannZeta s
      = Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) :=
        (riemannZeta_eulerProduct_exp_log hs).symm
    _ = Complex.exp (∑' p : Nat.Primes, s * ∫ x in Set.Ioi (0 : ℝ), F p x) := by
        refine congrArg Complex.exp (tsum_congr fun p ↦ (h_eval p).symm)
    _ = Complex.exp (s * ∑' p : Nat.Primes, ∫ x in Set.Ioi (0 : ℝ), F p x) := by
        rw [tsum_mul_left]
    _ = Complex.exp (s * ∫ x in Set.Ioi (0 : ℝ),
          ((Nat.primeCounting ⌊x⌋₊ : ℂ) / ((x : ℂ) * ((x : ℂ) ^ s - 1)))) := by
        rw [hsum_int, hint_eq]

/-- Equation (3.20): if $R(T) = \mathcal{O}(T^\theta)$, then for every $r \ge 1$,
$\int_0^{\overset{r-1}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt - H(\overset{r-1}{T}) =
\mathcal{O}(T^\theta)$ as $T \to \infty$. -/
theorem eq_3_20_of_remainder_isBigO {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) {θ : ℝ}
    (hR : hardyLittlewoodRemainder =O[atTop] fun T : ℝ ↦ T ^ θ) :
    (fun T : ℝ ↦
        RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevIter μ (r - 1) T) -
          RiemannZeta.hardyLittlewoodMain (RiemannZeta.jacobsLadderRevIter μ (r - 1) T)) =O[atTop]
      fun T : ℝ ↦ T ^ θ := by
  cases r with
  | zero => exact absurd hr (by omega)
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hR' :
        (fun T : ℝ ↦ RiemannZeta.zetaMeanSq T - RiemannZeta.hardyLittlewoodMain T) =O[atTop]
          fun T : ℝ ↦ T ^ θ :=
      hR.congr' (Eventually.of_forall fun T ↦ hardyLittlewoodRemainder_def T)
        (EventuallyEq.refl _ _)
    have hcomp := hR'.comp_tendsto (RiemannZeta.tendsto_jacobsLadderRevIter_atTop hμ m)
    exact hcomp.trans (isBigO_rpow_comp_of_isEquivalent_id (revIter_isEquivalent_id hμ m) θ)

/-- Equation (3.21) (corrected sign): for every $r \ge 1$,
$\int_0^{\overset{r}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt =
\overset{r-1}{T}\ln \overset{r-1}{T} + (c - \ln 2\pi)\overset{r-1}{T} + c_0 +
\mathcal{O}(\ln T / T)$. -/
theorem eq_3_21_corrected {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) :
    (fun T : ℝ ↦
        RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevIter μ r T) -
          (RiemannZeta.atkinsonMain (RiemannZeta.jacobsLadderRevIter μ (r - 1) T) +
            RiemannZeta.koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T := by
  have hf2 := (RiemannZeta.zetaMeanSq_sub_atkinsonMain_jacobsLadder_isBigO hμ).comp_tendsto
    (RiemannZeta.tendsto_jacobsLadderRevIter_atTop hμ r)
  have hdiv : Tendsto (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevIter μ r T / T) atTop (nhds 1) :=
    tendsto_div_id_of_isEquivalent_id (revIter_isEquivalent_id hμ r)
  have hscale : (fun T : ℝ ↦
        Real.log (RiemannZeta.jacobsLadderRevIter μ r T) /
          RiemannZeta.jacobsLadderRevIter μ r T) =O[atTop]
      fun T : ℝ ↦ Real.log T / T := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hdiv.eventually
        (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with
      T hT2 hratio
    have hTpos : 0 < T := by linarith
    have hlo : (1 / 2 : ℝ) * T ≤ RiemannZeta.jacobsLadderRevIter μ r T := by
      linarith [(le_div_iff₀ hTpos).mp hratio.1.le]
    have hhi : RiemannZeta.jacobsLadderRevIter μ r T ≤ 2 * T := by
      linarith [(div_le_iff₀ hTpos).mp hratio.2.le]
    have h1 : 1 ≤ RiemannZeta.jacobsLadderRevIter μ r T := by linarith
    have hpos : 0 < RiemannZeta.jacobsLadderRevIter μ r T := by linarith
    have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT2
    have hlog_le : Real.log (RiemannZeta.jacobsLadderRevIter μ r T) ≤ 2 * Real.log T := by
      calc
        Real.log (RiemannZeta.jacobsLadderRevIter μ r T) ≤ Real.log (2 * T) :=
          Real.log_le_log hpos hhi
        _ = Real.log 2 + Real.log T := Real.log_mul two_ne_zero hTpos.ne'
        _ ≤ 2 * Real.log T := by linarith
    have hlog_nn : 0 ≤ Real.log (RiemannZeta.jacobsLadderRevIter μ r T) := Real.log_nonneg h1
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg hlog_nn hpos.le),
      Real.norm_of_nonneg (div_nonneg hlogT_nn hTpos.le)]
    calc
      Real.log (RiemannZeta.jacobsLadderRevIter μ r T) /
          RiemannZeta.jacobsLadderRevIter μ r T
        ≤ (2 * Real.log T) / ((1 / 2 : ℝ) * T) :=
          div_le_div₀ (by positivity) hlog_le (by positivity) hlo
      _ = 4 * (Real.log T / T) := by ring
  refine (hf2.trans hscale).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [jacobsLadder_revIter_eq_eventually hμ r] with T ⟨heq, _⟩
  dsimp only [Function.comp_def]
  rw [heq r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)]

/-- Erratum for Equation (3.21) (`JL83.tex:603`): replacing $+(c - \ln 2\pi)\overset{r-1}{T}$
by $-(c - \ln 2\pi)\overset{r-1}{T}$ leaves a discrepancy $-2(c - \ln 2\pi)\overset{r-1}{T}$ of
linear order $\asymp T$, contradicting $\mathcal{O}(\ln T / T)$. -/
theorem not_eq_3_21_printed_sign {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) :
    ¬ ((fun T : ℝ ↦
        RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevIter μ r T) -
          (RiemannZeta.jacobsLadderRevIter μ (r - 1) T *
              Real.log (RiemannZeta.jacobsLadderRevIter μ (r - 1) T) -
            (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
              RiemannZeta.jacobsLadderRevIter μ (r - 1) T +
            RiemannZeta.koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T) := by
  intro hbad
  have hgood := eq_3_21_corrected hμ hr
  have hsub := hgood.sub hbad
  have hid : ∀ T : ℝ,
      (RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevIter μ r T) -
          (RiemannZeta.atkinsonMain (RiemannZeta.jacobsLadderRevIter μ (r - 1) T) +
            RiemannZeta.koberAtkinsonConst)) -
        (RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevIter μ r T) -
          (RiemannZeta.jacobsLadderRevIter μ (r - 1) T *
              Real.log (RiemannZeta.jacobsLadderRevIter μ (r - 1) T) -
            (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
              RiemannZeta.jacobsLadderRevIter μ (r - 1) T +
            RiemannZeta.koberAtkinsonConst)) =
      2 * (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) *
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T := by
    intro T
    rw [RiemannZeta.atkinsonMain_def]
    ring
  have hdiffO : (fun T : ℝ ↦
        2 * (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) *
          RiemannZeta.jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ Real.log T / T :=
    hsub.congr' (Eventually.of_forall hid) (EventuallyEq.refl _ _)
  let c : ℝ := 2 * (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)
  have hc_pos : 0 < c := by
    have h2pi : Real.exp 1 < 2 * Real.pi := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith [Real.pi_gt_three]
    have hlog_gt : 1 < Real.log (2 * Real.pi) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h2pi
    dsimp only [c]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlo : (fun T : ℝ ↦ c * RiemannZeta.jacobsLadderRevIter μ (r - 1) T) =o[atTop]
      fun _ : ℝ ↦ (1 : ℝ) :=
    hdiffO.trans_isLittleO log_div_id_isLittleO_one
  have htend :=
    (RiemannZeta.tendsto_jacobsLadderRevIter_atTop hμ (r - 1)).eventually_ge_atTop (1 / c)
  obtain ⟨T, hTb, hT_ge⟩ := ((hlo.bound (by norm_num : (0 : ℝ) < 1 / 2)).and htend).exists
  rw [Real.norm_eq_abs, norm_one, mul_one] at hTb
  have hpos_val : 0 < c * RiemannZeta.jacobsLadderRevIter μ (r - 1) T :=
    mul_pos hc_pos (lt_of_lt_of_le (by positivity) hT_ge)
  rw [abs_of_pos hpos_val] at hTb
  have hge1 : 1 ≤ c * RiemannZeta.jacobsLadderRevIter μ (r - 1) T := by
    have hmul := mul_le_mul_of_nonneg_left hT_ge hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at hmul
  linarith

/-- General Moser derivation (3.7) $\implies$ (3.18): whenever $R(T) = \mathcal{O}(T^\theta)$ with
$\theta \ge 0$, subtracting (3.20) from (3.21) yields
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt =
(1 - c)\overset{r-1}{T} + \mathcal{O}(T^\theta)$ for every $r \ge 1$. -/
theorem almostLinearIncrements_of_remainder_isBigO {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (hθ : 0 ≤ θ)
    (hR : hardyLittlewoodRemainder =O[atTop] fun T : ℝ ↦ T ^ θ) :
    (fun T : ℝ ↦
        (∫ t in RiemannZeta.jacobsLadderRevIter μ (r - 1) T..RiemannZeta.jacobsLadderRevIter μ r T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          (1 - Real.eulerMascheroniConstant) *
            RiemannZeta.jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ θ := by
  have h320 := eq_3_20_of_remainder_isBigO hμ hr hR
  have h321 := eq_3_21_corrected hμ hr
  have h321_θ := h321.trans (log_div_id_isBigO_rpow_of_nonneg hθ)
  have hc0 : (fun _ : ℝ ↦ RiemannZeta.koberAtkinsonConst) =O[atTop] fun T : ℝ ↦ T ^ θ := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|RiemannZeta.koberAtkinsonConst|, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have h1 : 1 ≤ T ^ θ := Real.one_le_rpow hT1 hθ
    nlinarith [abs_nonneg RiemannZeta.koberAtkinsonConst]
  have hcomb := (h321_θ.sub h320).add hc0
  refine hcomb.congr' (Eventually.of_forall fun T ↦ ?_) (EventuallyEq.refl _ _)
  have hint :
      ∫ t in RiemannZeta.jacobsLadderRevIter μ (r - 1) T..RiemannZeta.jacobsLadderRevIter μ r T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
        RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevIter μ r T) -
          RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevIter μ (r - 1) T) := by
    rw [RiemannZeta.zetaMeanSq_def, RiemannZeta.zetaMeanSq_def]
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_zetaCriticalNormSq' _ _)
      (intervalIntegrable_zetaCriticalNormSq' _ _)).symm
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [hint, ← RiemannZeta.atkinsonMain_sub_hardyLittlewoodMain
    (RiemannZeta.jacobsLadderRevIter μ (r - 1) T)]
  ring

/-- **Formula 4** (`mydef94`, eq. (3.18)): via Balasubramanian's theorem ($a = 1/3$), for every
$r \ge 1$ and $\delta > 0$,
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt -
(1 - c)\overset{r-1}{T} = \mathcal{O}(T^{1/3 + \delta})$ as $T \to \infty$. -/
theorem formula4_almostLinearIncrements {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
        (∫ t in RiemannZeta.jacobsLadderRevIter μ (r - 1) T..RiemannZeta.jacobsLadderRevIter μ r T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          (1 - Real.eulerMascheroniConstant) *
            RiemannZeta.jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + δ) := by
  refine almostLinearIncrements_of_remainder_isBigO hμ hr (by positivity) ?_
  refine (balasubramanian_1978_secondMoment hδ).congr' ?_ (EventuallyEq.refl _ _)
  exact Eventually.of_forall fun T ↦ (hardyLittlewoodRemainder_def T).symm

/-- Equation (2.6): almost linear increments of the Hardy–Littlewood integral,
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt \sim
(1 - c) \overset{r-1}{T}$ as $T \to \infty$. -/
theorem revIter_piece_integral_isEquivalent {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) :
    (fun T : ℝ ↦
        ∫ t in RiemannZeta.jacobsLadderRevIter μ (r - 1) T..RiemannZeta.jacobsLadderRevIter μ r T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) *
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T := by
  have h4 := formula4_almostLinearIncrements hμ hr (by norm_num : (0 : ℝ) < 1 / 6)
  have hdom : (fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + 1 / 6)) =o[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) *
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T := by
    have hT : (fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + 1 / 6)) =o[atTop] fun T : ℝ ↦ T := by
      refine isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
        exact absurd h0 hT.ne'
      · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
          show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hT, Real.rpow_one]
    have hid : (fun T : ℝ ↦ T) =O[atTop] fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) *
        RiemannZeta.jacobsLadderRevIter μ (r - 1) T :=
      ((revIter_isEquivalent_id hμ (r - 1)).symm.isBigO).const_mul_right
        one_sub_eulerMascheroniConstant_ne_zero
    exact hT.trans_isBigO hid
  exact h4.trans_isLittleO hdom

/-- Asymptotic form of (2.6) relative to $T$:
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt \sim
(1 - c) T$ as $T \to \infty$. -/
theorem revIter_piece_integral_isEquivalent_base {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr : 1 ≤ r) :
    (fun T : ℝ ↦
        ∫ t in RiemannZeta.jacobsLadderRevIter μ (r - 1) T..RiemannZeta.jacobsLadderRevIter μ r T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T :=
  (revIter_piece_integral_isEquivalent hμ hr).trans
    (isEquivalent_const_mul' (1 - Real.eulerMascheroniConstant)
      (revIter_isEquivalent_id hμ (r - 1)))

/-- **Property 2, Asymptotic Equality of Integral Pieces** (`mydef82`, eq. (2.13)): for every
fixed $r \ge 1$ (in particular $1 \le r \le k - 1$ for any $k \ge 1$),
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt \sim
\int_{\overset{r}{T}}^{\overset{r+1}{T}} \lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt$ as
$T \to \infty$. -/
theorem jacobsLadder_property2_asymptotic_equal {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {r : ℕ} (hr1 : 1 ≤ r) :
    (fun T : ℝ ↦
        ∫ t in RiemannZeta.jacobsLadderRevIter μ (r - 1) T..RiemannZeta.jacobsLadderRevIter μ r T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦
        ∫ t in RiemannZeta.jacobsLadderRevIter μ r T..RiemannZeta.jacobsLadderRevIter μ (r + 1) T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have h1 := revIter_piece_integral_isEquivalent_base hμ hr1
  have h2 := revIter_piece_integral_isEquivalent_base hμ (by omega : 1 ≤ r + 1)
  simpa only [Nat.add_sub_cancel] using h1.trans h2.symm

/-! ### 2. First $\zeta$-functional and $\zeta$-equivalent of Fermat's Last Theorem -/

/-- Equation (3.22): the first $\zeta$-functional,
$\lim_{\tau \to \infty} \frac{1}{\tau} \int_{\frac{x}{1-c}\tau}^{[\frac{x}{1-c}\tau]^1}
\lVert\zeta(\tfrac{1}{2} + it)\rVert^2 \, dt = x$ for every fixed $x > 0$. -/
theorem eq_3_22_first_zeta_functional {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (x / (1 - Real.eulerMascheroniConstant) * τ)..
            RiemannZeta.jacobsLadderRevStep μ (x / (1 - Real.eulerMascheroniConstant) * τ),
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      atTop (nhds x) := by
  have hc_pos := one_sub_eulerMascheroniConstant_pos
  have hc_ne := one_sub_eulerMascheroniConstant_ne_zero
  let S : ℝ → ℝ := fun T ↦
    ∫ t in T..RiemannZeta.jacobsLadderRevStep μ T,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  have hbase : S ~[atTop] fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
    have h1 := revIter_piece_integral_isEquivalent_base hμ (by omega : 1 ≤ 1)
    refine h1.congr_left ?_
    refine Eventually.of_forall fun T ↦ ?_
    simp only [Nat.sub_self, RiemannZeta.jacobsLadderRevIter_zero,
      RiemannZeta.jacobsLadderRevIter_succ, S]
  have hdiv : Tendsto (fun T : ℝ ↦ S T / ((1 - Real.eulerMascheroniConstant) * T))
      atTop (nhds 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hbase
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_ne_zero hc_ne hT.ne'
  have hscale : Tendsto (fun τ : ℝ ↦ x / (1 - Real.eulerMascheroniConstant) * τ) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hx hc_pos) tendsto_id
  have hcomp := (hdiv.comp hscale).const_mul x
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hfactor : x / ((1 - Real.eulerMascheroniConstant) *
      (x / (1 - Real.eulerMascheroniConstant) * τ)) = 1 / τ := by
    field_simp [hx.ne', hc_ne, hτ.ne']
  dsimp only [Function.comp_def, S]
  rw [mul_div_assoc', ← div_mul_eq_mul_div, hfactor]

/-- Fermat rational $\frac{a^m + b^m}{c^m}$ for natural numbers $a, b, c, m$
(eqs. (3.23) and (5.15)). -/
noncomputable def fermatRational (a b c m : ℕ) : ℝ :=
  ((a : ℝ) ^ m + (b : ℝ) ^ m) / (c : ℝ) ^ m

/-- Defining formula for `fermatRational`. -/
theorem fermatRational_def (a b c m : ℕ) :
    fermatRational a b c m = ((a : ℝ) ^ m + (b : ℝ) ^ m) / (c : ℝ) ^ m := by
  rw [fermatRational]

/-- Positivity of `fermatRational a b c m` for positive $a, b, c \in \mathbb{N}$. -/
theorem fermatRational_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    0 < fermatRational a b c m := by
  rw [fermatRational_def]
  have ha' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hc' : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  positivity

/-- Characterization `fermatRational a b c m = 1 ↔ a ^ m + b ^ m = c ^ m` for $0 < c$. -/
theorem fermatRational_eq_one_iff {a b c : ℕ} (hc : 0 < c) (m : ℕ) :
    fermatRational a b c m = 1 ↔ a ^ m + b ^ m = c ^ m := by
  rw [fermatRational_def]
  have hc_ne : ((c : ℝ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))
  rw [div_eq_one_iff_eq hc_ne]
  exact_mod_cast Iff.rfl

/-- First $\zeta$-condition equivalent of Fermat's Last Theorem (eq. (3.23)). -/
def FirstZetaFermatWilesCondition (μ : ℝ → ℝ) : Prop :=
  ∀ a b c m : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ m →
    ¬ Tendsto
      (fun τ : ℝ ↦
        (1 / τ) *
          ∫ t in (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)..
            RiemannZeta.jacobsLadderRevStep μ
              (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ),
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      atTop (nhds 1)

/-- Unfolding equivalence for `FirstZetaFermatWilesCondition`. -/
@[simp]
theorem firstZetaFermatWilesCondition_iff (μ : ℝ → ℝ) :
    FirstZetaFermatWilesCondition μ ↔
      ∀ a b c m : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ m →
        ¬ Tendsto
          (fun τ : ℝ ↦
            (1 / τ) *
              ∫ t in (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ)..
                RiemannZeta.jacobsLadderRevStep μ
                  (fermatRational a b c m / (1 - Real.eulerMascheroniConstant) * τ),
                ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
          atTop (nhds 1) := by
  rw [FirstZetaFermatWilesCondition]

/-- Equation (3.23): for every admissible cutoff $\mu$, the first $\zeta$-condition is equivalent
to `FermatLastTheorem`. -/
theorem eq_3_23_first_zeta_fermatWiles_equiv {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    FirstZetaFermatWilesCondition μ ↔ FermatLastTheorem := by
  rw [firstZetaFermatWilesCondition_iff, FermatLastTheorem]
  constructor
  · intro hzeta m hm a b c ha hb hc heq
    apply hzeta a b c m (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      (Nat.pos_of_ne_zero hc) hm
    have hlim := eq_3_22_first_zeta_functional hμ (fermatRational_pos
      (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) m)
    have h1 : fermatRational a b c m = 1 :=
      (fermatRational_eq_one_iff (Nat.pos_of_ne_zero hc) m).mpr heq
    convert hlim using 2
    exact h1.symm
  · intro hflt a b c m ha hb hc hm hlim1
    have hlim := eq_3_22_first_zeta_functional hμ (fermatRational_pos ha hb hc m)
    have h1 : fermatRational a b c m = 1 := tendsto_nhds_unique hlim hlim1
    have heq : a ^ m + b ^ m = c ^ m := (fermatRational_eq_one_iff hc m).mp h1
    exact hflt m hm a b c (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) (Nat.ne_of_gt hc) heq

end

end Papers.arxiv_2610_37723
