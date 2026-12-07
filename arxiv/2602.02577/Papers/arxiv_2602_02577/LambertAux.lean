module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiji Xiao, Yufeng Zhang, Chubo Liu, Yan
   Ding, Keqin Li, Kenli Li, "Relaxed Triangle Inequality for Kullback-Leibler Divergence
   Between Multivariate Gaussian Distributions", arXiv:2602.02577 (v2),
   https://arxiv.org/abs/2602.02577v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Auxiliary Lambert $W$ Branches and Bivariate Objective Functions for Gaussian KL Supremum

This module formalizes Section III (`sections/notations.tex`), Lemma B.2, Lemma B.3, Remark B.4,
and Lemma C.3 of `arXiv:2602.02577v2`:

1. **The log-linear kernel $f(x) = x - \log x$** (`klAuxFun`): minimum $f(x) \ge 1$ on $(0, \infty)$
   with equality iff $x = 1$, strict antitonicity on $(0, 1]$, strict monotonicity on $[1, \infty)$,
   and derivative $f'(x) = 1 - x^{-1}$.
2. **The Lambert $W$ branch solutions $w_1(t)$ and $w_2(t)$** (`w1`, `w2`, Lemma III.2):
   $w_1(t) = -W_0(-e^{-(1+t)}) \in (0, 1]$ and $w_2(t) = -W_{-1}(-e^{-(1+t)}) \in [1, \infty)$ for
   $t \ge 0$, exact characterization of positive roots of $x - \log x = 1 + t$, monotonicity,
   continuity, derivative $w_2'(t) = w_2(t) / (w_2(t) - 1)$ on $(0, \infty)$, root asymmetry
   $1 - w_1(t) < w_2(t) - 1$ for $t > 0$, and two-sided square-root enclosures
   $\sqrt{2t} < w_2(t) - 1 < \sqrt{2t} + t$ (Lemma C.3).
3. **Strict superadditivity of $(w_2(t) - 1)^2$ and half-argument inequality** (Lemma B.2):
   $(w_2(x_1) - 1)^2 + (w_2(x_2) - 1)^2 \le (w_2(x_1 + x_2) - 1)^2$ for $x_1, x_2 \ge 0$ with
   equality iff $x_1 = 0 \lor x_2 = 0$, its finite-sum extension, and
   $w_2(x) - 1 \ge \sqrt{2}(w_2(x / 2) - 1)$ with equality iff $x = 0$.
4. **Auxiliary domain $\Omega(\Delta_1, \Delta_2)$ and bivariate functions $F, G, H$**:
   `omegaDomain`, `intOmegaDomain`, `auxF`, `auxG`, `auxH`, the identity
   $f(w_2(x) w_2(y)) = F(x, y) + 1$ (Remark B.4), superadditivity
   $F(x_1, y_1) + F(x_2, y_2) \le F(x_1 + x_2, y_1 + y_2)$ (Lemma B.3), its equality
   characterization, and the single-zero-sum boundary counterexample.

## Main declarations

* `Papers.arxiv_2602_02577.klAuxFun`, `Papers.arxiv_2602_02577.one_le_klAuxFun`,
  `Papers.arxiv_2602_02577.klAuxFun_eq_one_iff`.
* `Papers.arxiv_2602_02577.w1`, `Papers.arxiv_2602_02577.w2`,
  `Papers.arxiv_2602_02577.w1_mem_Ioc`, `Papers.arxiv_2602_02577.w2_mem_Ici`,
  `Papers.arxiv_2602_02577.klAuxFun_w1`, `Papers.arxiv_2602_02577.klAuxFun_w2`,
  `Papers.arxiv_2602_02577.klAuxFun_eq_one_add_iff`, `Papers.arxiv_2602_02577.hasDerivAt_w2`.
* `Papers.arxiv_2602_02577.sqrt_two_mul_lt_w2_sub_one`,
  `Papers.arxiv_2602_02577.w2_sub_one_lt_sqrt_two_mul_add`,
  `Papers.arxiv_2602_02577.sqrt_two_mul_w2_half_sub_one_le`,
  `Papers.arxiv_2602_02577.w2_sub_one_eq_sqrt_two_mul_w2_half_sub_one_iff`.
* `Papers.arxiv_2602_02577.omegaDomain`, `Papers.arxiv_2602_02577.intOmegaDomain`,
  `Papers.arxiv_2602_02577.auxF`, `Papers.arxiv_2602_02577.auxG`,
  `Papers.arxiv_2602_02577.auxH`, `Papers.arxiv_2602_02577.klAuxFun_w2_mul_w2`,
  `Papers.arxiv_2602_02577.auxF_add_le`, `Papers.arxiv_2602_02577.auxF_add_eq_iff_of_pos`,
  `Papers.arxiv_2602_02577.auxF_add_eq_iff`,
  `Papers.arxiv_2602_02577.counterexample_lem_MaxF_zero_sum`.

## Source correspondence

* `sections/notations.tex`:
  - Definition III.1 (`sections/notations.tex:4`): `Real.lambertW`, `Real.lambertWLower`.
  - Lemma III.2 (`sections/notations.tex:10`): `w1`, `w2`, `w1_mem_Ioc`, `w2_mem_Ici`,
    `klAuxFun_w1`, `klAuxFun_w2`, `klAuxFun_eq_one_add_iff`.
  - Table I (`\label{tab_notations}`, `sections/notations.tex:21-56`): `klAuxFun`,
    `omegaDomain`, `intOmegaDomain`, `auxF`, `auxG`, `auxH`.
* `appendix/MaxSigmaFun.tex`:
  - Lemma B.2 (`\label{lem_IeqOfW2(x/2)}`, `appendix/MaxSigmaFun.tex:62`):
    `sqrt_two_mul_w2_half_sub_one_le`, `w2_sub_one_eq_sqrt_two_mul_w2_half_sub_one_iff`.
  - Lemma B.3 (`\label{lem_MaxF}`, `appendix/MaxSigmaFun.tex:107`):
    `auxF_add_le`, `auxF_add_eq_iff_of_pos`, `auxF_add_eq_iff`,
    `counterexample_lem_MaxF_zero_sum`.
  - Remark B.4 (`appendix/MaxSigmaFun.tex:115`): `klAuxFun_w2_mul_w2`.
* `appendix/MaxH.tex`:
  - Lemma C.3 (`\label{lem_W2tGreatSqrt2t}`, `appendix/MaxH.tex:83`):
    `sqrt_two_mul_lt_w2_sub_one`.

## Formalization Notes

* In Lemma B.3 (`\label{lem_MaxF}`, `appendix/MaxSigmaFun.tex:107-113`), the inequality
  $F(x_1, y_1) + F(x_2, y_2) \le F(x_1 + x_2, y_1 + y_2)$ holds for all $x_1, x_2, y_1, y_2 \ge 0$,
  and the stated equality condition ($x_1 = y_1 = 0$ or $x_2 = y_2 = 0$) holds whenever
  $x_1 + x_2 > 0$ and $y_1 + y_2 > 0$ (`auxF_add_eq_iff_of_pos`). On the single-zero-sum boundary
  $x_1 = x_2 = 0$ (or $y_1 = y_2 = 0$), $w_2(0) - 1 = 0$ gives $F(0, y) = y$, so equality holds
  for all $y_1, y_2 \ge 0$ (`auxF_add_eq_iff`, `counterexample_lem_MaxF_zero_sum`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Filter Real Set
open scoped Topology

namespace Papers.arxiv_2602_02577

/-! ### 1. The auxiliary function $f(x) = x - \log x$ -/

/-- The univariate function $f(x) = x - \log x$ from Table I of Section III. -/
def klAuxFun (x : ℝ) : ℝ :=
  x - log x

/-- Definitional unfolding of `klAuxFun`. -/
theorem klAuxFun_def (x : ℝ) : klAuxFun x = x - log x := by rfl

@[simp, grind =]
theorem klAuxFun_one : klAuxFun 1 = 1 := by
  simp [klAuxFun]

/-- Derivative of $f(x) = x - \log x$ for $x \ne 0$: $f'(x) = 1 - x^{-1}$. -/
theorem hasDerivAt_klAuxFun {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt klAuxFun (1 - x⁻¹) x :=
  (hasDerivAt_id x).sub (hasDerivAt_log hx)

/-- Strict antitonicity of $f(x) = x - \log x$ on $(0, 1]$. -/
theorem strictAntiOn_klAuxFun_Ioc : StrictAntiOn klAuxFun (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ fun x hx ↦ ?_
  · exact continuousOn_id.sub (continuousOn_log.mono fun y hy ↦ hy.1.ne')
  · rw [interior_Ioc] at hx
    rw [(hasDerivAt_klAuxFun hx.1.ne').deriv]
    have hgt : 1 < x⁻¹ := one_lt_inv₀ hx.1 |>.mpr hx.2
    linarith

/-- Strict monotonicity of $f(x) = x - \log x$ on $[1, \infty)$. -/
theorem strictMonoOn_klAuxFun_Ici : StrictMonoOn klAuxFun (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun x hx ↦ ?_
  · exact continuousOn_id.sub (continuousOn_log.mono fun y hy ↦ (zero_lt_one.trans_le hy).ne')
  · rw [interior_Ici] at hx
    have hxpos : 0 < x := zero_lt_one.trans hx
    rw [(hasDerivAt_klAuxFun hxpos.ne').deriv]
    have hlt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    linarith

/-- For every $x > 0$, $f(x) = x - \log x \ge 1$. -/
theorem one_le_klAuxFun {x : ℝ} (hx : 0 < x) : 1 ≤ klAuxFun x := by
  rw [klAuxFun_def]
  linarith [log_le_sub_one_of_pos hx]

/-- For $x > 0$, $f(x) = x - \log x = 1$ if and only if $x = 1$. -/
theorem klAuxFun_eq_one_iff {x : ℝ} (hx : 0 < x) : klAuxFun x = 1 ↔ x = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hgt1 : klAuxFun 1 < klAuxFun x :=
        strictAntiOn_klAuxFun_Ioc ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
      rw [klAuxFun_one] at hgt1
      linarith
    · rfl
    · have hgt1 : klAuxFun 1 < klAuxFun x :=
        strictMonoOn_klAuxFun_Ici le_rfl hgt.le hgt
      rw [klAuxFun_one] at hgt1
      linarith
  · rintro rfl
    exact klAuxFun_one

/-- For $x > 0$, $x - \log x = 1 + t$ if and only if $(-x) e^{-x} = -e^{-(1 + t)}$. -/
theorem klAuxFun_eq_one_add_iff_neg_mul_exp_neg {x t : ℝ} (hx : 0 < x) :
    klAuxFun x = 1 + t ↔ (-x) * exp (-x) = -exp (-(1 + t)) := by
  rw [klAuxFun_def]
  constructor
  · intro h
    have hlog : log x - x = -(1 + t) := by linarith
    have hexp := congrArg exp hlog
    rw [exp_sub, exp_log hx, div_eq_mul_inv, ← exp_neg] at hexp
    linarith
  · intro h
    have hpos : x * exp (-x) = exp (-(1 + t)) := by linarith
    have hlog := congrArg log hpos
    rw [log_mul hx.ne' (exp_ne_zero _), log_exp, log_exp] at hlog
    linarith

/-! ### 2. The Lambert $W$ branch solutions $w_1(t)$ and $w_2(t)$ (Lemma III.2) -/

private lemma neg_exp_neg_one_add_mem_Ico {t : ℝ} (ht : 0 ≤ t) :
    -exp (-(1 + t)) ∈ Ico (-exp (-1)) 0 := by
  refine ⟨?_, neg_lt_zero.mpr (exp_pos _)⟩
  rw [neg_le_neg_iff, exp_le_exp]
  linarith

private lemma neg_exp_neg_one_add_mem_Ioo {t : ℝ} (ht : 0 < t) :
    -exp (-(1 + t)) ∈ Ioo (-exp (-1)) 0 := by
  refine ⟨?_, neg_lt_zero.mpr (exp_pos _)⟩
  rw [neg_lt_neg_iff, exp_lt_exp]
  linarith

/-- The smaller solution $w_1(t) = -W_0(-e^{-(1+t)}) \in (0, 1]$ of $x - \log x = 1 + t$ for
$t \ge 0$ (Lemma III.2). -/
def w1 (t : ℝ) : ℝ :=
  -lambertW (-exp (-(1 + t)))

/-- Definitional unfolding of `w1`. -/
theorem w1_def (t : ℝ) : w1 t = -lambertW (-exp (-(1 + t))) := by rfl

/-- The larger solution $w_2(t) = -W_{-1}(-e^{-(1+t)}) \in [1, \infty)$ of $x - \log x = 1 + t$
for $t \ge 0$ (Lemma III.2). -/
def w2 (t : ℝ) : ℝ :=
  -lambertWLower (-exp (-(1 + t)))

/-- Definitional unfolding of `w2`. -/
theorem w2_def (t : ℝ) : w2 t = -lambertWLower (-exp (-(1 + t))) := by rfl

@[simp, grind =]
theorem w1_zero : w1 0 = 1 := by
  simp [w1]

@[simp, grind =]
theorem w2_zero : w2 0 = 1 := by
  simp [w2]

/-- For $t \ge 0$, $w_1(t) \in (0, 1]$ (first part of Lemma III.2). -/
theorem w1_mem_Ioc {t : ℝ} (ht : 0 ≤ t) : w1 t ∈ Ioc 0 1 := by
  have hmem := neg_exp_neg_one_add_mem_Ico ht
  have hge : -1 ≤ lambertW (-exp (-(1 + t))) := lambertW_ge_neg_one hmem.1
  have hlt : lambertW (-exp (-(1 + t))) < 0 := by
    by_contra hnot
    push Not at hnot
    have hnonneg : 0 ≤ -exp (-(1 + t)) := (lambertW_nonneg_iff hmem.1).mp hnot
    linarith [hmem.2]
  rw [w1_def]
  exact ⟨by linarith, by linarith⟩

theorem w1_pos {t : ℝ} (ht : 0 ≤ t) : 0 < w1 t :=
  (w1_mem_Ioc ht).1

theorem w1_le_one {t : ℝ} (ht : 0 ≤ t) : w1 t ≤ 1 :=
  (w1_mem_Ioc ht).2

/-- For $t > 0$, $w_1(t) < 1$. -/
theorem w1_lt_one {t : ℝ} (ht : 0 < t) : w1 t < 1 := by
  have hmem := neg_exp_neg_one_add_mem_Ioo ht
  have hgt : -1 < lambertW (-exp (-(1 + t))) := lambertW_neg_one_lt hmem.1
  rw [w1_def]
  linarith

/-- For $t \ge 0$, $w_2(t) \in [1, \infty)$ (second part of Lemma III.2). -/
theorem w2_mem_Ici {t : ℝ} (ht : 0 ≤ t) : w2 t ∈ Ici 1 := by
  have hmem := neg_exp_neg_one_add_mem_Ico ht
  have hle : lambertWLower (-exp (-(1 + t))) ≤ -1 := lambertWLower_le_neg_one hmem
  rw [w2_def, mem_Ici]
  linarith

theorem one_le_w2 {t : ℝ} (ht : 0 ≤ t) : 1 ≤ w2 t :=
  w2_mem_Ici ht

theorem w2_pos {t : ℝ} (ht : 0 ≤ t) : 0 < w2 t :=
  zero_lt_one.trans_le (one_le_w2 ht)

theorem w2_sub_one_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w2 t - 1 :=
  sub_nonneg.mpr (one_le_w2 ht)

/-- For $t > 0$, $1 < w_2(t)$. -/
theorem one_lt_w2 {t : ℝ} (ht : 0 < t) : 1 < w2 t := by
  have hmem := neg_exp_neg_one_add_mem_Ioo ht
  have hlt : lambertWLower (-exp (-(1 + t))) < -1 := lambertWLower_lt_neg_one hmem
  rw [w2_def]
  linarith

theorem w2_sub_one_pos {t : ℝ} (ht : 0 < t) : 0 < w2 t - 1 :=
  sub_pos.mpr (one_lt_w2 ht)

/-- For $t \ge 0$, $w_2(t) = 1$ if and only if $t = 0$. -/
theorem w2_eq_one_iff {t : ℝ} (ht : 0 ≤ t) : w2 t = 1 ↔ t = 0 := by
  constructor
  · intro h
    by_contra hne
    have hgt : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    linarith [one_lt_w2 hgt]
  · rintro rfl
    exact w2_zero

/-- For $t \ge 0$, $w_2(t) - 1 = 0$ if and only if $t = 0$. -/
theorem w2_sub_one_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) : w2 t - 1 = 0 ↔ t = 0 := by
  rw [sub_eq_zero, w2_eq_one_iff ht]

/-- For $t \ge 0$, $w_1(t)$ solves $f(w_1(t)) = w_1(t) - \log w_1(t) = 1 + t$ (Lemma III.2). -/
theorem klAuxFun_w1 {t : ℝ} (ht : 0 ≤ t) : klAuxFun (w1 t) = 1 + t := by
  rw [klAuxFun_eq_one_add_iff_neg_mul_exp_neg (w1_pos ht), w1_def, neg_neg]
  exact lambertW_mul_exp (neg_exp_neg_one_add_mem_Ico ht).1

/-- Logarithmic identity $\log w_1(t) = w_1(t) - (1 + t)$ for $t \ge 0$. -/
theorem log_w1 {t : ℝ} (ht : 0 ≤ t) : log (w1 t) = w1 t - (1 + t) := by
  have h := klAuxFun_w1 ht
  rw [klAuxFun_def] at h
  linarith

/-- For $t \ge 0$, $w_2(t)$ solves $f(w_2(t)) = w_2(t) - \log w_2(t) = 1 + t$ (Lemma III.2). -/
theorem klAuxFun_w2 {t : ℝ} (ht : 0 ≤ t) : klAuxFun (w2 t) = 1 + t := by
  rw [klAuxFun_eq_one_add_iff_neg_mul_exp_neg (w2_pos ht), w2_def, neg_neg]
  exact lambertWLower_mul_exp (neg_exp_neg_one_add_mem_Ico ht)

/-- Logarithmic identity $\log w_2(t) = w_2(t) - (1 + t)$ for $t \ge 0$. -/
theorem log_w2 {t : ℝ} (ht : 0 ≤ t) : log (w2 t) = w2 t - (1 + t) := by
  have h := klAuxFun_w2 ht
  rw [klAuxFun_def] at h
  linarith

/-- Left inverse property of $w_1$ on $(0, 1]$: for $x \in (0, 1]$, $w_1(x - \log x - 1) = x$. -/
theorem w1_klAuxFun_sub_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    w1 (klAuxFun x - 1) = x := by
  have ht : 0 ≤ klAuxFun x - 1 := sub_nonneg.mpr (one_le_klAuxFun hx0)
  have heq : klAuxFun (w1 (klAuxFun x - 1)) = klAuxFun x := by
    rw [klAuxFun_w1 ht, add_sub_cancel]
  exact strictAntiOn_klAuxFun_Ioc.injOn (w1_mem_Ioc ht) ⟨hx0, hx1⟩ heq

/-- Left inverse property of $w_2$ on $[1, \infty)$: for $x \ge 1$, $w_2(x - \log x - 1) = x$. -/
theorem w2_klAuxFun_sub_one {x : ℝ} (hx : 1 ≤ x) :
    w2 (klAuxFun x - 1) = x := by
  have ht : 0 ≤ klAuxFun x - 1 := sub_nonneg.mpr (one_le_klAuxFun (zero_lt_one.trans_le hx))
  have heq : klAuxFun (w2 (klAuxFun x - 1)) = klAuxFun x := by
    rw [klAuxFun_w2 ht, add_sub_cancel]
  exact strictMonoOn_klAuxFun_Ici.injOn (w2_mem_Ici ht) hx heq

/-- **Lemma III.2 (complete root classification)**: for $t \ge 0$ and $x > 0$,
$f(x) = x - \log x = 1 + t$ if and only if $x = w_1(t)$ or $x = w_2(t)$. -/
theorem klAuxFun_eq_one_add_iff {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    klAuxFun x = 1 + t ↔ x = w1 t ∨ x = w2 t := by
  constructor
  · intro h
    have ht_eq : t = klAuxFun x - 1 := by linarith
    rcases le_total x 1 with hx1 | hx1
    · left
      rw [ht_eq, w1_klAuxFun_sub_one hx hx1]
    · right
      rw [ht_eq, w2_klAuxFun_sub_one hx1]
  · rintro (rfl | rfl)
    · exact klAuxFun_w1 ht
    · exact klAuxFun_w2 ht

/-- Characterization of $w_2(t)$ as the unique solution $x \ge 1$ of $x - \log x = 1 + t$ for
$t \ge 0$. -/
theorem klAuxFun_eq_one_add_iff_eq_w2 {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    klAuxFun x = 1 + t ↔ x = w2 t := by
  constructor
  · intro h
    have ht_eq : t = klAuxFun x - 1 := by linarith
    rw [ht_eq, w2_klAuxFun_sub_one hx]
  · rintro rfl
    exact klAuxFun_w2 ht

/-- For $x \ge 1$ and $t \ge 0$, $x - \log x \le 1 + t$ if and only if $x \le w_2(t)$. -/
theorem klAuxFun_le_one_add_iff_le_w2 {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t) :
    klAuxFun x ≤ 1 + t ↔ x ≤ w2 t := by
  rw [← klAuxFun_w2 ht]
  exact strictMonoOn_klAuxFun_Ici.le_iff_le hx (w2_mem_Ici ht)

/-- For $x \in \mathbb{R}$ and $t \ge 0$, if $x - \log x \le 1 + t$ then $x \le w_2(t)$. -/
theorem le_w2_of_klAuxFun_le {x t : ℝ} (ht : 0 ≤ t) (h : klAuxFun x ≤ 1 + t) :
    x ≤ w2 t := by
  rcases le_total x 1 with hx1 | hx1
  · exact hx1.trans (one_le_w2 ht)
  · exact (klAuxFun_le_one_add_iff_le_w2 hx1 ht).mp h

/-- Strict antitonicity of $w_1$ on $[0, \infty)$. -/
theorem strictAntiOn_w1 : StrictAntiOn w1 (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : klAuxFun (w1 t₁) < klAuxFun (w1 t₂) := by
    rw [klAuxFun_w1 ht₁, klAuxFun_w1 ht₂]
    linarith
  by_contra hnot
  push Not at hnot
  have h2 : klAuxFun (w1 t₂) ≤ klAuxFun (w1 t₁) :=
    strictAntiOn_klAuxFun_Ioc.antitoneOn (w1_mem_Ioc ht₁) (w1_mem_Ioc ht₂) hnot
  linarith

/-- Strict monotonicity of $w_2$ on $[0, \infty)$. -/
theorem strictMonoOn_w2 : StrictMonoOn w2 (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : klAuxFun (w2 t₁) < klAuxFun (w2 t₂) := by
    rw [klAuxFun_w2 ht₁, klAuxFun_w2 ht₂]
    linarith
  by_contra hnot
  push Not at hnot
  have h2 : klAuxFun (w2 t₂) ≤ klAuxFun (w2 t₁) :=
    strictMonoOn_klAuxFun_Ici.monotoneOn (w2_mem_Ici ht₂) (w2_mem_Ici ht₁) hnot
  linarith

/-- Monotonicity of $w_2$ on $[0, \infty)$. -/
theorem monotoneOn_w2 : MonotoneOn w2 (Ici 0) :=
  strictMonoOn_w2.monotoneOn

/-- Continuity of $w_1$ on $[0, \infty)$. -/
theorem continuousOn_w1 : ContinuousOn w1 (Ici 0) := by
  have hmap : MapsTo (fun t : ℝ ↦ -exp (-(1 + t))) (Ici 0) (Ici (-exp (-1))) :=
    fun t ht ↦ (neg_exp_neg_one_add_mem_Ico ht).1
  have hinner : Continuous (fun t : ℝ ↦ -exp (-(1 + t))) := by fun_prop
  exact (continuousOn_lambertW.comp hinner.continuousOn hmap).neg

/-- Continuity of $w_2$ on $[0, \infty)$. -/
theorem continuousOn_w2 : ContinuousOn w2 (Ici 0) := by
  have hmap : MapsTo (fun t : ℝ ↦ -exp (-(1 + t))) (Ici 0) (Ico (-exp (-1)) 0) :=
    fun t ht ↦ neg_exp_neg_one_add_mem_Ico ht
  have hinner : Continuous (fun t : ℝ ↦ -exp (-(1 + t))) := by fun_prop
  exact (continuousOn_lambertWLower.comp hinner.continuousOn hmap).neg

/-- Continuity of $w_2$ at every $t > 0$. -/
theorem continuousAt_w2 {t : ℝ} (ht : 0 < t) : ContinuousAt w2 t :=
  continuousOn_w2.continuousAt (Ici_mem_nhds ht)

/-- Derivative of $w_2$ on $(0, \infty)$: $w_2'(t) = \frac{w_2(t)}{w_2(t) - 1}$. -/
theorem hasDerivAt_w2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt w2 (w2 t / (w2 t - 1)) t := by
  set c : ℝ := -exp (-(1 + t))
  have hc_mem : c ∈ Ioo (-exp (-1)) 0 := neg_exp_neg_one_add_mem_Ioo ht
  have hinner : HasDerivAt (fun s : ℝ ↦ -exp (-(1 + s))) (-c) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 + s)) (-1) t :=
      ((hasDerivAt_id t).const_add 1).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ -exp (-(1 + s))) (-(exp (-(1 + t)) * (-1))) t :=
      h1.exp.neg
    convert h2 using 1
    dsimp [c]
    ring
  have hW : HasDerivAt lambertWLower (lambertWLower c / (c * (1 + lambertWLower c))) c :=
    hasDerivAt_lambertWLower_of_ne_zero hc_mem
  have hcomp : HasDerivAt w2 (-(lambertWLower c / (c * (1 + lambertWLower c)) * (-c))) t :=
    (hW.comp t hinner).neg
  convert hcomp using 1
  have hc_ne : c ≠ 0 := hc_mem.2.ne
  have h1W : 1 + lambertWLower c = -(w2 t - 1) := by
    change 1 + lambertWLower c = -(-lambertWLower c - 1)
    ring
  have hW_eq : lambertWLower c = -w2 t := by
    change lambertWLower c = -(-lambertWLower c)
    ring
  have hden_ne : w2 t - 1 ≠ 0 := (w2_sub_one_pos ht).ne'
  rw [h1W, hW_eq]
  field_simp [hc_ne, hden_ne]

/-- `deriv w2 t = w2 t / (w2 t - 1)` for $t > 0$. -/
theorem deriv_w2 {t : ℝ} (ht : 0 < t) :
    deriv w2 t = w2 t / (w2 t - 1) :=
  (hasDerivAt_w2 ht).deriv

/-- Root asymmetry for $x - \log x$: for every $u \in (0, 1)$,
$f(1 + u) < f(1 - u)$. -/
theorem klAuxFun_one_add_lt_klAuxFun_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    klAuxFun (1 + u) < klAuxFun (1 - u) := by
  let g : ℝ → ℝ := fun s ↦ klAuxFun (1 - s) - klAuxFun (1 + s)
  have hcont : ContinuousOn g (Icc 0 u) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (continuousOn_const.sub continuousOn_id).sub ?_
      refine (continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_)
      simp only [mem_compl_singleton_iff]
      linarith [hs.2]
    · refine (continuousOn_const.add continuousOn_id).sub ?_
      refine (continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun s hs ↦ ?_)
      simp only [mem_compl_singleton_iff]
      linarith [hs.1]
  have hmono : StrictMonoOn g (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have h1add_pos : 0 < 1 + s := by linarith [hs.1]
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hadd : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s :=
      (hasDerivAt_id s).const_add 1
    have hd1 : HasDerivAt (fun r ↦ klAuxFun (1 - r)) ((1 - (1 - s)⁻¹) * (-1)) s :=
      HasDerivAt.comp s (hasDerivAt_klAuxFun h1s_pos.ne') hsub
    have hd2 : HasDerivAt (fun r ↦ klAuxFun (1 + r)) ((1 - (1 + s)⁻¹) * 1) s :=
      HasDerivAt.comp s (hasDerivAt_klAuxFun h1add_pos.ne') hadd
    have hdg : HasDerivAt g ((1 - (1 - s)⁻¹) * (-1) - (1 - (1 + s)⁻¹) * 1) s :=
      hd1.sub hd2
    rw [hdg.deriv]
    have hpos : 0 < 2 * s ^ 2 / ((1 - s) * (1 + s)) := by
      have : 0 < s := hs.1
      positivity
    have heq : (1 - (1 - s)⁻¹) * (-1) - (1 - (1 + s)⁻¹) * 1 =
        2 * s ^ 2 / ((1 - s) * (1 + s)) := by
      field_simp [h1s_pos.ne', h1add_pos.ne']
      ring
    linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : 0 < g u := hg0 ▸ hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  dsimp [g] at hgu
  linarith

/-- For every $t > 0$, $1 - w_1(t) < w_2(t) - 1$ (equivalently $w_1(t) + w_2(t) > 2$). -/
theorem one_sub_w1_lt_w2_sub_one {t : ℝ} (ht : 0 < t) :
    1 - w1 t < w2 t - 1 := by
  set u : ℝ := 1 - w1 t
  have hu0 : 0 < u := sub_pos.mpr (w1_lt_one ht)
  have hu1 : u < 1 := by
    dsimp [u]
    linarith [w1_pos ht.le]
  have h1u : 1 - u = w1 t := by
    dsimp [u]
    ring
  have hlt : klAuxFun (1 + u) < klAuxFun (w2 t) := by
    calc klAuxFun (1 + u) < klAuxFun (1 - u) := klAuxFun_one_add_lt_klAuxFun_one_sub hu0 hu1
      _ = klAuxFun (w1 t) := by rw [h1u]
      _ = 1 + t := klAuxFun_w1 ht.le
      _ = klAuxFun (w2 t) := (klAuxFun_w2 ht.le).symm
  have h1add_ge : 1 ≤ 1 + u := by linarith
  by_contra hnot
  push Not at hnot
  have hle : 1 + u ≥ w2 t := by linarith
  have hmono : klAuxFun (w2 t) ≤ klAuxFun (1 + u) :=
    strictMonoOn_klAuxFun_Ici.monotoneOn (w2_mem_Ici ht.le) h1add_ge hle
  linarith

/-- For any $x > 0$ and $t \ge 0$ satisfying $x - \log x = 1 + t$, $|x - 1| \le w_2(t) - 1$. -/
theorem abs_sub_one_le_w2_sub_one {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (h : klAuxFun x = 1 + t) :
    |x - 1| ≤ w2 t - 1 := by
  rcases (klAuxFun_eq_one_add_iff hx ht).mp h with rfl | rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr (w1_le_one ht)), neg_sub]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · exact (one_sub_w1_lt_w2_sub_one ht_pos).le
  · rw [abs_of_nonneg (w2_sub_one_nonneg ht)]

/-- For $x > 0$ and $t \ge 0$ satisfying $x - \log x = 1 + t$, $(x - 1)^2 = (w_2(t) - 1)^2$
if and only if $x = w_2(t)$. -/
theorem sq_sub_one_eq_sq_w2_sub_one_iff {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (h : klAuxFun x = 1 + t) :
    (x - 1) ^ 2 = (w2 t - 1) ^ 2 ↔ x = w2 t := by
  constructor
  · intro hsq
    rcases (klAuxFun_eq_one_add_iff hx ht).mp h with rfl | rfl
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · have hlt := one_sub_w1_lt_w2_sub_one ht_pos
        have hpos : 0 < 1 - w1 t := sub_pos.mpr (w1_lt_one ht_pos)
        have hsq_lt : (w1 t - 1) ^ 2 < (w2 t - 1) ^ 2 := by
          nlinarith
        linarith
    · rfl
  · rintro rfl
    rfl

/-! ### 3. Square-root bounds on $w_2(t) - 1$ (Lemma C.3) and small-$t$ asymptotics -/

/-- **Lemma C.3 (`\label{lem_W2tGreatSqrt2t}`, `appendix/MaxH.tex:83`)**:
for all $t > 0$, $\sqrt{2t} < w_2(t) - 1$. -/
theorem sqrt_two_mul_lt_w2_sub_one {t : ℝ} (ht : 0 < t) :
    √(2 * t) < w2 t - 1 := by
  set x : ℝ := w2 t
  have hx1 : 1 < x := one_lt_w2 ht
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have ht_eq : t = x - log x - 1 := by
    have h := klAuxFun_w2 ht.le
    rw [klAuxFun_def] at h
    linarith
  let r : ℝ → ℝ := fun u ↦ 2⁻¹ * (u - 1) ^ 2 - (klAuxFun u - 1)
  have hr_cont : ContinuousOn r (Icc 1 x) := by
    have hlog : ContinuousOn log (Icc 1 x) :=
      continuousOn_log.mono fun u (hu : u ∈ Icc 1 x) ↦ (zero_lt_one.trans_le hu.1).ne'
    refine ((continuousOn_id.sub continuousOn_const).pow 2 |>.const_mul 2⁻¹).sub ?_
    exact (continuousOn_id.sub hlog).sub continuousOn_const
  have hr_mono : StrictMonoOn r (Icc 1 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 x) hr_cont fun u hu ↦ ?_
    rw [interior_Icc, mem_Ioo] at hu
    have hu_pos : 0 < u := zero_lt_one.trans hu.1
    have hd1 : HasDerivAt (fun v : ℝ ↦ 2⁻¹ * (v - 1) ^ 2) (u - 1) u := by
      have hsub : HasDerivAt (fun v : ℝ ↦ v - 1) 1 u := (hasDerivAt_id u).sub_const 1
      convert (hsub.pow 2).const_mul (2⁻¹ : ℝ) using 1
      ring
    have hd2 : HasDerivAt (fun v : ℝ ↦ klAuxFun v - 1) (1 - u⁻¹) u :=
      (hasDerivAt_klAuxFun hu_pos.ne').sub_const 1
    have hdr : HasDerivAt r ((u - 1) - (1 - u⁻¹)) u := hd1.sub hd2
    rw [hdr.deriv]
    have hpos : 0 < (u - 1) ^ 2 / u := div_pos (sq_pos_of_pos (sub_pos.mpr hu.1)) hu_pos
    have heq : (u - 1) - (1 - u⁻¹) = (u - 1) ^ 2 / u := by
      field_simp [hu_pos.ne']
    linarith
  have hr1 : r 1 = 0 := by simp [r]
  have hrx : 0 < r x := hr1 ▸ hr_mono ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1
  dsimp [r, klAuxFun] at hrx
  rw [← ht_eq] at hrx
  have hsq : 2 * t < (x - 1) ^ 2 := by linarith
  have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
  rwa [Real.sqrt_sq (sub_pos.mpr hx1).le] at hsqrt

/-- Nonnegative version of Lemma C.3: for all $t \ge 0$, $\sqrt{2t} \le w_2(t) - 1$. -/
theorem sqrt_two_mul_le_w2_sub_one {t : ℝ} (ht : 0 ≤ t) :
    √(2 * t) ≤ w2 t - 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · exact (sqrt_two_mul_lt_w2_sub_one ht_pos).le

/-- Companion upper bound to Lemma C.3: for all $t > 0$, $w_2(t) - 1 < \sqrt{2t} + t$. -/
theorem w2_sub_one_lt_sqrt_two_mul_add {t : ℝ} (ht : 0 < t) :
    w2 t - 1 < √(2 * t) + t := by
  set u : ℝ := w2 t - 1
  have hu : 0 < u := w2_sub_one_pos ht
  have h1u : 0 < 1 + u := by linarith
  have hw2 : w2 t = 1 + u := by dsimp [u]; ring
  have ht_eq : t = u - log (1 + u) := by
    have h := klAuxFun_w2 ht.le
    rw [klAuxFun_def, hw2] at h
    linarith
  have hsub_eq : u - t = log (1 + u) := by linarith
  let φ : ℝ → ℝ := fun s ↦ 2 * (s - log (1 + s)) - (log (1 + s)) ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 u) := by
    have hlog : ContinuousOn (fun s : ℝ ↦ log (1 + s)) (Icc 0 u) :=
      continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun s hs ↦ by
        simp only [mem_compl_singleton_iff]; linarith [hs.1]
    exact ((continuousOn_id.sub hlog).const_mul 2).sub (hlog.pow 2)
  have hφ_mono : StrictMonoOn φ (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hφ_cont fun s hs ↦ ?_
    rw [interior_Icc, mem_Ioo] at hs
    have hs_pos : 0 < s := hs.1
    have h1s_pos : 0 < 1 + s := by linarith
    have hd_log : HasDerivAt (fun r : ℝ ↦ log (1 + r)) ((1 + s)⁻¹ * 1) s :=
      HasDerivAt.comp s (hasDerivAt_log h1s_pos.ne') ((hasDerivAt_id s).const_add 1)
    have hd1 : HasDerivAt (fun r : ℝ ↦ 2 * (r - log (1 + r)))
        (2 * (1 - (1 + s)⁻¹ * 1)) s :=
      ((hasDerivAt_id s).sub hd_log).const_mul 2
    have hd2 : HasDerivAt (fun r : ℝ ↦ (log (1 + r)) ^ 2)
        ((2 : ℕ) * (log (1 + s)) ^ (2 - 1) * ((1 + s)⁻¹ * 1)) s :=
      hd_log.pow 2
    have hdφ : HasDerivAt φ
        (2 * (1 - (1 + s)⁻¹ * 1) - (2 : ℕ) * (log (1 + s)) ^ (2 - 1) * ((1 + s)⁻¹ * 1)) s :=
      hd1.sub hd2
    rw [hdφ.deriv]
    have hlog_lt : log (1 + s) < s := by
      have hle := log_le_sub_one_of_pos h1s_pos
      have hne : 1 + s ≠ 1 := by linarith
      have hkl_ne : klAuxFun (1 + s) ≠ 1 := mt (klAuxFun_eq_one_iff h1s_pos).mp hne
      rw [klAuxFun_def] at hkl_ne
      exact lt_of_le_of_ne (by linarith) (by intro heq; apply hkl_ne; linarith)
    have heq : 2 * (1 - (1 + s)⁻¹ * 1) -
        (2 : ℕ) * (log (1 + s)) ^ (2 - 1) * ((1 + s)⁻¹ * 1) =
        2 * (s - log (1 + s)) / (1 + s) := by
      push_cast
      field_simp [h1s_pos.ne']
      ring
    rw [heq]
    exact div_pos (by linarith) h1s_pos
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφu : 0 < φ u := hφ0 ▸ hφ_mono ⟨le_rfl, hu.le⟩ ⟨hu.le, le_rfl⟩ hu
  dsimp [φ] at hφu
  rw [← ht_eq, ← hsub_eq] at hφu
  have hsq : (u - t) ^ 2 < 2 * t := by linarith
  have hlog_pos : 0 < u - t := by
    rw [hsub_eq]
    exact log_pos (by linarith)
  have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq
  rw [Real.sqrt_sq hlog_pos.le] at hsqrt
  linarith

/-- Nonnegative version of the upper bound: for all $t \ge 0$, $w_2(t) - 1 \le \sqrt{2t} + t$. -/
theorem w2_sub_one_le_sqrt_two_mul_add {t : ℝ} (ht : 0 ≤ t) :
    w2 t - 1 ≤ √(2 * t) + t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · exact (w2_sub_one_lt_sqrt_two_mul_add ht_pos).le

/-- Small-$\epsilon$ asymptotic expansion $w_2(\epsilon) - (1 + \sqrt{2\epsilon}) = O(\epsilon)$
on `𝓝[>] 0` (Equation (J.191) used in the proof of Theorem IV.4,
`appendix/KLSupremumForEpsilon.tex:6`). -/
theorem isBigO_w2_sub_one_sub_sqrt :
    (fun ε : ℝ ↦ w2 ε - (1 + √(2 * ε))) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [mem_Ioi] at hε
  have h1 := sqrt_two_mul_lt_w2_sub_one hε
  have h2 := w2_sub_one_lt_sqrt_two_mul_add hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hε,
    show w2 ε - (1 + √(2 * ε)) = (w2 ε - 1) - √(2 * ε) by ring,
    abs_of_pos (by linarith)]
  linarith

/-! ### 4. Superadditivity of $(w_2(t) - 1)^2$ and Lemma B.2 -/

/-- Derivative of $(w_2(t) - 1)^2$ on $(0, \infty)$:
$\frac{d}{dt}[(w_2(t) - 1)^2] = 2 w_2(t)$. -/
theorem hasDerivAt_w2_sub_one_sq {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (w2 s - 1) ^ 2) (2 * w2 t) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ w2 s - 1) (w2 t / (w2 t - 1)) t :=
    (hasDerivAt_w2 ht).sub_const 1
  have hpow := hsub.pow 2
  convert hpow using 1
  have hne : w2 t - 1 ≠ 0 := (w2_sub_one_pos ht).ne'
  push_cast
  field_simp [hne]

/-- **Strict superadditivity of $(w_2(t) - 1)^2$**: for any $x_1 > 0$ and $x_2 > 0$,
$(w_2(x_1) - 1)^2 + (w_2(x_2) - 1)^2 < (w_2(x_1 + x_2) - 1)^2$. -/
theorem w2_sub_one_sq_add_lt {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (w2 x₁ - 1) ^ 2 + (w2 x₂ - 1) ^ 2 < (w2 (x₁ + x₂) - 1) ^ 2 := by
  let d : ℝ → ℝ := fun s ↦ (w2 (x₁ + s) - 1) ^ 2 - (w2 x₁ - 1) ^ 2 - (w2 s - 1) ^ 2
  have hd_cont : ContinuousOn d (Icc 0 x₂) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ w2 (x₁ + s)) (Icc 0 x₂) :=
      continuousOn_w2.comp (continuousOn_const.add continuousOn_id) fun s hs ↦ by
        simp only [mem_Ici]; linarith [hs.1]
    have h2 : ContinuousOn w2 (Icc 0 x₂) :=
      continuousOn_w2.mono fun s hs ↦ hs.1
    exact (((h1.sub continuousOn_const).pow 2).sub continuousOn_const).sub
      ((h2.sub continuousOn_const).pow 2)
  have hd_mono : StrictMonoOn d (Icc 0 x₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₂) hd_cont fun s hs ↦ ?_
    rw [interior_Icc, mem_Ioo] at hs
    have hs_pos : 0 < s := hs.1
    have hx₁s_pos : 0 < x₁ + s := add_pos hx₁ hs_pos
    have hd1 : HasDerivAt (fun r : ℝ ↦ (w2 (x₁ + r) - 1) ^ 2)
        ((2 * w2 (x₁ + s)) * 1) s :=
      HasDerivAt.comp s (hasDerivAt_w2_sub_one_sq hx₁s_pos) ((hasDerivAt_id s).const_add x₁)
    have hd2 : HasDerivAt (fun r : ℝ ↦ (w2 r - 1) ^ 2) (2 * w2 s) s :=
      hasDerivAt_w2_sub_one_sq hs_pos
    have hd_all : HasDerivAt d ((2 * w2 (x₁ + s)) * 1 - 2 * w2 s) s :=
      (hd1.sub_const ((w2 x₁ - 1) ^ 2)).sub hd2
    rw [hd_all.deriv]
    have hw_lt : w2 s < w2 (x₁ + s) :=
      strictMonoOn_w2 hs_pos.le hx₁s_pos.le (lt_add_of_pos_left s hx₁)
    linarith
  have hd0 : d 0 = 0 := by simp [d]
  have hdx₂ : 0 < d x₂ := hd0 ▸ hd_mono ⟨le_rfl, hx₂.le⟩ ⟨hx₂.le, le_rfl⟩ hx₂
  dsimp [d] at hdx₂
  linarith

/-- **Superadditivity of $(w_2(t) - 1)^2$**: for any $x_1 \ge 0$ and $x_2 \ge 0$,
$(w_2(x_1) - 1)^2 + (w_2(x_2) - 1)^2 \le (w_2(x_1 + x_2) - 1)^2$. -/
theorem w2_sub_one_sq_add_le {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    (w2 x₁ - 1) ^ 2 + (w2 x₂ - 1) ^ 2 ≤ (w2 (x₁ + x₂) - 1) ^ 2 := by
  rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos
  · simp
  · rcases eq_or_lt_of_le hx₂ with rfl | hx₂_pos
    · simp
    · exact (w2_sub_one_sq_add_lt hx₁_pos hx₂_pos).le

/-- Equality characterization for superadditivity of $(w_2(t) - 1)^2$: for $x_1, x_2 \ge 0$,
$(w_2(x_1) - 1)^2 + (w_2(x_2) - 1)^2 = (w_2(x_1 + x_2) - 1)^2 \iff x_1 = 0 \lor x_2 = 0$. -/
theorem w2_sub_one_sq_add_eq_iff {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    (w2 x₁ - 1) ^ 2 + (w2 x₂ - 1) ^ 2 = (w2 (x₁ + x₂) - 1) ^ 2 ↔ x₁ = 0 ∨ x₂ = 0 := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁ (Ne.symm hnot.1)
    have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂ (Ne.symm hnot.2)
    linarith [w2_sub_one_sq_add_lt hx₁_pos hx₂_pos]
  · rintro (rfl | rfl) <;> simp

/-- Finite-sum superadditivity of $(w_2(t) - 1)^2$: for any finite index set $s$ and
$x_i \ge 0$, $\sum_{i \in s} (w_2(x_i) - 1)^2 \le (w_2(\sum_{i \in s} x_i) - 1)^2$. -/
theorem sum_w2_sub_one_sq_le {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, (w2 (x i) - 1) ^ 2 ≤ (w2 (∑ i ∈ s, x i) - 1) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs0
    exact (add_le_add_right (ih hs0) ((w2 (x a) - 1) ^ 2)).trans' (by linarith) |>.trans
      (w2_sub_one_sq_add_le ha0 hsum0)

/-- Equality in finite-sum superadditivity of $(w_2(t) - 1)^2$ with positive total sum:
if $x_i \ge 0$, $\sum_{i \in s} x_i > 0$, and
$\sum_{i \in s} (w_2(x_i) - 1)^2 = (w_2(\sum_{i \in s} x_i) - 1)^2$, then there exists $i_0 \in s$
such that $x_{i_0} = \sum_{i \in s} x_i$ and $x_j = 0$ for all $j \in s \setminus \{i_0\}$. -/
theorem exists_eq_sum_of_sum_w2_sub_one_sq_eq {ι : Type*} (s : Finset ι)
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) (hpos : 0 < ∑ i ∈ s, x i)
    (heq : ∑ i ∈ s, (w2 (x i) - 1) ^ 2 = (w2 (∑ i ∈ s, x i) - 1) ^ 2) :
    ∃ i₀ ∈ s, x i₀ = ∑ i ∈ s, x i ∧ ∀ j ∈ s, j ≠ i₀ → x j = 0 := by
  classical
  obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ : ∃ i₀ ∈ s, 0 < x i₀ := by
    by_contra hnot
    push Not at hnot
    have hzero : ∑ i ∈ s, x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnot i hi) (hx i hi)
    linarith
  have hsplit_x : ∑ i ∈ s, x i = x i₀ + ∑ i ∈ s.erase i₀, x i :=
    (Finset.add_sum_erase s x hi₀_mem).symm
  have hsplit_sq : ∑ i ∈ s, (w2 (x i) - 1) ^ 2 =
      (w2 (x i₀) - 1) ^ 2 + ∑ i ∈ s.erase i₀, (w2 (x i) - 1) ^ 2 :=
    (Finset.add_sum_erase s (fun i ↦ (w2 (x i) - 1) ^ 2) hi₀_mem).symm
  have herase_nn : ∀ i ∈ s.erase i₀, 0 ≤ x i :=
    fun i hi ↦ hx i (Finset.mem_of_mem_erase hi)
  have hsum_erase_nn : 0 ≤ ∑ i ∈ s.erase i₀, x i := Finset.sum_nonneg herase_nn
  have hle1 : ∑ i ∈ s.erase i₀, (w2 (x i) - 1) ^ 2 ≤ (w2 (∑ i ∈ s.erase i₀, x i) - 1) ^ 2 :=
    sum_w2_sub_one_sq_le (s.erase i₀) herase_nn
  have hle2 : (w2 (x i₀) - 1) ^ 2 + (w2 (∑ i ∈ s.erase i₀, x i) - 1) ^ 2 ≤
      (w2 (x i₀ + ∑ i ∈ s.erase i₀, x i) - 1) ^ 2 :=
    w2_sub_one_sq_add_le hi₀_pos.le hsum_erase_nn
  have heq_rhs : (w2 (∑ i ∈ s, x i) - 1) ^ 2 = (w2 (x i₀ + ∑ i ∈ s.erase i₀, x i) - 1) ^ 2 := by
    rw [hsplit_x]
  have heq2 : (w2 (x i₀) - 1) ^ 2 + (w2 (∑ i ∈ s.erase i₀, x i) - 1) ^ 2 =
      (w2 (x i₀ + ∑ i ∈ s.erase i₀, x i) - 1) ^ 2 := by
    linarith
  have herase_zero : ∑ i ∈ s.erase i₀, x i = 0 := by
    rcases (w2_sub_one_sq_add_eq_iff hi₀_pos.le hsum_erase_nn).mp heq2 with h0 | h0
    · linarith
    · exact h0
  refine ⟨i₀, hi₀_mem, by linarith, fun j hj hjne ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg herase_nn).mp herase_zero j
    (Finset.mem_erase.mpr ⟨hjne, hj⟩)

/-- **Lemma B.2 (`\label{lem_IeqOfW2(x/2)}`, `appendix/MaxSigmaFun.tex:62`)**:
for all $x \ge 0$, $\sqrt{2}(w_2(x / 2) - 1) \le w_2(x) - 1$. -/
theorem sqrt_two_mul_w2_half_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    √2 * (w2 (x / 2) - 1) ≤ w2 x - 1 := by
  have hhalf : 0 ≤ x / 2 := div_nonneg hx zero_le_two
  have hsq : 2 * (w2 (x / 2) - 1) ^ 2 ≤ (w2 x - 1) ^ 2 := by
    have h := w2_sub_one_sq_add_le hhalf hhalf
    rw [add_halves] at h
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (w2_sub_one_nonneg hhalf),
    Real.sqrt_sq (w2_sub_one_nonneg hx)] at hsqrt
  exact hsqrt

/-- **Lemma B.2 equality characterization (`\label{lem_IeqOfW2(x/2)}`,
`appendix/MaxSigmaFun.tex:67`)**: for $x \ge 0$,
$w_2(x) - 1 = \sqrt{2}(w_2(x / 2) - 1)$ if and only if $x = 0$. -/
theorem w2_sub_one_eq_sqrt_two_mul_w2_half_sub_one_iff {x : ℝ} (hx : 0 ≤ x) :
    w2 x - 1 = √2 * (w2 (x / 2) - 1) ↔ x = 0 := by
  constructor
  · intro h
    have hhalf : 0 ≤ x / 2 := div_nonneg hx zero_le_two
    have hsq : (w2 (x / 2) - 1) ^ 2 + (w2 (x / 2) - 1) ^ 2 = (w2 (x / 2 + x / 2) - 1) ^ 2 := by
      rw [add_halves, h, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rcases (w2_sub_one_sq_add_eq_iff hhalf hhalf).mp hsq with h0 | h0 <;> linarith
  · rintro rfl
    simp

/-- Strict inequality form of Lemma B.2: for all $x > 0$,
$\sqrt{2}(w_2(x / 2) - 1) < w_2(x) - 1$. -/
theorem sqrt_two_mul_w2_half_sub_one_lt {x : ℝ} (hx : 0 < x) :
    √2 * (w2 (x / 2) - 1) < w2 x - 1 :=
  lt_of_le_of_ne (sqrt_two_mul_w2_half_sub_one_le hx.le)
    (Ne.symm ((w2_sub_one_eq_sqrt_two_mul_w2_half_sub_one_iff hx.le).not.mpr hx.ne'))

/-! ### 5. Auxiliary domain $\Omega(\Delta_1, \Delta_2)$ and functions $F, G, H$ -/

/-- The rectangular domain $\Omega(\Delta_1, \Delta_2) = [0, 2\Delta_1] \times [0, 2\Delta_2]$
from Section III (Table I). -/
def omegaDomain (Δ₁ Δ₂ : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (2 * Δ₁) ×ˢ Icc 0 (2 * Δ₂)

/-- Definitional unfolding of `omegaDomain`. -/
theorem omegaDomain_def (Δ₁ Δ₂ : ℝ) :
    omegaDomain Δ₁ Δ₂ = Icc 0 (2 * Δ₁) ×ˢ Icc 0 (2 * Δ₂) := by rfl

@[simp, grind =]
theorem mem_omegaDomain_iff {p : ℝ × ℝ} {Δ₁ Δ₂ : ℝ} :
    p ∈ omegaDomain Δ₁ Δ₂ ↔ (0 ≤ p.1 ∧ p.1 ≤ 2 * Δ₁) ∧ (0 ≤ p.2 ∧ p.2 ≤ 2 * Δ₂) :=
  Iff.rfl

/-- The interior
$\mathrm{int}(\Omega(\Delta_1, \Delta_2)) = (0, 2\Delta_1) \times (0, 2\Delta_2)$
from Section III (Table I). -/
def intOmegaDomain (Δ₁ Δ₂ : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 (2 * Δ₁) ×ˢ Ioo 0 (2 * Δ₂)

/-- Definitional unfolding of `intOmegaDomain`. -/
theorem intOmegaDomain_def (Δ₁ Δ₂ : ℝ) :
    intOmegaDomain Δ₁ Δ₂ = Ioo 0 (2 * Δ₁) ×ˢ Ioo 0 (2 * Δ₂) := by rfl

@[simp, grind =]
theorem mem_intOmegaDomain_iff {p : ℝ × ℝ} {Δ₁ Δ₂ : ℝ} :
    p ∈ intOmegaDomain Δ₁ Δ₂ ↔ (0 < p.1 ∧ p.1 < 2 * Δ₁) ∧ (0 < p.2 ∧ p.2 < 2 * Δ₂) :=
  Iff.rfl

/-- Topological interior identification: `interior (omegaDomain Δ₁ Δ₂) = intOmegaDomain Δ₁ Δ₂`. -/
theorem interior_omegaDomain (Δ₁ Δ₂ : ℝ) :
    interior (omegaDomain Δ₁ Δ₂) = intOmegaDomain Δ₁ Δ₂ := by
  rw [omegaDomain_def, intOmegaDomain_def, interior_prod_eq, interior_Icc, interior_Icc]

/-- The auxiliary bivariate function $F(x, y) = (w_2(x) - 1)(w_2(y) - 1) + x + y$ from
Section III (Table I). -/
def auxF (x y : ℝ) : ℝ :=
  (w2 x - 1) * (w2 y - 1) + x + y

/-- Definitional unfolding of `auxF`. -/
theorem auxF_def (x y : ℝ) :
    auxF x y = (w2 x - 1) * (w2 y - 1) + x + y := by rfl

@[simp, grind =]
theorem auxF_zero_left (y : ℝ) : auxF 0 y = y := by
  simp [auxF]

@[simp, grind =]
theorem auxF_zero_right (x : ℝ) : auxF x 0 = x := by
  simp [auxF]

theorem auxF_comm (x y : ℝ) : auxF x y = auxF y x := by
  dsimp [auxF]
  ring

theorem auxF_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ auxF x y := by
  rw [auxF_def]
  have h1 := w2_sub_one_nonneg hx
  have h2 := w2_sub_one_nonneg hy
  positivity

theorem auxF_pos_of_pos_left {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) : 0 < auxF x y := by
  rw [auxF_def]
  have h1 := w2_sub_one_pos hx
  have h2 := w2_sub_one_nonneg hy
  have hprod : 0 ≤ (w2 x - 1) * (w2 y - 1) := mul_nonneg h1.le h2
  linarith

/-- The auxiliary function
$G(x, y; \Delta_1, \Delta_2) = (\sqrt{w_2(y)(2\Delta_1 - x)} + \sqrt{2\Delta_2 - y})^2$
from Section III (Table I). -/
def auxG (x y Δ₁ Δ₂ : ℝ) : ℝ :=
  (√(w2 y * (2 * Δ₁ - x)) + √(2 * Δ₂ - y)) ^ 2

/-- Definitional unfolding of `auxG`. -/
theorem auxG_def (x y Δ₁ Δ₂ : ℝ) :
    auxG x y Δ₁ Δ₂ = (√(w2 y * (2 * Δ₁ - x)) + √(2 * Δ₂ - y)) ^ 2 := by rfl

@[simp, grind =]
theorem auxG_two_mul (Δ₁ Δ₂ : ℝ) : auxG (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ = 0 := by
  simp [auxG]

/-- The auxiliary objective function
$H(x, y; \Delta_1, \Delta_2) = \frac{1}{2}(F(x, y) + G(x, y; \Delta_1, \Delta_2))$
from Section III (Table I). -/
def auxH (x y Δ₁ Δ₂ : ℝ) : ℝ :=
  2⁻¹ * (auxF x y + auxG x y Δ₁ Δ₂)

/-- Definitional unfolding of `auxH`. -/
theorem auxH_def (x y Δ₁ Δ₂ : ℝ) :
    auxH x y Δ₁ Δ₂ = 2⁻¹ * (auxF x y + auxG x y Δ₁ Δ₂) := by rfl

@[simp, grind =]
theorem auxH_two_mul (Δ₁ Δ₂ : ℝ) :
    auxH (2 * Δ₁) (2 * Δ₂) Δ₁ Δ₂ = 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) := by
  simp [auxH]

/-- **Remark B.4 (`appendix/MaxSigmaFun.tex:115`)**: for all $x, y \ge 0$,
$f(w_2(x) w_2(y)) = F(x, y) + 1$. -/
theorem klAuxFun_w2_mul_w2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    klAuxFun (w2 x * w2 y) = auxF x y + 1 := by
  rw [klAuxFun_def, log_mul (w2_pos hx).ne' (w2_pos hy).ne', log_w2 hx, log_w2 hy, auxF_def]
  ring

/-! ### 6. Lemma B.3 (`\label{lem_MaxF}`, superadditivity of $F(x, y)$) -/

/-- **Lemma B.3 (`\label{lem_MaxF}`, `appendix/MaxSigmaFun.tex:107`)**:
for any $x_1, x_2 \ge 0$ and $y_1, y_2 \ge 0$,
$F(x_1, y_1) + F(x_2, y_2) \le F(x_1 + x_2, y_1 + y_2)$. -/
theorem auxF_add_le {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    auxF x₁ y₁ + auxF x₂ y₂ ≤ auxF (x₁ + x₂) (y₁ + y₂) := by
  dsimp [auxF]
  set a₁ : ℝ := w2 x₁ - 1
  set a₂ : ℝ := w2 x₂ - 1
  set b₁ : ℝ := w2 y₁ - 1
  set b₂ : ℝ := w2 y₂ - 1
  set A : ℝ := w2 (x₁ + x₂) - 1
  set B : ℝ := w2 (y₁ + y₂) - 1
  have ha₁ : 0 ≤ a₁ := w2_sub_one_nonneg hx₁
  have ha₂ : 0 ≤ a₂ := w2_sub_one_nonneg hx₂
  have hb₁ : 0 ≤ b₁ := w2_sub_one_nonneg hy₁
  have hb₂ : 0 ≤ b₂ := w2_sub_one_nonneg hy₂
  have hA : 0 ≤ A := w2_sub_one_nonneg (add_nonneg hx₁ hx₂)
  have hB : 0 ≤ B := w2_sub_one_nonneg (add_nonneg hy₁ hy₂)
  have hcs : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    have : 0 ≤ (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_nonneg _
    linarith
  have hA_sq : a₁ ^ 2 + a₂ ^ 2 ≤ A ^ 2 := w2_sub_one_sq_add_le hx₁ hx₂
  have hB_sq : b₁ ^ 2 + b₂ ^ 2 ≤ B ^ 2 := w2_sub_one_sq_add_le hy₁ hy₂
  have hprod_sq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (A * B) ^ 2 := by
    calc (a₁ * b₁ + a₂ * b₂) ^ 2
        ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := hcs
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hA_sq hB_sq (by positivity) (by positivity)
      _ = (A * B) ^ 2 := (mul_pow A B 2).symm
  have hsqrt := Real.sqrt_le_sqrt hprod_sq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg hA hB)] at hsqrt
  linarith

/-- **Lemma B.3 equality characterization under positive sums (`\label{lem_MaxF}`,
`appendix/MaxSigmaFun.tex:112`)**: for $x_1, x_2, y_1, y_2 \ge 0$ with $x_1 + x_2 > 0$ and
$y_1 + y_2 > 0$, $F(x_1, y_1) + F(x_2, y_2) = F(x_1 + x_2, y_1 + y_2)$ if and only if
$(x_1 = 0 \land y_1 = 0) \lor (x_2 = 0 \land y_2 = 0)$. -/
theorem auxF_add_eq_iff_of_pos {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hx_pos : 0 < x₁ + x₂) (hy_pos : 0 < y₁ + y₂) :
    auxF x₁ y₁ + auxF x₂ y₂ = auxF (x₁ + x₂) (y₁ + y₂) ↔
      (x₁ = 0 ∧ y₁ = 0) ∨ (x₂ = 0 ∧ y₂ = 0) := by
  constructor
  · intro h
    dsimp [auxF] at h
    set a₁ : ℝ := w2 x₁ - 1
    set a₂ : ℝ := w2 x₂ - 1
    set b₁ : ℝ := w2 y₁ - 1
    set b₂ : ℝ := w2 y₂ - 1
    set A : ℝ := w2 (x₁ + x₂) - 1
    set B : ℝ := w2 (y₁ + y₂) - 1
    have hA_pos : 0 < A := w2_sub_one_pos hx_pos
    have hB_pos : 0 < B := w2_sub_one_pos hy_pos
    have hprod_eq : a₁ * b₁ + a₂ * b₂ = A * B := by linarith
    have hcs : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
      have : 0 ≤ (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_nonneg _
      linarith
    have hA_sq : a₁ ^ 2 + a₂ ^ 2 ≤ A ^ 2 := w2_sub_one_sq_add_le hx₁ hx₂
    have hB_sq : b₁ ^ 2 + b₂ ^ 2 ≤ B ^ 2 := w2_sub_one_sq_add_le hy₁ hy₂
    have hsq_eq : (a₁ * b₁ + a₂ * b₂) ^ 2 = A ^ 2 * B ^ 2 := by
      rw [hprod_eq, mul_pow]
    have hB_sq_eq : b₁ ^ 2 + b₂ ^ 2 = B ^ 2 := by
      by_contra hne
      have hlt : b₁ ^ 2 + b₂ ^ 2 < B ^ 2 := lt_of_le_of_ne hB_sq hne
      have hmul_lt : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) < A ^ 2 * B ^ 2 :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hA_sq hlt (by positivity) (sq_pos_of_pos hA_pos)
      linarith
    have hA_sq_eq : a₁ ^ 2 + a₂ ^ 2 = A ^ 2 := by
      by_contra hne
      have hlt : a₁ ^ 2 + a₂ ^ 2 < A ^ 2 := lt_of_le_of_ne hA_sq hne
      have hmul_lt : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) < A ^ 2 * B ^ 2 := by
        rw [hB_sq_eq]
        exact mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hB_pos)
      linarith
    rcases (w2_sub_one_sq_add_eq_iff hx₁ hx₂).mp hA_sq_eq with rfl | rfl
    · rcases (w2_sub_one_sq_add_eq_iff hy₁ hy₂).mp hB_sq_eq with rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · exfalso
        have ha₁0 : a₁ = 0 := by simp [a₁]
        have hb₂0 : b₂ = 0 := by simp [b₂]
        rw [ha₁0, hb₂0, zero_mul, mul_zero, add_zero] at hprod_eq
        exact (mul_pos hA_pos hB_pos).ne hprod_eq
    · rcases (w2_sub_one_sq_add_eq_iff hy₁ hy₂).mp hB_sq_eq with rfl | rfl
      · exfalso
        have ha₂0 : a₂ = 0 := by simp [a₂]
        have hb₁0 : b₁ = 0 := by simp [b₁]
        rw [ha₂0, hb₁0, mul_zero, zero_mul, add_zero] at hprod_eq
        exact (mul_pos hA_pos hB_pos).ne hprod_eq
      · right; exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- **Complete Lemma B.3 equality characterization across all $x_1, x_2, y_1, y_2 \ge 0$**:
$F(x_1, y_1) + F(x_2, y_2) = F(x_1 + x_2, y_1 + y_2)$ if and only if
$(x_1 = 0 \land y_1 = 0) \lor (x_2 = 0 \land y_2 = 0) \lor (x_1 = 0 \land x_2 = 0) \lor
(y_1 = 0 \land y_2 = 0)$. -/
theorem auxF_add_eq_iff {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    auxF x₁ y₁ + auxF x₂ y₂ = auxF (x₁ + x₂) (y₁ + y₂) ↔
      (x₁ = 0 ∧ y₁ = 0) ∨ (x₂ = 0 ∧ y₂ = 0) ∨ (x₁ = 0 ∧ x₂ = 0) ∨ (y₁ = 0 ∧ y₂ = 0) := by
  rcases eq_or_lt_of_le (add_nonneg hx₁ hx₂) with hx0 | hx_pos
  · have hx₁0 : x₁ = 0 := by linarith
    have hx₂0 : x₂ = 0 := by linarith
    subst hx₁0 hx₂0
    simp
  · rcases eq_or_lt_of_le (add_nonneg hy₁ hy₂) with hy0 | hy_pos
    · have hy₁0 : y₁ = 0 := by linarith
      have hy₂0 : y₂ = 0 := by linarith
      subst hy₁0 hy₂0
      simp
    · rw [auxF_add_eq_iff_of_pos hx₁ hx₂ hy₁ hy₂ hx_pos hy_pos]
      have hno_x : ¬(x₁ = 0 ∧ x₂ = 0) := by rintro ⟨rfl, rfl⟩; linarith
      have hno_y : ¬(y₁ = 0 ∧ y₂ = 0) := by rintro ⟨rfl, rfl⟩; linarith
      tauto

/-- Single-zero-sum boundary counterexample for the unguarded iff in Lemma B.3
(`README.md#formalization-notes`):
at $x_1 = x_2 = 0$ and $y_1 = y_2 = 1$, $F(x_1, y_1) + F(x_2, y_2) = F(x_1 + x_2, y_1 + y_2) = 2$,
while neither $x_1 = y_1 = 0$ nor $x_2 = y_2 = 0$ holds. -/
theorem counterexample_lem_MaxF_zero_sum :
    ∃ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ y₁ ∧ 0 ≤ y₂ ∧
      auxF x₁ y₁ + auxF x₂ y₂ = auxF (x₁ + x₂) (y₁ + y₂) ∧
      ¬((x₁ = 0 ∧ y₁ = 0) ∨ (x₂ = 0 ∧ y₂ = 0)) :=
  ⟨0, 0, 1, 1, le_rfl, le_rfl, zero_le_one, zero_le_one, by simp, by norm_num⟩

end Papers.arxiv_2602_02577

end
