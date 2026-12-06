module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10926.ClassicalMoments
public import Papers.arxiv_2602_10926.EventuallyPositiveSecond
public import Papers.arxiv_2602_10926.MomentsBasic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Problems on Symmetric Two-Point Moments and Eventually Positive Semigroups

Formalization of three problems from Philipp J. di Dio, *Linear Operators on Polynomials and
$K$-Positivity Preserver -- A journey from analysis to algebra and back* (`arXiv:2602.10926v1`),
proved under standard Lean axioms:

1. **Chapter 11, Problem 1** (`2026-02-10_MomenteOperators.tex`, lines 6145–6155):
   Analysis of the drift parameter $a \in \mathbb{R}$ and the drift term $a \partial_x$ in the
   generator $A_a = a \partial_x + \frac{1}{2}(x^2 - 1) \partial_x^2$ on $\mathbb{R}[X]_{\le 2}$:
   - At $a = 0$, $(e^{t A_0})_{t \ge 0}$ preserves $\mathrm{pos}(\mathbb{R})_{\le 2}$ only at
     $t = 0$; for every $t > 0$, `quadEvPosTrueMin 0 t = -(Real.exp t - 1) < 0` and
     $(e^{t A_0} X^2)(0) = -(e^t - 1) < 0$.
   - For fixed $t > 0$, `quadEvPosTrueMin a t` is strictly increasing in $a^2$, reflecting the
     competition between the negative diffusion push of $\frac{1}{2}(x^2 - 1)\partial_x^2$ inside
     $(-1, 1)$ (vanishing at $x = \pm 1$) and the positive quadratic drift-variance interplay for
     $|a| > 1$.
   - The true positive threshold $\tau_a = \tau_{|a|}$ is symmetric under $a \mapsto -a$, strictly
     decreasing in $|a|$ on $(1, \infty)$, and satisfies $\lim_{|a| \to \infty} \tau_a = 0$.
2. **Chapter 11, Problem 2** (`2026-02-10_MomenteOperators.tex`, lines 6158–6168):
   Sharp six-decimal bisection brackets via explicit Taylor bounds on the true unique positive
   eventual-positivity threshold $\tau_{\pm a} > 0$ of `quadEvPosSemigroup (±a)` for $a = \pm 5$,
   $a = \pm 25$, and $a = \pm 50$, together with explicit non-preservation at each lower endpoint
   and preservation for all $t$ at or above each upper endpoint.
3. **Chapter 1, Problem 1** (lines 822–832, cross-referenced in Ch. 10
   Examples 132):
   For $t \in [0, \infty)$, the sequence $s(t) = (1, 0, t, 0, t^2, 0, \dots)$ is an
   $\mathbb{R}$-moment sequence represented by the compactly supported probability measure
   $\mu_t = \frac{1}{2} \delta_{-\sqrt{t}} + \frac{1}{2} \delta_{\sqrt{t}}$ (reducing to
   $\delta_0$ at $t = 0$) and is determinate (`IsDeterminate` on `polySubspace1` and unique
   among all Borel measures on $\mathbb{R}$ integrating polynomials).

## Main declarations

* `Papers.«arxiv-2602.10926».quadEvPosDet_zero_left`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueMin_zero_left`,
  `Papers.«arxiv-2602.10926».quadEvPosSemigroup_zero_left_X_sq_eval`,
  `Papers.«arxiv-2602.10926».quadEvPosSemigroup_zero_left_preserves_iff`,
  `Papers.«arxiv-2602.10926».not_isEventuallyPositiveOn_quadEvPosSemigroup_zero_left`.
* `Papers.«arxiv-2602.10926».one_lt_quadEvPosTrueRatio`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueMin_eq_neg_exp_sub_one_add_sq_mul`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueMin_strictMono_sq`,
  `Papers.«arxiv-2602.10926».quadEvPosDet_neg_left`,
  `Papers.«arxiv-2602.10926».quadEvPosSemigroup_neg_preserves_iff`.
* `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold_neg`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold_strictAnti_abs`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold_tendsto_zero`,
  `Papers.«arxiv-2602.10926».quadEvPosSemigroup_preserves_iff_ge_trueThreshold`.
* `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold_five`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold_twentyfive`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold_fifty`,
  `Papers.«arxiv-2602.10926».quadEvPosTrueThreshold_bounds_five_twentyfive_fifty`.
* `Papers.«arxiv-2602.10926».not_isEventuallyPositiveOn_quadEvPosSemigroup_exm1_a`,
  `Papers.«arxiv-2602.10926».not_preserves_degreeLEPosCone_quadEvPosSemigroup_hundred_paper_bound`.
* `Papers.«arxiv-2602.10926».stSeq`, `Papers.«arxiv-2602.10926».stMeasure`,
  `Papers.«arxiv-2602.10926».stMeasure_zero`,
  `Papers.«arxiv-2602.10926».isProbabilityMeasure_stMeasure`,
  `Papers.«arxiv-2602.10926».isUniMomentSeq_univ_stSeq`,
  `Papers.«arxiv-2602.10926».isUniMomentSeq_univ_stSeq_iff`.
* `Papers.«arxiv-2602.10926».uniRieszFunctional`,
  `Papers.«arxiv-2602.10926».isRepresentingMeasure_stMeasure`,
  `Papers.«arxiv-2602.10926».eq_stMeasure_of_isRepresentingMeasure`,
  `Papers.«arxiv-2602.10926».eq_stMeasure_of_forall_integral_eval_eq`,
  `Papers.«arxiv-2602.10926».isDeterminate_uniRieszFunctional_stSeq`,
  `Papers.«arxiv-2602.10926».existsUnique_measure_momentLinearMap_stSeq`.

## Source correspondence and formalization notes

* `2026-02-10_MomenteOperators.tex`:
  - Chapter 1, Problem 1 (lines 822–832) and Chapter 10 Examples 132
    (c) (lines 5371–5384).
  - Chapter 11, Examples 141 parts (a) and (e) (lines 6114–6137), Problem 1 (lines 6145–6155),
    and Problem 2 (lines 6158–6168).
* As documented in `EventuallyPositiveSecond.lean`, the printed formula `quadEvPosPaperM` in
  `arXiv:2602.10926v1` (Eq. (47), line 6035, referenced in the hint to Ch. 11 Problem 2)
  evaluates the quadratic determinant at $+a(e^t - 1 - t)/(e^t - 1)$ instead of the vertex
  $-a(e^t - 1 - t)/(e^t - 1)$; hence Problem 2 is formalized using the true minimum
  `quadEvPosTrueMin`, whose unique positive root is the true eventual-positivity threshold
  $\tau_{\pm a}$ of `quadEvPosSemigroup (±a)`.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter MeasureTheory Module Polynomial Set Topology
open scoped ENNReal Polynomial Topology

/-! ### Chapter 11, Problem 1: Effect of Drift `a` and `a * ∂` -/

section Problem1

private lemma quadEvPosTrueMin_formula (a t : ℝ) :
    quadEvPosTrueMin a t =
      ((a ^ 2 - 1) * (Real.exp t - 1) ^ 2 - a ^ 2 * t ^ 2 * Real.exp t) / (Real.exp t - 1) :=
  rfl

private lemma quadEvPosTrueRatio_formula (t : ℝ) :
    quadEvPosTrueRatio t = (Real.exp t - 1) ^ 2 / (t ^ 2 * Real.exp t) :=
  rfl

/-- At $a = 0$, the generator $A_0 = \frac{1}{2}(X^2 - 1)\partial_x^2$ maps $X^2$ to $X^2 - 1$,
which equals $-1$ at $x = 0$ and vanishes at $x = \pm 1$. -/
theorem quadEvPosGen_zero_left_X_sq :
    (quadEvPosGen 0 (monomialBasis 2 2) : ℝ[X]) = X ^ 2 - 1 ∧
      (quadEvPosGen 0 (monomialBasis 2 2) : ℝ[X]).eval 0 = -1 ∧
      (quadEvPosGen 0 (monomialBasis 2 2) : ℝ[X]).eval 1 = 0 ∧
      (quadEvPosGen 0 (monomialBasis 2 2) : ℝ[X]).eval (-1) = 0 := by
  have hgen : (quadEvPosGen 0 (monomialBasis 2 2) : ℝ[X]) = X ^ 2 - 1 := by
    rw [quadEvPosGen_monomialBasis_two, Submodule.coe_add, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, monomialBasis_val, monomialBasis_val,
      monomialBasis_val]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_zero, zero_smul, add_zero,
      smul_eq_C_mul]
    norm_num
    ring
  refine ⟨hgen, ?_, ?_, ?_⟩ <;> simp [hgen]

/-- Action of $A_a$ on $(X - c)^2$ evaluated at $x = \pm 1$: the diffusion part
$\frac{1}{2}(x^2 - 1)\partial_x^2$ vanishes at $x = \pm 1$, leaving pure drift $2a(x - c)$. -/
theorem quadEvPosGen_sq_sub_eval_pm_one (a c : ℝ) :
    (quadEvPosGen a (monomialBasis 2 2 + (-2 * c) • monomialBasis 2 1 +
        (c ^ 2) • monomialBasis 2 0) : ℝ[X]).eval 1 = 2 * a * (1 - c) ∧
      (quadEvPosGen a (monomialBasis 2 2 + (-2 * c) • monomialBasis 2 1 +
        (c ^ 2) • monomialBasis 2 0) : ℝ[X]).eval (-1) = 2 * a * (-1 - c) := by
  simp only [map_add, map_smul, quadEvPosGen_monomialBasis_zero,
    quadEvPosGen_monomialBasis_one, quadEvPosGen_monomialBasis_two,
    Submodule.coe_add, Submodule.coe_smul, monomialBasis_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, smul_eq_C_mul, smul_zero, add_zero, eval_add, eval_mul,
    eval_C, eval_pow, eval_X, eval_one]
  constructor <;> ring

/-- At $a = 0$, the Hankel determinant reduces to $h(0, t)(x) = (e^t - 1)(x^2 - 1)$, vanishing at
$x = \pm 1$ and taking negative values on $(-1, 1)$ when $t > 0$. -/
theorem quadEvPosDet_zero_left (t x : ℝ) :
    quadEvPosDet 0 t x = (Real.exp t - 1) * (x ^ 2 - 1) := by
  rw [quadEvPosDet_eq]
  ring

/-- For $a = 0$ and $t > 0$, `quadEvPosDet 0 t x` vanishes at $x = \pm 1$ and is strictly negative
on $(-1, 1)$. -/
theorem quadEvPosDet_zero_left_neg_of_abs_lt_one {t x : ℝ} (ht : 0 < t) (hx : |x| < 1) :
    quadEvPosDet 0 t x < 0 := by
  rw [quadEvPosDet_zero_left]
  have hx2 : x ^ 2 < 1 := by
    have h := pow_lt_pow_left₀ hx (abs_nonneg x) (by decide : 2 ≠ 0)
    simpa [sq_abs] using h
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) (sub_neg.mpr hx2)

/-- At $a = 0$, the minimum of $h(0, t)(x)$ equals $-(e^t - 1)$ for all $t \in \mathbb{R}$, and is
strictly negative for every $t > 0$. -/
theorem quadEvPosTrueMin_zero_left (t : ℝ) :
    quadEvPosTrueMin 0 t = -(Real.exp t - 1) := by
  rw [quadEvPosTrueMin_formula]
  by_cases he : Real.exp t - 1 = 0
  · simp [he]
  · field_simp [he]
    ring

/-- For every $t > 0$, `quadEvPosTrueMin 0 t < 0`. -/
theorem quadEvPosTrueMin_zero_left_neg {t : ℝ} (ht : 0 < t) :
    quadEvPosTrueMin 0 t < 0 := by
  rw [quadEvPosTrueMin_zero_left]
  linarith [Real.one_lt_exp_iff.mpr ht]

/-- Explicit action of $e^{t A_0}$ on $1$ and $X^2$: $e^{t A_0}(1) = 1$ and
$(e^{t A_0} X^2)(x) = -(e^t - 1) + e^t x^2$. In particular, for $t > 0$, $(e^{t A_0} X^2)(0) =
-(e^t - 1) < 0$ while $(e^{t A_0} X^2)(\pm 1) = 1$. -/
theorem quadEvPosSemigroup_zero_left_X_sq_eval (t x : ℝ) :
    quadEvPosSemigroup 0 t (monomialBasis 2 0) = monomialBasis 2 0 ∧
      (quadEvPosSemigroup 0 t (monomialBasis 2 2) : ℝ[X]).eval x =
        -(Real.exp t - 1) + Real.exp t * x ^ 2 ∧
      (quadEvPosSemigroup 0 t (monomialBasis 2 2) : ℝ[X]).eval 0 = -(Real.exp t - 1) ∧
      (quadEvPosSemigroup 0 t (monomialBasis 2 2) : ℝ[X]).eval 1 = 1 ∧
      (quadEvPosSemigroup 0 t (monomialBasis 2 2) : ℝ[X]).eval (-1) = 1 := by
  have h0 : quadEvPosSemigroup 0 t (monomialBasis 2 0) = monomialBasis 2 0 :=
    quadEvPosSemigroup_monomialBasis_zero 0 t
  have heval : ∀ y : ℝ, (quadEvPosSemigroup 0 t (monomialBasis 2 2) : ℝ[X]).eval y =
      -(Real.exp t - 1) + Real.exp t * y ^ 2 := fun y ↦ by
    rw [quadEvPosSemigroup_monomialBasis_two, Submodule.coe_add, Submodule.coe_add,
      Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, monomialBasis_val,
      monomialBasis_val, monomialBasis_val]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, smul_eq_C_mul,
      eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    ring
  refine ⟨h0, heval x, ?_, ?_, ?_⟩
  · simpa using heval 0
  · rw [heval 1]; ring
  · rw [heval (-1)]; ring

/-- For every $t > 0$, $X^2 \in \mathrm{pos}(\mathbb{R})_{\le 2}$ witnesses that
`quadEvPosSemigroup 0 t` fails to preserve `degreeLEPosCone 2` because
$(e^{t A_0} X^2)(0) = -(e^t - 1) < 0$. -/
theorem quadEvPosSemigroup_zero_left_X_sq_neg_at_zero {t : ℝ} (ht : 0 < t) :
    monomialBasis 2 2 ∈ degreeLEPosCone 2 ∧
      (quadEvPosSemigroup 0 t (monomialBasis 2 2) : ℝ[X]).eval 0 < 0 ∧
      quadEvPosSemigroup 0 t (monomialBasis 2 2) ∉ degreeLEPosCone 2 := by
  have hx2 : monomialBasis 2 2 ∈ degreeLEPosCone 2 := fun y ↦ by
    simp only [monomialBasis_val, Fin.val_two, eval_pow, eval_X]
    exact sq_nonneg y
  have hneg : (quadEvPosSemigroup 0 t (monomialBasis 2 2) : ℝ[X]).eval 0 < 0 := by
    rw [(quadEvPosSemigroup_zero_left_X_sq_eval t 0).2.2.1]
    linarith [Real.one_lt_exp_iff.mpr ht]
  have hnot : quadEvPosSemigroup 0 t (monomialBasis 2 2) ∉ degreeLEPosCone 2 := fun hmem ↦
    not_lt.mpr (mem_degreeLEPosCone_iff.mp hmem 0) hneg
  exact ⟨hx2, hneg, hnot⟩

/-- At $a = 0$, `quadEvPosSemigroup 0 t` preserves `degreeLEPosCone 2` if and only if $t = 0$. -/
theorem quadEvPosSemigroup_zero_left_preserves_iff (t : ℝ) :
    (∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup 0 t p ∈ degreeLEPosCone 2) ↔ t = 0 := by
  constructor
  · intro hpres
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exfalso
      have hdet := (quadEvPosSemigroup_preserves_degreeLEPosCone_iff_det_nonneg 0 t).mp hpres 2
      rw [quadEvPosDet_zero_left] at hdet
      have he1 : Real.exp t - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt)
      linarith
    · rfl
    · exfalso
      obtain ⟨hx2, _, hnot⟩ := quadEvPosSemigroup_zero_left_X_sq_neg_at_zero hgt
      exact hnot (hpres _ hx2)
  · rintro rfl p hp
    simpa [quadEvPosSemigroup_zero] using hp

/-- At $a = 0$, `quadEvPosSemigroup 0` is not eventually positive on `degreeLEPosCone 2`. -/
theorem not_isEventuallyPositiveOn_quadEvPosSemigroup_zero_left :
    ¬ IsEventuallyPositiveOn (degreeLEPosCone 2) (quadEvPosSemigroup 0) :=
  not_isEventuallyPositiveOn_quadEvPosSemigroup_of_abs_le_one (by norm_num)

/-- Even symmetry of `quadEvPosDet` under $(a, x) \mapsto (-a, -x)$. -/
theorem quadEvPosDet_neg_left (a t x : ℝ) :
    quadEvPosDet (-a) t x = quadEvPosDet a t (-x) := by
  simp only [quadEvPosDet_eq]
  ring

/-- For every $a, t \in \mathbb{R}$, `quadEvPosSemigroup (-a) t` preserves `degreeLEPosCone 2` if
and only if `quadEvPosSemigroup a t` preserves `degreeLEPosCone 2`. -/
theorem quadEvPosSemigroup_neg_preserves_iff (a t : ℝ) :
    (∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup (-a) t p ∈ degreeLEPosCone 2) ↔
      (∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a t p ∈ degreeLEPosCone 2) := by
  rw [quadEvPosSemigroup_preserves_degreeLEPosCone_iff_det_nonneg,
    quadEvPosSemigroup_preserves_degreeLEPosCone_iff_det_nonneg]
  exact ⟨fun h x ↦ by simpa [quadEvPosDet_neg_left] using h (-x),
    fun h x ↦ by rw [quadEvPosDet_neg_left]; exact h (-x)⟩

/-- For every $t > 0$, $\phi(t) = \frac{(e^t - 1)^2}{t^2 e^t} > 1$. -/
theorem one_lt_quadEvPosTrueRatio {t : ℝ} (ht : 0 < t) :
    1 < quadEvPosTrueRatio t := by
  by_contra hle
  push Not at hle
  have hs_pos : 0 < t / 2 := half_pos ht
  have hs_lt : quadEvPosTrueRatio (t / 2) < 1 :=
    (strictMonoOn_quadEvPosTrueRatio hs_pos ht (half_lt_self ht)).trans_le hle
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r, hr_gt, hr_mem⟩ :=
    ((tendsto_quadEvPosTrueRatio_zero.eventually (Ioi_mem_nhds hs_lt)).and
      (Ioo_mem_nhdsGT hs_pos)).exists
  have hr_lt := strictMonoOn_quadEvPosTrueRatio hr_mem.1 hs_pos hr_mem.2
  linarith

/-- Decomposition of `quadEvPosTrueMin a t` into its negative $a = 0$ baseline $-(e^t - 1)$ plus a
purely $a^2$-proportional drift-variance term. -/
theorem quadEvPosTrueMin_eq_neg_exp_sub_one_add_sq_mul (a t : ℝ) :
    quadEvPosTrueMin a t =
      -(Real.exp t - 1) +
        a ^ 2 * (((Real.exp t - 1) ^ 2 - t ^ 2 * Real.exp t) / (Real.exp t - 1)) := by
  rw [quadEvPosTrueMin_formula]
  by_cases he : Real.exp t - 1 = 0
  · simp [he]
  · field_simp [he]
    ring

/-- For every $t > 0$, the coefficient of $a^2$ in `quadEvPosTrueMin a t` is strictly positive. -/
theorem quadEvPosTrueMin_sq_coeff_pos {t : ℝ} (ht : 0 < t) :
    0 < ((Real.exp t - 1) ^ 2 - t ^ 2 * Real.exp t) / (Real.exp t - 1) := by
  have he1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hden : 0 < t ^ 2 * Real.exp t := mul_pos (sq_pos_of_ne_zero ht.ne') (Real.exp_pos t)
  have hratio := one_lt_quadEvPosTrueRatio ht
  rw [quadEvPosTrueRatio_formula, one_lt_div hden] at hratio
  exact div_pos (sub_pos.mpr hratio) he1

/-- For each fixed $t > 0$, `quadEvPosTrueMin a t` is strictly increasing in $a^2$ (and hence in
$|a|$). -/
theorem quadEvPosTrueMin_strictMono_sq {t : ℝ} (ht : 0 < t) {a₁ a₂ : ℝ} (ha : a₁ ^ 2 < a₂ ^ 2) :
    quadEvPosTrueMin a₁ t < quadEvPosTrueMin a₂ t := by
  rw [quadEvPosTrueMin_eq_neg_exp_sub_one_add_sq_mul a₁ t,
    quadEvPosTrueMin_eq_neg_exp_sub_one_add_sq_mul a₂ t]
  have hc := quadEvPosTrueMin_sq_coeff_pos ht
  nlinarith

/-- For each fixed $t > 0$, `a ↦ quadEvPosTrueMin a t` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_quadEvPosTrueMin_nonneg {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (fun a : ℝ ↦ quadEvPosTrueMin a t) (Set.Ici 0) := fun a ha b hb hab ↦
  quadEvPosTrueMin_strictMono_sq ht (pow_lt_pow_left₀ hab ha (by decide))

/-- For each fixed $t > 0$, `a ↦ quadEvPosTrueMin a t` is strictly decreasing on $(-\infty, 0]$. -/
theorem strictAntiOn_quadEvPosTrueMin_nonpos {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun a : ℝ ↦ quadEvPosTrueMin a t) (Set.Iic 0) := by
  intro a ha b hb hab
  have hsq : b ^ 2 < a ^ 2 := by
    have ha' : 0 ≤ -a := neg_nonneg.mpr ha
    have hb' : 0 ≤ -b := neg_nonneg.mpr hb
    have hlt := pow_lt_pow_left₀ (neg_lt_neg hab) hb' (by decide : 2 ≠ 0)
    simpa [neg_sq] using hlt
  exact quadEvPosTrueMin_strictMono_sq ht hsq

/-- Explicit value at $|a| = 1$: `quadEvPosTrueMin (±1) t = - t^2 e^t / (e^t - 1) < 0` for $t > 0$.
-/
theorem quadEvPosTrueMin_abs_one {a t : ℝ} (ha : |a| = 1) :
    quadEvPosTrueMin a t = -(t ^ 2 * Real.exp t) / (Real.exp t - 1) := by
  have ha2 : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
  rw [quadEvPosTrueMin_formula, ha2]
  ring

/-- For $|a| = 1$ and $t > 0$, `quadEvPosTrueMin a t < 0`. -/
theorem quadEvPosTrueMin_abs_one_neg {a t : ℝ} (ha : |a| = 1) (ht : 0 < t) :
    quadEvPosTrueMin a t < 0 := by
  rw [quadEvPosTrueMin_abs_one ha]
  have he1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hnum : 0 < t ^ 2 * Real.exp t := mul_pos (sq_pos_of_ne_zero ht.ne') (Real.exp_pos t)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) he1

/-- Drift-variance interplay at the diffusion zeros $x = \pm 1$: for every $t > 0$,
`e^{t A_a}((X + 1)^2)(-1)` is negative for $a \in (0, 1)$ and positive for $a > 1$, while
`e^{t A_a}((X - 1)^2)(1)` is negative for $a \in (-1, 0)$ and positive for $a < -1$. -/
theorem quadEvPosSemigroup_boundary_eval_sign {a t : ℝ} (ht : 0 < t) :
    (0 < a → a < 1 →
      (quadEvPosSemigroup a t (monomialBasis 2 0 + (2 : ℝ) • monomialBasis 2 1 +
        monomialBasis 2 2) : ℝ[X]).eval (-1) < 0) ∧
    (1 < a →
      0 < (quadEvPosSemigroup a t (monomialBasis 2 0 + (2 : ℝ) • monomialBasis 2 1 +
        monomialBasis 2 2) : ℝ[X]).eval (-1)) ∧
    (-1 < a → a < 0 →
      (quadEvPosSemigroup a t (monomialBasis 2 0 + (-2 : ℝ) • monomialBasis 2 1 +
        monomialBasis 2 2) : ℝ[X]).eval 1 < 0) ∧
    (a < -1 →
      0 < (quadEvPosSemigroup a t (monomialBasis 2 0 + (-2 : ℝ) • monomialBasis 2 1 +
        monomialBasis 2 2) : ℝ[X]).eval 1) := by
  have hexp_pos : 0 < Real.exp t - 1 - t := by
    have h := Real.sum_le_exp_of_nonneg ht.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    linarith
  refine ⟨fun ha0 ha1 ↦ ?_, fun ha1 ↦ ?_, fun ha1 ha0 ↦ ?_, fun ha1 ↦ ?_⟩
  · rw [quadEvPosSemigroup_X_add_one_sq_eval_neg_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hexp_pos
  · rw [quadEvPosSemigroup_X_add_one_sq_eval_neg_one]
    exact mul_pos (mul_pos (by linarith) (by linarith)) hexp_pos
  · rw [quadEvPosSemigroup_X_sub_one_sq_eval_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hexp_pos
  · rw [quadEvPosSemigroup_X_sub_one_sq_eval_one]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hexp_pos

/-- The unique positive eventual-positivity threshold $\tau_a > 0$ for `quadEvPosSemigroup a`
when $|a| > 1$, defined as the unique positive root of `quadEvPosTrueMin a τ = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def quadEvPosTrueThreshold {a : ℝ} (ha : 1 < |a|) : ℝ :=
  Classical.choose (existsUnique_trueThreshold ha)

/-- Definitional unfolding of `quadEvPosTrueThreshold`. -/
lemma quadEvPosTrueThreshold_def {a : ℝ} (ha : 1 < |a|) :
    quadEvPosTrueThreshold ha = Classical.choose (existsUnique_trueThreshold ha) := by rfl

/-- Positivity of `quadEvPosTrueThreshold ha`. -/
theorem quadEvPosTrueThreshold_pos {a : ℝ} (ha : 1 < |a|) :
    0 < quadEvPosTrueThreshold ha :=
  (Classical.choose_spec (existsUnique_trueThreshold ha)).1.1

/-- The threshold $\tau_a$ satisfies `quadEvPosTrueMin a τ_a = 0`. -/
theorem quadEvPosTrueMin_quadEvPosTrueThreshold {a : ℝ} (ha : 1 < |a|) :
    quadEvPosTrueMin a (quadEvPosTrueThreshold ha) = 0 :=
  (Classical.choose_spec (existsUnique_trueThreshold ha)).1.2

/-- Uniqueness characterization: any positive root of `quadEvPosTrueMin a τ = 0` equals
`quadEvPosTrueThreshold ha`. -/
theorem eq_quadEvPosTrueThreshold_of_pos_of_trueMin_eq_zero {a : ℝ} (ha : 1 < |a|)
    {τ : ℝ} (hτ : 0 < τ) (h0 : quadEvPosTrueMin a τ = 0) :
    τ = quadEvPosTrueThreshold ha :=
  (Classical.choose_spec (existsUnique_trueThreshold ha)).2 τ ⟨hτ, h0⟩

/-- Ratio formula $\phi(\tau_a) = \frac{a^2}{a^2 - 1}$ for `quadEvPosTrueThreshold ha`. -/
theorem quadEvPosTrueRatio_quadEvPosTrueThreshold {a : ℝ} (ha : 1 < |a|) :
    quadEvPosTrueRatio (quadEvPosTrueThreshold ha) = a ^ 2 / (a ^ 2 - 1) := by
  have ha_sq : 1 < a ^ 2 := by
    have := pow_lt_pow_left₀ ha (by positivity) (by decide : 2 ≠ 0)
    simpa [sq_abs] using this
  have hτ_pos := quadEvPosTrueThreshold_pos ha
  have he_tau : 0 < Real.exp (quadEvPosTrueThreshold ha) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ_pos)
  have h0 := quadEvPosTrueMin_quadEvPosTrueThreshold ha
  rw [quadEvPosTrueMin_formula, div_eq_zero_iff, or_iff_left he_tau.ne'] at h0
  rw [quadEvPosTrueRatio_formula]
  field_simp [hτ_pos.ne', (Real.exp_pos _).ne', (by linarith : a ^ 2 - 1 ≠ 0)]
  linarith

/-- Dependence only on $|a|$: if $|a_1| = |a_2| > 1$, then $\tau_{a_1} = \tau_{a_2}$. -/
theorem quadEvPosTrueThreshold_eq_of_abs_eq {a₁ a₂ : ℝ} (ha₁ : 1 < |a₁|) (ha₂ : 1 < |a₂|)
    (hab : |a₁| = |a₂|) :
    quadEvPosTrueThreshold ha₁ = quadEvPosTrueThreshold ha₂ := by
  have ha_sq : a₁ ^ 2 = a₂ ^ 2 := by rw [← sq_abs a₁, ← sq_abs a₂, hab]
  have hmin : quadEvPosTrueMin a₂ (quadEvPosTrueThreshold ha₁) = 0 := by
    have h1 := quadEvPosTrueMin_quadEvPosTrueThreshold ha₁
    rw [quadEvPosTrueMin_formula] at h1 ⊢
    rw [← ha_sq]
    exact h1
  exact eq_quadEvPosTrueThreshold_of_pos_of_trueMin_eq_zero ha₂
    (quadEvPosTrueThreshold_pos ha₁) hmin

/-- Even symmetry $\tau_{-a} = \tau_a$ under $a \mapsto -a$. -/
theorem quadEvPosTrueThreshold_neg {a : ℝ} (ha : 1 < |a|) (hneg : 1 < |-a|) :
    quadEvPosTrueThreshold hneg = quadEvPosTrueThreshold ha :=
  quadEvPosTrueThreshold_eq_of_abs_eq hneg ha (abs_neg a)

/-- For $1 < |a|$ and $t > 0$, `quadEvPosSemigroup a t` preserves `degreeLEPosCone 2` if and only
if $\tau_a \le t$. -/
theorem quadEvPosSemigroup_preserves_iff_ge_trueThreshold {a : ℝ} (ha : 1 < |a|)
    {t : ℝ} (ht : 0 < t) :
    (∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a t p ∈ degreeLEPosCone 2) ↔
      quadEvPosTrueThreshold ha ≤ t := by
  have ha_sq : 1 < a ^ 2 := by
    have := pow_lt_pow_left₀ ha (by positivity) (by decide : 2 ≠ 0)
    simpa [sq_abs] using this
  have he1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hτ_pos := quadEvPosTrueThreshold_pos ha
  have hτ_ratio := quadEvPosTrueRatio_quadEvPosTrueThreshold ha
  rw [quadEvPosSemigroup_preserves_iff_trueMin_nonneg a ht, quadEvPosTrueMin_formula,
    div_nonneg_iff]
  have hnum_iff : 0 ≤ (a ^ 2 - 1) * (Real.exp t - 1) ^ 2 - a ^ 2 * t ^ 2 * Real.exp t ↔
      quadEvPosTrueThreshold ha ≤ t := by
    have hden : 0 < t ^ 2 * Real.exp t := mul_pos (sq_pos_of_ne_zero ht.ne') (Real.exp_pos t)
    have hdiv : a ^ 2 / (a ^ 2 - 1) ≤ quadEvPosTrueRatio t ↔
        0 ≤ (a ^ 2 - 1) * (Real.exp t - 1) ^ 2 - a ^ 2 * t ^ 2 * Real.exp t := by
      rw [quadEvPosTrueRatio_formula, div_le_div_iff₀ (by linarith) hden]
      constructor <;> intro h <;> linarith
    rw [← hdiv, ← hτ_ratio]
    exact strictMonoOn_quadEvPosTrueRatio.le_iff_le hτ_pos ht
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, hbad⟩)
    · exact hnum_iff.mp h1
    · linarith
  · intro hle
    exact Or.inl ⟨hnum_iff.mpr hle, he1.le⟩

/-- Witness form of eventual positivity for `quadEvPosSemigroup a` when $|a| > 1$, with explicit
threshold `quadEvPosTrueThreshold ha`. -/
theorem quadEvPosSemigroup_eventuallyPositive_with_trueThreshold {a : ℝ} (ha : 1 < |a|) :
    (∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a 0 p ∈ degreeLEPosCone 2) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (quadEvPosTrueThreshold ha),
        ¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a t p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ quadEvPosTrueThreshold ha,
        ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a t p ∈ degreeLEPosCone 2) := by
  refine ⟨fun p hp ↦ by simpa [quadEvPosSemigroup_zero] using hp, ?_, ?_⟩
  · rintro t ⟨ht0, ht_lt⟩ hpres
    have hle := (quadEvPosSemigroup_preserves_iff_ge_trueThreshold ha ht0).mp hpres
    linarith
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (quadEvPosTrueThreshold_pos ha) ht
    exact (quadEvPosSemigroup_preserves_iff_ge_trueThreshold ha ht0).mpr ht

/-- Target-ratio monotonicity: if $1 < |a_1| < |a_2|$, then
$\frac{a_2^2}{a_2^2 - 1} < \frac{a_1^2}{a_1^2 - 1}$. -/
theorem quadEvPosTrueRatio_target_strictAnti_abs {a₁ a₂ : ℝ} (ha₁ : 1 < |a₁|) (h12 : |a₁| < |a₂|) :
    a₂ ^ 2 / (a₂ ^ 2 - 1) < a₁ ^ 2 / (a₁ ^ 2 - 1) := by
  have ha₁_sq : 1 < a₁ ^ 2 := by
    have := pow_lt_pow_left₀ ha₁ (by positivity) (by decide : 2 ≠ 0)
    simpa [sq_abs] using this
  have hsq_lt : a₁ ^ 2 < a₂ ^ 2 := by
    have := pow_lt_pow_left₀ h12 (abs_nonneg a₁) (by decide : 2 ≠ 0)
    simpa [sq_abs] using this
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Strict anti-monotonicity of the true threshold $\tau_a$ in $|a|$: if $1 < |a_1| < |a_2|$,
then $\tau_{a_2} < \tau_{a_1}$. -/
theorem quadEvPosTrueThreshold_strictAnti_abs {a₁ a₂ : ℝ} (ha₁ : 1 < |a₁|) (ha₂ : 1 < |a₂|)
    (h12 : |a₁| < |a₂|) :
    quadEvPosTrueThreshold ha₂ < quadEvPosTrueThreshold ha₁ := by
  have hratio : quadEvPosTrueRatio (quadEvPosTrueThreshold ha₂) <
      quadEvPosTrueRatio (quadEvPosTrueThreshold ha₁) := by
    rw [quadEvPosTrueRatio_quadEvPosTrueThreshold ha₁,
      quadEvPosTrueRatio_quadEvPosTrueThreshold ha₂]
    exact quadEvPosTrueRatio_target_strictAnti_abs ha₁ h12
  exact (strictMonoOn_quadEvPosTrueRatio.lt_iff_lt
    (quadEvPosTrueThreshold_pos ha₂) (quadEvPosTrueThreshold_pos ha₁)).mp hratio

/-- Asymptotic collapse $\lim_{|a| \to \infty} \tau_a = 0$: for every $\varepsilon > 0$ there
exists $M > 1$ such that $\tau_a < \varepsilon$ whenever $|a| > M$. -/
theorem quadEvPosTrueThreshold_tendsto_zero :
    ∀ ε > 0, ∃ M : ℝ, 1 < M ∧
      ∀ (a : ℝ) (ha : 1 < |a|), M < |a| → quadEvPosTrueThreshold ha < ε := by
  intro ε hε
  let r : ℝ := quadEvPosTrueRatio ε
  have hr : 1 < r := one_lt_quadEvPosTrueRatio hε
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hquot : 1 < r / (r - 1) := by rw [one_lt_div hr1]; linarith
  let M : ℝ := Real.sqrt (r / (r - 1))
  have hM : 1 < M := Real.lt_sqrt_of_sq_lt (by simpa using hquot)
  refine ⟨M, hM, fun a ha hMa ↦ ?_⟩
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have ha_sq_gt : r / (r - 1) < a ^ 2 := by
    have hsq : M ^ 2 < |a| ^ 2 := pow_lt_pow_left₀ hMa hM0 (by decide)
    rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have ha_sq_gt1 : 1 < a ^ 2 := hquot.trans ha_sq_gt
  have htarget_lt : a ^ 2 / (a ^ 2 - 1) < r := by
    rw [div_lt_iff₀ (by linarith)]
    have hr_mul : r < a ^ 2 * (r - 1) := by
      have h := mul_lt_mul_of_pos_right ha_sq_gt hr1
      rwa [div_mul_cancel₀ _ hr1.ne'] at h
    linarith
  have hratio_lt : quadEvPosTrueRatio (quadEvPosTrueThreshold ha) < quadEvPosTrueRatio ε := by
    rw [quadEvPosTrueRatio_quadEvPosTrueThreshold ha]
    exact htarget_lt
  exact (strictMonoOn_quadEvPosTrueRatio.lt_iff_lt
    (quadEvPosTrueThreshold_pos ha) hε).mp hratio_lt

/-- Semigroup corollary of asymptotic collapse: for every $\varepsilon > 0$ there exists $M > 1$
such that for all $|a| > M$, the threshold $\tau_a$ lies in $(0, \varepsilon)$ and
`quadEvPosSemigroup a t` already preserves `degreeLEPosCone 2` for every $t \ge \varepsilon$. -/
theorem quadEvPosSemigroup_preserves_of_abs_gt_large :
    ∀ ε > 0, ∃ M : ℝ, 1 < M ∧ ∀ a : ℝ, M < |a| →
      (∃ τ ∈ Set.Ioo (0 : ℝ) ε, quadEvPosTrueMin a τ = 0) ∧
        ∀ t ≥ ε, ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a t p ∈ degreeLEPosCone 2 := by
  intro ε hε
  obtain ⟨M, hM, hlt⟩ := quadEvPosTrueThreshold_tendsto_zero ε hε
  refine ⟨M, hM, fun a hMa ↦ ?_⟩
  have ha : 1 < |a| := hM.trans hMa
  have hτ_lt := hlt a ha hMa
  refine ⟨⟨quadEvPosTrueThreshold ha, ⟨quadEvPosTrueThreshold_pos ha, hτ_lt⟩,
    quadEvPosTrueMin_quadEvPosTrueThreshold ha⟩, fun t ht ↦ ?_⟩
  exact (quadEvPosSemigroup_preserves_iff_ge_trueThreshold ha (hε.trans_le ht)).mpr
    (hτ_lt.le.trans ht)

end Problem1

/-! ### Chapter 11, Problem 2: Bisection Brackets for `a = ±5, ±25, ±50` -/

section Problem2

private lemma quadEvPosTrueMin_neg_of_bounds {a t elo ehi : ℝ} (ha : 1 ≤ a ^ 2)
    (ht : 0 < t) (hlo : elo ≤ Real.exp t) (hhi : Real.exp t ≤ ehi)
    (hnum : (a ^ 2 - 1) * (ehi - 1) ^ 2 - a ^ 2 * t ^ 2 * elo < 0) :
    quadEvPosTrueMin a t < 0 := by
  have he1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [quadEvPosTrueMin_formula, div_neg_iff]
  right
  refine ⟨?_, he1⟩
  have hsq : (Real.exp t - 1) ^ 2 ≤ (ehi - 1) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp ht.le)) (by linarith) 2
  have h1 : (a ^ 2 - 1) * (Real.exp t - 1) ^ 2 ≤ (a ^ 2 - 1) * (ehi - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  have h2 : a ^ 2 * t ^ 2 * elo ≤ a ^ 2 * t ^ 2 * Real.exp t :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  linarith

private lemma quadEvPosTrueMin_pos_of_bounds {a t elo ehi : ℝ} (ha : 1 ≤ a ^ 2)
    (ht : 0 < t) (hlo : elo ≤ Real.exp t) (hhi : Real.exp t ≤ ehi) (hlo1 : 1 ≤ elo)
    (hnum : 0 < (a ^ 2 - 1) * (elo - 1) ^ 2 - a ^ 2 * t ^ 2 * ehi) :
    0 < quadEvPosTrueMin a t := by
  have he1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [quadEvPosTrueMin_formula, div_pos_iff]
  left
  refine ⟨?_, he1⟩
  have hsq : (elo - 1) ^ 2 ≤ (Real.exp t - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h1 : (a ^ 2 - 1) * (elo - 1) ^ 2 ≤ (a ^ 2 - 1) * (Real.exp t - 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  have h2 : a ^ 2 * t ^ 2 * Real.exp t ≤ a ^ 2 * t ^ 2 * ehi :=
    mul_le_mul_of_nonneg_left hhi (by positivity)
  linarith

private lemma one_le_taylor_exp_sum {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ) := by
  have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
  have hsingle := Finset.single_le_sum (f := fun m ↦ t ^ m / (m.factorial : ℝ))
    (fun m _ ↦ div_nonneg (pow_nonneg ht m) (Nat.cast_nonneg _)) h0
  simpa using hsingle

/-- General bisection-bracket theorem: if $|a| > 1$, $0 < lo < hi$, `quadEvPosTrueMin a lo < 0`,
and `0 < quadEvPosTrueMin a hi`, then the unique threshold $\tau_a$ lies in $(lo, hi)$,
`quadEvPosSemigroup (±a) s` fails to preserve `degreeLEPosCone 2` for all $s \in (0, lo]$, and
`quadEvPosSemigroup (±a) t` preserves `degreeLEPosCone 2` for all $t \ge hi$. -/
theorem quadEvPosTrueThreshold_mem_Ioo_of_signs {a lo hi : ℝ} (ha : 1 < |a|)
    (hlo : 0 < lo) (hhi : lo < hi)
    (hneg : quadEvPosTrueMin a lo < 0) (hpos : 0 < quadEvPosTrueMin a hi) :
    (∃! τ > 0, quadEvPosTrueMin a τ = 0 ∧ τ ∈ Set.Ioo lo hi) ∧
      (∃! τ > 0, quadEvPosTrueMin (-a) τ = 0 ∧ τ ∈ Set.Ioo lo hi) ∧
      quadEvPosTrueThreshold ha ∈ Set.Ioo lo hi ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) lo,
        ¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a s p ∈ degreeLEPosCone 2) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) lo,
        ¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup (-a) s p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ hi, ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a t p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ hi, ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup (-a) t p ∈ degreeLEPosCone 2) := by
  have hhi_pos : 0 < hi := hlo.trans hhi
  have hτ_pos := quadEvPosTrueThreshold_pos ha
  have hlo_lt : lo < quadEvPosTrueThreshold ha := by
    by_contra hle
    push Not at hle
    have hpres : ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a lo p ∈ degreeLEPosCone 2 :=
      (quadEvPosSemigroup_preserves_iff_ge_trueThreshold ha hlo).mpr hle
    have hm := (quadEvPosSemigroup_preserves_iff_trueMin_nonneg a hlo).mp hpres
    linarith
  have hlt_hi : quadEvPosTrueThreshold ha < hi := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · have h0 := quadEvPosTrueMin_quadEvPosTrueThreshold ha
      linarith
    · have hfail := (quadEvPosSemigroup_eventuallyPositive_with_trueThreshold ha).2.1
        hi ⟨hhi_pos, hlt⟩
      exact hfail ((quadEvPosSemigroup_preserves_iff_trueMin_nonneg a hhi_pos).mpr hpos.le)
  have hτ_mem : quadEvPosTrueThreshold ha ∈ Set.Ioo lo hi := ⟨hlo_lt, hlt_hi⟩
  have huniq_a : ∃! τ > 0, quadEvPosTrueMin a τ = 0 ∧ τ ∈ Set.Ioo lo hi := by
    refine ⟨quadEvPosTrueThreshold ha,
      ⟨hτ_pos, quadEvPosTrueMin_quadEvPosTrueThreshold ha, hτ_mem⟩,
      fun s ⟨hs_pos, hs0, _⟩ ↦
        eq_quadEvPosTrueThreshold_of_pos_of_trueMin_eq_zero ha hs_pos hs0⟩
  have huniq_neg : ∃! τ > 0, quadEvPosTrueMin (-a) τ = 0 ∧ τ ∈ Set.Ioo lo hi := by
    refine ⟨quadEvPosTrueThreshold ha,
      ⟨hτ_pos, by simpa [quadEvPosTrueMin_neg_left] using
        quadEvPosTrueMin_quadEvPosTrueThreshold ha, hτ_mem⟩,
      fun s ⟨hs_pos, hs0, _⟩ ↦ ?_⟩
    rw [quadEvPosTrueMin_neg_left] at hs0
    exact eq_quadEvPosTrueThreshold_of_pos_of_trueMin_eq_zero ha hs_pos hs0
  have hfail_a : ∀ s ∈ Set.Ioc (0 : ℝ) lo,
      ¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup a s p ∈ degreeLEPosCone 2 := by
    rintro s ⟨hs0, hs_le⟩ hpres
    have hge := (quadEvPosSemigroup_preserves_iff_ge_trueThreshold ha hs0).mp hpres
    linarith
  have hfail_neg : ∀ s ∈ Set.Ioc (0 : ℝ) lo,
      ¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup (-a) s p ∈ degreeLEPosCone 2 := fun s hs hpres ↦
    hfail_a s hs ((quadEvPosSemigroup_neg_preserves_iff a s).mp hpres)
  have hok_a : ∀ t ≥ hi, ∀ p ∈ degreeLEPosCone 2,
      quadEvPosSemigroup a t p ∈ degreeLEPosCone 2 := fun t ht ↦
    (quadEvPosSemigroup_preserves_iff_ge_trueThreshold ha (hhi_pos.trans_le ht)).mpr
      (hlt_hi.le.trans ht)
  have hok_neg : ∀ t ≥ hi, ∀ p ∈ degreeLEPosCone 2,
      quadEvPosSemigroup (-a) t p ∈ degreeLEPosCone 2 := fun t ht ↦
    (quadEvPosSemigroup_neg_preserves_iff a t).mpr (hok_a t ht)
  exact ⟨huniq_a, huniq_neg, hτ_mem, hfail_a, hfail_neg, hok_a, hok_neg⟩

/-- At $a = 5$, `quadEvPosTrueMin 5 0.701330 < 0` and `0 < quadEvPosTrueMin 5 0.701331`. -/
theorem quadEvPosTrueMin_five_signs :
    quadEvPosTrueMin 5 0.701330 < 0 ∧ 0 < quadEvPosTrueMin 5 0.701331 := by
  constructor
  · have ht0 : (0 : ℝ) < 0.701330 := by norm_num
    have ht1 : (0.701330 : ℝ) ≤ 1 := by norm_num
    refine quadEvPosTrueMin_neg_of_bounds (by norm_num) ht0
      (Real.sum_le_exp_of_nonneg ht0.le 10)
      (Real.exp_bound' (n := 10) ht0.le ht1 (by decide)) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  · have ht0 : (0 : ℝ) < 0.701331 := by norm_num
    have ht1 : (0.701331 : ℝ) ≤ 1 := by norm_num
    refine quadEvPosTrueMin_pos_of_bounds (by norm_num) ht0
      (Real.sum_le_exp_of_nonneg ht0.le 10)
      (Real.exp_bound' (n := 10) ht0.le ht1 (by decide))
      (one_le_taylor_exp_sum (n := 10) (by decide) ht0.le) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

/-- At $a = 25$, `quadEvPosTrueMin 25 0.138630 < 0` and `0 < quadEvPosTrueMin 25 0.138631`. -/
theorem quadEvPosTrueMin_twentyfive_signs :
    quadEvPosTrueMin 25 0.138630 < 0 ∧ 0 < quadEvPosTrueMin 25 0.138631 := by
  constructor
  · have ht0 : (0 : ℝ) < 0.138630 := by norm_num
    have ht1 : (0.138630 : ℝ) ≤ 1 := by norm_num
    refine quadEvPosTrueMin_neg_of_bounds (by norm_num) ht0
      (Real.sum_le_exp_of_nonneg ht0.le 7)
      (Real.exp_bound' (n := 7) ht0.le ht1 (by decide)) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  · have ht0 : (0 : ℝ) < 0.138631 := by norm_num
    have ht1 : (0.138631 : ℝ) ≤ 1 := by norm_num
    refine quadEvPosTrueMin_pos_of_bounds (by norm_num) ht0
      (Real.sum_le_exp_of_nonneg ht0.le 7)
      (Real.exp_bound' (n := 7) ht0.le ht1 (by decide))
      (one_le_taylor_exp_sum (n := 7) (by decide) ht0.le) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

/-- At $a = 50$, `quadEvPosTrueMin 50 0.069290 < 0` and `0 < quadEvPosTrueMin 50 0.069291`. -/
theorem quadEvPosTrueMin_fifty_signs :
    quadEvPosTrueMin 50 0.069290 < 0 ∧ 0 < quadEvPosTrueMin 50 0.069291 := by
  constructor
  · have ht0 : (0 : ℝ) < 0.069290 := by norm_num
    have ht1 : (0.069290 : ℝ) ≤ 1 := by norm_num
    refine quadEvPosTrueMin_neg_of_bounds (by norm_num) ht0
      (Real.sum_le_exp_of_nonneg ht0.le 6)
      (Real.exp_bound' (n := 6) ht0.le ht1 (by decide)) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  · have ht0 : (0 : ℝ) < 0.069291 := by norm_num
    have ht1 : (0.069291 : ℝ) ≤ 1 := by norm_num
    refine quadEvPosTrueMin_pos_of_bounds (by norm_num) ht0
      (Real.sum_le_exp_of_nonneg ht0.le 6)
      (Real.exp_bound' (n := 6) ht0.le ht1 (by decide))
      (one_le_taylor_exp_sum (n := 6) (by decide) ht0.le) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num

/-- **Chapter 11, Problem 2 (a)**: For $a = \pm 5$, the unique true eventual-positivity threshold
satisfies $0.701330 < \tau_{\pm 5} < 0.701331$ (width $10^{-6}$); `quadEvPosSemigroup (±5)` fails
to preserve `degreeLEPosCone 2` on $(0, 0.701330]$ and preserves it for all $t \ge 0.701331$. -/
theorem quadEvPosTrueThreshold_five :
    (∃! τ > 0, quadEvPosTrueMin 5 τ = 0 ∧ τ ∈ Set.Ioo (0.701330 : ℝ) 0.701331) ∧
      (∃! τ > 0, quadEvPosTrueMin (-5) τ = 0 ∧ τ ∈ Set.Ioo (0.701330 : ℝ) 0.701331) ∧
      (¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup 5 0.701330 p ∈ degreeLEPosCone 2) ∧
      (¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup (-5) 0.701330 p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ (0.701331 : ℝ), ∀ p ∈ degreeLEPosCone 2,
        quadEvPosSemigroup 5 t p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ (0.701331 : ℝ), ∀ p ∈ degreeLEPosCone 2,
        quadEvPosSemigroup (-5) t p ∈ degreeLEPosCone 2) := by
  have h := quadEvPosTrueThreshold_mem_Ioo_of_signs (a := (5 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) quadEvPosTrueMin_five_signs.1 quadEvPosTrueMin_five_signs.2
  exact ⟨h.1, h.2.1,
    h.2.2.2.1 0.701330 ⟨by norm_num, le_rfl⟩,
    h.2.2.2.2.1 0.701330 ⟨by norm_num, le_rfl⟩,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Chapter 11, Problem 2 (b)**: For $a = \pm 25$, the unique true eventual-positivity threshold
satisfies $0.138630 < \tau_{\pm 25} < 0.138631$ (width $10^{-6}$); `quadEvPosSemigroup (±25)` fails
to preserve `degreeLEPosCone 2` on $(0, 0.138630]$ and preserves it for all $t \ge 0.138631$. -/
theorem quadEvPosTrueThreshold_twentyfive :
    (∃! τ > 0, quadEvPosTrueMin 25 τ = 0 ∧ τ ∈ Set.Ioo (0.138630 : ℝ) 0.138631) ∧
      (∃! τ > 0, quadEvPosTrueMin (-25) τ = 0 ∧ τ ∈ Set.Ioo (0.138630 : ℝ) 0.138631) ∧
      (¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup 25 0.138630 p ∈ degreeLEPosCone 2) ∧
      (¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup (-25) 0.138630 p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ (0.138631 : ℝ), ∀ p ∈ degreeLEPosCone 2,
        quadEvPosSemigroup 25 t p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ (0.138631 : ℝ), ∀ p ∈ degreeLEPosCone 2,
        quadEvPosSemigroup (-25) t p ∈ degreeLEPosCone 2) := by
  have h := quadEvPosTrueThreshold_mem_Ioo_of_signs (a := (25 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) quadEvPosTrueMin_twentyfive_signs.1 quadEvPosTrueMin_twentyfive_signs.2
  exact ⟨h.1, h.2.1,
    h.2.2.2.1 0.138630 ⟨by norm_num, le_rfl⟩,
    h.2.2.2.2.1 0.138630 ⟨by norm_num, le_rfl⟩,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Chapter 11, Problem 2 (c)**: For $a = \pm 50$, the unique true eventual-positivity threshold
satisfies $0.069290 < \tau_{\pm 50} < 0.069291$ (width $10^{-6}$); `quadEvPosSemigroup (±50)` fails
to preserve `degreeLEPosCone 2` on $(0, 0.069290]$ and preserves it for all $t \ge 0.069291$. -/
theorem quadEvPosTrueThreshold_fifty :
    (∃! τ > 0, quadEvPosTrueMin 50 τ = 0 ∧ τ ∈ Set.Ioo (0.069290 : ℝ) 0.069291) ∧
      (∃! τ > 0, quadEvPosTrueMin (-50) τ = 0 ∧ τ ∈ Set.Ioo (0.069290 : ℝ) 0.069291) ∧
      (¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup 50 0.069290 p ∈ degreeLEPosCone 2) ∧
      (¬ ∀ p ∈ degreeLEPosCone 2, quadEvPosSemigroup (-50) 0.069290 p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ (0.069291 : ℝ), ∀ p ∈ degreeLEPosCone 2,
        quadEvPosSemigroup 50 t p ∈ degreeLEPosCone 2) ∧
      (∀ t ≥ (0.069291 : ℝ), ∀ p ∈ degreeLEPosCone 2,
        quadEvPosSemigroup (-50) t p ∈ degreeLEPosCone 2) := by
  have h := quadEvPosTrueThreshold_mem_Ioo_of_signs (a := (50 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) quadEvPosTrueMin_fifty_signs.1 quadEvPosTrueMin_fifty_signs.2
  exact ⟨h.1, h.2.1,
    h.2.2.2.1 0.069290 ⟨by norm_num, le_rfl⟩,
    h.2.2.2.2.1 0.069290 ⟨by norm_num, le_rfl⟩,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Combined summary of Chapter 11, Problem 2 (a)–(c) for $a = \pm 5, \pm 25, \pm 50$. -/
theorem quadEvPosTrueThreshold_bounds_five_twentyfive_fifty :
    (∃! τ > 0, quadEvPosTrueMin 5 τ = 0 ∧ τ ∈ Set.Ioo (0.701330 : ℝ) 0.701331) ∧
      (∃! τ > 0, quadEvPosTrueMin 25 τ = 0 ∧ τ ∈ Set.Ioo (0.138630 : ℝ) 0.138631) ∧
      (∃! τ > 0, quadEvPosTrueMin 50 τ = 0 ∧ τ ∈ Set.Ioo (0.069290 : ℝ) 0.069291) :=
  ⟨quadEvPosTrueThreshold_five.1,
    quadEvPosTrueThreshold_twentyfive.1,
    quadEvPosTrueThreshold_fifty.1⟩

end Problem2

/-! ### Chapter 11, Examples 141 (a) and (e): Remaining Counterexamples -/

section Example1RemainingCounterexamples

/-- At $a = 0.44721360 = 44721360 / 10^8$, one has $|a| > 1/\sqrt{5}$, yet
`quadEvPosSemigroup ((44721360 : ℝ) / 10 ^ 8)` is not eventually positive on
`degreeLEPosCone 2`. -/
theorem not_isEventuallyPositiveOn_quadEvPosSemigroup_exm1_a :
    1 / Real.sqrt 5 < |((44721360 : ℝ) / 10 ^ 8)| ∧
      ¬ IsEventuallyPositiveOn (degreeLEPosCone 2)
        (quadEvPosSemigroup ((44721360 : ℝ) / 10 ^ 8)) := by
  refine ⟨?_, not_isEventuallyPositiveOn_quadEvPosSemigroup_of_abs_le_one (by norm_num)⟩
  have h5 : (100000000 / 44721360 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpow : (10 : ℝ) ^ 8 = 100000000 := by norm_num
  rw [abs_of_pos (by norm_num : (0 : ℝ) < (44721360 : ℝ) / 10 ^ 8), hpow,
    div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
  linarith

/-- At $a = 100$ and $t = 9.6220 \cdot 10^{-3} = 9622 / 10^6$ (above the printed upper bound
for $\tau_{100}$), `quadEvPosSemigroup 100 ((9622 : ℝ) / 10 ^ 6)` still fails to preserve
`degreeLEPosCone 2`, since the true threshold satisfies $0.034642 < \tau_{100}$. -/
theorem not_preserves_degreeLEPosCone_quadEvPosSemigroup_hundred_paper_bound :
    ¬ ∀ p ∈ degreeLEPosCone 2,
      quadEvPosSemigroup 100 ((9622 : ℝ) / 10 ^ 6) p ∈ degreeLEPosCone 2 := by
  have ha : (1 : ℝ) < |(100 : ℝ)| := by norm_num
  have ht : (0 : ℝ) < (9622 : ℝ) / 10 ^ 6 := by norm_num
  obtain ⟨τ, ⟨hτ_pos, hτ_zero, hτ_lo, _⟩, _⟩ := quadEvPosTrueThreshold_bounds_ten_and_hundred.2
  have hτ_eq : τ = quadEvPosTrueThreshold ha :=
    eq_quadEvPosTrueThreshold_of_pos_of_trueMin_eq_zero ha hτ_pos hτ_zero
  rw [quadEvPosSemigroup_preserves_iff_ge_trueThreshold ha ht, not_le, ← hτ_eq]
  exact lt_trans (by norm_num) hτ_lo

end Example1RemainingCounterexamples

/-! ### Chapter 1, Problem 1: Moment Property and Determinacy of `s(t)` -/

section SymmetricTwoPointMoments

/-- The symmetric two-point moment sequence $s(t) = (1, 0, t, 0, t^2, 0, \dots)$ from Chapter 1,
Problem 1. -/
@[nolint defsWithUnderscore]
def stSeq (t : ℝ) : ℕ → ℝ :=
  fun k ↦ if Even k then t ^ (k / 2) else 0

/-- Definitional unfolding of `stSeq`. -/
lemma stSeq_def (t : ℝ) :
    stSeq t = fun k ↦ if Even k then t ^ (k / 2) else 0 := by rfl

@[simp, grind =]
theorem stSeq_apply (t : ℝ) (k : ℕ) :
    stSeq t k = if Even k then t ^ (k / 2) else 0 := by rfl

theorem stSeq_two_mul (t : ℝ) (m : ℕ) : stSeq t (2 * m) = t ^ m := by
  simp [stSeq_apply]

theorem stSeq_two_mul_add_one (t : ℝ) (m : ℕ) : stSeq t (2 * m + 1) = 0 := by
  have hnot : ¬ Even (2 * m + 1) := by
    rw [Nat.not_even_iff_odd]
    exact odd_two_mul_add_one m
  simp [stSeq_apply, hnot]

theorem stSeq_zero_right (t : ℝ) : stSeq t 0 = 1 := by
  simp

theorem stSeq_one_right (t : ℝ) : stSeq t 1 = 0 := by
  simp

theorem stSeq_two_right (t : ℝ) : stSeq t 2 = t := by
  simp

/-- The symmetric two-point probability measure
$\mu_t = \frac{1}{2}\delta_{-\sqrt{t}} + \frac{1}{2}\delta_{\sqrt{t}}$ on $\mathbb{R}$,
collapsing to $\delta_0$ at $t = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def stMeasure (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (-Real.sqrt t) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (Real.sqrt t)

/-- Definitional unfolding of `stMeasure`. -/
lemma stMeasure_def (t : ℝ) :
    stMeasure t =
      ENNReal.ofReal (1 / 2) • Measure.dirac (-Real.sqrt t) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (Real.sqrt t) := by rfl

/-- At $t = 0$, `stMeasure 0` reduces to the Dirac point mass $\delta_0$. -/
theorem stMeasure_zero : stMeasure 0 = Measure.dirac 0 := by
  rw [stMeasure_def, Real.sqrt_zero, neg_zero, ← add_smul]
  have hsum : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hsum, one_smul]

/-- For every $t \in \mathbb{R}$, `stMeasure t` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_stMeasure (t : ℝ) : IsProbabilityMeasure (stMeasure t) := by
  constructor
  rw [stMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `stMeasure t` vanishes outside the finite compact two-point set $\{-\sqrt{t}, \sqrt{t}\}$. -/
theorem stMeasure_pair_compl_eq_zero (t : ℝ) :
    stMeasure t ({-Real.sqrt t, Real.sqrt t}ᶜ) = 0 := by
  rw [stMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.compl (by measurability)),
    Measure.dirac_apply' _ (MeasurableSet.compl (by measurability))]
  simp

/-- `stMeasure t` is compactly supported in $[-\sqrt{t}, \sqrt{t}]$. -/
theorem stMeasure_Icc_compl_eq_zero (t : ℝ) :
    stMeasure t ((Set.Icc (-Real.sqrt t) (Real.sqrt t))ᶜ) = 0 := by
  have hsub : (Set.Icc (-Real.sqrt t) (Real.sqrt t))ᶜ ⊆ ({-Real.sqrt t, Real.sqrt t} : Set ℝ)ᶜ :=
    Set.compl_subset_compl.mpr (by
      rintro x (rfl | rfl) <;> simp [Real.sqrt_nonneg])
  exact measure_mono_null hsub (stMeasure_pair_compl_eq_zero t)

/-- Every monomial $x \mapsto x^k$ is integrable with respect to `stMeasure t`. -/
theorem integrable_pow_stMeasure (t : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (stMeasure t) := by
  rw [stMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- For $t \ge 0$, the $k$-th moment of `stMeasure t` equals `stSeq t k`. -/
theorem integral_pow_stMeasure {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(stMeasure t) = stSeq t k := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ k)
      (ENNReal.ofReal (1 / 2) • Measure.dirac (-Real.sqrt t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ x ^ k)
      (ENNReal.ofReal (1 / 2) • Measure.dirac (Real.sqrt t)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [stMeasure_def, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  by_cases hev : Even k
  · obtain ⟨m, rfl⟩ := hev
    rw [show m + m = 2 * m by omega, stSeq_two_mul]
    simp_rw [pow_mul]
    rw [neg_sq, Real.sq_sqrt ht]
    ring
  · have hodd := Nat.not_even_iff_odd.mp hev
    obtain ⟨m, rfl⟩ := hodd
    rw [stSeq_two_mul_add_one, (odd_two_mul_add_one m).neg_pow]
    ring

/-- **Chapter 1, Problem 1 (a)**: for every $t \ge 0$, `stSeq t` is an
$\mathbb{R}$-moment sequence represented by the compactly supported probability measure
`stMeasure t`. -/
theorem isUniMomentSeq_univ_stSeq {t : ℝ} (ht : 0 ≤ t) :
    IsUniMomentSeq Set.univ (stSeq t) :=
  (isUniMomentSeq_iff_exists_measure Set.univ (stSeq t)).mpr
    ⟨stMeasure t, by simp, fun k ↦ ⟨integrable_pow_stMeasure t k, integral_pow_stMeasure ht k⟩⟩

/-- `stSeq t` is also a $[-\sqrt{t}, \sqrt{t}]$-moment sequence for every $t \ge 0$. -/
theorem isUniMomentSeq_Icc_stSeq {t : ℝ} (ht : 0 ≤ t) :
    IsUniMomentSeq (Set.Icc (-Real.sqrt t) (Real.sqrt t)) (stSeq t) :=
  (isUniMomentSeq_iff_exists_measure _ (stSeq t)).mpr
    ⟨stMeasure t, stMeasure_Icc_compl_eq_zero t,
      fun k ↦ ⟨integrable_pow_stMeasure t k, integral_pow_stMeasure ht k⟩⟩

/-- Sharp characterization: `stSeq t` is an $\mathbb{R}$-moment sequence if and only if
$0 \le t$. -/
theorem isUniMomentSeq_univ_stSeq_iff (t : ℝ) :
    IsUniMomentSeq Set.univ (stSeq t) ↔ 0 ≤ t := by
  refine ⟨fun h ↦ ?_, isUniMomentSeq_univ_stSeq⟩
  obtain ⟨μ, _, hmom⟩ := (isUniMomentSeq_iff_exists_measure Set.univ (stSeq t)).mp h
  have h2 := (hmom 2).2
  rw [stSeq_two_right] at h2
  rw [← h2]
  exact integral_nonneg fun x ↦ sq_nonneg x

/-- Every univariate polynomial $p \in \mathbb{R}[X]$ is integrable against `stMeasure t`, and for
$t \ge 0$ its integral equals `momentLinearMap (stSeq t) p`. -/
theorem integrable_and_integral_eval_stMeasure {t : ℝ} (ht : 0 ≤ t) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) (stMeasure t) ∧
      ∫ x : ℝ, p.eval x ∂(stMeasure t) = momentLinearMap (stSeq t) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun x : ℝ ↦ (p + q).eval x) = (fun x ↦ p.eval x) + (fun x ↦ q.eval x) := by
      ext x; simp
    refine ⟨hadd ▸ hp.1.add hq.1, ?_⟩
    simp only [eval_add, map_add]
    rw [integral_add hp.1 hq.1, hp.2, hq.2]
  | monomial k c =>
    have hev : (fun x : ℝ ↦ (monomial k c).eval x) = fun x : ℝ ↦ c * x ^ k := by
      ext x; simp [eval_monomial]
    refine ⟨hev ▸ (integrable_pow_stMeasure t k).const_mul c, ?_⟩
    rw [hev, integral_const_mul, integral_pow_stMeasure ht k,
      ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul]

/-- The univariate polynomial Riesz functional $L_s : \mathbb{R}[x] \to \mathbb{R}$ on
`polySubspace1`, sending $x \mapsto x^k$ to $s_k$. -/
@[nolint defsWithUnderscore]
noncomputable def uniRieszFunctional (s : ℕ → ℝ) : polySubspace1 →ₗ[ℝ] ℝ :=
  (mvRieszFunctional (fun α : Fin 1 →₀ ℕ ↦ s (α 0))).comp
    mvPolyFin1EquivPolySubspace1.symm.toLinearMap

/-- Definitional unfolding of `uniRieszFunctional`. -/
lemma uniRieszFunctional_def (s : ℕ → ℝ) :
    uniRieszFunctional s =
      (mvRieszFunctional (fun α : Fin 1 →₀ ℕ ↦ s (α 0))).comp
        mvPolyFin1EquivPolySubspace1.symm.toLinearMap := by rfl

@[simp]
theorem uniRieszFunctional_pow (s : ℕ → ℝ) (k : ℕ) :
    uniRieszFunctional s ⟨fun x : ℝ ↦ x ^ k, pow_mem_polySubspace1 k⟩ = s k := by
  have heq : (⟨fun x : ℝ ↦ x ^ k, pow_mem_polySubspace1 k⟩ : polySubspace1) =
      mvPolyFin1EquivPolySubspace1 (MvPolynomial.X 0 ^ k) := by
    ext x
    simp
  rw [heq, uniRieszFunctional_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, MvPolynomial.X_pow_eq_monomial, mvRieszFunctional_monomial]
  simp

/-- Every univariate polynomial function `x ↦ p.eval x` belongs to `polySubspace1`. -/
theorem polynomial_eval_mem_polySubspace1 (p : ℝ[X]) :
    (fun x : ℝ ↦ p.eval x) ∈ polySubspace1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun x : ℝ ↦ (p + q).eval x) = (fun x ↦ p.eval x) + (fun x ↦ q.eval x) := by
      ext x; simp
    rw [hadd]
    exact polySubspace1.add_mem hp hq
  | monomial k c =>
    have hev : (fun x : ℝ ↦ (monomial k c).eval x) = c • (fun x : ℝ ↦ x ^ k) := by
      ext x; simp [eval_monomial, smul_eq_mul]
    rw [hev]
    exact polySubspace1.smul_mem c (pow_mem_polySubspace1 k)

/-- Compatibility between `uniRieszFunctional s` on `polySubspace1` and `momentLinearMap s` on
$\mathbb{R}[X]$. -/
theorem uniRieszFunctional_eval (s : ℕ → ℝ) (p : ℝ[X]) :
    uniRieszFunctional s ⟨fun x : ℝ ↦ p.eval x, polynomial_eval_mem_polySubspace1 p⟩ =
      momentLinearMap s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum : (⟨fun x : ℝ ↦ (p + q).eval x, polynomial_eval_mem_polySubspace1 (p + q)⟩ :
        polySubspace1) =
        ⟨fun x : ℝ ↦ p.eval x, polynomial_eval_mem_polySubspace1 p⟩ +
          ⟨fun x : ℝ ↦ q.eval x, polynomial_eval_mem_polySubspace1 q⟩ := by
      ext x; simp
    rw [hsum, map_add, map_add, hp, hq]
  | monomial k c =>
    have hsm : (⟨fun x : ℝ ↦ (monomial k c).eval x,
        polynomial_eval_mem_polySubspace1 (monomial k c)⟩ : polySubspace1) =
        c • ⟨fun x : ℝ ↦ x ^ k, pow_mem_polySubspace1 k⟩ := by
      ext x; simp [eval_monomial, smul_eq_mul]
    rw [hsm, map_smul, uniRieszFunctional_pow, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul,
      map_smul, momentLinearMap_X_pow]

/-- Equivalence between `IsRepresentingMeasure polySubspace1 (uniRieszFunctional s) ν` and
monomial moment matching against `s`. -/
theorem isRepresentingMeasure_uniRieszFunctional_iff_forall_pow (s : ℕ → ℝ) (ν : Measure ℝ) :
    IsRepresentingMeasure polySubspace1 (uniRieszFunctional s) ν ↔
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν ∧ ∫ x : ℝ, x ^ k ∂ν = s k := by
  constructor
  · intro hν k
    obtain ⟨hint, heq⟩ := hν ⟨fun x : ℝ ↦ x ^ k, pow_mem_polySubspace1 k⟩
    rw [uniRieszFunctional_pow] at heq
    exact ⟨hint, heq.symm⟩
  · intro hmom f
    let p : MvPolynomial (Fin 1) ℝ := mvPolyFin1EquivPolySubspace1.symm f
    have hf : f = mvPolyFin1EquivPolySubspace1 p :=
      (mvPolyFin1EquivPolySubspace1.apply_symm_apply f).symm
    rw [hf]
    induction p using MvPolynomial.induction_on' with
    | monomial α a =>
      have hcoe : (mvPolyFin1EquivPolySubspace1 (MvPolynomial.monomial α a)).1 =
          fun x : ℝ ↦ a * x ^ α 0 := by
        ext x
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
      refine ⟨hcoe ▸ (hmom (α 0)).1.const_mul a, ?_⟩
      rw [uniRieszFunctional_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, mvRieszFunctional_monomial, hcoe, integral_const_mul,
        (hmom (α 0)).2]
    | add p q hp hq =>
      refine ⟨by simpa only [map_add, Submodule.coe_add] using hp.1.add hq.1, ?_⟩
      rw [map_add, map_add, hp.2, hq.2, ← integral_add hp.1 hq.1]
      rfl

/-- Equivalence between `IsRepresentingMeasure polySubspace1 (uniRieszFunctional s) ν` and
polynomial moment matching via `momentLinearMap s`. -/
theorem isRepresentingMeasure_uniRieszFunctional_iff_forall_eval (s : ℕ → ℝ) (ν : Measure ℝ) :
    IsRepresentingMeasure polySubspace1 (uniRieszFunctional s) ν ↔
      ∀ p : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x) ν ∧
        momentLinearMap s p = ∫ x : ℝ, p.eval x ∂ν := by
  constructor
  · intro hν p
    obtain ⟨hint, heq⟩ := hν ⟨fun x : ℝ ↦ p.eval x, polynomial_eval_mem_polySubspace1 p⟩
    rw [uniRieszFunctional_eval] at heq
    exact ⟨hint, heq⟩
  · intro hpoly
    rw [isRepresentingMeasure_uniRieszFunctional_iff_forall_pow]
    intro k
    obtain ⟨hint, heq⟩ := hpoly (X ^ k)
    rw [momentLinearMap_X_pow] at heq
    exact ⟨by simpa using hint, by simpa using heq.symm⟩

private lemma funUnique_symm_eq_const_prob (x : ℝ) :
    ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x : Fin 1 → ℝ) = fun _ ↦ x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

private lemma isMvPolynomialRepresentingMeasure_map_uniRiesz (s : ℕ → ℝ) {ν : Measure ℝ}
    (hν : IsRepresentingMeasure polySubspace1 (uniRieszFunctional s) ν) :
    IsMvPolynomialRepresentingMeasure (mvRieszFunctional (fun α : Fin 1 →₀ ℕ ↦ s (α 0)))
      (Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ν) := by
  let emb : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  intro p
  let f : polySubspace1 := mvPolyFin1EquivPolySubspace1 p
  obtain ⟨hint, heq⟩ := hν f
  have hcomp_pt : ∀ x : ℝ, MvPolynomial.eval (emb x) p = f.1 x := fun x ↦ by
    dsimp only [f]
    rw [mvPolyFin1EquivPolySubspace1_apply_coe]
    exact congrArg (fun z ↦ MvPolynomial.eval z p) (funUnique_symm_eq_const_prob x)
  have hcomp : (fun z : Fin 1 → ℝ ↦ MvPolynomial.eval z p) ∘ emb = f.1 := funext hcomp_pt
  have hint_map : Integrable (fun z : Fin 1 → ℝ ↦ MvPolynomial.eval z p) (Measure.map emb ν) := by
    rw [emb.measurableEmbedding.integrable_map_iff]
    exact hcomp.symm ▸ hint
  refine ⟨hint_map, ?_⟩
  rw [emb.measurableEmbedding.integral_map]
  simp_rw [hcomp_pt]
  have hLp : mvRieszFunctional (fun α : Fin 1 →₀ ℕ ↦ s (α 0)) p = uniRieszFunctional s f := by
    simp [f, uniRieszFunctional_def]
  exact hLp.trans heq

/-- For every $t \ge 0$, `stMeasure t` is a representing measure for
`uniRieszFunctional (stSeq t)` on `polySubspace1`. -/
theorem isRepresentingMeasure_stMeasure {t : ℝ} (ht : 0 ≤ t) :
    IsRepresentingMeasure polySubspace1 (uniRieszFunctional (stSeq t)) (stMeasure t) :=
  (isRepresentingMeasure_uniRieszFunctional_iff_forall_pow (stSeq t) (stMeasure t)).mpr
    fun k ↦ ⟨integrable_pow_stMeasure t k, integral_pow_stMeasure ht k⟩

/-- **Chapter 1, Problem 1 (b)**: for every $t \ge 0$, every Borel representing
measure of `uniRieszFunctional (stSeq t)` on `polySubspace1` equals `stMeasure t`, deduced via
compact-support determinacy (`eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport`). -/
theorem eq_stMeasure_of_isRepresentingMeasure {t : ℝ} (ht : 0 ≤ t) {ν : Measure ℝ}
    (hν : IsRepresentingMeasure polySubspace1 (uniRieszFunctional (stSeq t)) ν) :
    ν = stMeasure t := by
  let emb : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  let K : Set (Fin 1 → ℝ) :=
    Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-Real.sqrt t) (Real.sqrt t)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpre : emb ⁻¹' K = Set.Icc (-Real.sqrt t) (Real.sqrt t) := by
    ext x
    change emb x ∈ K ↔ x ∈ Set.Icc (-Real.sqrt t) (Real.sqrt t)
    rw [show emb x = fun _ : Fin 1 ↦ x from funUnique_symm_eq_const_prob x]
    simp only [K, Set.mem_univ_pi, Set.mem_Icc, forall_const]
  have hμK : (Measure.map emb (stMeasure t)) Kᶜ = 0 := by
    rw [Measure.map_apply emb.measurable hK.measurableSet.compl, Set.preimage_compl, hpre]
    exact stMeasure_Icc_compl_eq_zero t
  have hmap_eq : Measure.map emb ν = Measure.map emb (stMeasure t) :=
    eq_of_isRepresentingMeasure_mvPolynomial_of_compactSupport hK hμK
      (isMvPolynomialRepresentingMeasure_map_uniRiesz (stSeq t)
        (isRepresentingMeasure_stMeasure ht))
      (isMvPolynomialRepresentingMeasure_map_uniRiesz (stSeq t) hν)
  calc
    ν = Measure.map emb.symm (Measure.map emb ν) := by
      rw [Measure.map_map emb.symm.measurable emb.measurable, emb.symm_comp_self, Measure.map_id]
    _ = Measure.map emb.symm (Measure.map emb (stMeasure t)) := by rw [hmap_eq]
    _ = stMeasure t := by
      rw [Measure.map_map emb.symm.measurable emb.measurable, emb.symm_comp_self, Measure.map_id]

/-- Any Borel measure on $\mathbb{R}$ matching `momentLinearMap (stSeq t)` on $\mathbb{R}[X]$
equals `stMeasure t`. -/
theorem eq_stMeasure_of_forall_integral_eval_eq {t : ℝ} (ht : 0 ≤ t) {ν : Measure ℝ}
    (hν : ∀ p : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x) ν ∧
      momentLinearMap (stSeq t) p = ∫ x : ℝ, p.eval x ∂ν) :
    ν = stMeasure t :=
  eq_stMeasure_of_isRepresentingMeasure ht
    ((isRepresentingMeasure_uniRieszFunctional_iff_forall_eval (stSeq t) ν).mpr hν)

/-- Any Borel measure on $\mathbb{R}$ with $k$-th moments equal to `stSeq t k` equals
`stMeasure t`. -/
theorem eq_stMeasure_of_forall_integral_pow_eq {t : ℝ} (ht : 0 ≤ t) {ν : Measure ℝ}
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν ∧ ∫ x : ℝ, x ^ k ∂ν = stSeq t k) :
    ν = stMeasure t :=
  eq_stMeasure_of_isRepresentingMeasure ht
    ((isRepresentingMeasure_uniRieszFunctional_iff_forall_pow (stSeq t) ν).mpr hν)

/-- **Chapter 1, Problem 1 (b)**: for every $t \ge 0$, the polynomial Riesz
functional `uniRieszFunctional (stSeq t)` is determinate on `polySubspace1`. -/
theorem isDeterminate_uniRieszFunctional_stSeq {t : ℝ} (ht : 0 ≤ t) :
    IsDeterminate polySubspace1 (uniRieszFunctional (stSeq t)) :=
  ⟨stMeasure t, isRepresentingMeasure_stMeasure ht,
    fun _ hν ↦ eq_stMeasure_of_isRepresentingMeasure ht hν⟩

/-- Unique Borel representing measure of `momentLinearMap (stSeq t)` on $\mathbb{R}[X]$ for
$t \ge 0$. -/
theorem existsUnique_measure_momentLinearMap_stSeq {t : ℝ} (ht : 0 ≤ t) :
    ∃! μ : Measure ℝ, ∀ p : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x) μ ∧
      momentLinearMap (stSeq t) p = ∫ x : ℝ, p.eval x ∂μ :=
  ⟨stMeasure t, fun p ↦ ⟨(integrable_and_integral_eval_stMeasure ht p).1,
      (integrable_and_integral_eval_stMeasure ht p).2.symm⟩,
    fun _ hν ↦ eq_stMeasure_of_forall_integral_eval_eq ht hν⟩

/-- Unique Borel representing measure of `stSeq t` in terms of monomial moments for $t \ge 0$. -/
theorem existsUnique_measure_pow_stSeq {t : ℝ} (ht : 0 ≤ t) :
    ∃! μ : Measure ℝ, ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ ∧
      ∫ x : ℝ, x ^ k ∂μ = stSeq t k :=
  ⟨stMeasure t, fun k ↦ ⟨integrable_pow_stMeasure t k, integral_pow_stMeasure ht k⟩,
    fun _ hν ↦ eq_stMeasure_of_forall_integral_pow_eq ht hν⟩

end SymmetricTwoPointMoments

end Papers.arxiv_2602_10926
