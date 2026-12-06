module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Gang Wang, Brindha Valson E, R.
   Vijayakumar, "Integral mean estimates for $(\alpha,\beta)$-harmonic functions", arXiv:2603.11449,
   https://arxiv.org/abs/2603.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2603_11449.Operators
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2603_11449.Preliminaries
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Series Convergence, Euler Operator Invariance, and Subharmonicity

This module formalizes the series expansion convergence theory, the differential operator invariance
(Proposition 1 on series), and the subharmonicity analysis (Proposition 2, including counterexamples
for general $(\alpha,\beta)$-harmonic functions and the repaired radial theorem) for
$(\alpha,\beta)$-harmonic functions on the unit disk $\mathbb{D}$ from `arXiv:2603.11449`.

## Main declarations

* `HasUnitConvergenceRadius`, `hasUnitConvergenceRadius_iff_forall_lt_one`,
  `HasUnitConvergenceRadius.mul_int`, `HasUnitConvergenceRadius.of_mul_geom_le`: Cauchy–Hadamard
  root-test predicate $\limsup_{|m|\to\infty} |c_m|^{1/|m|} \le 1$ and its characterization by
  absolute summability on every disk of radius $r < 1$.
* `abModePos`, `abModeNeg`, `abSeries`: the canonical $(\alpha,\beta)$-harmonic series modes
  ${}_2F_1(-\alpha, m - \beta; m + 1; |z|^2) z^m$ and
  ${}_2F_1(-\beta, m - \alpha; m + 1; |z|^2) \bar{z}^m$ and their bilateral sum.
* `summable_sup_iteratedFDeriv_abSeries`, `contDiffOn_abSeries`: uniform bounds on compact disks
  $\overline{B(0, R)}$ ($R < 1$), absolute convergence in $C^\infty(\mathbb{D})$, and smoothness.
* `abModePos_isAlphaBetaHarmonic`, `abModeNeg_isAlphaBetaHarmonic`,
  `abSeries_isAlphaBetaHarmonic`: each mode and every convergent series `abSeries α β c` is
  $(\alpha,\beta)$-harmonic on $\mathbb{D}$ (the sufficiency direction of Theorem A).
* `eulerDiffOp_abModePos`, `eulerDiffOp_abModeNeg`, `eulerDiffOp_abSeries`,
  `eulerDiffOp_abSeries_isAlphaBetaHarmonic`: action of
  $\mathcal{D} = z \partial_z - \bar{z} \partial_{\bar{z}}$ on series modes and preservation of
  $(\alpha,\beta)$-harmonicity (Proposition 1 on convergent series).
* `prop2_counterexample`, `prop2_counterexample_positive`: genuine $(\alpha,\beta)$-harmonic
  counterexamples with $\alpha, \beta > 0$ (both sign-indefinite and strictly positive on
  $\mathbb{D}$) failing `TauCeti.SubharmonicOn`.
* `subharmonicOn_canonical_radial`, `isCircleSubharmonicOn_canonical_radial`: repaired
  Proposition 2 showing that for $\alpha, \beta > 0$, the canonical radial function
  $z \mapsto {}_2F_1(-\alpha, -\beta; 1; |z|^2)$ is $(\alpha,\beta)$-harmonic and subharmonic
  (`TauCeti.SubharmonicOn` and `IsCircleSubharmonicOn`) on $\mathbb{D}$.

## Source correspondence

* `Integral_means_2026__3.12_.tex` (`arXiv:2603.11449`), Section 4:
  - Theorem A (`thmB`, lines 547–566, sufficiency direction `\eqref{series of (alpha,beta)}`–
    `\eqref{convergence of (alpha,beta)}`): `HasUnitConvergenceRadius`, `abSeries`,
    `contDiffOn_abSeries`, `abSeries_isAlphaBetaHarmonic`.
  - Proposition 1 (lines 613–640): `eulerDiffOp_abSeries`,
    `eulerDiffOp_abSeries_isAlphaBetaHarmonic`.
  - Proposition 2 (lines 641–667): `prop2_counterexample`, `prop2_counterexample_positive`,
    `subharmonicOn_canonical_radial`, `isCircleSubharmonicOn_canonical_radial`.

## Formalization Notes

* Proposition 2 (`Integral_means_2026__3.12_.tex`, lines 641–667) states broadly that for
  $\alpha > 0$ and $\beta > 0$, $(\alpha,\beta)$-harmonic functions are subharmonic on $\mathbb{D}$,
  whereas its proof establishes subharmonicity only for the canonical radial function
  $z \mapsto {}_2F_1(-\alpha, -\beta; 1; |z|^2)$. In fact, $(\alpha,\beta)$-harmonicity is closed
  under negation (`prop2_counterexample`), and even strictly positive real-valued
  $(\alpha,\beta)$-harmonic functions need not be subharmonic (`prop2_counterexample_positive`).
  Additionally, the proof's invocation of Lemma 6 (`seriesconverge`) directly on the power series
  $F(-\alpha, -\beta; 1; u) = \sum a_n u^n$ assumes $a_n > 0$ for all $n$, which fails when
  $\alpha \ge 1$ or $\beta \ge 1$; the repaired proof of `subharmonicOn_canonical_radial`
  establishes $\Delta F_{\mathrm{rad}} > 0$ for all $\alpha, \beta > 0$ via Euler's transformation
  and a positive-coefficient hypergeometric identity.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Nat NNReal Real

namespace Papers.arxiv_2603_11449

/-! ### 1. Root-Test Convergence and Mode Definitions -/

section RootTestAndModes

/-- Cauchy–Hadamard root-test condition $\limsup_{|m|\to\infty} |c_m|^{1/|m|} \le 1$ on a
two-sided complex coefficient sequence `c : ℤ → ℂ`, expressed in `EReal` so unbounded sequences
cannot collapse via real-valued `limsup` totalization. -/
def HasUnitConvergenceRadius (c : ℤ → ℂ) : Prop :=
  Filter.limsup (fun m : ℕ ↦ ((‖c (m : ℤ)‖ ^ (1 / (m : ℝ)) : ℝ) : EReal)) Filter.atTop ≤ 1 ∧
    Filter.limsup (fun m : ℕ ↦ ((‖c (-(m : ℤ))‖ ^ (1 / (m : ℝ)) : ℝ) : EReal)) Filter.atTop ≤ 1

lemma hasUnitConvergenceRadius_def (c : ℤ → ℂ) : HasUnitConvergenceRadius c ↔
    Filter.limsup (fun m : ℕ ↦ ((‖c (m : ℤ)‖ ^ (1 / (m : ℝ)) : ℝ) : EReal)) Filter.atTop ≤ 1 ∧
      Filter.limsup (fun m : ℕ ↦ ((‖c (-(m : ℤ))‖ ^ (1 / (m : ℝ)) : ℝ) : EReal))
        Filter.atTop ≤ 1 := Iff.rfl

@[simp, grind =]
lemma hasUnitConvergenceRadius_iff {c : ℤ → ℂ} : HasUnitConvergenceRadius c ↔
    Filter.limsup (fun m : ℕ ↦ ((‖c (m : ℤ)‖ ^ (1 / (m : ℝ)) : ℝ) : EReal)) Filter.atTop ≤ 1 ∧
      Filter.limsup (fun m : ℕ ↦ ((‖c (-(m : ℤ))‖ ^ (1 / (m : ℝ)) : ℝ) : EReal))
        Filter.atTop ≤ 1 := Iff.rfl

private lemma summable_of_nonneg_of_le_eventually {f g : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m)
    (hle : ∀ᶠ m in atTop, f m ≤ g m) (hg : Summable g) : Summable f :=
  Summable.of_norm_bounded_eventually_nat hg <| hle.mono fun m hm ↦ by
    simpa only [Real.norm_of_nonneg (hf m)] using hm

private lemma limsup_rpow_inv_le_one_iff_forall_lt_one {a : ℕ → ℝ} (ha : ∀ m : ℕ, 0 ≤ a m) :
    Filter.limsup (fun m : ℕ ↦ ((a m ^ (1 / (m : ℝ)) : ℝ) : EReal)) Filter.atTop ≤ 1 ↔
      ∀ r : ℝ, 0 < r → r < 1 → Summable (fun m : ℕ ↦ a m * r ^ m) := by
  constructor
  · intro hlim r hr0 hr1
    set s : ℝ := (1 + r⁻¹) / 2; have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
    have hs1 : 1 < s := by dsimp only [s]; linarith
    have hsr1 : s * r < 1 := (mul_lt_mul_of_pos_right (by dsimp only [s]; linarith) hr0).trans_eq
      (inv_mul_cancel₀ hr0.ne')
    refine summable_of_nonneg_of_le_eventually (fun m ↦ mul_nonneg (ha m) (pow_nonneg hr0.le m)) ?_
      (summable_geometric_of_lt_one (by positivity) hsr1)
    filter_upwards [Filter.eventually_lt_of_limsup_lt (hlim.trans_lt
      (by simpa only [EReal.coe_one] using EReal.coe_lt_coe_iff.mpr hs1)), eventually_ge_atTop 1]
      with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have ham_le : a m ≤ s ^ m := by
      rcases eq_or_lt_of_le (ha m) with ha0 | _
      · rw [← ha0]; positivity
      · have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (ha m) _) (EReal.coe_lt_coe_iff.mp hm) hm_pos
        rw [← Real.rpow_mul (ha m), one_div_mul_cancel hm_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at hp; exact hp.le
    exact (mul_le_mul_of_nonneg_right ham_le (pow_nonneg hr0.le m)).trans_eq (mul_pow s r m).symm
  · intro hsum; rw [Filter.limsup_le_iff]; intro y hy
    cases y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe t =>
      have ht1 : (1 : ℝ) < t := EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_one] using hy)
      have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
      set r : ℝ := (t⁻¹ + 1) / 2; have hr_gt : t⁻¹ < r := by dsimp only [r]; linarith
      have hr0 : 0 < r := (inv_pos.mpr (zero_lt_one.trans ht1)).trans hr_gt
      filter_upwards [(hsum r hr0 (by dsimp only [r]; linarith))
        |>.tendsto_atTop_zero.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with m hm hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hroot_le : a m ^ (1 / (m : ℝ)) ≤ r⁻¹ :=
        (Real.rpow_le_rpow (ha m) (by simpa only [one_div, inv_pow] using
          (le_div_iff₀ (pow_pos hr0 m)).mpr hm) (by positivity)).trans_eq <| by
            rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hr0.le),
              mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      exact EReal.coe_lt_coe_iff.mpr
        (hroot_le.trans_lt ((inv_lt_comm₀ (zero_lt_one.trans ht1) hr0).mp hr_gt))

/-- Equivalence between `HasUnitConvergenceRadius c` and geometric absolute summability on
every disk of radius `r < 1`. -/
theorem hasUnitConvergenceRadius_iff_forall_lt_one {c : ℤ → ℂ} :
    HasUnitConvergenceRadius c ↔
      ∀ r : ℝ, 0 < r → r < 1 →
        Summable (fun m : ℕ ↦ ‖c (m : ℤ)‖ * r ^ m) ∧
          Summable (fun m : ℕ ↦ ‖c (-(m : ℤ))‖ * r ^ m) := by
  rw [hasUnitConvergenceRadius_def,
    limsup_rpow_inv_le_one_iff_forall_lt_one (fun m ↦ norm_nonneg _),
    limsup_rpow_inv_le_one_iff_forall_lt_one (fun m ↦ norm_nonneg _)]; aesop

/-- Polynomial-weighted geometric summability under `HasUnitConvergenceRadius c`. -/
theorem HasUnitConvergenceRadius.summable_pow_mul_norm {c : ℤ → ℂ}
    (hc : HasUnitConvergenceRadius c) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun m : ℕ ↦ ((m : ℝ) ^ k) * ‖c (m : ℤ)‖ * r ^ m) ∧
      Summable (fun m : ℕ ↦ ((m : ℝ) ^ k) * ‖c (-(m : ℤ))‖ * r ^ m) := by
  set R : ℝ := (r + 1) / 2; have hrR : r < R := by dsimp only [R]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  obtain ⟨hpos, hneg⟩ := hasUnitConvergenceRadius_iff_forall_lt_one.mp hc R hR0
    (by dsimp only [R]; linarith)
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ k * r ^ m ≤ R ^ m := by
    filter_upwards [(tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg hr0.le hR0.le)
      ((div_lt_one hR0).mpr hrR)).eventually_le_const zero_lt_one] with m hm
    rw [div_pow, ← mul_div_assoc] at hm; exact (div_le_one (pow_pos hR0 m)).mp hm
  refine ⟨summable_of_nonneg_of_le_eventually (fun _ ↦ by positivity)
      (hev.mono fun m hm ↦ (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq' (by ring)) hpos,
    summable_of_nonneg_of_le_eventually (fun _ ↦ by positivity)
      (hev.mono fun m hm ↦ (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq' (by ring)) hneg⟩

/-- Shifted `(m + 1)^k`-weighted geometric summability under `HasUnitConvergenceRadius c`. -/
theorem HasUnitConvergenceRadius.summable_succ_pow_mul_norm {c : ℤ → ℂ}
    (hc : HasUnitConvergenceRadius c) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * ‖c (m : ℤ)‖ * r ^ m) ∧
      Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * ‖c (-(m + 1 : ℤ))‖ * r ^ (m + 1)) := by
  obtain ⟨hpos, hneg⟩ := hc.summable_pow_mul_norm hr0 hr1 k
  refine ⟨summable_of_nonneg_of_le_eventually (fun _ ↦ by positivity) ?_
      (hpos.mul_left ((2 : ℝ) ^ k)), ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm_le : ((m + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (m : ℝ) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show m + 1 ≤ 2 * m by omega)) k
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _))
      (pow_nonneg hr0.le m)).trans_eq (by ring)
  · rw [← summable_nat_add_iff (k := 1)] at hneg
    exact hneg.congr fun m ↦ by simp only [Nat.cast_add, Nat.cast_one]

/-- Multiplying `c : ℤ → ℂ` by the index `m` preserves `HasUnitConvergenceRadius`. -/
theorem HasUnitConvergenceRadius.mul_int {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c) :
    HasUnitConvergenceRadius (fun m : ℤ ↦ (m : ℂ) * c m) := by
  rw [hasUnitConvergenceRadius_iff_forall_lt_one]; intro r hr0 hr1
  obtain ⟨hpos, hneg⟩ := hc.summable_pow_mul_norm hr0 hr1 1
  refine ⟨hpos.congr fun m ↦ ?_, hneg.congr fun m ↦ ?_⟩
  · rw [norm_mul, Complex.norm_intCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m),
      pow_one]
  · rw [norm_mul, Complex.norm_intCast, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg m), pow_one]

/-- If `‖c_m‖ R^m` is bounded for every `R ∈ (0, 1)`, then `c` has unit convergence radius. -/
theorem HasUnitConvergenceRadius.of_mul_geom_le {c : ℤ → ℂ}
    (h : ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∃ M : ℝ, 0 ≤ M ∧
      ∀ m : ℕ, ‖c (m : ℤ)‖ * R ^ m ≤ M ∧ ‖c (-(m : ℤ))‖ * R ^ m ≤ M) :
    HasUnitConvergenceRadius c := by
  rw [hasUnitConvergenceRadius_iff_forall_lt_one]; intro r hr0 hr1
  set R : ℝ := (r + 1) / 2; have hrR : r < R := by dsimp only [R]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  obtain ⟨M, _, hbound⟩ := h R ⟨hR0, by dsimp only [R]; linarith⟩
  have hratio0 : 0 ≤ r / R := div_nonneg hr0.le hR0.le
  have hgeom := (summable_geometric_of_lt_one hratio0 ((div_lt_one hR0).mpr hrR)).mul_left M
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom,
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom⟩
  · exact (mul_le_mul_of_nonneg_right (hbound m).1 (pow_nonneg hratio0 m)).trans_eq' <| by
      rw [← mul_div_cancel₀ (r ^ m) (pow_ne_zero m hR0.ne')]; simp only [div_pow r R m]; ring
  · exact (mul_le_mul_of_nonneg_right (hbound m).2 (pow_nonneg hratio0 m)).trans_eq' <| by
      rw [← mul_div_cancel₀ (r ^ m) (pow_ne_zero m hR0.ne')]; simp only [div_pow r R m]; ring

/-- The `m`-th analytic-sector $(\alpha,\beta)$-harmonic series mode
${}_2F_1(-\alpha, m - \beta; m + 1; |z|^2)\, z^m$. -/
noncomputable def abModePos (α β : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m

lemma abModePos_def (α β : ℂ) (m : ℕ) (z : ℂ) : abModePos α β m z =
    ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m := rfl

/-- The `m`-th antianalytic-sector $(\alpha,\beta)$-harmonic series mode
${}_2F_1(-\beta, m - \alpha; m + 1; |z|^2)\, \bar{z}^m$. -/
noncomputable def abModeNeg (α β : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  ordinaryHypergeometric (-β) (m - α) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ m

lemma abModeNeg_def (α β : ℂ) (m : ℕ) (z : ℂ) : abModeNeg α β m z =
    ordinaryHypergeometric (-β) (m - α) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ m := rfl

/-- Bilateral $(\alpha,\beta)$-harmonic series expansion with coefficient sequence `c : ℤ → ℂ`. -/
noncomputable def abSeries (α β : ℂ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  (∑' m : ℕ, c (m : ℤ) * abModePos α β m z) +
    (∑' m : ℕ, c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) z)

lemma abSeries_def (α β : ℂ) (c : ℤ → ℂ) (z : ℂ) : abSeries α β c z =
    (∑' m : ℕ, c (m : ℤ) * abModePos α β m z) +
      (∑' m : ℕ, c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) z) := rfl

lemma abModeNeg_eq_abModePos_conj (α β : ℂ) (m : ℕ) (z : ℂ) :
    abModeNeg α β m z = abModePos β α m (star z) := by
  simp only [abModeNeg_def, abModePos_def, norm_star]

private lemma star_ascPochhammer_eval (n : ℕ) (a : ℂ) :
    star ((ascPochhammer ℂ n).eval a) = (ascPochhammer ℂ n).eval (star a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, Complex.star_def, map_mul, map_add, Complex.conj_natCast]
    rw [← Complex.star_def, ih]

private lemma star_ordinaryHypergeometric (a b c x : ℂ) : star (ordinaryHypergeometric a b c x) =
    ordinaryHypergeometric (star a) (star b) (star c) (star x) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum]
  change Complex.conjCLE _ = _; rw [Complex.conjCLE.map_tsum]; refine tsum_congr fun n ↦ ?_
  change star (((n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
    ((ascPochhammer ℂ n).eval c)⁻¹) * x ^ n) = _
  simp only [smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_pow, Complex.conj_natCast]
  simp only [← Complex.star_def, star_ascPochhammer_eval]

lemma abModeNeg_eq_star_abModePos (α β : ℂ) (m : ℕ) (z : ℂ) :
    abModeNeg α β m z = star (abModePos (star β) (star α) m z) := by
  rw [abModePos_def, Complex.star_def, map_mul, ← Complex.star_def, star_ordinaryHypergeometric,
    abModeNeg_def]; simp only [Complex.star_def, map_neg, map_sub, map_add, map_one, map_pow,
    Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_conj]

end RootTestAndModes

/-! ### 2. Uniform Compact-Disk Derivative Bounds and $C^\infty(\mathbb{D})$ Convergence -/

section SmoothConvergence

private lemma ascPochhammer_eval_nonneg_real {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

private lemma norm_ascPochhammer_le (n : ℕ) (a : ℂ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval ‖a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul ih ((norm_add_le a (n : ℂ)).trans_eq (by rw [Complex.norm_natCast]))
      (norm_nonneg _) (ascPochhammer_eval_nonneg_real (norm_nonneg a) n)

private lemma norm_ascPochhammer_sub_div_succ_le (β : ℂ) (m j : ℕ) :
    ‖(ascPochhammer ℂ j).eval ((m : ℂ) - β)‖ / ‖(ascPochhammer ℂ j).eval ((m : ℂ) + 1)‖ ≤
      (ascPochhammer ℝ j).eval (‖β‖ + 1) / (j ! : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hfac : ((j + 1)! : ℝ) = ((j : ℝ) + 1) * (j ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul,
      norm_mul, hfac]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 + (j : ℝ) := by positivity
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hnum : ‖(m : ℂ) - β + (j : ℂ)‖ ≤ (m : ℝ) + (j : ℝ) + ‖β‖ :=
      (show (m : ℂ) - β + (j : ℂ) = (((m + j : ℕ) : ℝ) : ℂ) + (-β) by push_cast; ring) ▸
        (norm_add_le _ _).trans_eq (by rw [Complex.norm_real,
          Real.norm_of_nonneg (Nat.cast_nonneg _), norm_neg, Nat.cast_add])
    have hden : ‖(m : ℂ) + 1 + (j : ℂ)‖ = (m : ℝ) + 1 + (j : ℝ) := by
      rw [show (m : ℂ) + 1 + (j : ℂ) = (((m + 1 + j : ℕ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]; push_cast; ring
    have hstep : ‖(m : ℂ) - β + (j : ℂ)‖ / ‖(m : ℂ) + 1 + (j : ℂ)‖ ≤
        (‖β‖ + 1 + (j : ℝ)) / ((j : ℝ) + 1) := by
      rw [hden]; calc ‖(m : ℂ) - β + (j : ℂ)‖ / ((m : ℝ) + 1 + (j : ℝ))
          ≤ ((m : ℝ) + 1 + (j : ℝ) + ‖β‖) / ((m : ℝ) + 1 + (j : ℝ)) := by gcongr; linarith
        _ = 1 + ‖β‖ / ((m : ℝ) + 1 + (j : ℝ)) := by field_simp [hm1_pos.ne']
        _ ≤ 1 + ‖β‖ / ((j : ℝ) + 1) := add_le_add_right
            (div_le_div_of_nonneg_left (norm_nonneg β) hj1
              (by linarith [Nat.cast_nonneg (α := ℝ) m])) 1
        _ = (‖β‖ + 1 + (j : ℝ)) / ((j : ℝ) + 1) := by field_simp [hj1.ne']; ring
    rw [mul_div_mul_comm]; exact (mul_le_mul ih hstep (by positivity) (div_nonneg
      (ascPochhammer_eval_nonneg_real (by positivity) j) (by positivity))).trans_eq
      (by field_simp [hj_ne, hj1.ne'])

private lemma norm_ordinaryHypergeometricCoefficient_mode_le (α β : ℂ) (m j : ℕ) :
    ‖ordinaryHypergeometricCoefficient (-α) ((m : ℂ) - β) ((m : ℂ) + 1) j‖ ≤
      ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j := by
  simp only [ordinaryHypergeometricCoefficient, norm_mul, norm_inv, Complex.norm_natCast,
    ascPochhammer_eval_one]
  have h1 := norm_ascPochhammer_le j (-α); rw [norm_neg] at h1
  calc _ = ((j ! : ℝ)⁻¹ * ‖(ascPochhammer ℂ j).eval (-α)‖) *
          (‖(ascPochhammer ℂ j).eval ((m : ℂ) - β)‖ /
            ‖(ascPochhammer ℂ j).eval ((m : ℂ) + 1)‖) := by rw [div_eq_mul_inv]; ring
    _ ≤ ((j ! : ℝ)⁻¹ * (ascPochhammer ℝ j).eval ‖α‖) *
          ((ascPochhammer ℝ j).eval (‖β‖ + 1) / (j ! : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
            (norm_ascPochhammer_sub_div_succ_le β m j) (by positivity)
            (mul_nonneg (by positivity) (ascPochhammer_eval_nonneg_real (norm_nonneg α) j))
    _ = _ := by rw [div_eq_mul_inv]; ring

private lemma summable_descFactorial_ordinaryHypergeometricCoefficient (α β : ℂ) (i : ℕ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun j : ℕ ↦ (j.descFactorial i : ℝ) *
        ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j * ρ ^ (j - i)) := by
  set r₀ : ℝ := (ρ + 1) / 2; have hρr₀ : ρ < r₀ := by dsimp only [r₀]; linarith
  have hr₀0 : 0 < r₀ := lt_of_le_of_lt hρ0 hρr₀; set r₁ : ℝ := (r₀ + 1) / 2
  have hr₀r₁ : r₀ < r₁ := by dsimp only [r₁]; linarith [show r₀ < 1 by dsimp only [r₀]; linarith]
  have hr₁0 : 0 < r₁ := hr₀0.trans hr₀r₁
  have hrad : ENNReal.ofNNReal ⟨r₁, hr₁0.le⟩ <
      (ordinaryHypergeometricSeries ℝ ‖α‖ (‖β‖ + 1) 1).radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_one_iff.mpr (Subtype.mk_lt_mk.mpr
      (by dsimp only [r₀, r₁]; linarith)))
      (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ ‖α‖ (‖β‖ + 1) 1)
  have hbase : Summable (fun j : ℕ ↦
      ‖ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j‖ * r₁ ^ j) :=
    ((ordinaryHypergeometricSeries ℝ ‖α‖ (‖β‖ + 1) 1).summable_norm_mul_pow
      (r := ⟨r₁, hr₁0.le⟩) hrad).congr fun j ↦ by
        rw [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm]; rfl
  have hev : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ i * r₀ ^ j ≤ r₁ ^ j := by
    filter_upwards [(tendsto_pow_const_mul_const_pow_of_lt_one i (div_nonneg hr₀0.le hr₁0.le)
      ((div_lt_one hr₁0).mpr hr₀r₁)).eventually_le_const zero_lt_one] with j hj
    rw [div_pow, ← mul_div_assoc] at hj; exact (div_le_one (pow_pos hr₁0 j)).mp hj
  have hcoeff_nn : ∀ j, 0 ≤ ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j := fun j ↦ by
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (ascPochhammer_eval_nonneg_real (norm_nonneg α) j))
      (ascPochhammer_eval_nonneg_real (by positivity) j)) (by positivity)
  refine summable_of_nonneg_of_le_eventually (fun j ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (hcoeff_nn j)) (pow_nonneg hρ0 _)) ?_ (hbase.mul_left (r₀⁻¹ ^ i))
  filter_upwards [hev, eventually_ge_atTop i] with j hj hj_ge
  have hr₀_eq : r₀ ^ (j - i) = r₀⁻¹ ^ i * r₀ ^ j := by
    rw [inv_pow, mul_comm ((r₀ ^ i)⁻¹), ← div_eq_mul_inv, eq_div_iff (pow_ne_zero i hr₀0.ne'),
      ← pow_add, Nat.sub_add_cancel hj_ge]
  calc _ ≤ (j : ℝ) ^ i * ‖ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j‖ * r₀ ^ (j - i) :=
          mul_le_mul (mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow j i)
            ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm) (hcoeff_nn j) (by positivity))
            (pow_le_pow_left₀ hρ0 hρr₀.le (j - i)) (pow_nonneg hρ0 _) (by positivity)
    _ = r₀⁻¹ ^ i * (‖ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j‖ *
          ((j : ℝ) ^ i * r₀ ^ j)) := by rw [hr₀_eq]; ring
    _ ≤ r₀⁻¹ ^ i * (‖ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j‖ * r₁ ^ j) := by gcongr

private lemma exists_bound_iteratedFDeriv_hypergeometric_mode (α β : ℂ) (k : ℕ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m i : ℕ), i ≤ k → ∀ x ∈ Metric.closedBall (0 : ℂ) R,
      ‖iteratedFDeriv ℝ i (ordinaryHypergeometric (-α) (m - β) (m + 1)) x‖ ≤ C := by
  let B : ℕ → ℝ := fun i ↦ ∑' j : ℕ, (j.descFactorial i : ℝ) *
    ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j * R ^ (j - i)
  have hB_nn : ∀ i : ℕ, 0 ≤ B i := fun i ↦ tsum_nonneg fun j ↦ by
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (ascPochhammer_eval_nonneg_real (norm_nonneg α) j))
      (ascPochhammer_eval_nonneg_real (by positivity) j)) (by positivity))) (pow_nonneg hR0 _)
  refine ⟨(Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ B,
    (hB_nn 0).trans (Finset.le_sup' B (Finset.mem_range.mpr (Nat.succ_pos k))),
    fun m i hik x hx ↦ ?_⟩
  have hR_le : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have h1 := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ (-α) (m - β) (m + 1)
  have hps : HasFPowerSeriesOnBall (ordinaryHypergeometric (-α) (m - β) (m + 1))
      (FormalMultilinearSeries.ofScalars ℂ
        (ordinaryHypergeometricCoefficient (-α) ((m : ℂ) - β) ((m : ℂ) + 1))) 0 1 :=
    ((ordinaryHypergeometricSeries ℂ (-α) (m - β) (m + 1)).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le h1)).mono zero_lt_one h1
  have hx_eb : ‖x‖ₑ < (1 : ENNReal) :=
    (ofReal_norm x) ▸ ENNReal.ofReal_lt_one.mpr (hR_le.trans_lt hR1)
  have hcd : ContDiffAt ℂ i (ordinaryHypergeometric (-α) (m - β) (m + 1)) x :=
    ((hps.analyticAt_of_mem (by simpa only [Metric.mem_eball, edist_zero_right] using hx_eb))
      |>.contDiffAt).of_le le_top
  rw [← hcd.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    hps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hx_eb i]
  have hterm_le : ∀ j : ℕ, ‖(j.descFactorial i : ℂ) *
      ordinaryHypergeometricCoefficient (-α) ((m : ℂ) - β) ((m : ℂ) + 1) j * x ^ (j - i)‖ ≤
      (j.descFactorial i : ℝ) *
        ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 1) 1 j * R ^ (j - i) := fun j ↦ by
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
        (norm_ordinaryHypergeometricCoefficient_mode_le α β m j) (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg x) hR_le (j - i)) (pow_nonneg (norm_nonneg x) _)
      (mul_nonneg (Nat.cast_nonneg _)
        ((norm_nonneg _).trans (norm_ordinaryHypergeometricCoefficient_mode_le α β m j)))
  have hsumm := summable_descFactorial_ordinaryHypergeometricCoefficient α β i hR0 hR1
  have hsumm_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsumm
  exact ((norm_tsum_le_tsum_norm hsumm_lhs).trans (hsumm_lhs.tsum_mono hsumm hterm_le)).trans
    (Finset.le_sup' B (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)))

private lemma norm_iteratedFDeriv_norm_sq_cast_bound (k : ℕ) {R : ℝ} (_ : 0 ≤ R) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z‖ ≤ D ^ i := by
  have hq : ContDiff ℝ ⊤ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  have hbdd : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z‖ ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      ((hq.continuous_iteratedFDeriv (mod_cast le_top)).norm.continuousOn)
    exact ⟨max M 0, le_max_right _ _, fun z hz ↦
      by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hM z hz).trans (le_max_left M 0)⟩
  choose M hM_nn hM using hbdd
  let D : ℝ := 1 + (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ M
  have hD1 : 1 ≤ D := le_add_of_nonneg_right
    ((hM_nn 0).trans (Finset.le_sup' M (Finset.mem_range.mpr (Nat.succ_pos k))))
  refine ⟨D, hD1, fun i hi1 hik z hz ↦ (hM i z hz).trans ?_⟩
  have hMi : M i ≤ D := (Finset.le_sup' M (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))).trans
    (by dsimp only [D]; linarith)
  exact hMi.trans (by simpa only [pow_one] using pow_le_pow_right₀ hD1 hi1)

/-- Every `abModePos α β m` is analytic (`C^ω`) on the open unit disk `Metric.ball 0 1`. -/
theorem contDiffOn_abModePos (α β : ℂ) (m : ℕ) :
    ContDiffOn ℝ ⊤ (abModePos α β m) (Metric.ball (0 : ℂ) 1) := by
  have hg_cd : ContDiffOn ℝ ⊤ (ordinaryHypergeometric (-α) (m - β) (m + 1))
      (Metric.ball (0 : ℂ) 1) :=
    ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-α) (m - β)
      (m + 1)).contDiffOn_of_completeSpace (𝕜 := ℂ)).restrict_scalars ℝ
  have hq : ContDiff ℝ ⊤ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  have hmap : MapsTo (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg w]
  exact (hg_cd.comp hq.contDiffOn hmap).mul (contDiff_id.pow m).contDiffOn

/-- Every `abModeNeg α β m` is analytic (`C^ω`) on the open unit disk `Metric.ball 0 1`. -/
theorem contDiffOn_abModeNeg (α β : ℂ) (m : ℕ) :
    ContDiffOn ℝ ⊤ (abModeNeg α β m) (Metric.ball (0 : ℂ) 1) := by
  rw [show abModeNeg α β m = fun w ↦ abModePos β α m (Complex.conjCLE w) from
    funext (abModeNeg_eq_abModePos_conj α β m)]
  exact (contDiffOn_abModePos β α m).comp Complex.conjCLE.contDiff.contDiffOn
    fun w hw ↦ by simpa [mem_ball_zero_iff] using hw

/-- Uniform higher-derivative bound for `abModePos α β m` on every closed disk
`Metric.closedBall 0 R` (`0 ≤ R < 1`). -/
theorem exists_bound_iteratedFDeriv_abModePos (α β : ℂ) (k : ℕ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r ∈ Set.Ioo R 1, ∀ (m : ℕ), ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖iteratedFDeriv ℝ k (abModePos α β m) z‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ k * r ^ m := by
  set r : ℝ := (R + 1) / 2; have hRr : R < r := by dsimp only [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt hR0 hRr; have hr1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨Ch, _, hCh⟩ := exists_bound_iteratedFDeriv_hypergeometric_mode α β k (sq_nonneg r)
    (by nlinarith)
  obtain ⟨D, hD1, hD⟩ := norm_iteratedFDeriv_norm_sq_cast_bound k hR0
  let s : Set ℂ := Metric.ball (0 : ℂ) r; let q : ℂ → ℂ := fun w ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)
  have hq : ContDiff ℝ ⊤ q := Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  have hmap : MapsTo q s (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg w]
  have hg_cd : ∀ m : ℕ, ContDiffOn ℝ ⊤ (ordinaryHypergeometric (-α) (m - β) (m + 1))
      (Metric.ball (0 : ℂ) 1) := fun m ↦ ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ
      (-α) (m - β) (m + 1)).contDiffOn_of_completeSpace (𝕜 := ℂ)).restrict_scalars ℝ
  have hcomp_bound : ∀ (m i : ℕ), i ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖iteratedFDeriv ℝ i (fun w ↦ ordinaryHypergeometric (-α) (m - β) (m + 1) (q w)) z‖ ≤
        (k ! : ℝ) * Ch * D ^ k := fun m i hik z hz ↦ by
    have hzs : z ∈ s := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hRr)
    have hq_mem : q z ∈ Metric.closedBall (0 : ℂ) (r ^ 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hz_le : ‖z‖ ≤ r := (mem_closedBall_zero_iff.mp hz).trans hRr.le
      nlinarith [norm_nonneg z]
    have hle := norm_iteratedFDerivWithin_comp_le (n := i) (N := (⊤ : ℕ∞ω)) (hg_cd m) hq.contDiffOn
      le_top isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn hmap hzs (C := Ch) (D := D)
      (fun j hj ↦ by
        rw [iteratedFDerivWithin_of_isOpen j isOpen_ball (hmap hzs)]
        exact hCh m j (hj.trans hik) (q z) hq_mem)
      (fun j hj1 hji ↦ by
        rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hzs]
        exact hD j hj1 (hji.trans hik) z hz)
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hzs] at hle
    exact hle.trans (by gcongr)
  let Ccomp : ℝ := (k ! : ℝ) * Ch * D ^ k
  refine ⟨((2 : ℝ) ^ k * Ccomp) / r ^ k, by positivity, r, ⟨hRr, hr1⟩, fun m z hz ↦ ?_⟩
  have hzs : z ∈ s := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hRr)
  have hz_le : ‖z‖ ≤ r := (mem_closedBall_zero_iff.mp hz).trans hRr.le
  have hmul := norm_iteratedFDerivWithin_mul_le ((hg_cd m).comp hq.contDiffOn hmap)
    (contDiff_id.pow m).contDiffOn isOpen_ball.uniqueDiffOn hzs (n := k) le_top
  rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hzs] at hmul
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (fun w ↦ ordinaryHypergeometric (-α) (m - β) (m + 1) (q w)) s z‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (fun w : ℂ ↦ w ^ m) s z‖ ≤
      (k.choose i : ℝ) * (Ccomp * ((m + 1 : ℕ) : ℝ) ^ k * r ^ m / r ^ k) := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hzs,
      iteratedFDerivWithin_of_isOpen (k - i) isOpen_ball hzs,
      TauCeti.Complex.norm_iteratedFDeriv_pow]
    have hdesc : (m.descFactorial (k - i) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := by
      exact_mod_cast (Nat.descFactorial_le_pow m (k - i)).trans ((Nat.pow_le_pow_left
        (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.sub_le k i)))
    have hpow_z : ‖z‖ ^ (m - (k - i)) ≤ r ^ m / r ^ k :=
      (pow_le_pow_left₀ (norm_nonneg z) hz_le _).trans <| (le_div_iff₀ (pow_pos hr0 k)).mpr <|
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.sub_le k i))
          (pow_nonneg hr0.le _)).trans <| (pow_add _ _ _).symm.trans_le
          (pow_le_pow_of_le_one hr0.le hr1.le (by omega))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hcomp_bound m i hik z hz) (Nat.cast_nonneg _))
      (mul_le_mul hdesc hpow_z (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  refine hmul.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring

/-- Uniform higher-derivative bound for `abModeNeg α β m` on every closed disk
`Metric.closedBall 0 R` (`0 ≤ R < 1`). -/
theorem exists_bound_iteratedFDeriv_abModeNeg (α β : ℂ) (k : ℕ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r ∈ Set.Ioo R 1, ∀ (m : ℕ), ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖iteratedFDeriv ℝ k (abModeNeg α β m) z‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ k * r ^ m := by
  obtain ⟨C, hC, r, hr, hbound⟩ := exists_bound_iteratedFDeriv_abModePos β α k hR0 hR1
  refine ⟨C, hC, r, hr, fun m z hz ↦ ?_⟩
  rw [show abModeNeg α β m = (abModePos β α m) ∘ Complex.conjLIE from
    funext (abModeNeg_eq_abModePos_conj α β m), Complex.conjLIE.norm_iteratedFDeriv_comp_right]
  exact hbound m (Complex.conjLIE z) (by simpa [mem_closedBall_zero_iff] using hz)

private noncomputable def dzCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ where
  toFun L := (2 : ℂ)⁻¹ * (L 1 - I * L I)
  map_add' _ _ := by simp only [add_apply]; ring
  map_smul' _ _ := by simp [Complex.real_smul]; ring
  cont := continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.sub
    (continuous_const.mul (ContinuousLinearMap.apply ℝ ℂ I).continuous))

private noncomputable def dbarCLM : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ where
  toFun L := (2 : ℂ)⁻¹ * (L 1 + I * L I)
  map_add' _ _ := by simp only [add_apply]; ring
  map_smul' _ _ := by simp [Complex.real_smul]; ring
  cont := continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.add
    (continuous_const.mul (ContinuousLinearMap.apply ℝ ℂ I).continuous))

private lemma wirtingerDz_eq_dzCLM (g : ℂ → ℂ) (z : ℂ) :
    wirtingerDz g z = dzCLM (fderiv ℝ g z) := by
  rw [wirtingerDz_def, TauCeti.wirtingerDeriv_apply]; simp [dzCLM, smul_eq_mul]

private lemma wirtingerDbar_eq_dbarCLM (g : ℂ → ℂ) (z : ℂ) :
    wirtingerDbar g z = dbarCLM (fderiv ℝ g z) := by
  rw [wirtingerDbar_def, TauCeti.conjWirtingerDeriv_apply]; simp [dbarCLM, smul_eq_mul]

private lemma sector_tsum_smooth_and_derivs {f : ℕ → ℂ → ℂ} {v : ℕ → ℕ → ℝ}
    {R : ℝ} (hR0 : 0 < R) (hf : ∀ m, ContDiffOn ℝ ∞ (f m) (Metric.ball 0 R))
    (hv : ∀ k, Summable (v k))
    (hb : ∀ k m, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖iteratedFDeriv ℝ k (f m) z‖ ≤ v k m) :
    ContDiffOn ℝ ∞ (fun w ↦ ∑' m, f m w) (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R,
        Summable (fun m ↦ f m z) ∧ Summable (fun m ↦ wirtingerDz (f m) z) ∧
        Summable (fun m ↦ wirtingerDbar (f m) z) ∧
        Summable (fun m ↦ wirtingerDz (wirtingerDbar (f m)) z) ∧
        DifferentiableAt ℝ (fun w ↦ ∑' m, wirtingerDbar (f m) w) z ∧
        wirtingerDz (fun w ↦ ∑' m, f m w) z = ∑' m, wirtingerDz (f m) z ∧
        wirtingerDbar (fun w ↦ ∑' m, f m w) z = ∑' m, wirtingerDbar (f m) z ∧
        wirtingerDz (fun w ↦ ∑' m, wirtingerDbar (f m) w) z =
          ∑' m, wirtingerDz (wirtingerDbar (f m)) z) := by
  have hdiff_k : ∀ (k m : ℕ), ∀ y ∈ Metric.ball (0 : ℂ) R,
      DifferentiableAt ℝ (iteratedFDeriv ℝ k (f m)) y := fun k m y hy ↦
    (((hf m).differentiableOn_iteratedFDerivWithin (m := k) (mod_cast WithTop.coe_lt_top k)
        isOpen_ball.uniqueDiffOn y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq (eventually_of_mem
        (isOpen_ball.mem_nhds hy) fun x hx ↦ (iteratedFDerivWithin_of_isOpen k isOpen_ball hx).symm)
  have hfd_sum : ∀ (k : ℕ), ∀ x ∈ Metric.ball (0 : ℂ) R,
      HasFDerivAt (fun y ↦ ∑' m, iteratedFDeriv ℝ k (f m) y)
        (∑' m, fderiv ℝ (iteratedFDeriv ℝ k (f m)) x) x := fun k x hx ↦
    hasFDerivAt_tsum_of_isPreconnected (hv (k + 1)) isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected (fun m y hy ↦ (hdiff_k k m y hy).hasFDerivAt)
      (fun m y hy ↦ by rw [fderiv_iteratedFDeriv, Function.comp_apply,
        LinearIsometryEquiv.norm_map]; exact hb (k + 1) m y hy)
      (mem_ball_self hR0) (.of_norm_bounded (hv k) fun m ↦ hb k m 0 (mem_ball_self hR0)) hx
  have hiter : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : ℂ) R,
      iteratedFDeriv ℝ k (fun y ↦ ∑' m, f m y) x = ∑' m, iteratedFDeriv ℝ k (f m) x := by
    intro k; induction k with
    | zero => intro x _; simp_rw [iteratedFDeriv_zero_eq_comp]; exact
        (continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.toContinuousLinearEquiv.map_tsum
    | succ k ih =>
      intro x hx; rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        ((hfd_sum k x hx).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hx)
          fun y hy ↦ ih y hy)).fderiv]
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ ℂ) ℂ)
        |>.symm.toContinuousLinearEquiv.map_tsum
  have hcd : ContDiffOn ℝ ∞ (fun w ↦ ∑' m, f m w) (Metric.ball 0 R) := by
    rw [contDiffOn_iff_continuousOn_differentiableOn isOpen_ball.uniqueDiffOn]
    refine ⟨fun m _ ↦ ((continuousOn_tsum (fun i ↦ ((hf i).continuousOn_iteratedFDerivWithin
        (mod_cast le_top) isOpen_ball.uniqueDiffOn).congr fun x hx ↦
          (iteratedFDerivWithin_of_isOpen m isOpen_ball hx).symm)
        (hv m) (fun i x hx ↦ hb m i x hx)).congr fun x hx ↦ hiter m x hx).congr
        fun x hx ↦ iteratedFDerivWithin_of_isOpen m isOpen_ball hx,
      fun m _ ↦ DifferentiableOn.congr (fun x hx ↦ ((hfd_sum m x hx).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hiter m y hy)).differentiableAt
          |>.differentiableWithinAt)
        fun x hx ↦ iteratedFDerivWithin_of_isOpen m isOpen_ball hx⟩
  have hfd0 : ∀ y ∈ Metric.ball (0 : ℂ) R,
      fderiv ℝ (fun w ↦ ∑' m, f m w) y = ∑' m, fderiv ℝ (f m) y := fun y hy ↦
    (hasFDerivAt_tsum_of_isPreconnected (hv 1) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
      (fun m x hx ↦ (((hf m).differentiableOn (by simp) x hx).differentiableAt
        (isOpen_ball.mem_nhds hx)).hasFDerivAt)
      (fun m x hx ↦ by simpa [norm_iteratedFDeriv_one] using hb 1 m x hx) (mem_ball_self hR0)
      (.of_norm_bounded (hv 0) fun m ↦ by
        simpa [norm_iteratedFDeriv_zero] using hb 0 m 0 (mem_ball_self hR0)) hy).fderiv
  have hdb_eq : ∀ m, wirtingerDbar (f m) = dbarCLM ∘ fderiv ℝ (f m) :=
    fun m ↦ funext fun _ ↦ wirtingerDbar_eq_dbarCLM _ _
  have hf1 : ∀ m, ∀ y ∈ Metric.ball (0 : ℂ) R, DifferentiableAt ℝ (fderiv ℝ (f m)) y :=
    fun m y hy ↦ by
      rw [show fderiv ℝ (f m) = continuousMultilinearCurryFin1 ℝ ℂ ℂ ∘ iteratedFDeriv ℝ 1 (f m)
        from by ext w u; simp [iteratedFDeriv_one_apply]]
      exact (continuousMultilinearCurryFin1 ℝ ℂ ℂ).toContinuousLinearEquiv.differentiableAt.comp y
        (hdiff_k 1 m y hy)
  have hdb_bd : ∀ m, ∀ y ∈ Metric.ball (0 : ℂ) R,
      ‖fderiv ℝ (wirtingerDbar (f m)) y‖ ≤ ‖dbarCLM‖ * v 2 m := fun m y hy ↦ by
    rw [hdb_eq m, (dbarCLM.hasFDerivAt.comp y (hf1 m y hy).hasFDerivAt).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [(norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ (f m)) (x := y)).symm.trans
      (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := f m) (x := y))]
    exact mul_le_mul_of_nonneg_left (hb 2 m y hy) (norm_nonneg _)
  have hclm_sum : ∀ (L : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ) {x : ℂ}, x ∈ Metric.ball (0 : ℂ) R →
      Summable (fun m ↦ L (fderiv ℝ (f m) x)) := fun L {x} hx ↦
    .of_norm_bounded ((hv 1).mul_left ‖L‖) fun m ↦ (L.le_opNorm _).trans (by
      simpa [norm_iteratedFDeriv_one] using mul_le_mul_of_nonneg_left (hb 1 m x hx) (norm_nonneg L))
  refine ⟨hcd, fun z hz ↦ ?_⟩
  have hs_fd : Summable (fun m ↦ fderiv ℝ (f m) z) :=
    .of_norm_bounded (hv 1) fun m ↦ by simpa [norm_iteratedFDeriv_one] using hb 1 m z hz
  have hs_db_fd : Summable (fun m ↦ fderiv ℝ (wirtingerDbar (f m)) z) :=
    .of_norm_bounded ((hv 2).mul_left ‖dbarCLM‖) fun m ↦ hdb_bd m z hz
  have hs_db0 : Summable (fun m ↦ wirtingerDbar (f m) 0) := by
    simpa only [← wirtingerDbar_eq_dbarCLM] using hclm_sum dbarCLM (x := 0) (mem_ball_self hR0)
  have hdb_hasfd := hasFDerivAt_tsum_of_isPreconnected ((hv 2).mul_left ‖dbarCLM‖) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun m y hy ↦ (show DifferentiableAt ℝ (wirtingerDbar (f m)) y from by
      rw [hdb_eq m]; exact dbarCLM.differentiableAt.comp y (hf1 m y hy)).hasFDerivAt)
    hdb_bd (mem_ball_self hR0) hs_db0 hz
  refine ⟨.of_norm_bounded (hv 0) fun m ↦ by simpa [norm_iteratedFDeriv_zero] using hb 0 m z hz,
    by simpa only [← wirtingerDz_eq_dzCLM] using hclm_sum dzCLM (x := z) hz,
    by simpa only [← wirtingerDbar_eq_dbarCLM] using hclm_sum dbarCLM (x := z) hz,
    .of_norm_bounded (((hv 2).mul_left ‖dbarCLM‖).mul_left ‖dzCLM‖) fun m ↦ by
      rw [wirtingerDz_eq_dzCLM]; exact (dzCLM.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hdb_bd m z hz) (norm_nonneg _)),
    hdb_hasfd.differentiableAt,
    by rw [wirtingerDz_eq_dzCLM, hfd0 z hz, dzCLM.map_tsum hs_fd]
       exact tsum_congr fun m ↦ (wirtingerDz_eq_dzCLM (f m) z).symm,
    by rw [wirtingerDbar_eq_dbarCLM, hfd0 z hz, dbarCLM.map_tsum hs_fd]
       exact tsum_congr fun m ↦ (wirtingerDbar_eq_dbarCLM (f m) z).symm,
    by rw [wirtingerDz_eq_dzCLM, hdb_hasfd.fderiv, dzCLM.map_tsum hs_db_fd]
       exact tsum_congr fun m ↦ (wirtingerDz_eq_dzCLM (wirtingerDbar (f m)) z).symm⟩

private lemma summable_abSeries_sectors {α β : ℂ} {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (k : ℕ) :
    ∃ up un : ℕ → ℝ, Summable up ∧ Summable un ∧
      (∀ m : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖iteratedFDeriv ℝ k (fun w ↦ c (m : ℤ) * abModePos α β m w) z‖ ≤ up m) ∧
      (∀ m : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖iteratedFDeriv ℝ k (fun w ↦ c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) w) z‖ ≤ un m) := by
  obtain ⟨Cp, _, rp, hrp, hp⟩ := exists_bound_iteratedFDeriv_abModePos α β k hR0 hR1
  obtain ⟨Cn, _, rn, hrn, hn⟩ := exists_bound_iteratedFDeriv_abModeNeg α β k hR0 hR1
  have hrp0 : 0 < rp := lt_of_le_of_lt hR0 hrp.1; have hrn0 : 0 < rn := lt_of_le_of_lt hR0 hrn.1
  obtain ⟨hsum_p, _⟩ := hc.summable_succ_pow_mul_norm hrp0 hrp.2 k
  obtain ⟨_, hsum_n⟩ := hc.summable_succ_pow_mul_norm hrn0 hrn.2 k
  refine ⟨fun m ↦ Cp * (((m + 1 : ℕ) : ℝ) ^ k * ‖c (m : ℤ)‖ * rp ^ m),
    fun m ↦ Cn * (2 : ℝ) ^ k * (((m + 1 : ℕ) : ℝ) ^ k * ‖c (-(m + 1 : ℤ))‖ * rn ^ (m + 1)),
    hsum_p.mul_left Cp, hsum_n.mul_left (Cn * (2 : ℝ) ^ k), fun m z hz ↦ ?_, fun m z hz ↦ ?_⟩
  · have hcd := ((contDiffOn_abModePos α β m).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)))).of_le
      (le_top : (k : ℕ∞ω) ≤ ⊤)
    rw [show (fun w ↦ c (m : ℤ) * abModePos α β m w) = c (m : ℤ) • abModePos α β m from rfl,
      iteratedFDeriv_const_smul_apply hcd, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hp m z hz) (norm_nonneg _)).trans_eq (by ring)
  · have hcd := ((contDiffOn_abModeNeg α β (m + 1)).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR1)))).of_le
      (le_top : (k : ℕ∞ω) ≤ ⊤)
    rw [show (fun w ↦ c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) w) =
      c (-(m + 1 : ℤ)) • abModeNeg α β (m + 1) from rfl, iteratedFDeriv_const_smul_apply hcd,
      norm_smul]
    have hm_le : (((m + 1) + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
    refine (mul_le_mul_of_nonneg_left (hn (m + 1) z hz) (norm_nonneg _)).trans ?_
    have hpow0 : 0 ≤ rn ^ (m + 1) := pow_nonneg hrn0.le _
    calc ‖c (-(m + 1 : ℤ))‖ * (Cn * (((m + 1) + 1 : ℕ) : ℝ) ^ k * rn ^ (m + 1))
        ≤ ‖c (-(m + 1 : ℤ))‖ * (Cn * ((2 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k) *
            rn ^ (m + 1)) := by gcongr
      _ = _ := by ring

/-- Absolute convergence of `abSeries α β c` in $C^\infty(\mathbb{D})$: for every $0 \le R < 1$
and derivative order $k$, the supremum norms of the $k$-th derivatives on $\overline{B(0, R)}$ are
summable across both sectors. -/
theorem summable_sup_iteratedFDeriv_abSeries {α β : ℂ} {c : ℤ → ℂ}
    (hc : HasUnitConvergenceRadius c) (k : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun m : ℕ ↦ ⨆ z : Metric.closedBall (0 : ℂ) R,
        ‖iteratedFDeriv ℝ k (fun w ↦ c (m : ℤ) * abModePos α β m w) z‖) ∧
      Summable (fun m : ℕ ↦ ⨆ z : Metric.closedBall (0 : ℂ) R,
        ‖iteratedFDeriv ℝ k (fun w ↦ c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) w) z‖) := by
  have : Nonempty (Metric.closedBall (0 : ℂ) R) := ⟨⟨0, mem_closedBall_self hR0⟩⟩
  obtain ⟨up, un, hup, hun, hbp, hbn⟩ := summable_abSeries_sectors (α := α) (β := β) hc hR0 hR1 k
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ciSup_le fun ⟨z, hz⟩ ↦ hbp m z hz) hup,
    Summable.of_nonneg_of_le (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ciSup_le fun ⟨z, hz⟩ ↦ hbn m z hz) hun⟩

private lemma wirtingerDbar_const_mul_fn (a : ℂ) (f : ℂ → ℂ) :
    wirtingerDbar (fun w ↦ a * f w) = fun w ↦ a * wirtingerDbar f w :=
  funext (wirtingerDbar_const_mul a f)

private lemma abSeries_sectors_smooth_and_derivs {α β : ℂ} {c : ℤ → ℂ}
    (hc : HasUnitConvergenceRadius c) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ContDiffOn ℝ ∞ (fun w ↦ ∑' m : ℕ, c (m : ℤ) * abModePos α β m w) (Metric.ball 0 R) ∧
      ContDiffOn ℝ ∞ (fun w ↦ ∑' m : ℕ, c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) w)
        (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R,
        Summable (fun m : ℕ ↦ c (m : ℤ) * abModePos α β m z) ∧
        Summable (fun m : ℕ ↦ c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) z) ∧
        Summable (fun m : ℕ ↦ c (m : ℤ) * wirtingerDz (abModePos α β m) z) ∧
        Summable (fun m : ℕ ↦ c (-(m + 1 : ℤ)) * wirtingerDz (abModeNeg α β (m + 1)) z) ∧
        Summable (fun m : ℕ ↦ c (m : ℤ) * wirtingerDbar (abModePos α β m) z) ∧
        Summable (fun m : ℕ ↦ c (-(m + 1 : ℤ)) * wirtingerDbar (abModeNeg α β (m + 1)) z) ∧
        Summable (fun m : ℕ ↦ c (m : ℤ) * wirtingerDz (wirtingerDbar (abModePos α β m)) z) ∧
        Summable (fun m : ℕ ↦
          c (-(m + 1 : ℤ)) * wirtingerDz (wirtingerDbar (abModeNeg α β (m + 1))) z) ∧
        wirtingerDz (abSeries α β c) z =
          (∑' m : ℕ, c (m : ℤ) * wirtingerDz (abModePos α β m) z) +
            (∑' m : ℕ, c (-(m + 1 : ℤ)) * wirtingerDz (abModeNeg α β (m + 1)) z) ∧
        wirtingerDbar (abSeries α β c) z =
          (∑' m : ℕ, c (m : ℤ) * wirtingerDbar (abModePos α β m) z) +
            (∑' m : ℕ, c (-(m + 1 : ℤ)) * wirtingerDbar (abModeNeg α β (m + 1)) z) ∧
        wirtingerDz (wirtingerDbar (abSeries α β c)) z =
          (∑' m : ℕ, c (m : ℤ) * wirtingerDz (wirtingerDbar (abModePos α β m)) z) +
            (∑' m : ℕ, c (-(m + 1 : ℤ)) *
              wirtingerDz (wirtingerDbar (abModeNeg α β (m + 1))) z)) := by
  have hall : ∀ k : ℕ, ∃ vp vn : ℕ → ℝ, Summable vp ∧ Summable vn ∧
      (∀ (m : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R →
        ‖iteratedFDeriv ℝ k (fun w ↦ c (m : ℤ) * abModePos α β m w) z‖ ≤ vp m) ∧
      (∀ (m : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R →
        ‖iteratedFDeriv ℝ k (fun w ↦ c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) w) z‖ ≤ vn m) :=
    fun k ↦ by
      obtain ⟨vp, vn, hvp, hvn, hbp, hbn⟩ :=
        summable_abSeries_sectors (α := α) (β := β) hc hR0.le hR1 k
      exact ⟨vp, vn, hvp, hvn, fun m z hz ↦ hbp m z (ball_subset_closedBall hz),
        fun m z hz ↦ hbn m z (ball_subset_closedBall hz)⟩
  choose vp vn hvp hvn hbp hbn using hall
  have hsub := Metric.ball_subset_ball (x := (0 : ℂ)) hR1.le
  obtain ⟨hcdp, hdp⟩ := sector_tsum_smooth_and_derivs hR0 (fun m ↦
    (contDiffOn_const.mul ((contDiffOn_abModePos α β m).mono hsub)).of_le (by simp)) hvp hbp
  obtain ⟨hcdn, hdn⟩ := sector_tsum_smooth_and_derivs hR0 (fun m ↦
    (contDiffOn_const.mul ((contDiffOn_abModeNeg α β (m + 1)).mono hsub)).of_le (by simp)) hvn hbn
  refine ⟨hcdp, hcdn, fun z hz ↦ ?_⟩
  obtain ⟨hs0p, hdzp, hdbp, hdzbp, hdiff_dbp, eq_dzp, _, eq_dzbp⟩ := hdp z hz
  obtain ⟨hs0n, hdzn, hdbn, hdzbn, hdiff_dbn, eq_dzn, _, eq_dzbn⟩ := hdn z hz
  simp only [wirtingerDbar_const_mul_fn] at hdzbp hdzbn hdiff_dbp hdiff_dbn eq_dzbp eq_dzbn
  simp only [wirtingerDz_const_mul, wirtingerDbar_const_mul] at hdzp hdzn hdbp hdbn hdzbp hdzbn
  simp only [wirtingerDz_const_mul] at hdiff_dbp hdiff_dbn eq_dzp eq_dzn eq_dzbp eq_dzbn
  have hdbar_eq : ∀ w ∈ Metric.ball (0 : ℂ) R, wirtingerDbar (abSeries α β c) w =
      (∑' m : ℕ, c (m : ℤ) * wirtingerDbar (abModePos α β m) w) +
        (∑' m : ℕ, c (-(m + 1 : ℤ)) * wirtingerDbar (abModeNeg α β (m + 1)) w) := fun w hw ↦ by
    have hp_w := (hdp w hw).2.2.2.2.2.2.1; have hn_w := (hdn w hw).2.2.2.2.2.2.1
    simp only [wirtingerDbar_const_mul] at hp_w hn_w
    change wirtingerDbar (fun u ↦ (∑' m : ℕ, c (m : ℤ) * abModePos α β m u) +
        (∑' m : ℕ, c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) u)) w = _
    rw [wirtingerDbar_add ((hcdp.differentiableOn (by simp) w hw).differentiableAt
      (isOpen_ball.mem_nhds hw)) ((hcdn.differentiableOn (by simp) w hw).differentiableAt
      (isOpen_ball.mem_nhds hw)), hp_w, hn_w]
  have hev_db : wirtingerDbar (abSeries α β c) =ᶠ[𝓝 z]
      (fun w ↦ ∑' m : ℕ, c (m : ℤ) * wirtingerDbar (abModePos α β m) w) +
        (fun w ↦ ∑' m : ℕ, c (-(m + 1 : ℤ)) * wirtingerDbar (abModeNeg α β (m + 1)) w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) hdbar_eq
  refine ⟨hs0p, hs0n, hdzp, hdzn, hdbp, hdbn, hdzbp, hdzbn, ?_, hdbar_eq z hz, ?_⟩
  · change wirtingerDz (fun u ↦ (∑' m : ℕ, c (m : ℤ) * abModePos α β m u) +
        (∑' m : ℕ, c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) u)) z = _
    rw [wirtingerDz_add ((hcdp.differentiableOn (by simp) z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)) ((hcdn.differentiableOn (by simp) z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)), eq_dzp, eq_dzn]
  · rw [wirtingerDz_eq_dzCLM, hev_db.fderiv_eq, fderiv_add hdiff_dbp hdiff_dbn, map_add,
      ← wirtingerDz_eq_dzCLM, ← wirtingerDz_eq_dzCLM, eq_dzbp, eq_dzbn]

/-- Any `abSeries α β c` satisfying `HasUnitConvergenceRadius c` is $C^\infty$ on $\mathbb{D}$. -/
theorem contDiffOn_abSeries {α β : ℂ} {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c) :
    ContDiffOn ℝ ∞ (abSeries α β c) (Metric.ball (0 : ℂ) 1) := by
  intro z hz; have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; set R : ℝ := (‖z‖ + 1) / 2
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp only [R]; linarith
  obtain ⟨hpos, hneg, _⟩ := abSeries_sectors_smooth_and_derivs hc (R := R)
    (by dsimp only [R]; positivity) (by dsimp only [R]; linarith)
  exact ((hpos.add hneg).contDiffAt (isOpen_ball.mem_nhds hzR)).contDiffWithinAt

end SmoothConvergence

/-! ### 3. $(\alpha,\beta)$-Harmonicity of Modes and Convergent Series (Theorem A $\Leftarrow$) -/

section AlphaBetaHarmonicSeries

private lemma wirtingerDz_norm_sq (z : ℂ) :
    wirtingerDz (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) z = star z := by
  have hstar : DifferentiableAt ℝ (fun y : ℂ ↦ star y) z := Complex.conjCLE.differentiableAt
  rw [show (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) = fun y ↦ y * star y from
      funext fun y ↦ by rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl,
    wirtingerDz_mul differentiableAt_fun_id hstar, wirtingerDz_star, mul_zero, zero_add,
    wirtingerDz_fun_id, mul_one]

private lemma wirtingerDbar_norm_sq (z : ℂ) :
    wirtingerDbar (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) z = z := by
  have hstar : DifferentiableAt ℝ (fun y : ℂ ↦ star y) z := Complex.conjCLE.differentiableAt
  rw [show (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) = fun y ↦ y * star y from
      funext fun y ↦ by rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl,
    wirtingerDbar_mul differentiableAt_fun_id hstar, wirtingerDbar_star, mul_one,
    wirtingerDbar_fun_id, mul_zero, add_zero]

private lemma diffAt_norm_sq_cast (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z (hasStrictFDerivAt_norm_sq z).differentiableAt

private lemma norm_sq_mem_ball_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg z]

private lemma abModePos_F_diffAt (α β : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (ordinaryHypergeometric (-α) (m - β) (m + 1)) ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-α) (m - β) (m + 1) _
    (norm_sq_mem_ball_one hz)).differentiableAt

private lemma abModePos_F_comp_diffAt (α β : ℂ) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : DifferentiableAt ℝ
      (fun w ↦ ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖w‖ ^ 2 : ℝ) : ℂ)) z :=
  ((abModePos_F_diffAt α β m hz).restrictScalars ℝ).comp (f := fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z
    (diffAt_norm_sq_cast z)

private lemma wirtingerDz_pow (k : ℕ) (z : ℂ) :
    wirtingerDz (fun w : ℂ ↦ w ^ k) z = (k : ℂ) * z ^ (k - 1) := by
  rw [wirtingerDz_def, (hasDerivAt_pow k z).differentiableAt.wirtingerDeriv_eq_fderiv,
    (hasDerivAt_pow k z).hasFDerivAt.fderiv]; simp

private lemma wirtingerDz_comp_holomorphic_norm_sq (F : ℂ → ℂ) {z : ℂ}
    (hF : DifferentiableAt ℂ F ((‖z‖ ^ 2 : ℝ) : ℂ)) :
    wirtingerDz (fun w ↦ F ((‖w‖ ^ 2 : ℝ) : ℂ)) z = deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) * star z := by
  have hcomp : HasFDerivAt (fun w ↦ F ((‖w‖ ^ 2 : ℝ) : ℂ))
      (deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) • fderiv ℝ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z) z :=
    hF.hasDerivAt.comp_hasFDerivAt z (diffAt_norm_sq_cast z).hasFDerivAt
  have h1 := wirtingerDz_norm_sq z; rw [wirtingerDz_eq_dzCLM] at h1 ⊢; rw [hcomp.fderiv]
  have hsmul : dzCLM (deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) •
      fderiv ℝ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z) =
      deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) * dzCLM (fderiv ℝ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z) := by
    simp only [dzCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul, h1]

private lemma wirtingerDbar_comp_holomorphic_norm_sq (F : ℂ → ℂ) {z : ℂ}
    (hF : DifferentiableAt ℂ F ((‖z‖ ^ 2 : ℝ) : ℂ)) :
    wirtingerDbar (fun w ↦ F ((‖w‖ ^ 2 : ℝ) : ℂ)) z = deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) * z := by
  have hcomp : HasFDerivAt (fun w ↦ F ((‖w‖ ^ 2 : ℝ) : ℂ))
      (deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) • fderiv ℝ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z) z :=
    hF.hasDerivAt.comp_hasFDerivAt z (diffAt_norm_sq_cast z).hasFDerivAt
  have h1 := wirtingerDbar_norm_sq z; rw [wirtingerDbar_eq_dbarCLM] at h1 ⊢; rw [hcomp.fderiv]
  have hsmul : dbarCLM (deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) •
      fderiv ℝ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z) =
      deriv F ((‖z‖ ^ 2 : ℝ) : ℂ) * dbarCLM (fderiv ℝ (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z) := by
    simp only [dbarCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul, h1]

private lemma wirtingerDz_abModePos_eq (α β : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    wirtingerDz (abModePos α β m) z =
      (m : ℂ) * ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ (m - 1) +
        deriv (ordinaryHypergeometric (-α) (m - β) (m + 1)) ((‖z‖ ^ 2 : ℝ) : ℂ) *
          star z * z ^ m := by
  change wirtingerDz (fun w ↦ ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖w‖ ^ 2 : ℝ) : ℂ) *
    w ^ m) z = _
  rw [wirtingerDz_mul (abModePos_F_comp_diffAt α β m hz)
      ((hasDerivAt_pow m z).differentiableAt.restrictScalars ℝ), wirtingerDz_pow m z,
    wirtingerDz_comp_holomorphic_norm_sq _ (abModePos_F_diffAt α β m hz)]; ring

private lemma wirtingerDbar_abModePos_eq (α β : ℂ) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : wirtingerDbar (abModePos α β m) z =
      deriv (ordinaryHypergeometric (-α) (m - β) (m + 1)) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ (m + 1) := by
  change wirtingerDbar (fun w ↦ ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖w‖ ^ 2 : ℝ) : ℂ) *
    w ^ m) z = _
  rw [wirtingerDbar_mul (abModePos_F_comp_diffAt α β m hz)
      ((hasDerivAt_pow m z).differentiableAt.restrictScalars ℝ),
    show wirtingerDbar (fun w : ℂ ↦ w ^ m) z = 0 from by
      rw [wirtingerDbar_def, (hasDerivAt_pow m z).differentiableAt.conjWirtingerDeriv_eq_zero,
        zero_apply],
    wirtingerDbar_comp_holomorphic_norm_sq _ (abModePos_F_diffAt α β m hz), pow_succ]; ring

private lemma wirtingerDz_wirtingerDbar_abModePos_eq (α β : ℂ) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    wirtingerDz (wirtingerDbar (abModePos α β m)) z =
      ((m + 1 : ℂ) * deriv (ordinaryHypergeometric (-α) (m - β) (m + 1)) ((‖z‖ ^ 2 : ℝ) : ℂ) +
        ((‖z‖ ^ 2 : ℝ) : ℂ) * deriv (deriv (ordinaryHypergeometric (-α) (m - β) (m + 1)))
            ((‖z‖ ^ 2 : ℝ) : ℂ)) * z ^ m := by
  let F : ℂ → ℂ := ordinaryHypergeometric (-α) (m - β) (m + 1)
  have hev : wirtingerDbar (abModePos α β m) =ᶠ[𝓝 z]
      fun w ↦ deriv F ((‖w‖ ^ 2 : ℝ) : ℂ) * w ^ (m + 1) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ wirtingerDbar_abModePos_eq α β m hw
  rw [wirtingerDz_eq_dzCLM, hev.fderiv_eq, ← wirtingerDz_eq_dzCLM]
  have hF'x : DifferentiableAt ℂ (deriv F) ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    (((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-α) (m - β) (m + 1)).deriv_of_isOpen
      isOpen_ball) _ (norm_sq_mem_ball_one hz)).differentiableAt
  have hF'q : DifferentiableAt ℝ (fun w ↦ deriv F ((‖w‖ ^ 2 : ℝ) : ℂ)) z :=
    (hF'x.restrictScalars ℝ).comp (f := fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) z (diffAt_norm_sq_cast z)
  rw [wirtingerDz_mul hF'q ((hasDerivAt_pow (m + 1) z).differentiableAt.restrictScalars ℝ),
    wirtingerDz_pow (m + 1) z, wirtingerDz_comp_holomorphic_norm_sq (deriv F) hF'x]
  have hzz : z ^ (m + 1) * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m := by
    rw [pow_succ, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, mul_comm]
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination (deriv (deriv F) ((‖z‖ ^ 2 : ℝ) : ℂ)) * hzz

/-- Every analytic-sector mode `abModePos α β m` is $(\alpha,\beta)$-harmonic on $\mathbb{D}$. -/
theorem abModePos_isAlphaBetaHarmonic (α β : ℂ) (m : ℕ) :
    IsAlphaBetaHarmonic α β (abModePos α β m) := by
  refine ⟨(contDiffOn_abModePos α β m).of_le (by simp), fun z hz ↦ ?_⟩
  let F : ℂ → ℂ := ordinaryHypergeometric (-α) (m - β) (m + 1); let x : ℂ := ((‖z‖ ^ 2 : ℝ) : ℂ)
  have hc : ∀ n : ℕ, ((m : ℂ) + 1) + n ≠ 0 := fun n ↦ by
    rw [show ((m : ℂ) + 1) + (n : ℂ) = ((m + 1 + n : ℕ) : ℂ) by push_cast; ring, Nat.cast_ne_zero]
    omega
  have hode := ordinaryHypergeometric_ode (-α) ((m : ℂ) - β) hc
    (mem_ball_zero_iff.mp (norm_sq_mem_ball_one hz))
  have hx_mul : z * star z = x := by
    dsimp only [x]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hstar_z_pow : star z * z ^ (m + 1) = x * z ^ m := by
    rw [pow_succ', ← mul_assoc, mul_comm (star z) z, hx_mul]
  have hz_pow_sub : z * ((m : ℂ) * z ^ (m - 1)) = (m : ℂ) * z ^ m := by
    cases m with | zero => simp | succ k => rw [Nat.add_sub_cancel, ← mul_assoc, mul_comm z,
      mul_assoc, ← pow_succ']
  rw [deltaAlphaBeta_def, Complex.ofReal_sub, Complex.ofReal_one,
    wirtingerDz_wirtingerDbar_abModePos_eq α β m hz,
    wirtingerDz_abModePos_eq α β m hz, wirtingerDbar_abModePos_eq α β m hz, abModePos_def]
  change (1 - x) * (((m + 1 : ℂ) * deriv F x + x * deriv (deriv F) x) * z ^ m) +
      α * z * ((m : ℂ) * F x * z ^ (m - 1) + deriv F x * star z * z ^ m) +
      β * star z * (deriv F x * z ^ (m + 1)) - α * β * (F x * z ^ m) = 0
  rw [show α * z * ((m : ℂ) * F x * z ^ (m - 1) + deriv F x * star z * z ^ m) =
      (α * (m : ℂ) * F x + α * x * deriv F x) * z ^ m from by
      linear_combination α * F x * hz_pow_sub + α * deriv F x * z ^ m * hx_mul,
    show β * star z * (deriv F x * z ^ (m + 1)) = β * x * deriv F x * z ^ m from by
      linear_combination β * deriv F x * hstar_z_pow]
  linear_combination z ^ m * hode

/-- Every antianalytic-sector mode `abModeNeg α β m` is $(\alpha,\beta)$-harmonic on
$\mathbb{D}$. -/
theorem abModeNeg_isAlphaBetaHarmonic (α β : ℂ) (m : ℕ) :
    IsAlphaBetaHarmonic α β (abModeNeg α β m) := by
  rw [show abModeNeg α β m = fun z ↦ star (abModePos (star β) (star α) m z) from
    funext (abModeNeg_eq_star_abModePos α β m)]
  simpa using IsAlphaBetaHarmonic.conj.mpr (abModePos_isAlphaBetaHarmonic (star β) (star α) m)

private lemma isAlphaBetaHarmonic_congr {α β : ℂ} {w₁ w₂ : ℂ → ℂ}
    (heq : Set.EqOn w₁ w₂ (Metric.ball (0 : ℂ) 1)) (hw₁ : IsAlphaBetaHarmonic α β w₁) :
    IsAlphaBetaHarmonic α β w₂ := by
  rw [isAlphaBetaHarmonic_iff] at hw₁ ⊢; refine ⟨hw₁.1.congr heq.symm, fun z hz ↦ ?_⟩
  have hnhds : w₂ =ᶠ[𝓝 z] w₁ := eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ (heq hy).symm
  have hdbar : wirtingerDbar w₂ =ᶠ[𝓝 z] wirtingerDbar w₁ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact wirtingerDbar_congr_nhds
      (eventually_of_mem (isOpen_ball.mem_nhds hy) fun u hu ↦ (heq hu).symm)
  rw [deltaAlphaBeta_def, (by rw [wirtingerDz_eq_dzCLM, hdbar.fderiv_eq, ← wirtingerDz_eq_dzCLM] :
    wirtingerDz (wirtingerDbar w₂) z = wirtingerDz (wirtingerDbar w₁) z),
    wirtingerDz_congr_nhds hnhds, wirtingerDbar_congr_nhds hnhds, ← heq hz, ← deltaAlphaBeta_def]
  exact hw₁.2 z hz

private lemma deltaAlphaBeta_tsum_zero {α β : ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ m, deltaAlphaBeta α β (f m) z = 0)
    (hs0 : Summable (fun m ↦ f m z)) (hs_dz : Summable (fun m ↦ wirtingerDz (f m) z))
    (hs_db : Summable (fun m ↦ wirtingerDbar (f m) z))
    (hs_dzb : Summable (fun m ↦ wirtingerDz (wirtingerDbar (f m)) z)) :
    ((1 - (‖z‖ ^ 2 : ℝ) : ℂ) * ∑' m, wirtingerDz (wirtingerDbar (f m)) z +
      α * z * ∑' m, wirtingerDz (f m) z +
      β * star z * ∑' m, wirtingerDbar (f m) z - α * β * ∑' m, f m z) = 0 := by
  have ha1 := (hs_dzb.mul_left ((1 - (‖z‖ ^ 2 : ℝ) : ℂ))).add (hs_dz.mul_left (α * z))
  have ha2 := ha1.add (hs_db.mul_left (β * star z))
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← (hs_dzb.mul_left _).tsum_add (hs_dz.mul_left _), ← ha1.tsum_add (hs_db.mul_left _),
    ← ha2.tsum_sub (hs0.mul_left _),
    show (fun m ↦ ((1 - (‖z‖ ^ 2 : ℝ) : ℂ) * wirtingerDz (wirtingerDbar (f m)) z +
      α * z * wirtingerDz (f m) z + β * star z * wirtingerDbar (f m) z - α * β * f m z)) =
      fun _ ↦ (0 : ℂ) from funext fun m ↦ by
        have hm := hf m; rw [deltaAlphaBeta_def, Complex.ofReal_sub, Complex.ofReal_one] at hm
        simpa [Complex.ofReal_sub, Complex.ofReal_one] using hm, tsum_zero]

/-- Every convergent bilateral series `abSeries α β c` (`HasUnitConvergenceRadius c`) is
$(\alpha,\beta)$-harmonic on the open unit disk $\mathbb{D}$. -/
theorem abSeries_isAlphaBetaHarmonic (α β : ℂ) {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c) :
    IsAlphaBetaHarmonic α β (abSeries α β c) := by
  refine ⟨(contDiffOn_abSeries hc).of_le (by simp), fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; set R : ℝ := (‖z‖ + 1) / 2
  obtain ⟨_, _, hderivs⟩ := abSeries_sectors_smooth_and_derivs (α := α) (β := β) hc (R := R)
    (by dsimp only [R]; positivity) (by dsimp only [R]; linarith)
  obtain ⟨hs0p, hs0n, hs_dzp, hs_dzn, hs_dbp, hs_dbn, hs_dzbp, hs_dzbn, hdz, hdbar, hdzbar⟩ :=
    hderivs z (by rw [mem_ball_zero_iff]; dsimp only [R]; linarith)
  have hp0 := deltaAlphaBeta_tsum_zero (f := fun m w ↦ c (m : ℤ) * abModePos α β m w)
    (fun m ↦ by
      rw [deltaAlphaBeta_const_mul, (abModePos_isAlphaBetaHarmonic α β m).delta_eq_zero hz,
        mul_zero])
    hs0p (by simpa only [wirtingerDz_const_mul] using hs_dzp)
    (by simpa only [wirtingerDbar_const_mul] using hs_dbp)
    (by simpa only [wirtingerDbar_const_mul_fn, wirtingerDz_const_mul] using hs_dzbp)
  have hn0 := deltaAlphaBeta_tsum_zero (f := fun m w ↦ c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) w)
    (fun m ↦ by
      rw [deltaAlphaBeta_const_mul,
        (abModeNeg_isAlphaBetaHarmonic α β (m + 1)).delta_eq_zero hz, mul_zero])
    hs0n (by simpa only [wirtingerDz_const_mul] using hs_dzn)
    (by simpa only [wirtingerDbar_const_mul] using hs_dbn)
    (by simpa only [wirtingerDbar_const_mul_fn, wirtingerDz_const_mul] using hs_dzbn)
  simp only [wirtingerDbar_const_mul_fn, wirtingerDz_const_mul,
    wirtingerDbar_const_mul] at hp0 hn0
  rw [deltaAlphaBeta_def, hdzbar, hdz, hdbar, abSeries_def, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination hp0 + hn0

end AlphaBetaHarmonicSeries

/-! ### 4. Proposition 1 on Convergent Series -/

section PropositionOne

/-- Action of $\mathcal{D} = z \partial_z - \bar{z} \partial_{\bar{z}}$ on analytic-sector modes:
$\mathcal{D}(\mathrm{abModePos}\; \alpha\; \beta\; m)(z) =
m\,\mathrm{abModePos}\; \alpha\; \beta\; m(z)$ on $\mathbb{D}$. -/
theorem eulerDiffOp_abModePos (α β : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDiffOp (abModePos α β m) z = (m : ℂ) * abModePos α β m z := by
  rw [eulerDiffOp_def, wirtingerDz_abModePos_eq α β m hz, wirtingerDbar_abModePos_eq α β m hz,
    abModePos_def]
  have hzz_pow : z * ((m : ℂ) * z ^ (m - 1)) = (m : ℂ) * z ^ m := by
    cases m with | zero => simp | succ k => rw [Nat.add_sub_cancel, ← mul_assoc, mul_comm z,
      mul_assoc, ← pow_succ']
  have hcross : z * (star z * z ^ m) - star z * z ^ (m + 1) = 0 := by rw [pow_succ]; ring
  linear_combination ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * hzz_pow +
    deriv (ordinaryHypergeometric (-α) (m - β) (m + 1)) ((‖z‖ ^ 2 : ℝ) : ℂ) * hcross

/-- Action of $\mathcal{D} = z \partial_z - \bar{z} \partial_{\bar{z}}$ on antianalytic-sector
modes: $\mathcal{D}(\mathrm{abModeNeg}\; \alpha\; \beta\; m)(z) =
-m\,\mathrm{abModeNeg}\; \alpha\; \beta\; m(z)$ on $\mathbb{D}$. -/
theorem eulerDiffOp_abModeNeg (α β : ℂ) (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDiffOp (abModeNeg α β m) z = -(m : ℂ) * abModeNeg α β m z := by
  rw [show abModeNeg α β m = fun w ↦ star (abModePos (star β) (star α) m w) from
      funext (abModeNeg_eq_star_abModePos α β m),
    eulerDiffOp_conj, eulerDiffOp_abModePos (star β) (star α) m hz]; simp

/-- Action of $\mathcal{D} = z \partial_z - \bar{z} \partial_{\bar{z}}$ on a convergent bilateral
series: if `HasUnitConvergenceRadius c`, then for every $z \in \mathbb{D}$,
$\mathcal{D}(\mathrm{abSeries}\;\alpha\;\beta\; c)(z) =
\mathrm{abSeries}\;\alpha\;\beta\; (m \mapsto m\, c_m)(z)$. -/
theorem eulerDiffOp_abSeries (α β : ℂ) {c : ℤ → ℂ} (hc : HasUnitConvergenceRadius c)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    eulerDiffOp (abSeries α β c) z = abSeries α β (fun m : ℤ ↦ (m : ℂ) * c m) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; set R : ℝ := (‖z‖ + 1) / 2
  obtain ⟨_, _, hderivs⟩ := abSeries_sectors_smooth_and_derivs (α := α) (β := β) hc (R := R)
    (by dsimp only [R]; positivity) (by dsimp only [R]; linarith)
  obtain ⟨_, _, hs_dzp, hs_dzn, hs_dbp, hs_dbn, _, _, hdz, hdbar, _⟩ := hderivs z
    (by rw [mem_ball_zero_iff]; dsimp only [R]; linarith)
  rw [eulerDiffOp_def, hdz, hdbar, abSeries_def]
  have hpos_eq : z * (∑' m : ℕ, c (m : ℤ) * wirtingerDz (abModePos α β m) z) -
      star z * (∑' m : ℕ, c (m : ℤ) * wirtingerDbar (abModePos α β m) z) =
      ∑' m : ℕ, ((m : ℤ) : ℂ) * c (m : ℤ) * abModePos α β m z := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs_dzp.mul_left z).tsum_sub (hs_dbp.mul_left (star z))]
    exact tsum_congr fun m ↦ by
      have he := eulerDiffOp_abModePos α β m hz; rw [eulerDiffOp_def] at he
      linear_combination c (m : ℤ) * he
  have hneg_eq : z * (∑' m : ℕ, c (-(m + 1 : ℤ)) * wirtingerDz (abModeNeg α β (m + 1)) z) -
      star z * (∑' m : ℕ, c (-(m + 1 : ℤ)) * wirtingerDbar (abModeNeg α β (m + 1)) z) =
      ∑' m : ℕ, ((-(m + 1 : ℤ) : ℤ) : ℂ) * c (-(m + 1 : ℤ)) * abModeNeg α β (m + 1) z := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs_dzn.mul_left z).tsum_sub (hs_dbn.mul_left (star z))]
    exact tsum_congr fun m ↦ by
      have he := eulerDiffOp_abModeNeg α β (m + 1) hz
      rw [eulerDiffOp_def] at he
      linear_combination c (-(m + 1 : ℤ)) *
        (by simpa [Int.cast_neg, Int.cast_natCast] using he :
          z * wirtingerDz (abModeNeg α β (m + 1)) z -
            star z * wirtingerDbar (abModeNeg α β (m + 1)) z =
            (((-(m + 1 : ℤ) : ℤ) : ℂ)) * abModeNeg α β (m + 1) z)
  linear_combination hpos_eq + hneg_eq

/-- Invariance of $(\alpha,\beta)$-harmonicity under $\mathcal{D}$ on convergent bilateral series:
if `HasUnitConvergenceRadius c`, then `eulerDiffOp (abSeries α β c)` is $(\alpha,\beta)$-harmonic
on $\mathbb{D}$. -/
theorem eulerDiffOp_abSeries_isAlphaBetaHarmonic (α β : ℂ) {c : ℤ → ℂ}
    (hc : HasUnitConvergenceRadius c) :
    IsAlphaBetaHarmonic α β (eulerDiffOp (abSeries α β c)) :=
  isAlphaBetaHarmonic_congr (fun _ hz ↦ (eulerDiffOp_abSeries α β hc hz).symm)
    (abSeries_isAlphaBetaHarmonic α β hc.mul_int)

end PropositionOne

/-! ### 5. Proposition 2: Counterexamples and Repaired Radial Subharmonicity -/

section PropositionTwo

private lemma abModePos_one_one_zero (z : ℂ) :
    abModePos 1 1 0 z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [abModePos_def, pow_zero, mul_one, ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_sum (s := range 2)]
  · simp [Finset.sum_range_succ, smul_eq_mul]
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    simp [show (ascPochhammer ℂ n).eval (-1 : ℂ) = 0 from by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) (k := 1) (n := n) (by omega)]

private lemma abModePos_one_one_two (z : ℂ) :
    abModePos 1 1 2 z = ((1 - ‖z‖ ^ 2 / 3 : ℝ) : ℂ) * z ^ 2 := by
  rw [abModePos_def, ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_sum (s := range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, inv_one, ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero,
      smul_eq_mul, Nat.factorial_one, ascPochhammer_one, Polynomial.eval_X, pow_one]; push_cast
    have h3 : (1 : ℂ) * -1 * ((2 : ℂ) - 1) * ((2 : ℂ) + 1)⁻¹ = -(1 / 3 : ℂ) := by norm_num
    rw [h3]; ring
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    simp [show (ascPochhammer ℂ n).eval (-1 : ℂ) = 0 from by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℂ) (k := 1) (n := n) (by omega)]

/-- Counterexample showing that for $\alpha, \beta > 0$, a general real-valued
$(\alpha,\beta)$-harmonic function on $\mathbb{D}$ need not be subharmonic: taking
$\alpha = \beta = 1$ and $w(z) = -(1 + |z|^2) = -\mathrm{abModePos}\;1\;1\;0(z)$, $w$ is
$(1,1)$-harmonic and real-valued, yet $w(0) = -1 > -5/4 = \frac{1}{2\pi}\int_0^{2\pi}
w(\tfrac{1}{2}e^{i\theta})\,d\theta$. -/
theorem prop2_counterexample :
    ∃ (α β : ℝ) (w : ℂ → ℂ), 0 < α ∧ 0 < β ∧
      IsAlphaBetaHarmonic (α : ℂ) (β : ℂ) w ∧ (∀ z : ℂ, (w z).im = 0) ∧
      ¬ TauCeti.SubharmonicOn (fun z ↦ (w z).re) (Metric.ball (0 : ℂ) 1) := by
  let w : ℂ → ℂ := fun z ↦ -((1 + ‖z‖ ^ 2 : ℝ) : ℂ)
  refine ⟨1, 1, w, zero_lt_one, zero_lt_one, (by
    rw [show w = fun z ↦ (-1 : ℂ) * abModePos 1 1 0 z from
      funext fun z ↦ by simp [w, abModePos_one_one_zero]]
    exact (abModePos_isAlphaBetaHarmonic 1 1 0).const_mul (-1)),
    fun z ↦ by dsimp only [w]; rw [Complex.neg_im, Complex.ofReal_im, neg_zero], fun hsub ↦ ?_⟩
  have havg := ((subharmonicOn_iff_circleAverage isOpen_ball).mp hsub).2 0 (1 / 2) (by norm_num)
    fun z hz ↦ by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num)
  have hre : ∀ θ : ℝ,
      (w (0 + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re = -(5 / 4 : ℝ) :=
    fun θ ↦ by simp only [w, zero_add, Complex.neg_re, Complex.ofReal_re, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  have hint : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      (w (0 + ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re = -(5 / 4 : ℝ) := by
    simp_rw [hre, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  rw [hint, show (w 0).re = -1 from by simp [w]] at havg; norm_num at havg

/-- Strictly positive real-valued counterexample to general $(\alpha,\beta)$-harmonic
subharmonicity: for $\alpha = \beta = 1$,
$w(z) = 1 + |z|^2 + \frac{7}{5}\mathrm{Re}\!\left(z^2(1 - |z|^2/3)\right)$ is $(1,1)$-harmonic and
strictly positive on $\mathbb{D}$, yet fails `TauCeti.SubharmonicOn` on $\mathbb{D}$ (violating
the circular mean-value inequality at $a = 6/7$ with $r = 1/14$). -/
theorem prop2_counterexample_positive :
    ∃ (α β : ℝ) (w : ℂ → ℂ), 0 < α ∧ 0 < β ∧
      IsAlphaBetaHarmonic (α : ℂ) (β : ℂ) w ∧ (∀ z : ℂ, (w z).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (w z).re) ∧
      ¬ TauCeti.SubharmonicOn (fun z ↦ (w z).re) (Metric.ball (0 : ℂ) 1) := by
  let w : ℂ → ℂ := fun z ↦ ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) +
    ((7 / 5 : ℝ) : ℂ) * (((z ^ 2 * ((1 - ‖z‖ ^ 2 / 3 : ℝ) : ℂ)).re : ℝ) : ℂ)
  have hw_harm : IsAlphaBetaHarmonic (1 : ℂ) (1 : ℂ) w := by
    rw [show w = fun z ↦ abModePos 1 1 0 z +
        (7 / 10 : ℂ) * (abModePos 1 1 2 z + star (abModePos 1 1 2 z)) from funext fun z ↦ by
      have hre : abModePos 1 1 2 z + star (abModePos 1 1 2 z) =
          2 * (((z ^ 2 * ((1 - ‖z‖ ^ 2 / 3 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
        rw [abModePos_one_one_two, Complex.star_def, mul_comm ((1 - ‖z‖ ^ 2 / 3 : ℝ) : ℂ),
          Complex.add_conj]; push_cast; ring
      rw [abModePos_one_one_zero, hre]; dsimp only [w]; push_cast; ring]
    have h2 := abModePos_isAlphaBetaHarmonic 1 1 2
    exact (abModePos_isAlphaBetaHarmonic 1 1 0).add
      ((h2.add (by simpa using IsAlphaBetaHarmonic.conj.mpr h2)).const_mul (7 / 10 : ℂ))
  have hw_im : ∀ z : ℂ, (w z).im = 0 := fun z ↦ by
    dsimp only [w]; rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.ofReal_im]
    ring
  have hw_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (w z).re := fun z hz ↦ by
    have hnorm_sq_lt : ‖z‖ ^ 2 < 1 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
    have hre_bound : ‖z ^ 2 * ((1 - ‖z‖ ^ 2 / 3 : ℝ) : ℂ)‖ = ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2 / 3) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [sq_nonneg ‖z‖])]
    have hre_ge : -(‖z‖ ^ 2 * (1 - ‖z‖ ^ 2 / 3)) ≤ (z ^ 2 * ((1 - ‖z‖ ^ 2 / 3 : ℝ) : ℂ)).re :=
      (neg_abs_le _).trans' (by rw [← hre_bound]; exact neg_le_neg (Complex.abs_re_le_norm _))
    have hwre : (w z).re =
        1 + ‖z‖ ^ 2 + (7 / 5 : ℝ) * (z ^ 2 * ((1 - ‖z‖ ^ 2 / 3 : ℝ) : ℂ)).re := by
      dsimp only [w]; simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    rw [hwre]; nlinarith [sq_nonneg (‖z‖ ^ 2 - 3 / 7)]
  refine ⟨1, 1, w, zero_lt_one, zero_lt_one, hw_harm, hw_im, hw_pos, fun hsub ↦ ?_⟩
  let a : ℂ := ((6 / 7 : ℝ) : ℂ); let r : ℝ := 1 / 14
  have havg := ((subharmonicOn_iff_circleAverage isOpen_ball).mp hsub).2 a r (by norm_num)
    fun z hz ↦ by
      rw [mem_ball_zero_iff]; have hdist : ‖z - a‖ ≤ 1 / 14 := mem_closedBall_iff_norm.mp hz
      have ha : ‖a‖ = 6 / 7 := by simp [a]
      exact (le_of_eq_of_le (by ring_nf) (norm_add_le (z - a) a)).trans_lt (by linarith)
  have hint_zpow : ∀ k : ℤ, (∫ θ in (0 : ℝ)..2 * Real.pi,
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ k) = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 :=
    fun k ↦ by
      rw [show (fun θ : ℝ ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ k) =
        fun θ : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * θ) from
        funext fun θ ↦ by rw [← Complex.exp_int_mul]; congr 1; ring]
      split_ifs with hk
      · subst hk; simp
      · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero),
          show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I)
            by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]; simp
  let u : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  let coeff : ℤ → ℂ := fun k ↦
    if k = 0 then 1 + a ^ 2 + (r : ℂ) ^ 2 +
        (7 / 5 : ℂ) * (a ^ 2 * (1 - a ^ 2 / 3) - a ^ 2 * (r : ℂ) ^ 2)
    else if k = 1 ∨ k = -1 then a * r + (7 / 5 : ℂ) *
        (a * r * (1 - (a ^ 2 + (r : ℂ) ^ 2) / 3) - a ^ 3 * r / 3 - a * (r : ℂ) ^ 3 / 6)
    else if k = 2 ∨ k = -2 then (7 / 10 : ℂ) *
        ((r : ℂ) ^ 2 * (1 - (a ^ 2 + (r : ℂ) ^ 2) / 3) - 2 * a ^ 2 * (r : ℂ) ^ 2 / 3)
    else -(7 / 30 : ℂ) * a * (r : ℂ) ^ 3
  have hfun : ∀ θ : ℝ, (((w (a + (r : ℂ) * u θ)).re : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-3 : ℤ) 3, coeff k * (u θ) ^ k := fun θ ↦ by
    rw [show (((w (a + (r : ℂ) * u θ)).re : ℝ) : ℂ) = w (a + (r : ℂ) * u θ) from
      Complex.ext rfl (by simp [hw_im])]
    have hstar_p : star (a + (r : ℂ) * u θ) = a + (r : ℂ) * (u θ)⁻¹ := by
      dsimp only [a]; rw [Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.exp_conj]; simp [u, ← Complex.exp_neg]
    have hnorm_sq : ((‖a + (r : ℂ) * u θ‖ ^ 2 : ℝ) : ℂ) =
        (a + (r : ℂ) * u θ) * (a + (r : ℂ) * (u θ)⁻¹) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, hstar_p]
    have hre_part : ((((a + (r : ℂ) * u θ) ^ 2 *
          ((1 - ‖a + (r : ℂ) * u θ‖ ^ 2 / 3 : ℝ) : ℂ)).re : ℝ) : ℂ) =
        ((a + (r : ℂ) * u θ) ^ 2 + (a + (r : ℂ) * (u θ)⁻¹) ^ 2) *
          (1 - (a + (r : ℂ) * u θ) * (a + (r : ℂ) * (u θ)⁻¹) / 3) / 2 := by
      rw [show ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (z + star z) / 2 from
          fun z ↦ by rw [Complex.star_def, Complex.add_conj]; push_cast; ring,
        star_mul, star_pow, hstar_p, show star ((1 - ‖a + (r : ℂ) * u θ‖ ^ 2 / 3 : ℝ) : ℂ) =
          ((1 - ‖a + (r : ℂ) * u θ‖ ^ 2 / 3 : ℝ) : ℂ) by simp]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hnorm_sq]; ring
    dsimp only [w]; rw [Complex.ofReal_add, Complex.ofReal_one, hnorm_sq, hre_part,
      show Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} by decide, Finset.sum_insert
        (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert
        (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; dsimp only [coeff]; push_cast; norm_num [zpow_neg, zpow_ofNat]
    have hu_ne : u θ ≠ 0 := Complex.exp_ne_zero _; field_simp [hu_ne]; ring
  have hint_complex : (∫ θ in (0 : ℝ)..2 * Real.pi, (((w (a + (r : ℂ) * u θ)).re : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) * coeff 0 := by
    simp_rw [hfun]; rw [intervalIntegral.integral_finsetSum fun k _ ↦ ((Continuous.zpow₀
      (by fun_prop) k fun θ ↦ Or.inl (Complex.exp_ne_zero _)).const_mul _).intervalIntegrable _ _,
      Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [intervalIntegral.integral_const_mul, hint_zpow,
        hk]) (by simp), intervalIntegral.integral_const_mul, hint_zpow]
    simp only [↓reduceIte]; ring
  have hofReal : (∫ θ in (0 : ℝ)..2 * Real.pi, (((w (a + (r : ℂ) * u θ)).re : ℝ) : ℂ)) =
      ((∫ θ in (0 : ℝ)..2 * Real.pi, (w (a + (r : ℂ) * u θ)).re : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have hc0 : coeff 0 = (((1 + (6 / 7 : ℝ) ^ 2 + (7 / 5) * (6 / 7) ^ 2 * (1 - (6 / 7) ^ 2 / 3) +
      (1 / 14) ^ 2 * (1 - (7 / 5) * (6 / 7) ^ 2) : ℝ) : ℂ)) := by
    dsimp only [coeff, a, r]; simp only [↓reduceIte]; push_cast; ring
  rw [hint_complex, hc0, ← Complex.ofReal_mul] at hofReal
  have hint_real : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (w (a + (r : ℂ) * u θ)).re =
      1 + (6 / 7 : ℝ) ^ 2 + (7 / 5) * (6 / 7) ^ 2 * (1 - (6 / 7) ^ 2 / 3) +
        (1 / 14) ^ 2 * (1 - (7 / 5) * (6 / 7) ^ 2) := by
    rw [← Complex.ofReal_inj.mp hofReal]; field_simp [Real.pi_ne_zero]
  have hwa : (w a).re = 1 + (6 / 7 : ℝ) ^ 2 + (7 / 5) * (6 / 7) ^ 2 * (1 - (6 / 7) ^ 2 / 3) := by
    dsimp only [w, a]; simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 7),
      show ((6 / 7 : ℝ) : ℂ) ^ 2 * ((1 - (6 / 7 : ℝ) ^ 2 / 3 : ℝ) : ℂ) =
        (((6 / 7 : ℝ) ^ 2 * (1 - (6 / 7) ^ 2 / 3) : ℝ) : ℂ) by push_cast; ring]; ring
  rw [hint_real, hwa] at havg; norm_num at havg

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, show (Polynomial.X + 1 :
    Polynomial ℝ) = (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) by simp,
    ascPochhammer_eval_comp]; simp

private lemma hypergeometric_euler_contiguous_identity {α β u : ℝ} (hu : |u| < 1) :
    (1 - u) * ordinaryHypergeometric (α + 1) (β + 1) 1 u -
      (α + β) * u * ordinaryHypergeometric (α + 1) (β + 1) 2 u =
      ordinaryHypergeometric α β 1 u := by
  have hu_norm : ‖u‖ < 1 := by simpa [Real.norm_eq_abs] using hu
  let d := ordinaryHypergeometricCoefficient (α + 1) (β + 1) 1
  let e := ordinaryHypergeometricCoefficient (α + 1) (β + 1) 2
  have hshift : ∀ {f : ℕ → ℝ} {S : ℝ}, HasSum (fun n ↦ f n * u ^ n) S →
      HasSum (fun n ↦ (if n = 0 then 0 else f (n - 1)) * u ^ n) (u * S) := fun hf ↦ by
    rw [← hasSum_nat_add_iff' 1]; simp only [range_one, sum_singleton, ↓reduceIte, zero_mul,
      sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    exact (hf.mul_left u).congr_fun fun m ↦ by rw [pow_succ]; ring
  have hd_sum := hasSum_ordinaryHypergeometric (α + 1) (β + 1) 1 hu_norm
  have he_sum := hasSum_ordinaryHypergeometric (α + 1) (β + 1) 2 hu_norm
  have hlhs_sum : HasSum (fun n : ℕ ↦ (d n - (if n = 0 then 0 else d (n - 1)) -
        (if n = 0 then 0 else (α + β) * e (n - 1))) * u ^ n)
      ((1 - u) * ordinaryHypergeometric (α + 1) (β + 1) 1 u -
        (α + β) * u * ordinaryHypergeometric (α + 1) (β + 1) 2 u) := by
    convert (hd_sum.sub (hshift hd_sum)).sub ((hshift he_sum).mul_left (α + β)) using 1
    · ext n; split_ifs <;> ring
    · ring
  refine hlhs_sum.unique ((hasSum_ordinaryHypergeometric α β 1 hu_norm).congr_fun fun n ↦ ?_)
  cases n with
  | zero => simp [d, ordinaryHypergeometricCoefficient]
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpoch2 : (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1)! : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ascPochhammer_nat_eq_natCast_ascFactorial,
        Nat.ascFactorial_eq_factorial_mul_choose, show (1 + k).choose k = k + 1 from by
          rw [add_comm 1 k]; exact Nat.choose_succ_self_right k, Nat.factorial_succ]
      push_cast; ring
    have hdk1 : d (k + 1) = ((α + 1 + (k : ℝ)) * (β + 1 + (k : ℝ)) / ((k : ℝ) + 1) ^ 2) * d k := by
      simp only [d, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
        ascPochhammer_eval_one, hfac]; field_simp [hk_ne, hk1_ne]; ring
    have hek : e k = d k / ((k : ℝ) + 1) := by
      simp only [e, d, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, hpoch2, hfac]
      field_simp [hk_ne, hk1_ne]
    have hc_eq : ordinaryHypergeometricCoefficient α β 1 (k + 1) =
        (α * β / ((k : ℝ) + 1) ^ 2) * d k := by
      simp only [d, ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_real,
        ascPochhammer_eval_one, hfac]; field_simp [hk_ne, hk1_ne]
    rw [hdk1, hek, hc_eq]; congr 1; field_simp [hk1_ne]; ring

/-- The canonical radial function $z \mapsto {}_2F_1(-\alpha, -\beta; 1; |z|^2)$ is strictly
positive on $\mathbb{D}$ for $\alpha, \beta > 0$. -/
theorem canonicalRadial_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < ordinaryHypergeometric (-α) (-β) 1 (‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hu0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  have hu1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hu_abs : |‖z‖ ^ 2| < 1 := by rwa [abs_of_nonneg hu0]
  rw [Real.ordinaryHypergeometric_euler_transform (-α) (-β) (fun _ ↦ by positivity) hu_abs]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (ordinaryHypergeometric_pos_of_nonneg (by simpa [sub_neg_eq_add] using (add_pos one_pos hα).le)
      (by simpa [sub_neg_eq_add] using (add_pos one_pos hβ).le) zero_lt_one hu0 hu1)

private lemma canonicalRadial_isAlphaBetaHarmonic (α β : ℝ) :
    IsAlphaBetaHarmonic (α : ℂ) (β : ℂ)
      (fun z : ℂ ↦ ((ordinaryHypergeometric (-α) (-β) 1 (‖z‖ ^ 2) : ℝ) : ℂ)) :=
  isAlphaBetaHarmonic_congr (fun z hz ↦ by
    have hz1 := mem_ball_zero_iff.mp hz
    have hz_abs : |‖z‖ ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg z]
    simpa [abModePos_def] using
      (ordinaryHypergeometric_ofReal_eq (-α) (-β) 1 (‖z‖ ^ 2) hz_abs).symm)
    (abModePos_isAlphaBetaHarmonic (α : ℂ) (β : ℂ) 0)

/-- Exact Laplacian formula for the canonical radial function
$F_{\mathrm{rad}}(z) = {}_2F_1(-\alpha, -\beta; 1; |z|^2)$ on $\mathbb{D}$:
$\Delta F_{\mathrm{rad}}(z) = 4 \alpha \beta (1 - |z|^2)^{\alpha + \beta - 1}
{}_2F_1(\alpha, \beta; 1; |z|^2)$. -/
theorem laplacian_canonicalRadial_eq (α β : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Laplacian.laplacian (fun w : ℂ ↦ ordinaryHypergeometric (-α) (-β) 1 (‖w‖ ^ 2)) z =
      4 * α * β * (1 - ‖z‖ ^ 2) ^ (α + β - 1) * ordinaryHypergeometric α β 1 (‖z‖ ^ 2) := by
  let F : ℝ → ℝ := ordinaryHypergeometric (-α) (-β) 1; let F_rad : ℂ → ℝ := fun w ↦ F (‖w‖ ^ 2)
  have hu1 : ‖z‖ ^ 2 < 1 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hu_abs : |‖z‖ ^ 2| < 1 := by rwa [abs_of_nonneg (sq_nonneg ‖z‖)]
  have h1u : 0 < 1 - ‖z‖ ^ 2 := by linarith
  have hw_harm := canonicalRadial_isAlphaBetaHarmonic α β
  have hdelta0 := hw_harm.delta_eq_zero hz
  rw [deltaAlphaBeta_eq_laplacian_add (α := (α : ℂ)) (β := (β : ℂ))
    (hw_harm.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz))] at hdelta0
  have hF_cd : ContDiffAt ℝ 2 F (‖z‖ ^ 2) := (((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ
    (-α) (-β) 1) _ (mem_ball_zero_iff.mpr hu_abs)).contDiffAt).of_le le_top
  have hFrad_cd : ContDiffAt ℝ 2 F_rad z := hF_cd.comp z (contDiff_norm_sq ℝ).contDiffAt
  have hlap_cast : Laplacian.laplacian (fun w : ℂ ↦ (F_rad w : ℂ)) z =
      ((Laplacian.laplacian F_rad z : ℝ) : ℂ) := by
    change Laplacian.laplacian (Complex.ofRealCLM ∘ F_rad) z =
      Complex.ofRealCLM (Laplacian.laplacian F_rad z); exact hFrad_cd.laplacian_CLM_comp_left
  have hdz : wirtingerDz (fun w : ℂ ↦ (F_rad w : ℂ)) z =
      ((deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * star z := by
    have hdF := (hF_cd.differentiableAt (by simp)).hasDerivAt
    have hdq := (hasStrictFDerivAt_norm_sq z).differentiableAt.hasFDerivAt
    have hF_rad : HasFDerivAt F_rad (deriv F (‖z‖ ^ 2) • fderiv ℝ (fun w ↦ ‖w‖ ^ 2) z) z :=
      hdF.comp_hasFDerivAt z hdq
    have hcomp : HasFDerivAt (fun w ↦ (F_rad w : ℂ))
        (Complex.ofRealCLM.comp (deriv F (‖z‖ ^ 2) • fderiv ℝ (fun w ↦ ‖w‖ ^ 2) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hF_rad
    have hfd_rad : HasFDerivAt (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖w‖ ^ 2) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hdq
    have h1 := wirtingerDz_norm_sq z; rw [wirtingerDz_eq_dzCLM, hfd_rad.fderiv] at h1
    rw [wirtingerDz_eq_dzCLM, hcomp.fderiv]
    have hlin : Complex.ofRealCLM.comp (deriv F (‖z‖ ^ 2) • fderiv ℝ (fun w ↦ ‖w‖ ^ 2) z) =
        ((deriv F (‖z‖ ^ 2) : ℝ) : ℂ) •
          (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖w‖ ^ 2) z)) := by
      ext v; simp [Complex.real_smul]
    rw [hlin, show dzCLM (((deriv F (‖z‖ ^ 2) : ℝ) : ℂ) •
        (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖w‖ ^ 2) z))) =
        ((deriv F (‖z‖ ^ 2) : ℝ) : ℂ) *
          dzCLM (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖w‖ ^ 2) z)) from by
      simp only [dzCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring, h1]
  have hdbar : wirtingerDbar (fun w : ℂ ↦ (F_rad w : ℂ)) z =
      ((deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * z := by
    have hconj := wirtingerDbar_conj (fun w : ℂ ↦ (F_rad w : ℂ)) z
    rw [show (fun y : ℂ ↦ star ((F_rad y : ℝ) : ℂ)) = fun y ↦ (F_rad y : ℂ) from
      funext fun y ↦ by simp, hdz, Complex.star_def, map_mul, Complex.conj_ofReal,
      Complex.conj_conj] at hconj; exact hconj
  rw [hlap_cast, hdz, hdbar] at hdelta0; have hre0 := congrArg Complex.re hdelta0
  have hzz_re : z.re * (star z).re - z.im * (star z).im = ‖z‖ ^ 2 := by
    have h := congrArg Complex.re (Complex.mul_conj z)
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h; simpa [Complex.mul_re] using h
  simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofReal_mul, zero_mul, sub_zero,
    Complex.div_ofNat_im, zero_div] at hre0
  have hre_simpl : ((1 - ‖z‖ ^ 2) / 4) * Laplacian.laplacian F_rad z =
      α * β * F (‖z‖ ^ 2) - (α + β) * (‖z‖ ^ 2 * deriv F (‖z‖ ^ 2)) := by
    change _ = _ at hre0; dsimp only [F_rad] at hre0
    exact eq_of_sub_eq_zero <| by linear_combination hre0 - (α + β) * deriv F (‖z‖ ^ 2) * hzz_re
  have hF_euler : F (‖z‖ ^ 2) = (1 - ‖z‖ ^ 2) ^ (1 + α + β) *
      ordinaryHypergeometric (α + 1) (β + 1) 1 (‖z‖ ^ 2) := by
    simpa [F, sub_neg_eq_add, add_comm 1 α, add_comm 1 β] using
      Real.ordinaryHypergeometric_euler_transform (-α) (-β) (c := 1) (fun _ ↦ by positivity) hu_abs
  have hdF_euler : deriv F (‖z‖ ^ 2) = α * β * (1 - ‖z‖ ^ 2) ^ (α + β) *
      ordinaryHypergeometric (α + 1) (β + 1) 2 (‖z‖ ^ 2) := by
    have hd2 := Real.ordinaryHypergeometric_euler_transform (-α + 1) (-β + 1) (c := 2)
      (fun _ ↦ by positivity) hu_abs
    rw [show (2 : ℝ) - (-α + 1) - (-β + 1) = α + β by ring, show 2 - (-α + 1) = α + 1 by ring,
      show 2 - (-β + 1) = β + 1 by ring] at hd2
    rw [show deriv F (‖z‖ ^ 2) = _ from deriv_ordinaryHypergeometric (-α) (-β) (c := 1)
      (z := ‖z‖ ^ 2) (fun _ ↦ by positivity) (by simpa [Real.norm_eq_abs] using hu_abs),
      show (1 : ℝ) + 1 = 2 by norm_num, hd2]; ring
  rw [hF_euler, hdF_euler, show (1 - ‖z‖ ^ 2) ^ (1 + α + β) =
      (1 - ‖z‖ ^ 2) ^ (α + β) * (1 - ‖z‖ ^ 2) from by
        rw [show 1 + α + β = (α + β) + 1 by ring, Real.rpow_add h1u, Real.rpow_one],
    show α * β * ((1 - ‖z‖ ^ 2) ^ (α + β) * (1 - ‖z‖ ^ 2) *
          ordinaryHypergeometric (α + 1) (β + 1) 1 (‖z‖ ^ 2)) -
        (α + β) * (‖z‖ ^ 2 * (α * β * (1 - ‖z‖ ^ 2) ^ (α + β) *
          ordinaryHypergeometric (α + 1) (β + 1) 2 (‖z‖ ^ 2))) =
        α * β * (1 - ‖z‖ ^ 2) ^ (α + β) * ordinaryHypergeometric α β 1 (‖z‖ ^ 2) from by
        linear_combination α * β * (1 - ‖z‖ ^ 2) ^ (α + β) *
          hypergeometric_euler_contiguous_identity (α := α) (β := β) hu_abs] at hre_simpl
  rw [show Laplacian.laplacian F_rad z = 4 * α * β * ((1 - ‖z‖ ^ 2) ^ (α + β) /
      (1 - ‖z‖ ^ 2)) * ordinaryHypergeometric α β 1 (‖z‖ ^ 2) from by
      field_simp [h1u.ne']; linarith, ← Real.rpow_sub_one h1u.ne']

/-- For $\alpha > 0$ and $\beta > 0$, $z \mapsto {}_2F_1(-\alpha, -\beta; 1; |z|^2)$ is
$(\alpha,\beta)$-harmonic and subharmonic (`TauCeti.SubharmonicOn`) on $\mathbb{D}$. -/
theorem subharmonicOn_canonical_radial {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsAlphaBetaHarmonic (α : ℂ) (β : ℂ)
        (fun z : ℂ ↦ ((ordinaryHypergeometric (-α) (-β) 1 (‖z‖ ^ 2) : ℝ) : ℂ)) ∧
      TauCeti.SubharmonicOn (fun z : ℂ ↦ ordinaryHypergeometric (-α) (-β) 1 (‖z‖ ^ 2))
        (Metric.ball (0 : ℂ) 1) := by
  have hw_harm := canonicalRadial_isAlphaBetaHarmonic α β
  refine ⟨hw_harm, subharmonicOn_of_laplacian_nonneg isOpen_ball
    (Complex.reCLM.contDiff.comp_contDiffOn hw_harm.contDiffOn) fun z hz ↦ ?_⟩
  rw [laplacian_canonicalRadial_eq α β hz]
  have hu1 : ‖z‖ ^ 2 < 1 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
    (ordinaryHypergeometric_pos_of_nonneg hα.le hβ.le zero_lt_one (sq_nonneg ‖z‖) hu1).le

/-- Circle-subharmonic formulation of `subharmonicOn_canonical_radial` on $\mathbb{D}$. -/
theorem isCircleSubharmonicOn_canonical_radial {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsAlphaBetaHarmonic (α : ℂ) (β : ℂ)
        (fun z : ℂ ↦ ((ordinaryHypergeometric (-α) (-β) 1 (‖z‖ ^ 2) : ℝ) : ℂ)) ∧
      IsCircleSubharmonicOn (fun z : ℂ ↦ ordinaryHypergeometric (-α) (-β) 1 (‖z‖ ^ 2))
        (Metric.ball (0 : ℂ) 1) :=
  let ⟨h1, h2⟩ := subharmonicOn_canonical_radial hα hβ
  ⟨h1, isCircleSubharmonicOn_iff_subharmonicOn.mpr
    ⟨isOpen_ball, (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr zero_lt_one), h2⟩⟩

end PropositionTwo
end Papers.arxiv_2603_11449
end
