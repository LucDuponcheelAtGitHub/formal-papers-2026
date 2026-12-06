module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27951.IndexCorrection

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compactified Hölder Regularity $\breve{H}^\mu$

This module formalizes Definition `def:holder` of Jules Flin, *Stationary Distribution of Brownian
Motion in the Half-Plane with Two-sided Reflections* (`arXiv:2604.27951`), defining the compactified
Hölder class $\breve{H}^\mu$ ($0 < \mu \le 1$) and proving the existence of a common limit at
$\pm\infty$, uniform local Hölder regularity on unit intervals, and uniform boundedness, together
with the literal disjoint-domain definition `IsPrintedBreveHolder` and a counterexample
(`indicatorUnitIcc_cauchy_blowup_at_endpoints`, `not_printedBreveHolder_sokhotski_plemelj_limits`)
showing logarithmic Cauchy-integral blow-up at $t = \pm 1$ when continuity across the interval
endpoints is omitted.

## Main declarations

* `IsBreveHolder`: Repaired Definition `def:holder` matching Möbius-circle $\mu$-Hölder regularity.
* `IsPrintedBreveHolder`: Literal Definition `def:holder` on disjoint $I = [a, b]$ and
  $\mathbb{R} \setminus I$.
* `IsBreveHolder.exists_limit_at_infinity`: Existence and decay rate toward $f(\infty)$.
* `IsBreveHolder.uniform_unit_holder`: Uniform local $\mu$-Hölder bound on unit intervals.
* `IsBreveHolder.bounded`: Uniform boundedness on $\mathbb{R}$.
* `indicatorUnitIcc`, `indicatorUnitIcc_cauchy_blowup_at_endpoints`,
  `not_printedBreveHolder_sokhotski_plemelj_limits`: Counterexample refuting literal Proposition
  `prop:SP` at $t = \pm 1$ under `IsPrintedBreveHolder`.

## Source correspondence

Corresponds to `main.tex` (Section 3.1):

* `\label{def:holder}` (lines 354--363): `IsBreveHolder`, `IsPrintedBreveHolder`.
* `\label{prop:SP}` (lines 365--372, endpoint regularity): `indicatorUnitIcc`,
  `indicatorUnitIcc_cauchy_blowup_at_endpoints`, `not_printedBreveHolder_sokhotski_plemelj_limits`.

## Formalization Notes

In Definition `def:holder` (`main.tex`, lines 354--361), conditions (i) and (ii) impose
$\mu$-Hölder bounds separately on a closed interval $I = [a, b]$ ($a < 0 < b$) and its disjoint
complement $\mathbb{R} \setminus I$, without requiring continuity across $\{a, b\}$ (whereas line
363 states equivalence with $\mu$-Hölder continuity on the Möbius circle). Under the literal
disjoint condition (`IsPrintedBreveHolder`), $f = \mathbf{1}_{[-1, 1]}$ belongs to $\breve{H}^\mu$
for all $\mu \in (0, 1]$, yet its Cauchy-type integral diverges logarithmically as $z \to \pm 1$
from $\{\pm\mathrm{Im}(z) > 0\}$, refuting Proposition `prop:SP` at $t = \pm 1$; see
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Compactified Hölder Class $\breve{H}^\mu$ (Definition `def:holder`) -/

section BreveHolder

/-- Definition `def:holder`: a continuous function $f : \mathbb{R} \to \mathbb{C}$ satisfies the
compactified Hölder condition $\breve{H}^\mu$ ($0 < \mu \le 1$) if there exists a closed interval
$I = [a, b]$ containing $0$ in its interior ($a < 0 < b$) such that $f$ is $\mu$-Hölder
continuous on $[a - 1, b + 1]$ and $\mu$-Hölder continuous in $1/t$ on $\mathbb{R} \setminus [a, b]$
(equivalently, its Möbius pullback to $S^1$ is $\mu$-Hölder continuous). -/
def IsBreveHolder (μ : ℝ) (f : ℝ → ℂ) : Prop :=
  Continuous f ∧
  ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
    (∃ κ > (0 : ℝ), ∀ s ∈ Icc (a - 1) (b + 1), ∀ t ∈ Icc (a - 1) (b + 1),
      ‖f s - f t‖ ≤ κ * |s - t| ^ μ) ∧
    (∃ κ' > (0 : ℝ), ∀ s ∉ Icc a b, ∀ t ∉ Icc a b,
      ‖f s - f t‖ ≤ κ' * |s⁻¹ - t⁻¹| ^ μ)

/-- Every $f \in \breve{H}^\mu$ ($0 < \mu$) admits a unique common limit $f_\infty$ as
$t \to +\infty$ and $t \to -\infty$, with decay $\|f(t) - f_\infty\| \le \kappa' |t|^{-\mu}$
outside $[a, b]$. -/
theorem IsBreveHolder.exists_limit_at_infinity {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) :
    ∃ fInf : ℂ, Tendsto f atTop (𝓝 fInf) ∧ Tendsto f atBot (𝓝 fInf) ∧
      ∃ a b κ' : ℝ, a < 0 ∧ 0 < b ∧ 0 < κ' ∧
        ∀ t ∉ Icc a b, ‖f t - fInf‖ ≤ κ' * |t⁻¹| ^ μ := by
  obtain ⟨_, a, b, ha, hb, _, κ', hκ', hinf⟩ := hf
  let seq : ℕ → ℝ := fun n ↦ (n : ℝ) + b + 1
  have hseq_notMem : ∀ n : ℕ, seq n ∉ Icc a b := by
    intro n hmem
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [hmem.2]
  have hseq_pos : ∀ n : ℕ, 0 < seq n := by
    intro n; have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; dsimp [seq]; linarith
  have hcauchy : CauchySeq (fun n : ℕ ↦ f (seq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim0 : Tendsto (fun N : ℕ ↦ κ' * (2 / ((N : ℝ) + b + 1)) ^ μ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 2 / ((N : ℝ) + b + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
      simpa [Real.zero_rpow hμ.ne'] using (tendsto_const_nhds (x := κ')).mul
        ((Real.continuous_rpow_const hμ.le).tendsto 0 |>.comp h1)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hm_pos := hseq_pos m
    have hn_pos := hseq_pos n
    have hdiff : |(seq m)⁻¹ - (seq n)⁻¹| ≤ 2 / ((N : ℝ) + b + 1) := by
      have h1 : |(seq m)⁻¹ - (seq n)⁻¹| ≤ |(seq m)⁻¹| + |(seq n)⁻¹| := abs_sub _ _
      rw [abs_of_pos (inv_pos.mpr hm_pos), abs_of_pos (inv_pos.mpr hn_pos)] at h1
      have hN_pos : 0 < (N : ℝ) + b + 1 := by
        have : 0 ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
      have hm_ge : (N : ℝ) + b + 1 ≤ seq m := by
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        dsimp [seq]; linarith
      have hn_ge : (N : ℝ) + b + 1 ≤ seq n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [seq]; linarith
      have hmi : (seq m)⁻¹ ≤ ((N : ℝ) + b + 1)⁻¹ := inv_anti₀ hN_pos hm_ge
      have hni : (seq n)⁻¹ ≤ ((N : ℝ) + b + 1)⁻¹ := inv_anti₀ hN_pos hn_ge
      linarith [show 2 / ((N : ℝ) + b + 1) = 2 * ((N : ℝ) + b + 1)⁻¹ by ring]
    have hbound : ‖f (seq m) - f (seq n)‖ ≤ κ' * (2 / ((N : ℝ) + b + 1)) ^ μ := by
      calc ‖f (seq m) - f (seq n)‖
        _ ≤ κ' * |(seq m)⁻¹ - (seq n)⁻¹| ^ μ := hinf _ (hseq_notMem m) _ (hseq_notMem n)
        _ ≤ κ' * (2 / ((N : ℝ) + b + 1)) ^ μ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hdiff hμ.le) hκ'.le
    have hN_lt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_lt
    linarith
  obtain ⟨fInf, hfInf⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdecay : ∀ t ∉ Icc a b, ‖f t - fInf‖ ≤ κ' * |t⁻¹| ^ μ := by
    intro t ht
    have hlim_lhs : Tendsto (fun n : ℕ ↦ ‖f t - f (seq n)‖) atTop (𝓝 ‖f t - fInf‖) :=
      (continuous_norm.tendsto _).comp ((tendsto_const_nhds (x := f t)).sub hfInf)
    have hlim_rhs : Tendsto (fun n : ℕ ↦ κ' * |t⁻¹ - (seq n)⁻¹| ^ μ) atTop
        (𝓝 (κ' * |t⁻¹| ^ μ)) := by
      have hinv0 : Tendsto (fun n : ℕ ↦ (seq n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
      have habs : Tendsto (fun n : ℕ ↦ |t⁻¹ - (seq n)⁻¹|) atTop (𝓝 |t⁻¹|) := by
        simpa [Function.comp_def] using
          (continuous_abs.tendsto _).comp ((tendsto_const_nhds (x := t⁻¹)).sub hinv0)
      exact (tendsto_const_nhds (x := κ')).mul
        ((Real.continuous_rpow_const hμ.le).tendsto _ |>.comp habs)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun n ↦ hinf t ht (seq n) (hseq_notMem n))
  have hlim0 : Tendsto (fun t : ℝ ↦ κ' * |t⁻¹| ^ μ) atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun t : ℝ ↦ |t⁻¹|) atTop (𝓝 0) := by
      simpa [Function.comp_def, abs_zero] using
        (continuous_abs.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    simpa [Real.zero_rpow hμ.ne'] using (tendsto_const_nhds (x := κ')).mul
      ((Real.continuous_rpow_const hμ.le).tendsto 0 |>.comp hinv0)
  refine ⟨fInf, ?_, ?_, a, b, κ', ha, hb, hκ', hdecay⟩
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
    refine ⟨max (b + 1) M, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have ht_notMem : t ∉ Icc a b := fun hmem ↦ by linarith [hmem.2, le_max_left (b + 1) M]
    have hM_lt := hM t (le_trans (le_max_right (b + 1) M) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM_lt
    linarith [hdecay t ht_notMem]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atBot]
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
    refine ⟨min (a - 1) (-M), fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have ht_notMem : t ∉ Icc a b := fun hmem ↦ by linarith [hmem.1, min_le_left (a - 1) (-M)]
    have hneg_ge : M ≤ -t := by linarith [min_le_right (a - 1) (-M)]
    have hM_lt := hM (-t) hneg_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), inv_neg, abs_neg] at hM_lt
    linarith [hdecay t ht_notMem]

/-- Uniform local $\mu$-Hölder bound on unit intervals for every $f \in \breve{H}^\mu$
($0 < \mu$). -/
theorem IsBreveHolder.uniform_unit_holder {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ)
    (hf : IsBreveHolder μ f) :
    ∃ L > (0 : ℝ), ∀ x : ℝ, ∀ τ ∈ Ioo (x - 1) (x + 1), ‖f τ - f x‖ ≤ L * |τ - x| ^ μ := by
  obtain ⟨_, a, b, ha, hb, ⟨κ, hκ, hloc⟩, ⟨κ', hκ', hinf⟩⟩ := hf
  let m0 : ℝ := min (-a) b
  have hm0 : 0 < m0 := lt_min (neg_pos.mpr ha) hb
  let L : ℝ := max κ (κ' / (m0 ^ 2) ^ μ)
  refine ⟨L, lt_of_lt_of_le hκ (le_max_left _ _), fun x τ hτ ↦ ?_⟩
  by_cases hx_in : x ∈ Icc a b
  · have hτ_in : τ ∈ Icc (a - 1) (b + 1) :=
      ⟨by linarith [hx_in.1, hτ.1], by linarith [hx_in.2, hτ.2]⟩
    have hx_in' : x ∈ Icc (a - 1) (b + 1) := ⟨by linarith [hx_in.1], by linarith [hx_in.2]⟩
    calc ‖f τ - f x‖
      _ ≤ κ * |τ - x| ^ μ := hloc τ hτ_in x hx_in'
      _ ≤ L * |τ - x| ^ μ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · by_cases hτ_in : τ ∈ Icc a b
    · have hx_in' : x ∈ Icc (a - 1) (b + 1) :=
        ⟨by linarith [hτ_in.1, hτ.2], by linarith [hτ_in.2, hτ.1]⟩
      have hτ_in' : τ ∈ Icc (a - 1) (b + 1) := ⟨by linarith [hτ_in.1], by linarith [hτ_in.2]⟩
      calc ‖f τ - f x‖
        _ ≤ κ * |τ - x| ^ μ := hloc τ hτ_in' x hx_in'
        _ ≤ L * |τ - x| ^ μ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hm_x : m0 ≤ |x| := by
        simp only [mem_Icc, not_and_or, not_le] at hx_in
        rcases hx_in with hlt | hgt
        · rw [abs_of_neg (lt_trans hlt ha)]
          exact le_trans (min_le_left (-a) b) (by linarith)
        · rw [abs_of_pos (lt_trans hb hgt)]
          exact le_trans (min_le_right (-a) b) hgt.le
      have hm_τ : m0 ≤ |τ| := by
        simp only [mem_Icc, not_and_or, not_le] at hτ_in
        rcases hτ_in with hlt | hgt
        · rw [abs_of_neg (lt_trans hlt ha)]
          exact le_trans (min_le_left (-a) b) (by linarith)
        · rw [abs_of_pos (lt_trans hb hgt)]
          exact le_trans (min_le_right (-a) b) hgt.le
      have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm0 hm_x)
      have hτ_ne : τ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm0 hm_τ)
      have hinv_diff : |τ⁻¹ - x⁻¹| ≤ |τ - x| / m0 ^ 2 := by
        rw [inv_sub_inv hτ_ne hx_ne, abs_div, abs_sub_comm x τ, abs_mul]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (by nlinarith [mul_le_mul hm_x hm_τ hm0.le (abs_nonneg x)])
      calc ‖f τ - f x‖
        _ ≤ κ' * |τ⁻¹ - x⁻¹| ^ μ := hinf τ hτ_in x hx_in
        _ ≤ κ' * (|τ - x| / m0 ^ 2) ^ μ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hinv_diff hμ.le) hκ'.le
        _ = (κ' / (m0 ^ 2) ^ μ) * |τ - x| ^ μ := by
            rw [Real.div_rpow (abs_nonneg _) (by positivity)]; ring
        _ ≤ L * |τ - x| ^ μ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform boundedness of every $f \in \breve{H}^\mu$ ($0 < \mu$) on $\mathbb{R}$. -/
theorem IsBreveHolder.bounded {μ : ℝ} {f : ℝ → ℂ} (hμ : 0 < μ) (hf : IsBreveHolder μ f) :
    ∃ M > (0 : ℝ), ∀ t : ℝ, ‖f t‖ ≤ M := by
  obtain ⟨fInf, _, _, a, b, κ', ha, hb, hκ', hdecay⟩ := hf.exists_limit_at_infinity hμ
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf.1.continuousOn
  let m0 : ℝ := min (-a) b
  have hm0 : 0 < m0 := lt_min (neg_pos.mpr ha) hb
  let M : ℝ := max (max M₀ 1) (‖fInf‖ + κ' * m0⁻¹ ^ μ)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _)), fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc a b
  · exact le_trans (hM₀ t ht) (le_trans (le_max_left _ _) (le_max_left _ _))
  · have hm_t : m0 ≤ |t| := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · rw [abs_of_neg (lt_trans hlt ha)]
        exact le_trans (min_le_left (-a) b) (by linarith)
      · rw [abs_of_pos (lt_trans hb hgt)]
        exact le_trans (min_le_right (-a) b) hgt.le
    have hinv_le : |t⁻¹| ≤ m0⁻¹ := by
      rw [abs_inv]; exact inv_anti₀ hm0 hm_t
    have h_tri : ‖f t‖ ≤ ‖fInf‖ + ‖f t - fInf‖ := by
      simpa [sub_add_cancel] using norm_add_le fInf (f t - fInf)
    have h_dec := hdecay t ht
    calc ‖f t‖
      _ ≤ ‖fInf‖ + κ' * |t⁻¹| ^ μ := by linarith
      _ ≤ ‖fInf‖ + κ' * m0⁻¹ ^ μ := by gcongr
      _ ≤ M := le_max_right _ _

/-- Literal Definition `def:holder` as printed in `main.tex` (lines 354--361), imposing
$\mu$-Hölder bounds separately on a closed interval $I = [a, b]$ ($a < 0 < b$) and its disjoint
complement $\mathbb{R} \setminus [a, b]$ without requiring continuity across $\{a, b\}$. -/
def IsPrintedBreveHolder (μ : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
    (∃ κ > (0 : ℝ), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖f s - f t‖ ≤ κ * |s - t| ^ μ) ∧
    (∃ κ' > (0 : ℝ), ∀ s ∉ Icc a b, ∀ t ∉ Icc a b,
      ‖f s - f t‖ ≤ κ' * |s⁻¹ - t⁻¹| ^ μ)

/-- Every function in the repaired compactified Hölder class `IsBreveHolder` also satisfies the
literal disjoint condition `IsPrintedBreveHolder`. -/
theorem IsBreveHolder.isPrintedBreveHolder {μ : ℝ} {f : ℝ → ℂ} (hf : IsBreveHolder μ f) :
    IsPrintedBreveHolder μ f := by
  obtain ⟨_, a, b, ha, hb, ⟨κ, hκ, hloc⟩, hinf⟩ := hf
  refine ⟨a, b, ha, hb, ⟨κ, hκ, fun s hs t ht ↦ hloc s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, hinf⟩

/-- Indicator function $\mathbf{1}_{[-1, 1]} : \mathbb{R} \to \mathbb{C}$, used as the concrete
counterexample witness for literal Definition `def:holder` / Proposition `prop:SP`. -/
def indicatorUnitIcc (t : ℝ) : ℂ :=
  (Icc (-1 : ℝ) 1).indicator 1 t

/-- For every $\mu \in \mathbb{R}$, $f = \mathbf{1}_{[-1, 1]}$ satisfies `IsPrintedBreveHolder`
on $I = [-1, 1]$ (being constant $1$ on $I$ and constant $0$ on $\mathbb{R} \setminus I$). -/
theorem isPrintedBreveHolder_indicatorUnitIcc (μ : ℝ) :
    IsPrintedBreveHolder μ indicatorUnitIcc := by
  refine ⟨-1, 1, by norm_num, by norm_num, ⟨1, zero_lt_one, fun s hs t ht ↦ ?_⟩,
    ⟨1, zero_lt_one, fun s hs t ht ↦ ?_⟩⟩
  · simp only [indicatorUnitIcc, indicator_of_mem hs, indicator_of_mem ht, Pi.one_apply, sub_self,
      norm_zero]
    positivity
  · simp only [indicatorUnitIcc, indicator_of_notMem hs, indicator_of_notMem ht, sub_self,
      norm_zero]
    positivity

private lemma cauchy_im_indicatorUnitIcc_at_one {y : ℝ} (hy : y ≠ 0) :
    (((2 * Real.pi * Complex.I)⁻¹ *
      ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))).im) =
    (4 * Real.pi)⁻¹ * Real.log ((4 + y ^ 2) / y ^ 2) := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hden_pos : ∀ τ : ℝ, 0 < (τ - 1) ^ 2 + y ^ 2 := fun τ ↦ by positivity
  have hden_ne : ∀ τ : ℝ, (τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
    intro τ h0
    have him := congrArg Complex.im h0
    simp only [sub_im, ofReal_im, add_im, one_im, mul_im, I_re, I_im, ofReal_re, zero_mul,
      one_mul, zero_add, zero_sub, neg_eq_zero, zero_im] at him
    exact hy him
  have h_ind_eq : (fun τ : ℝ ↦ indicatorUnitIcc τ / ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))) =
      (Icc (-1 : ℝ) 1).indicator
        (fun τ : ℝ ↦ ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹) := by
    ext τ
    by_cases hτ : τ ∈ Icc (-1 : ℝ) 1 <;> simp [indicatorUnitIcc, hτ, one_div]
  have hcont : Continuous (fun τ : ℝ ↦ ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹) :=
    Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) hden_ne
  have hint_eq : (∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))) =
      ∫ τ in (-1 : ℝ)..1, ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹ := by
    rw [h_ind_eq, integral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hint_eq]
  have hpref : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
      -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [mul_inv_rev, Complex.inv_I]
    push_cast
    ring
  have him_prod : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ τ in (-1 : ℝ)..1, ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹).im =
      -(2 * Real.pi)⁻¹ *
        (∫ τ in (-1 : ℝ)..1, ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹).re := by
    rw [hpref]
    simp
  rw [him_prod]
  have hre_int : (∫ τ in (-1 : ℝ)..1, ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹).re =
      ∫ τ in (-1 : ℝ)..1, (τ - 1) / ((τ - 1) ^ 2 + y ^ 2) := by
    have hre_pt : ∀ τ : ℝ, (((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹).re =
        (τ - 1) / ((τ - 1) ^ 2 + y ^ 2) := by
      intro τ
      have hz : (τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)) =
          ((τ - 1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hz, Complex.inv_def]
      simp only [normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, conj_re, conj_im]
      ring
    have hint_iv : IntervalIntegrable
        (fun τ : ℝ ↦ ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))⁻¹) volume (-1) 1 :=
      hcont.intervalIntegrable (-1) 1
    simpa only [Function.comp_def, Complex.reCLM_apply, hre_pt] using
      (Complex.reCLM.intervalIntegral_comp_comm hint_iv).symm
  rw [hre_int]
  have hftc : (∫ τ in (-1 : ℝ)..1, (τ - 1) / ((τ - 1) ^ 2 + y ^ 2)) =
      (1 / 2 : ℝ) * Real.log (y ^ 2) - (1 / 2 : ℝ) * Real.log (4 + y ^ 2) := by
    have hderiv : ∀ τ ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log ((s - 1) ^ 2 + y ^ 2))
          ((τ - 1) / ((τ - 1) ^ 2 + y ^ 2)) τ := by
      intro τ _
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 + y ^ 2) (2 * (τ - 1)) τ := by
        simpa using (((hasDerivAt_id τ).sub_const (1 : ℝ)).pow 2).add_const (y ^ 2)
      have hd2 := (hd1.log (hden_pos τ).ne').const_mul (1 / 2 : ℝ)
      convert hd2 using 1
      field_simp [(hden_pos τ).ne']
    have hint_rat : IntervalIntegrable (fun τ : ℝ ↦ (τ - 1) / ((τ - 1) ^ 2 + y ^ 2))
        volume (-1) 1 := by
      refine (Continuous.div (by fun_prop) (by fun_prop)
        (fun τ ↦ (hden_pos τ).ne')).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rat]
    norm_num
  rw [hftc, Real.log_div (by positivity) hy2.ne']
  ring

private lemma cauchy_im_indicatorUnitIcc_at_neg_one {y : ℝ} (hy : y ≠ 0) :
    (((2 * Real.pi * Complex.I)⁻¹ *
      ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))).im) =
    -(4 * Real.pi)⁻¹ * Real.log ((4 + y ^ 2) / y ^ 2) := by
  have h_ind1 : (fun τ : ℝ ↦ indicatorUnitIcc τ /
      ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))) =
      (Icc (-1 : ℝ) 1).indicator
        (fun τ : ℝ ↦ ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))⁻¹) := by
    ext τ
    by_cases hτ : τ ∈ Icc (-1 : ℝ) 1 <;> simp [indicatorUnitIcc, hτ, one_div]
  have h_ind2 : (fun τ : ℝ ↦ indicatorUnitIcc τ /
      ((τ : ℂ) - ((1 : ℂ) + Complex.I * ((-y : ℝ) : ℂ)))) =
      (Icc (-1 : ℝ) 1).indicator
        (fun τ : ℝ ↦ ((τ : ℂ) - ((1 : ℂ) + Complex.I * ((-y : ℝ) : ℂ)))⁻¹) := by
    ext τ
    by_cases hτ : τ ∈ Icc (-1 : ℝ) 1 <;> simp [indicatorUnitIcc, hτ, one_div]
  have h_neg : (∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))) =
      -(∫ u : ℝ, indicatorUnitIcc u / ((u : ℂ) - ((1 : ℂ) + Complex.I * ((-y : ℝ) : ℂ)))) := by
    rw [h_ind1, h_ind2, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun τ : ℝ ↦ ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))⁻¹) (a := (-1 : ℝ)) (b := 1)
    simp only [neg_neg] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hden : ((-u : ℝ) : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)) =
        -((u : ℂ) - ((1 : ℂ) + Complex.I * ((-y : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hden, inv_neg]
  rw [h_neg, mul_neg, neg_im]
  have h1 := cauchy_im_indicatorUnitIcc_at_one (neg_ne_zero.mpr hy)
  simp only [neg_sq] at h1
  rw [h1]
  ring

private lemma tendsto_log_four_add_sq_div_sq_nhdsNE_zero :
    Tendsto (fun y : ℝ ↦ Real.log ((4 + y ^ 2) / y ^ 2)) (𝓝[≠] 0) atTop := by
  have h_sq0 : Tendsto (fun y : ℝ ↦ y ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
      exact sq_pos_of_ne_zero hy
  have h_inv : Tendsto (fun y : ℝ ↦ 4 * (y ^ 2)⁻¹ + 1) (𝓝[≠] (0 : ℝ)) atTop :=
    ((tendsto_inv_nhdsGT_zero.comp h_sq0).const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
      tendsto_const_nhds
  refine (Real.tendsto_log_atTop.comp h_inv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
  dsimp only [Function.comp_apply]
  congr 1
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  field_simp [hy2]

/-- Endpoint blow-up counterexample to literal Proposition `prop:SP` under `IsPrintedBreveHolder`:
for every $\mu \in (0, 1]$, $f = \mathbf{1}_{[-1, 1]}$ satisfies `IsPrintedBreveHolder μ f`, yet
the Cauchy-type integral $F(z) = \frac{1}{2\pi i}\int_{\mathbb{R}} \frac{f(\tau)}{\tau - z}\,d\tau$
blows up logarithmically along $z = \pm 1 + iy$ as $y \to 0^\pm$, admitting neither an upper nor
a lower boundary limit at $t = 1$ or $t = -1$. -/
theorem indicatorUnitIcc_cauchy_blowup_at_endpoints {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    IsPrintedBreveHolder μ indicatorUnitIcc ∧
    ¬ IsBreveHolder μ indicatorUnitIcc ∧
    Tendsto (fun y : ℝ ↦
      ‖(2 * Real.pi * Complex.I)⁻¹ *
        ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))‖)
      (𝓝[≠] 0) atTop ∧
    Tendsto (fun y : ℝ ↦
      ‖(2 * Real.pi * Complex.I)⁻¹ *
        ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))‖)
      (𝓝[≠] 0) atTop ∧
    (∀ t ∈ ({(1 : ℝ), (-1 : ℝ)} : Set ℝ),
      (¬ ∃ FPos : ℂ, Tendsto
        (fun z : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - z))
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 FPos)) ∧
      (¬ ∃ FNeg : ℂ, Tendsto
        (fun z : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - z))
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 FNeg))) := by
  have _ := hμ
  have hnot_cont : ¬ Continuous indicatorUnitIcc := by
    intro hc
    have h1 : indicatorUnitIcc 1 = 1 := by
      simp [indicatorUnitIcc]
    have harg : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have htend : Tendsto (fun n : ℕ ↦ indicatorUnitIcc (1 + ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 (indicatorUnitIcc 1)) :=
      (hc.tendsto 1).comp harg
    have h0 : ∀ n : ℕ, indicatorUnitIcc (1 + ((n : ℝ) + 1)⁻¹) = 0 := by
      intro n
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have hnot : (1 : ℝ) + ((n : ℝ) + 1)⁻¹ ∉ Icc (-1 : ℝ) 1 := fun hm ↦ by linarith [hm.2]
      simp [indicatorUnitIcc, hnot]
    simp_rw [h0, h1] at htend
    exact one_ne_zero (tendsto_nhds_unique htend tendsto_const_nhds)
  have hblow1 : Tendsto (fun y : ℝ ↦
      ‖(2 * Real.pi * Complex.I)⁻¹ *
        ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))‖)
      (𝓝[≠] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_log_four_add_sq_div_sq_nhdsNE_zero.const_mul_atTop
        (by positivity : 0 < (4 * Real.pi)⁻¹))
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    calc (4 * Real.pi)⁻¹ * Real.log ((4 + y ^ 2) / y ^ 2)
      _ ≤ |((2 * Real.pi * Complex.I)⁻¹ *
            ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))).im| := by
          rw [cauchy_im_indicatorUnitIcc_at_one hy]; exact le_abs_self _
      _ ≤ ‖(2 * Real.pi * Complex.I)⁻¹ *
            ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((1 : ℂ) + Complex.I * (y : ℂ)))‖ :=
          Complex.abs_im_le_norm _
  have hblow_neg1 : Tendsto (fun y : ℝ ↦
      ‖(2 * Real.pi * Complex.I)⁻¹ *
        ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))‖)
      (𝓝[≠] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_log_four_add_sq_div_sq_nhdsNE_zero.const_mul_atTop
        (by positivity : 0 < (4 * Real.pi)⁻¹))
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    calc (4 * Real.pi)⁻¹ * Real.log ((4 + y ^ 2) / y ^ 2)
      _ ≤ |-((4 * Real.pi)⁻¹ * Real.log ((4 + y ^ 2) / y ^ 2))| := by
          rw [abs_neg]; exact le_abs_self _
      _ = |((2 * Real.pi * Complex.I)⁻¹ *
            ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))).im| := by
          rw [cauchy_im_indicatorUnitIcc_at_neg_one hy, neg_mul]
      _ ≤ ‖(2 * Real.pi * Complex.I)⁻¹ *
            ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - ((-1 : ℂ) + Complex.I * (y : ℂ)))‖ :=
          Complex.abs_im_le_norm _
  refine ⟨isPrintedBreveHolder_indicatorUnitIcc μ, fun hb ↦ hnot_cont hb.1, hblow1, hblow_neg1, ?_⟩
  intro t ht
  have h_no_lim : ∀ (c : ℂ), c.im = 0 →
      Tendsto (fun y : ℝ ↦
        ‖(2 * Real.pi * Complex.I)⁻¹ *
          ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - (c + Complex.I * (y : ℂ)))‖)
        (𝓝[≠] 0) atTop →
      (¬ ∃ FPos : ℂ, Tendsto
        (fun z : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - z))
        (𝓝[{z : ℂ | 0 < z.im}] c) (𝓝 FPos)) ∧
      (¬ ∃ FNeg : ℂ, Tendsto
        (fun z : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ τ : ℝ, indicatorUnitIcc τ / ((τ : ℂ) - z))
        (𝓝[{z : ℂ | z.im < 0}] c) (𝓝 FNeg)) := by
    intro c hc_im hc_blow
    refine ⟨?_, ?_⟩
    · rintro ⟨FPos, hFP⟩
      let yseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have hy_pos : ∀ n : ℕ, 0 < yseq n := fun n ↦ inv_pos.mpr (by positivity)
      have hy_lim0 : Tendsto yseq atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hy_ne0 : Tendsto yseq atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hy_lim0, Eventually.of_forall fun n ↦ (hy_pos n).ne'⟩
      have hz_lim : Tendsto (fun n : ℕ ↦ c + Complex.I * (yseq n : ℂ))
          atTop (𝓝[{z : ℂ | 0 < z.im}] c) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · simpa using tendsto_const_nhds.add
            ((Complex.continuous_ofReal.tendsto 0).comp hy_lim0 |>.const_mul Complex.I)
        · simp [hc_im, hy_pos n]
      have h_bdd := (hFP.comp hz_lim).norm
      exact not_tendsto_nhds_of_tendsto_atTop (hc_blow.comp hy_ne0) _ h_bdd
    · rintro ⟨FNeg, hFN⟩
      let yseq : ℕ → ℝ := fun n ↦ -((n : ℝ) + 1)⁻¹
      have hy_neg : ∀ n : ℕ, yseq n < 0 := fun n ↦ neg_lt_zero.mpr (inv_pos.mpr (by positivity))
      have hy_lim0 : Tendsto yseq atTop (𝓝 0) := by
        simpa [yseq] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).neg
      have hy_ne0 : Tendsto yseq atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hy_lim0, Eventually.of_forall fun n ↦ (hy_neg n).ne⟩
      have hz_lim : Tendsto (fun n : ℕ ↦ c + Complex.I * (yseq n : ℂ))
          atTop (𝓝[{z : ℂ | z.im < 0}] c) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · simpa using tendsto_const_nhds.add
            ((Complex.continuous_ofReal.tendsto 0).comp hy_lim0 |>.const_mul Complex.I)
        · simp [hc_im, hy_neg n]
      have h_bdd := (hFN.comp hz_lim).norm
      exact not_tendsto_nhds_of_tendsto_atTop (hc_blow.comp hy_ne0) _ h_bdd
  rcases ht with rfl | ht'
  · simpa using h_no_lim (1 : ℂ) (by simp) hblow1
  · rw [mem_singleton_iff] at ht'
    subst ht'
    simpa using h_no_lim (-1 : ℂ) (by simp) hblow_neg1

/-- Disproof of literal Proposition `prop:SP` when `IsBreveHolder` is replaced by the literal
disjoint-domain condition `IsPrintedBreveHolder` (`main.tex`, lines 354--372). -/
theorem not_printedBreveHolder_sokhotski_plemelj_limits :
    ¬ ∀ (μ : ℝ), μ ∈ Ioc (0 : ℝ) 1 → ∀ (f : ℝ → ℂ), IsPrintedBreveHolder μ f →
      ∀ t : ℝ,
        (∃ FPos : ℂ, Tendsto
          (fun z : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ τ : ℝ, f τ / ((τ : ℂ) - z))
          (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 FPos)) ∧
        (∃ FNeg : ℂ, Tendsto
          (fun z : ℂ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ τ : ℝ, f τ / ((τ : ℂ) - z))
          (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 FNeg)) := by
  intro hall
  have h1 := hall 1 ⟨zero_lt_one, le_rfl⟩ indicatorUnitIcc
    (isPrintedBreveHolder_indicatorUnitIcc 1) 1
  exact ((indicatorUnitIcc_cauchy_blowup_at_endpoints ⟨zero_lt_one, le_rfl⟩).2.2.2.2 1
    (Or.inl rfl)).1 h1.1

end BreveHolder

end Papers.arxiv_2604_27951
