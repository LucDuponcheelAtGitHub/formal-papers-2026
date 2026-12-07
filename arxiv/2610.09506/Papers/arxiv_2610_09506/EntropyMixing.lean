module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2610_09506.MarkovSpectral
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Relative Entropy Inequalities and Salez's Discrete Entropy-Gap Mixing Bound

This module formalizes the relative-entropy inequalities and Salez's discrete-time mixing bound from
`v4.tex` (`arXiv:2610.09506`):

1. **Relative entropy on finite probability spaces**:
   `relEntropy` ($D(\mu \,\Vert\, \nu) \in \mathbb{R}_{\ge 0}^\infty$), exact bridge to
   `InformationTheory.klDiv`, characterization $D(\mu \,\Vert\, \nu) = 0 \iff \mu = \nu$, the weak
   triangle inequality `weak_triangle_inequality`, and the Markov-kernel chain rule
   `entropy_chain_rule`.
2. **Extended-natural total variation mixing time and Salez's discrete mixing bound**:
   `tvMixingTime` ($t_{\mathrm{mix}}(\mathbf{Q}, \varepsilon) \in \mathbb{N}_\infty$),
   `tvMixingTimeQuarter` ($t_{\mathrm{mix}}(\mathbf{Q}) = t_{\mathrm{mix}}(\mathbf{Q}, 1/4)$),
   bridge to `Matrix.mixingTime`, and `salez_entropy_gap`.

## Main declarations

- `Papers.arxiv_2610_09506.relEntropy`, `Papers.arxiv_2610_09506.relEntropy_eq_klDiv`,
  `Papers.arxiv_2610_09506.relEntropy_eq_zero_iff`.
- `Papers.arxiv_2610_09506.weak_triangle_inequality`,
  `Papers.arxiv_2610_09506.entropy_chain_rule`.
- `Papers.arxiv_2610_09506.tvMixingTime`, `Papers.arxiv_2610_09506.tvMixingTimeQuarter`,
  `Papers.arxiv_2610_09506.salez_entropy_gap`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{eq:mixing-time}`: `tvMixingTime`, `tvMixingTimeQuarter`.
  - `\label{lem:weak-triangle-inequality}`: `weak_triangle_inequality`.
  - `\label{lem:entropy-chain-rule}`: `entropy_chain_rule`.
  - `\label{lem:salez-entropy-gap}`: `salez_entropy_gap`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset ProbabilityTheory MeasureTheory InformationTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Relative Entropy, Weak Triangle Inequality, and Chain Rule -/

section RelativeEntropy
variable {Y : Type*} [Fintype Y]

/-- Relative entropy (Kullback–Leibler divergence) $D(\mu \,\Vert\, \nu) \in
\mathbb{R}_{\ge 0}^\infty$ of probability vectors on a finite set $\mathcal{Y}$, equal to $+\infty$
when $\nu(y) \le 0 < \mu(y)$ for some $y$, and $\sum_{y \in \mathcal{Y}} \mu(y) \log(\mu(y) /
\nu(y))$ (with $0 \log(0 / \nu(y)) = 0$) otherwise. -/
noncomputable def relEntropy (μ ν : Y → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ y : Y, 0 < μ y ∧ ν y ≤ 0 then ⊤
    else ENNReal.ofReal (∑ y : Y, μ y * Real.log (μ y / ν y))

private lemma mul_log_sub_add_one_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u * Real.log u - u + 1 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    linarith

private lemma mul_log_sub_add_one_eq_zero_iff {u : ℝ} (hu : 0 ≤ u) :
    u * Real.log u - u + 1 = 0 ↔ u = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by subst h1; simp⟩
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num at h0
  · by_contra hne
    have hinv_ne : u⁻¹ ≠ 1 := fun hi ↦ hne (inv_eq_one.mp hi)
    have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hpos) hinv_ne
    rw [Real.log_inv] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hpos
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    linarith

private lemma sum_univ_mul_log_eq_filter {μ ν : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    [DecidablePred fun y : Y ↦ 0 < μ y] :
    (∑ y : Y, μ y * Real.log (μ y / ν y)) =
      ∑ y ∈ univ.filter (fun y ↦ 0 < μ y), μ y * Real.log (μ y / ν y) := by
  refine (sum_subset (subset_univ _) fun y _ hy ↦ ?_).symm
  have h0 : μ y = 0 := le_antisymm
    (not_lt.mp fun hgt ↦ hy (mem_filter.mpr ⟨mem_univ y, hgt⟩)) (hμ y)
  simp [h0]

/-- Nonnegativity of the real KL sum for probability distributions when $\mu \ll \nu$. -/
theorem sum_mul_log_div_nonneg {μ ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hac : ∀ y : Y, 0 < μ y → 0 < ν y) :
    0 ≤ ∑ y : Y, μ y * Real.log (μ y / ν y) := by
  classical
  rw [sum_univ_mul_log_eq_filter hμ.nonneg]
  let S := univ.filter (fun y : Y ↦ 0 < μ y)
  have hμ_sum : ∑ y ∈ S, μ y = 1 := by
    rw [← hμ.sum_eq_one]
    refine sum_subset (subset_univ S) fun y _ hy ↦ ?_
    exact le_antisymm (not_lt.mp fun hgt ↦ hy (mem_filter.mpr ⟨mem_univ y, hgt⟩)) (hμ.nonneg y)
  have hν_le : ∑ y ∈ S, ν y ≤ 1 := by
    rw [← hν.sum_eq_one]
    exact sum_le_univ_sum_of_nonneg hν.nonneg
  have hterm : ∑ y ∈ S, (μ y * Real.log (μ y / ν y) - μ y + ν y) =
      (∑ y ∈ S, μ y * Real.log (μ y / ν y)) - (∑ y ∈ S, μ y) + ∑ y ∈ S, ν y := by
    simp only [sum_add_distrib, sum_sub_distrib]
  have hnn : 0 ≤ ∑ y ∈ S, (μ y * Real.log (μ y / ν y) - μ y + ν y) := by
    refine sum_nonneg fun y hy ↦ ?_
    have hμy : 0 < μ y := (mem_filter.mp hy).2
    have hνy : 0 < ν y := hac y hμy
    have hmul := mul_nonneg hνy.le (mul_log_sub_add_one_nonneg (div_nonneg hμy.le hνy.le))
    have hident : ν y * ((μ y / ν y) * Real.log (μ y / ν y) - μ y / ν y + 1) =
        μ y * Real.log (μ y / ν y) - μ y + ν y := by field_simp [hνy.ne']
    linarith
  linarith

lemma relEntropy_of_ac {μ ν : Y → ℝ} (hac : ∀ y : Y, 0 < μ y → 0 < ν y) :
    relEntropy μ ν = ENNReal.ofReal (∑ y : Y, μ y * Real.log (μ y / ν y)) := by
  classical
  unfold relEntropy
  split_ifs with h
  · rcases h with ⟨y, hμy, hνy⟩
    exact absurd (hac y hμy) (not_lt_of_ge hνy)
  · rfl

lemma relEntropy_eq_top_iff {μ ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) :
    relEntropy μ ν = ⊤ ↔ ∃ y : Y, 0 < μ y ∧ ν y = 0 := by
  classical
  unfold relEntropy
  split_ifs with h
  · simp only [true_iff]
    rcases h with ⟨y, hy1, hy2⟩
    exact ⟨y, hy1, le_antisymm hy2 (hν y)⟩
  · simp only [ENNReal.ofReal_ne_top, false_iff]; push Not at h ⊢
    intro y hy; exact (h y hy).ne'

/-- Bridge to `InformationTheory.klDiv` on induced finite probability measures. -/
theorem relEntropy_eq_klDiv [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    relEntropy μ ν = InformationTheory.klDiv hμ.toPMF.toMeasure hν.toPMF.toMeasure := by
  classical
  set P := hμ.toPMF.toMeasure
  set Q := hν.toPMF.toMeasure
  have hP_sing (y : Y) : P {y} = ENNReal.ofReal (μ y) :=
    PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)
  have hQ_sing (y : Y) : Q {y} = ENNReal.ofReal (ν y) :=
    PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)
  have hP_real (y : Y) : P.real {y} = μ y := by
    rw [Measure.real, hP_sing, ENNReal.toReal_ofReal (hμ.nonneg y)]
  have hQ_real (y : Y) : Q.real {y} = ν y := by
    rw [Measure.real, hQ_sing, ENNReal.toReal_ofReal (hν.nonneg y)]
  by_cases hbad : ∃ y : Y, 0 < μ y ∧ ν y ≤ 0
  · rcases hbad with ⟨y, hμy, hνy⟩
    have hν0 : ν y = 0 := le_antisymm hνy (hν.nonneg y)
    rw [(relEntropy_eq_top_iff hν.nonneg).mpr ⟨y, hμy, hν0⟩]
    symm
    refine InformationTheory.klDiv_of_not_ac fun hac ↦ ?_
    have hQ0 : Q {y} = 0 := by rw [hQ_sing, hν0, ENNReal.ofReal_zero]
    have hP0 : P {y} = 0 := hac hQ0
    rw [hP_sing, ENNReal.ofReal_eq_zero] at hP0
    linarith
  · push Not at hbad
    rw [relEntropy_of_ac hbad]
    have hac : P ≪ Q := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
      refine sum_eq_zero fun y hy ↦ ?_
      have hQy : Q {y} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hy)) hs
      rw [hQ_sing, ENNReal.ofReal_eq_zero] at hQy
      have hμy : μ y ≤ 0 := by
        by_contra hgt; push Not at hgt; linarith [hbad y hgt]
      rw [hP_sing, ENNReal.ofReal_eq_zero]; exact hμy
    rw [InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite,
      integral_fintype (f := llr P Q) (μ := P) Integrable.of_finite]
    have hP_univ : P.real Set.univ = 1 := by simp [P]
    have hQ_univ : Q.real Set.univ = 1 := by simp [Q]
    rw [hP_univ, hQ_univ]
    congr 1
    have hsum_eq : (∑ y : Y, P.real {y} • llr P Q y) =
        ∑ y : Y, μ y * Real.log (μ y / ν y) := by
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [smul_eq_mul, hP_real]
      by_cases hμy : 0 < μ y
      · have hνy : 0 < ν y := hbad y hμy
        have hQne : Q {y} ≠ 0 := by rw [hQ_sing]; exact ENNReal.ofReal_pos.mpr hνy |>.ne'
        rw [Measure.llr_eq_log_real_div_real_singleton P Q y hQne (measure_ne_top Q _),
          hP_real, hQ_real]
      · have hμ0 : μ y = 0 := le_antisymm (not_lt.mp hμy) (hμ.nonneg y)
        simp [hμ0]
    linarith

/-- For probability distributions $\mu, \nu$ on a finite set, $D(\mu \,\Vert\, \nu) = 0$ if and
only if $\mu = \nu$. -/
theorem relEntropy_eq_zero_iff {μ ν : Y → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    relEntropy μ ν = 0 ↔ μ = ν := by
  classical
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · by_cases hbad : ∃ y : Y, 0 < μ y ∧ ν y ≤ 0
    · rcases hbad with ⟨y, hμy, hνy⟩
      rw [(relEntropy_eq_top_iff hν.nonneg).mpr ⟨y, hμy, le_antisymm hνy (hν.nonneg y)⟩] at h0
      simp at h0
    · push Not at hbad
      rw [relEntropy_of_ac hbad, ENNReal.ofReal_eq_zero] at h0
      have hnn := sum_mul_log_div_nonneg hμ hν hbad
      have hsum0 : ∑ y ∈ univ.filter (fun y : Y ↦ 0 < μ y), μ y * Real.log (μ y / ν y) = 0 := by
        rw [← sum_univ_mul_log_eq_filter hμ.nonneg]
        exact le_antisymm h0 hnn
      let S := univ.filter (fun y : Y ↦ 0 < μ y)
      have hμ_S : ∑ y ∈ S, μ y = 1 := by
        rw [← hμ.sum_eq_one]
        exact sum_subset (subset_univ S) fun y _ hy ↦ le_antisymm
          (not_lt.mp fun hgt ↦ hy (mem_filter.mpr ⟨mem_univ y, hgt⟩)) (hμ.nonneg y)
      have hterm_nn : ∀ y ∈ S, 0 ≤ μ y * Real.log (μ y / ν y) - μ y + ν y := fun y hy ↦ by
        have hμy : 0 < μ y := (mem_filter.mp hy).2
        have hνy : 0 < ν y := hbad y hμy
        have h := mul_nonneg hνy.le (mul_log_sub_add_one_nonneg (div_nonneg hμy.le hνy.le))
        have hident : ν y * ((μ y / ν y) * Real.log (μ y / ν y) - μ y / ν y + 1) =
            μ y * Real.log (μ y / ν y) - μ y + ν y := by field_simp [hνy.ne']
        linarith
      have hν_S_le : ∑ y ∈ S, ν y ≤ 1 := by
        rw [← hν.sum_eq_one]; exact sum_le_univ_sum_of_nonneg hν.nonneg
      have htot_le : ∑ y ∈ S, (μ y * Real.log (μ y / ν y) - μ y + ν y) ≤ 0 := by
        simp only [sum_add_distrib, sum_sub_distrib]; linarith
      have htot0 : ∑ y ∈ S, (μ y * Real.log (μ y / ν y) - μ y + ν y) = 0 :=
        le_antisymm htot_le (sum_nonneg hterm_nn)
      have hall0 := (sum_eq_zero_iff_of_nonneg hterm_nn).mp htot0
      have heq_S : ∀ y ∈ S, μ y = ν y := fun y hy ↦ by
        have hμy : 0 < μ y := (mem_filter.mp hy).2
        have hνy : 0 < ν y := hbad y hμy
        have hy0 := hall0 y hy
        have hdiv0 : (μ y / ν y) * Real.log (μ y / ν y) - μ y / ν y + 1 = 0 := by
          have hident : ν y * ((μ y / ν y) * Real.log (μ y / ν y) - μ y / ν y + 1) =
              μ y * Real.log (μ y / ν y) - μ y + ν y := by field_simp [hνy.ne']
          exact (mul_eq_zero.mp (by linarith)).resolve_left hνy.ne'
        exact (div_eq_one_iff_eq hνy.ne').mp
          ((mul_log_sub_add_one_eq_zero_iff (div_nonneg hμy.le hνy.le)).mp hdiv0)
      have hν_S_eq : ∑ y ∈ S, ν y = 1 := by
        rw [← sum_congr rfl heq_S]; exact hμ_S
      have hν_compl : ∑ y ∈ Sᶜ, ν y = 0 := by
        have := sum_add_sum_compl S ν
        linarith [hν.sum_eq_one]
      have hν_zero_compl := (sum_eq_zero_iff_of_nonneg fun y _ ↦ hν.nonneg y).mp hν_compl
      funext y
      by_cases hy : y ∈ S
      · exact heq_S y hy
      · have hμ0 : μ y = 0 := le_antisymm
          (not_lt.mp fun hgt ↦ hy (mem_filter.mpr ⟨mem_univ y, hgt⟩)) (hμ.nonneg y)
        rw [hμ0, hν_zero_compl y (mem_compl.mpr hy)]
  · subst heq
    rw [relEntropy_of_ac (fun _ h ↦ h)]
    have hsum : ∑ y : Y, μ y * Real.log (μ y / μ y) = 0 :=
      sum_eq_zero fun y _ ↦ by
        by_cases hy : μ y = 0
        · simp [hy]
        · rw [div_self hy, Real.log_one, mul_zero]
    rw [hsum, ENNReal.ofReal_zero]

/-- Weak triangle inequality for relative entropy: for probability distributions $\mu, \mu', \nu$
with $\nu > 0$ everywhere and $\mu(y) > 0 \implies \mu'(y) > 0$,
$$D(\mu \,\Vert\, \nu) \le 2 D(\mu \,\Vert\, \mu') +
\log\Bigl(1 + \Bigl\|\frac{\mu'}{\nu} - \mathbf{1}\Bigr\|_\nu^2\Bigr).$$ -/
theorem weak_triangle_inequality {μ μ' ν : Y → ℝ}
    (hμ : IsProbDist μ) (hμ' : IsProbDist μ') (hν : IsProbDist ν)
    (hν_pos : ∀ y : Y, 0 < ν y) (hac : ∀ y : Y, 0 < μ y → 0 < μ' y) :
    relEntropy μ ν ≤ 2 * relEntropy μ μ' +
      ENNReal.ofReal (Real.log (1 + weightedNormSq ν (fun y ↦ μ' y / ν y - 1))) := by
  classical
  let S := univ.filter (fun y : Y ↦ 0 < μ y)
  have hμ_S : ∑ y ∈ S, μ y = 1 := by
    rw [← hμ.sum_eq_one]
    exact sum_subset (subset_univ S) fun y _ hy ↦ le_antisymm
      (not_lt.mp fun hgt ↦ hy (mem_filter.mpr ⟨mem_univ y, hgt⟩)) (hμ.nonneg y)
  rw [relEntropy_of_ac (fun y _ ↦ hν_pos y), relEntropy_of_ac hac]
  have hkl_nn : 0 ≤ ∑ y : Y, μ y * Real.log (μ y / μ' y) :=
    sum_mul_log_div_nonneg hμ hμ' hac
  have hchi_eq : 1 + weightedNormSq ν (fun y ↦ μ' y / ν y - 1) = ∑ y : Y, μ' y ^ 2 / ν y := by
    calc 1 + weightedNormSq ν (fun y ↦ μ' y / ν y - 1)
        = 1 + ∑ y : Y, (μ' y ^ 2 / ν y - 2 * μ' y + ν y) := by
          rw [weightedNormSq_def]
          congr 1; refine sum_congr rfl fun y _ ↦ ?_
          have hne := (hν_pos y).ne'
          field_simp [hne]; ring
      _ = 1 + ((∑ y : Y, μ' y ^ 2 / ν y) - 2 * (∑ y : Y, μ' y) + ∑ y : Y, ν y) := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      _ = ∑ y : Y, μ' y ^ 2 / ν y := by rw [hμ'.sum_eq_one, hν.sum_eq_one]; ring
  have hlog_nn : 0 ≤ Real.log (1 + weightedNormSq ν (fun y ↦ μ' y / ν y - 1)) :=
    Real.log_nonneg (by linarith [weightedNormSq_nonneg hν.nonneg (fun y ↦ μ' y / ν y - 1)])
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hkl_nn) hlog_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_univ_mul_log_eq_filter hμ.nonneg, sum_univ_mul_log_eq_filter hμ.nonneg]
  have hsplit : ∑ y ∈ S, μ y * Real.log (μ y / ν y) =
      2 * (∑ y ∈ S, μ y * Real.log (μ y / μ' y)) +
        ∑ y ∈ S, μ y * Real.log (μ' y ^ 2 / (μ y * ν y)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y hy ↦ ?_
    have hμy : 0 < μ y := (mem_filter.mp hy).2
    have hμ'y : 0 < μ' y := hac y hμy
    have hνy : 0 < ν y := hν_pos y
    have h1 : Real.log (μ y / μ' y) = Real.log (μ y) - Real.log (μ' y) :=
      Real.log_div hμy.ne' hμ'y.ne'
    have h2 : Real.log (μ' y ^ 2 / (μ y * ν y)) =
        2 * Real.log (μ' y) - Real.log (μ y) - Real.log (ν y) := by
      rw [Real.log_div (pow_pos hμ'y 2).ne' (mul_pos hμy hνy).ne', Real.log_pow,
        Real.log_mul hμy.ne' hνy.ne']
      ring
    have h3 : Real.log (μ y / ν y) = Real.log (μ y) - Real.log (ν y) :=
      Real.log_div hμy.ne' hνy.ne'
    rw [h1, h2, h3]; ring
  rw [hsplit]
  have hjensen : ∑ y ∈ S, μ y * Real.log (μ' y ^ 2 / (μ y * ν y)) ≤
      Real.log (1 + weightedNormSq ν (fun y ↦ μ' y / ν y - 1)) := by
    set M := ∑ y ∈ S, μ y * (μ' y ^ 2 / (μ y * ν y))
    have hM_simp : M = ∑ y ∈ S, μ' y ^ 2 / ν y :=
      sum_congr rfl fun y hy ↦ by
        have hμy := (mem_filter.mp hy).2
        field_simp [hμy.ne', (hν_pos y).ne']
    have hM_pos : 0 < M := by
      rw [hM_simp]
      have hne_S : S.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hμ_S
        norm_num at hμ_S
      rcases hne_S with ⟨y₀, hy₀⟩
      exact sum_pos' (fun y _ ↦ div_nonneg (sq_nonneg _) (hν_pos y).le)
        ⟨y₀, hy₀, div_pos (sq_pos_of_pos (hac y₀ (mem_filter.mp hy₀).2)) (hν_pos y₀)⟩
    have hle_M : ∑ y ∈ S, μ y * Real.log (μ' y ^ 2 / (μ y * ν y)) ≤ Real.log M := by
      have hpt : ∀ y ∈ S,
          μ y * (Real.log (μ' y ^ 2 / (μ y * ν y)) - Real.log M) ≤
            μ y * (μ' y ^ 2 / (μ y * ν y)) / M - μ y := fun y hy ↦ by
        have hμy := (mem_filter.mp hy).2
        have hpy : 0 < μ' y ^ 2 / (μ y * ν y) :=
          div_pos (sq_pos_of_pos (hac y hμy)) (mul_pos hμy (hν_pos y))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpy hM_pos)
        rw [Real.log_div hpy.ne' hM_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hμy.le
        linarith [show μ y * ((μ' y ^ 2 / (μ y * ν y)) / M - 1) =
          μ y * (μ' y ^ 2 / (μ y * ν y)) / M - μ y by ring]
      have hsum_pt := sum_le_sum hpt
      have hlhs : (∑ y ∈ S, μ y * (Real.log (μ' y ^ 2 / (μ y * ν y)) - Real.log M)) =
          (∑ y ∈ S, μ y * Real.log (μ' y ^ 2 / (μ y * ν y))) - Real.log M := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ_S, one_mul]
      have hrhs : (∑ y ∈ S, (μ y * (μ' y ^ 2 / (μ y * ν y)) / M - μ y)) = 0 := by
        rw [sum_sub_distrib, ← sum_div, hμ_S, div_self hM_pos.ne', sub_self]
      linarith
    refine hle_M.trans ?_
    rw [hchi_eq]
    refine Real.log_le_log hM_pos ?_
    rw [hM_simp]
    exact sum_le_univ_sum_of_nonneg fun y ↦ div_nonneg (sq_nonneg _) (hν_pos y).le
  linarith

/-- Finite log-sum inequality: for positive $a_i, b_i$ on a `Finset`,
$\bigl(\sum_i a_i\bigr) \log \frac{\sum_i a_i}{\sum_i b_i} \le \sum_i a_i \log \frac{a_i}{b_i}$. -/
theorem finset_log_sum_inequality {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  by_cases hs : s.Nonempty
  · set B := ∑ i ∈ s, b i
    have hB_pos : 0 < B := sum_pos hb hs
    set A := ∑ i ∈ s, a i
    have hA_pos : 0 < A := sum_pos ha hs
    have hw_nn : ∀ i ∈ s, 0 ≤ b i / B := fun i hi ↦ div_nonneg (hb i hi).le hB_pos.le
    have hw_sum : ∑ i ∈ s, b i / B = 1 := by
      rw [← sum_div, div_self hB_pos.ne']
    have hj := Real.convexOn_mul_log.map_sum_le hw_nn hw_sum fun i hi ↦
      show a i / b i ∈ Set.Ici (0 : ℝ) from div_nonneg (ha i hi).le (hb i hi).le
    simp only [smul_eq_mul] at hj
    have hlhs : (∑ i ∈ s, (b i / B) * (a i / b i)) = A / B := by
      calc ∑ i ∈ s, (b i / B) * (a i / b i)
          = ∑ i ∈ s, a i / B := sum_congr rfl fun i hi ↦ by
            have hbi := (hb i hi).ne'; field_simp [hbi]
        _ = A / B := (sum_div ..).symm
    rw [hlhs] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hB_pos.le
    calc A * Real.log (A / B)
        = B * ((A / B) * Real.log (A / B)) := by field_simp [hB_pos.ne']
      _ ≤ B * ∑ i ∈ s, (b i / B) * ((a i / b i) * Real.log (a i / b i)) := hmul
      _ = ∑ i ∈ s, a i * Real.log (a i / b i) := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          have hbi := (hb i hi).ne'
          field_simp [hbi]
  · rw [not_nonempty_iff_eq_empty.mp hs]; simp

private lemma entropy_chain_rule_real {Q Q' : Matrix Y Y ℝ} {μ ν : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hQ' : IsStochasticMatrix Q')
    (hμ : IsProbDist μ) (hν : IsProbDist ν)
    [DecidablePred fun x : Y ↦ 0 < μ x]
    (hac_μ : ∀ x : Y, 0 < μ x → 0 < ν x)
    (hac_Q : ∀ x ∈ univ.filter (fun x : Y ↦ 0 < μ x), ∀ y : Y, 0 < Q x y → 0 < Q' x y)
    (hac_push : ∀ y : Y, 0 < (μ ᵥ* Q) y → 0 < (ν ᵥ* Q') y) :
    (∑ y : Y, (μ ᵥ* Q) y * Real.log ((μ ᵥ* Q) y / (ν ᵥ* Q') y)) ≤
      (∑ x : Y, μ x * Real.log (μ x / ν x)) +
        ∑ x ∈ univ.filter (fun x : Y ↦ 0 < μ x),
          μ x * ∑ y : Y, Q x y * Real.log (Q x y / Q' x y) := by
  classical
  let Sx := univ.filter (fun x : Y ↦ 0 < μ x)
  let Sy := univ.filter (fun y : Y ↦ 0 < (μ ᵥ* Q) y)
  have hμQ_nn : ∀ y : Y, 0 ≤ (μ ᵥ* Q) y := fun y ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) (hQ.nonneg x y)
  rw [sum_univ_mul_log_eq_filter hμQ_nn, sum_univ_mul_log_eq_filter hμ.nonneg]
  have hy_bound : ∀ y ∈ Sy, (μ ᵥ* Q) y * Real.log ((μ ᵥ* Q) y / (ν ᵥ* Q') y) ≤
      ∑ x ∈ univ.filter (fun x : Y ↦ 0 < μ x ∧ 0 < Q x y),
        (μ x * Q x y) * Real.log ((μ x * Q x y) / (ν x * Q' x y)) := by
    intro y hy
    let T_y := univ.filter (fun x : Y ↦ 0 < μ x ∧ 0 < Q x y)
    have hμQ_eq : (μ ᵥ* Q) y = ∑ x ∈ T_y, μ x * Q x y := by
      simp only [Matrix.vecMul, dotProduct]
      refine (sum_subset (subset_univ T_y) fun x _ hx ↦ ?_).symm
      rw [mem_filter] at hx; push Not at hx
      by_cases h1 : 0 < μ x
      · rw [le_antisymm (hx (mem_univ x) h1) (hQ.nonneg x y), mul_zero]
      · rw [le_antisymm (not_lt.mp h1) (hμ.nonneg x), zero_mul]
    have hA_pos : 0 < ∑ x ∈ T_y, μ x * Q x y := hμQ_eq ▸ (mem_filter.mp hy).2
    have hT_ne : T_y.Nonempty := nonempty_of_ne_empty fun he ↦ by simp [he] at hA_pos
    have hb_pos : ∀ x ∈ T_y, 0 < ν x * Q' x y := fun x hx ↦
      mul_pos (hac_μ x (mem_filter.mp hx).2.1)
        (hac_Q x (mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.1⟩) y (mem_filter.mp hx).2.2)
    have hνQ_ge : ∑ x ∈ T_y, ν x * Q' x y ≤ (ν ᵥ* Q') y := by
      simp only [Matrix.vecMul, dotProduct]
      exact sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hν.nonneg x) (hQ'.nonneg x y)
    have hmono : (∑ x ∈ T_y, μ x * Q x y) *
          Real.log ((∑ x ∈ T_y, μ x * Q x y) / (ν ᵥ* Q') y) ≤
        (∑ x ∈ T_y, μ x * Q x y) *
          Real.log ((∑ x ∈ T_y, μ x * Q x y) / ∑ x ∈ T_y, ν x * Q' x y) := by
      refine mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos hA_pos (hac_push y (mem_filter.mp hy).2)) ?_) hA_pos.le
      exact div_le_div_of_nonneg_left hA_pos.le (sum_pos hb_pos hT_ne) hνQ_ge
    rw [hμQ_eq]
    exact hmono.trans (finset_log_sum_inequality T_y
      (fun x hx ↦ mul_pos (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2) hb_pos)
  calc ∑ y ∈ Sy, (μ ᵥ* Q) y * Real.log ((μ ᵥ* Q) y / (ν ᵥ* Q') y)
      ≤ ∑ y : Y, ∑ x ∈ univ.filter (fun x : Y ↦ 0 < μ x ∧ 0 < Q x y),
          (μ x * Q x y) * Real.log ((μ x * Q x y) / (ν x * Q' x y)) := by
        refine (sum_le_sum hy_bound).trans_eq ?_
        refine sum_subset (subset_univ Sy) fun y _ hy ↦ ?_
        have hemp : univ.filter (fun x : Y ↦ 0 < μ x ∧ 0 < Q x y) = ∅ := by
          ext x; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, h2⟩; apply hy; rw [mem_filter]; refine ⟨mem_univ y, ?_⟩
          simp only [Matrix.vecMul, dotProduct]
          exact sum_pos' (fun z _ ↦ mul_nonneg (hμ.nonneg z) (hQ.nonneg z y))
            ⟨x, mem_univ x, mul_pos h1 h2⟩
        rw [hemp, sum_empty]
    _ = ∑ x ∈ Sx, ∑ y ∈ univ.filter (fun y : Y ↦ 0 < Q x y),
          (μ x * Q x y) * (Real.log (μ x / ν x) + Real.log (Q x y / Q' x y)) := by
        simp only [Sx, sum_filter]; rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases hμx : 0 < μ x
        · simp only [hμx, true_and, ↓reduceIte]
          refine sum_congr rfl fun y _ ↦ ?_
          by_cases hQxy : 0 < Q x y
          · simp only [hQxy, ↓reduceIte]
            rw [show (μ x * Q x y) / (ν x * Q' x y) = (μ x / ν x) * (Q x y / Q' x y) by ring,
              Real.log_mul (div_pos hμx (hac_μ x hμx)).ne'
                (div_pos hQxy (hac_Q x (mem_filter.mpr ⟨mem_univ x, hμx⟩) y hQxy)).ne']
          · simp [hQxy]
        · simp [hμx]
    _ = (∑ x ∈ Sx, μ x * Real.log (μ x / ν x)) +
          ∑ x ∈ Sx, μ x * ∑ y : Y, Q x y * Real.log (Q x y / Q' x y) := by
        simp only [mul_add, sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun x _ ↦ ?_
          have hQsum : ∑ y ∈ univ.filter (fun y : Y ↦ 0 < Q x y), Q x y = 1 := by
            rw [← hQ.row_sum x]
            exact sum_subset (subset_univ _) fun y _ hy ↦ le_antisymm
              (not_lt.mp fun hgt ↦ hy (mem_filter.mpr ⟨mem_univ y, hgt⟩)) (hQ.nonneg x y)
          calc ∑ y ∈ univ.filter (fun y : Y ↦ 0 < Q x y), (μ x * Q x y) * Real.log (μ x / ν x)
              = (μ x * Real.log (μ x / ν x)) *
                  ∑ y ∈ univ.filter (fun y : Y ↦ 0 < Q x y), Q x y := by
                rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
            _ = μ x * Real.log (μ x / ν x) := by rw [hQsum, mul_one]
        · refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_univ_mul_log_eq_filter (hQ.nonneg x), mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring

/-- Chain rule inequality for relative entropy under Markov kernels:
$$D(\mu \mathbf{Q} \,\Vert\, \nu \mathbf{Q}') \le D(\mu \,\Vert\, \nu) +
\sum_{x \in \mathcal{Y}} \mu(x) D(\mathbf{Q}(x, \cdot) \,\Vert\, \mathbf{Q}'(x, \cdot)),$$
where $0 \cdot \infty = 0$ in $\mathbb{R}_{\ge 0}^\infty$ matches the paper's sum over
$\{x : \mu(x) > 0\}$. -/
theorem entropy_chain_rule {Q Q' : Matrix Y Y ℝ} {μ ν : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hQ' : IsStochasticMatrix Q')
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    relEntropy (μ ᵥ* Q) (ν ᵥ* Q') ≤ relEntropy μ ν +
      ∑ x : Y, ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x) := by
  classical
  let Sx := univ.filter (fun x : Y ↦ 0 < μ x)
  have hsum_Sx : (∑ x : Y, ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x)) =
      ∑ x ∈ Sx, ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x) := by
    refine (sum_subset (subset_univ Sx) fun x _ hx ↦ ?_).symm
    have h0 : μ x = 0 := le_antisymm
      (not_lt.mp fun hgt ↦ hx (mem_filter.mpr ⟨mem_univ x, hgt⟩)) (hμ.nonneg x)
    simp [h0]
  rw [hsum_Sx]
  by_cases htop1 : relEntropy μ ν = ⊤
  · rw [htop1, top_add]; exact le_top
  by_cases htop2 : ∃ x ∈ Sx, relEntropy (Q x) (Q' x) = ⊤
  · rcases htop2 with ⟨x₀, hx₀, hQx₀⟩
    have hμ_pos : ENNReal.ofReal (μ x₀) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mem_filter.mp hx₀).2).ne'
    have hterm_top : ENNReal.ofReal (μ x₀) * relEntropy (Q x₀) (Q' x₀) = ⊤ := by
      rw [hQx₀, ENNReal.mul_top hμ_pos]
    have hsum_top : ∑ x ∈ Sx, ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x) = ⊤ := by
      have hle : ENNReal.ofReal (μ x₀) * relEntropy (Q x₀) (Q' x₀) ≤
          ∑ x ∈ Sx, ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x) :=
        single_le_sum (f := fun x ↦ ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x))
          (fun _ _ ↦ zero_le) hx₀
      exact eq_top_iff.mpr (hterm_top ▸ hle)
    rw [hsum_top, add_top]; exact le_top
  push Not at htop2
  have hac_μ : ∀ x : Y, 0 < μ x → 0 < ν x := fun x hx ↦ by
    by_contra hle; push Not at hle
    exact htop1 ((relEntropy_eq_top_iff hν.nonneg).mpr ⟨x, hx, le_antisymm hle (hν.nonneg x)⟩)
  have hac_Q : ∀ x ∈ Sx, ∀ y : Y, 0 < Q x y → 0 < Q' x y := fun x hx y hQxy ↦ by
    by_contra hle; push Not at hle
    exact htop2 x hx
      ((relEntropy_eq_top_iff (hQ'.nonneg x)).mpr ⟨y, hQxy, le_antisymm hle (hQ'.nonneg x y)⟩)
  have hac_push : ∀ y : Y, 0 < (μ ᵥ* Q) y → 0 < (ν ᵥ* Q') y := fun y hy ↦ by
    simp only [Matrix.vecMul, dotProduct] at hy ⊢
    obtain ⟨x, hx_pos⟩ : ∃ x : Y, 0 < μ x * Q x y := by
      by_contra hall; push Not at hall
      linarith [sum_nonpos fun x (_ : x ∈ univ) ↦ hall x]
    have hμx : 0 < μ x := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle (hμ.nonneg x), zero_mul] at hx_pos; exact lt_irrefl 0 hx_pos
    have hQxy : 0 < Q x y := pos_of_mul_pos_right hx_pos hμx.le
    exact sum_pos' (fun z _ ↦ mul_nonneg (hν.nonneg z) (hQ'.nonneg z y))
      ⟨x, mem_univ x,
        mul_pos (hac_μ x hμx) (hac_Q x (mem_filter.mpr ⟨mem_univ x, hμx⟩) y hQxy)⟩
  rw [relEntropy_of_ac hac_push, relEntropy_of_ac hac_μ]
  have hQx_prob (x : Y) : IsProbDist (Q x) := ⟨hQ.nonneg x, hQ.row_sum x⟩
  have hQ'x_prob (x : Y) : IsProbDist (Q' x) := ⟨hQ'.nonneg x, hQ'.row_sum x⟩
  have hrhs_eq : ∑ x ∈ Sx, ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x) =
      ENNReal.ofReal (∑ x ∈ Sx, μ x * ∑ y : Y, Q x y * Real.log (Q x y / Q' x y)) := by
    have hterm_eq : ∀ x ∈ Sx, ENNReal.ofReal (μ x) * relEntropy (Q x) (Q' x) =
        ENNReal.ofReal (μ x * ∑ y : Y, Q x y * Real.log (Q x y / Q' x y)) := fun x hx ↦ by
      rw [relEntropy_of_ac (hac_Q x hx), ← ENNReal.ofReal_mul (mem_filter.mp hx).2.le]
    rw [sum_congr rfl hterm_eq, ENNReal.ofReal_sum_of_nonneg]
    intro x hx
    exact mul_nonneg (mem_filter.mp hx).2.le
      (sum_mul_log_div_nonneg (hQx_prob x) (hQ'x_prob x) (hac_Q x hx))
  rw [hrhs_eq, ← ENNReal.ofReal_add (sum_mul_log_div_nonneg hμ hν hac_μ)
    (sum_nonneg fun x hx ↦ mul_nonneg (mem_filter.mp hx).2.le
      (sum_mul_log_div_nonneg (hQx_prob x) (hQ'x_prob x) (hac_Q x hx)))]
  exact ENNReal.ofReal_le_ofReal
    (entropy_chain_rule_real hQ hQ' hμ hν hac_μ hac_Q hac_push)

end RelativeEntropy

/-! ### 2. Extended Total Variation Mixing Time and Salez's Lemma -/

section SalezMixing
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Total variation mixing time $t_{\mathrm{mix}}(\mathbf{Q}, \varepsilon) \in \mathbb{N}_\infty$,
equal to $\min\{s \in \mathbb{N} : \max_{x \in \mathcal{Y}} \|\mathbf{Q}^s(x, \cdot) -
\pi\|_{\mathrm{TV}} \le \varepsilon\}$, or $\top$ ($+\infty$) if no such integer exists. -/
noncomputable def tvMixingTime (Q : Matrix Y Y ℝ) (π : Y → ℝ) (ε : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {s : ℕ | ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε})

lemma tvMixingTime_def (Q : Matrix Y Y ℝ) (π : Y → ℝ) (ε : ℝ) :
    tvMixingTime Q π ε =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {s : ℕ | ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε}) := by
  unfold tvMixingTime; rfl

/-- Standard quarter-distance mixing time $t_{\mathrm{mix}}(\mathbf{Q}) =
t_{\mathrm{mix}}(\mathbf{Q}, 1/4) \in \mathbb{N}_\infty$. -/
noncomputable def tvMixingTimeQuarter (Q : Matrix Y Y ℝ) (π : Y → ℝ) : ℕ∞ :=
  tvMixingTime Q π (1 / 4)

lemma tvMixingTimeQuarter_def (Q : Matrix Y Y ℝ) (π : Y → ℝ) :
    tvMixingTimeQuarter Q π = tvMixingTime Q π (1 / 4) := by
  unfold tvMixingTimeQuarter; rfl

lemma tvMixingTime_le_of_forall {Q : Matrix Y Y ℝ} {π : Y → ℝ} {ε : ℝ} {s : ℕ}
    (hs : ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε) :
    tvMixingTime Q π ε ≤ (s : ℕ∞) :=
  csInf_le (OrderBot.bddBelow _) ⟨s, hs, rfl⟩

/-- Bridge between `tvMixingTime` and `Matrix.mixingTime` when mixing occurs at some finite step. -/
theorem tvMixingTime_eq_coe_mixingTime [Nonempty Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ} {ε : ℝ}
    (hex : ∃ s : ℕ, ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε) :
    tvMixingTime Q π ε = (Q.mixingTime π ε : ℕ∞) := by
  have hset : {s : ℕ | ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε} =
      {s : ℕ | Q.maxTvDist π s ≤ ε} := by
    ext s; simp only [Set.mem_ofPred_eq, Matrix.maxTvDist_eq_sup', sup'_le_iff, mem_univ,
      forall_true_left]
  rw [tvMixingTime_def, hset]
  have hne : {s : ℕ | Q.maxTvDist π s ≤ ε}.Nonempty := hset ▸ hex
  refine le_antisymm ?_ ?_
  · exact csInf_le (OrderBot.bddBelow _) ⟨Q.mixingTime π ε, Nat.sInf_mem hne, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hs)

/-- Equivalence of the `EReal` mixing-time bound `(tvMixingTime Q π ε : EReal) ≤ (B : EReal)` with
finiteness and the real bound `(Q.mixingTime π ε : ℝ) ≤ B`. -/
@[simp]
theorem coe_tvMixingTime_le_coe_iff [Nonempty Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ} {ε B : ℝ} :
    ((tvMixingTime Q π ε : ℕ∞) : EReal) ≤ (B : EReal) ↔
      (∃ s : ℕ, ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε) ∧ (Q.mixingTime π ε : ℝ) ≤ B := by
  refine ⟨fun hle ↦ ?_, fun ⟨hex, hle⟩ ↦ ?_⟩
  · have hne_top : tvMixingTime Q π ε ≠ ⊤ := by
      intro htop; rw [htop] at hle; simp at hle
    have hex : ∃ s : ℕ, ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε := by
      by_contra hempty; push Not at hempty
      have hset0 : {s : ℕ | ∀ x : Y, tvDistVec ((Q ^ s) x) π ≤ ε} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
          let ⟨x, hx⟩ := hempty s; not_le_of_gt hx (hs x)
      rw [tvMixingTime_def, hset0, Set.image_empty, sInf_empty] at hne_top
      exact hne_top rfl
    rw [tvMixingTime_eq_coe_mixingTime hex] at hle
    have hcast : ((Q.mixingTime π ε : ℕ∞) : EReal) = (((Q.mixingTime π ε : ℝ)) : EReal) := by
      simp
    rw [hcast, EReal.coe_le_coe_iff] at hle
    exact ⟨hex, hle⟩
  · rw [tvMixingTime_eq_coe_mixingTime hex]
    have hcast : ((Q.mixingTime π ε : ℕ∞) : EReal) = (((Q.mixingTime π ε : ℝ)) : EReal) := by
      simp
    rw [hcast, EReal.coe_le_coe_iff]
    exact hle

/-- Every irreducible, reversible stochastic matrix on at least two states has
$\lambda_2(\mathbf{Q}) < 1$. -/
theorem secondEigenvalue_lt_one_of_isIrreducible [Nontrivial Y]
    {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hIrr : Q.IsIrreducible)
    (hrev : IsReversibleMeasure Q π) (hπ_prob : IsProbDist π) :
    Q.secondEigenvalue < 1 := by
  have hπ_pos : ∀ y : Y, 0 < π y :=
    IsProbDist.pos_of_isIrreducible_of_isStationaryMeasure hIrr
      (hrev.isStationaryMeasure hQ) hπ_prob
  have hPl : IsStochasticMatrix Q.lazyChain := Matrix.isStochasticMatrix_lazyChain hQ
  have hdiag1 : ∀ a b : Y, (1 / 2 : ℝ) * Q a b ≤ Q.lazyChain a b := fun a b ↦ by
    rw [Matrix.lazyChain_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; linarith [hQ.nonneg a a]
    · simp only [hab, ↓reduceIte]; linarith [hQ.nonneg a b]
  have hxx_half : ∀ x : Y, (1 / 2 : ℝ) ≤ Q.lazyChain x x := fun x ↦ by
    rw [Matrix.lazyChain_apply]; simp only [↓reduceIte]; linarith [hQ.nonneg x x]
  have hIrrl : Q.lazyChain.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hQ.nonneg] at hIrr
    rw [Matrix.isIrreducible_iff_exists_pow_pos hPl.nonneg]
    intro x y
    rcases eq_or_ne x y with rfl | _
    · refine ⟨1, Nat.zero_lt_one, ?_⟩
      rw [pow_one]; linarith [hxx_half x]
    · obtain ⟨k, hk_gt0, hk_pos⟩ := hIrr x y
      refine ⟨k, hk_gt0, ?_⟩
      have hdom : ∀ m : ℕ, ∀ a b : Y, (1 / 2 : ℝ) ^ m * (Q ^ m) a b ≤ (Q.lazyChain ^ m) a b := by
        intro m; induction m with
        | zero => intro a b; simp
        | succ m ih =>
          intro a b
          have hm1 : (Q ^ (m + 1)) a b = ∑ z : Y, (Q ^ m) a z * Q z b := by
            rw [pow_succ]; rfl
          have hm2 : (Q.lazyChain ^ (m + 1)) a b =
              ∑ z : Y, (Q.lazyChain ^ m) a z * Q.lazyChain z b := by
            rw [pow_succ]; rfl
          rw [hm1, hm2, pow_succ (1 / 2 : ℝ) m, mul_sum]
          refine sum_le_sum fun z _ ↦ ?_
          calc ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) * ((Q ^ m) a z * Q z b)
              = ((1 / 2 : ℝ) ^ m * (Q ^ m) a z) * ((1 / 2 : ℝ) * Q z b) := by ring
            _ ≤ (Q.lazyChain ^ m) a z * Q.lazyChain z b :=
                mul_le_mul (ih a z) (hdiag1 z b)
                  (mul_nonneg (by norm_num) (hQ.nonneg z b)) ((hPl.pow m).nonneg a z)
      exact lt_of_lt_of_le (mul_pos (by positivity) hk_pos) (hdom k x y)
  have hAper : Q.lazyChain.IsAperiodic := by
    rw [Matrix.isAperiodic_iff]
    intro x; refine ⟨1, fun k _ ↦ ?_⟩
    have hdiag : ∀ m : ℕ, (1 / 2 : ℝ) ^ m ≤ (Q.lazyChain ^ m) x x := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hm2 : (Q.lazyChain ^ (m + 1)) x x =
            ∑ z : Y, (Q.lazyChain ^ m) x z * Q.lazyChain z x := by
          rw [pow_succ]; rfl
        rw [hm2]
        have hsingle : (Q.lazyChain ^ m) x x * Q.lazyChain x x ≤
            ∑ z : Y, (Q.lazyChain ^ m) x z * Q.lazyChain z x :=
          single_le_sum (fun z _ ↦ mul_nonneg ((hPl.pow m).nonneg x z) (hPl.nonneg z x))
            (mem_univ x)
        calc (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := pow_succ _ m
          _ ≤ (Q.lazyChain ^ m) x x * Q.lazyChain x x :=
              mul_le_mul ih (hxx_half x) (by norm_num) ((hPl.pow m).nonneg x x)
          _ ≤ _ := hsingle
    exact lt_of_lt_of_le (by positivity) (hdiag k)
  have hPriml : Q.lazyChain.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic Q.lazyChain).mpr ⟨hIrrl, hAper⟩
  have hlt := Matrix.secondEigenvalue_lt_one_of_isPrimitive hPl hPriml
  rw [Matrix.secondEigenvalue_lazyChain hQ hrev hπ_prob hπ_pos] at hlt
  linarith

private lemma salez_truncation_bounds {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hπ_prob : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    {r : ℕ} {K : ℝ} (hK_pos : 0 < K) (x : Y)
    (hent : relEntropy ((Q ^ r) x) π ≤ ENNReal.ofReal K) :
    ∃ ν : Y → ℝ, probExpect π ν = 1 ∧
      (∑ z : Y, π z * |(Q ^ r) x z / π z - ν z| ≤ 1 / 4) ∧
      probVar π ν ≤ Real.exp (2 + 8 * K) := by
  classical
  set μ : Y → ℝ := fun y ↦ (Q ^ r) x y / π y
  have hμ_nn : ∀ y : Y, 0 ≤ μ y := fun y ↦ div_nonneg ((hQ.pow r).nonneg x y) (hπ_pos y).le
  have hμ_exp : ∑ y : Y, π y * μ y = 1 := by
    rw [show ∑ y : Y, π y * μ y = ∑ y : Y, (Q ^ r) x y from
      sum_congr rfl fun y _ ↦ mul_div_cancel₀ _ (hπ_pos y).ne', (hQ.pow r).row_sum x]
  let A := univ.filter (fun y : Y ↦ μ y < Real.exp (1 + 8 * K))
  have hkl_real : ∑ y : Y, π y * (μ y * Real.log (μ y) - μ y + 1) ≤ K := by
    have hre := hent
    rw [relEntropy_of_ac (fun y _ ↦ hπ_pos y), ENNReal.ofReal_le_ofReal_iff hK_pos.le] at hre
    have heq_kl : ∑ y : Y, π y * (μ y * Real.log (μ y) - μ y + 1) =
        ∑ y : Y, (Q ^ r) x y * Real.log ((Q ^ r) x y / π y) := by
      have h1 : ∑ y : Y, π y * (μ y * Real.log (μ y) - μ y + 1) =
          (∑ y : Y, π y * (μ y * Real.log (μ y))) - (∑ y : Y, π y * μ y) + ∑ y : Y, π y := by
        simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
      rw [h1, hμ_exp, hπ_prob.sum_eq_one, sub_add_cancel]
      refine sum_congr rfl fun y _ ↦ ?_
      have hpy := (hπ_pos y).ne'
      dsimp only [μ]; field_simp [hpy]
    linarith
  have htail : 8 * K * ∑ y ∈ Aᶜ, π y * μ y ≤ K := by
    calc 8 * K * ∑ y ∈ Aᶜ, π y * μ y
        = ∑ y ∈ Aᶜ, π y * (8 * K * μ y) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ y ∈ Aᶜ, π y * (μ y * Real.log (μ y) - μ y + 1) := by
          refine sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ (hπ_pos y).le
          have hge : Real.exp (1 + 8 * K) ≤ μ y :=
            not_lt.mp fun hlt ↦ (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ y, hlt⟩)
          have hμ_pos : 0 < μ y := lt_of_lt_of_le (Real.exp_pos _) hge
          have hlog_ge : 1 + 8 * K ≤ Real.log (μ y) := by
            rw [← Real.log_exp (1 + 8 * K)]; exact Real.log_le_log (Real.exp_pos _) hge
          linarith [mul_le_mul_of_nonneg_right hlog_ge hμ_pos.le]
      _ ≤ ∑ y : Y, π y * (μ y * Real.log (μ y) - μ y + 1) :=
          sum_le_univ_sum_of_nonneg fun y ↦
            mul_nonneg (hπ_pos y).le (mul_log_sub_add_one_nonneg (hμ_nn y))
      _ ≤ K := hkl_real
  set a := ∑ y ∈ A, π y * μ y
  have ha_compl : a + ∑ y ∈ Aᶜ, π y * μ y = 1 := by
    rw [← hμ_exp]; exact sum_add_sum_compl A (fun y ↦ π y * μ y)
  have ha_ge : 7 / 8 ≤ a := by
    have h1 : 8 * K * (1 - a) ≤ K := by
      rw [show 1 - a = ∑ y ∈ Aᶜ, π y * μ y by linarith]; exact htail
    have hpos8 : 0 < 8 * K := by positivity
    rw [← le_div_iff₀' hpos8] at h1
    have hsimp : K / (8 * K) = 1 / 8 := by field_simp [hK_pos.ne']
    linarith
  have ha_pos : 0 < a := by linarith
  have ha_le1 : a ≤ 1 := by
    linarith [sum_nonneg fun y (_ : y ∈ Aᶜ) ↦ mul_nonneg (hπ_pos y).le (hμ_nn y)]
  set ν : Y → ℝ := fun y ↦ if y ∈ A then μ y / a else 0
  have hν_exp : probExpect π ν = 1 := by
    rw [probExpect_def]
    have hsumA : ∑ y : Y, π y * ν y = (∑ y ∈ A, π y * μ y) / a := by
      simp only [ν, mul_ite, mul_zero, sum_ite_mem, univ_inter, ← mul_div_assoc, sum_div]
    rw [hsumA, div_self ha_pos.ne']
  refine ⟨ν, hν_exp, ?_, ?_⟩
  · rw [← sum_add_sum_compl A (fun z ↦ π z * |μ z - ν z|)]
    have h_in : ∑ z ∈ A, π z * |μ z - ν z| = 1 - a := by
      have hcongr : ∑ z ∈ A, π z * |μ z - ν z| = (1 / a - 1) * ∑ z ∈ A, π z * μ z := by
        rw [mul_sum]; refine sum_congr rfl fun z hz ↦ ?_
        simp only [ν, hz, ↓reduceIte]
        have hinv_ge : 1 ≤ 1 / a := (one_le_div ha_pos).mpr ha_le1
        rw [show μ z - μ z / a = -((1 / a - 1) * μ z) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg (by linarith) (hμ_nn z))]
        ring
      rw [hcongr]; change (1 / a - 1) * a = 1 - a; field_simp [ha_pos.ne']
    have h_out : ∑ z ∈ Aᶜ, π z * |μ z - ν z| = 1 - a := by
      have hcongr : ∑ z ∈ Aᶜ, π z * |μ z - ν z| = ∑ z ∈ Aᶜ, π z * μ z :=
        sum_congr rfl fun z hz ↦ by
          simp [ν, mem_compl.mp hz, abs_of_nonneg (hμ_nn z)]
      rw [hcongr]; linarith
    linarith
  · have hle_norm : probVar π ν ≤ weightedNormSq π ν := probVar_le_weightedNormSq hπ_prob ν
    have hnorm_le : weightedNormSq π ν ≤ Real.exp (1 + 8 * K) / a := by
      calc weightedNormSq π ν
          = ∑ y ∈ A, π y * (ν y * ν y) := by
            rw [weightedNormSq_def, ← sum_subset (subset_univ A)]
            · exact sum_congr rfl fun _ _ ↦ by ring
            · intro y _ hy; simp [ν, hy]
        _ ≤ ∑ y ∈ A, π y * ((Real.exp (1 + 8 * K) / a) * ν y) := by
            refine sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left ?_ (hπ_pos y).le
            have hν_nn : 0 ≤ ν y := by
              simp only [ν, hy, ↓reduceIte]; exact div_nonneg (hμ_nn y) ha_pos.le
            refine mul_le_mul_of_nonneg_right ?_ hν_nn
            simp only [ν, hy, ↓reduceIte]
            exact div_le_div_of_nonneg_right (mem_filter.mp hy).2.le ha_pos.le
        _ = (Real.exp (1 + 8 * K) / a) * probExpect π ν := by
            rw [probExpect_def, mul_sum, ← sum_subset (subset_univ A)]
            · exact sum_congr rfl fun _ _ ↦ by ring
            · intro y _ hy; simp [ν, hy]
        _ = Real.exp (1 + 8 * K) / a := by rw [hν_exp, mul_one]
    have h87 : Real.exp (1 + 8 * K) / a ≤ (8 / 7 : ℝ) * Real.exp (1 + 8 * K) := by
      rw [div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [inv_eq_one_div, div_le_div_iff₀ ha_pos (by norm_num)]
      linarith
    have he1 : (8 / 7 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : (8 / 7 : ℝ) * Real.exp (1 + 8 * K) ≤ Real.exp (2 + 8 * K) := by
      rw [show 2 + 8 * K = 1 + (1 + 8 * K) by ring, Real.exp_add 1 (1 + 8 * K)]
      exact mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    linarith

/-- Salez's discrete entropy-gap mixing lemma: if $\mathbf{Q}$ is an irreducible, reversible,
positive semidefinite Markov kernel on a finite set $\mathcal{Y}$ with $|\mathcal{Y}| \ge 2$ and
stationary distribution $\pi$, and $D(\mathbf{Q}^r(x, \cdot) \,\Vert\, \pi) \le K$ for all $x \in
\mathcal{Y}$, then
$$t_{\mathrm{mix}}(\mathbf{Q}, 1/4) \le r + \frac{4(K + 1)}{1 - \lambda_2(\mathbf{Q})}.$$ -/
theorem salez_entropy_gap [Nontrivial Y] {Q : Matrix Y Y ℝ} {π : Y → ℝ}
    (hQ : IsStochasticMatrix Q) (hIrr : Q.IsIrreducible)
    (hrev : IsReversibleMeasure Q π) (hπ_prob : IsProbDist π)
    (hpsd : IsPSDMarkov π Q) {r : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hent : ∀ x : Y, relEntropy ((Q ^ r) x) π ≤ ENNReal.ofReal K) :
    ((tvMixingTime Q π (1 / 4) : ℕ∞) : EReal) ≤
      (((r : ℝ) + 4 * (K + 1) / (1 - Q.secondEigenvalue) : ℝ) : EReal) := by
  have hstat : IsStationaryMeasure Q π := hrev.isStationaryMeasure hQ
  have hπ_pos : ∀ y : Y, 0 < π y :=
    IsProbDist.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat hπ_prob
  have hspec_nn : ∀ μ ∈ spectrum ℝ Q, 0 ≤ μ :=
    fun _ hμ ↦ nonneg_of_mem_spectrum_of_isPSDMarkov hrev hπ_pos hpsd hμ
  have heig_eq : Q.secondEigenvalueAbs = Q.secondEigenvalue :=
    Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg
      hQ hrev hπ_prob hπ_pos hspec_nn
  have hlam2_nn : 0 ≤ Q.secondEigenvalue := heig_eq ▸ Matrix.secondEigenvalueAbs_nonneg Q
  have hgap_pos : 0 < 1 - Q.secondEigenvalue :=
    sub_pos.mpr (secondEigenvalue_lt_one_of_isIrreducible hQ hIrr hrev hπ_prob)
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have htv0 : ∀ x : Y, tvDistVec ((Q ^ r) x) π ≤ 1 / 4 := fun x ↦ by
      have h0 : relEntropy ((Q ^ r) x) π = 0 := by simpa using hent x
      rw [(relEntropy_eq_zero_iff ⟨(hQ.pow r).nonneg x, (hQ.pow r).row_sum x⟩ hπ_prob).mp h0,
        tvDistVec_self]
      norm_num
    rw [coe_tvMixingTime_le_coe_iff]
    refine ⟨⟨r, htv0⟩, ?_⟩
    have hm_le : (Q.mixingTime π (1 / 4) : ℝ) ≤ r := by
      exact_mod_cast Matrix.mixingTime_le_of_le
        (by rw [Matrix.maxTvDist_eq_sup']; exact sup'_le _ _ fun x _ ↦ htv0 x)
    have hpos_add : 0 ≤ 4 * ((0 : ℝ) + 1) / (1 - Q.secondEigenvalue) := by positivity
    linarith
  set s : ℕ := ⌊4 * (K + 1) / (1 - Q.secondEigenvalue)⌋₊
  have hs_le : (s : ℝ) ≤ 4 * (K + 1) / (1 - Q.secondEigenvalue) := Nat.floor_le (by positivity)
  have hs_gap : 4 * K + 3 ≤ (s : ℝ) * (1 - Q.secondEigenvalue) := by
    have hlt : 4 * (K + 1) / (1 - Q.secondEigenvalue) < (s : ℝ) + 1 :=
      Nat.lt_floor_add_one (4 * (K + 1) / (1 - Q.secondEigenvalue))
    have hmul := mul_lt_mul_of_pos_right hlt hgap_pos
    rw [div_mul_cancel₀ _ hgap_pos.ne'] at hmul
    linarith
  have htv_rs : ∀ x : Y, tvDistVec ((Q ^ (r + s)) x) π ≤ 1 / 4 := fun x ↦ by
    set μ : Y → ℝ := fun y ↦ (Q ^ r) x y / π y
    obtain ⟨ν, hν_exp, hdiff_le, hν_var⟩ :=
      salez_truncation_bounds hQ hπ_prob hπ_pos hK_pos x (hent x)
    have hl1_cont : ∑ y : Y, π y * |(Q ^ s *ᵥ (μ - ν)) y| ≤ 1 / 4 := by
      calc ∑ y : Y, π y * |(Q ^ s *ᵥ (μ - ν)) y|
          ≤ ∑ y : Y, π y * ∑ z : Y, (Q ^ s) y z * |μ z - ν z| :=
            sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
              ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ by
                rw [abs_mul, abs_of_nonneg ((hQ.pow s).nonneg y z), Pi.sub_apply])) (hπ_pos y).le
        _ = ∑ z : Y, (∑ y : Y, π y * (Q ^ s) y z) * |μ z - ν z| := by
            simp only [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun _ _ ↦ by rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ z : Y, π z * |μ z - ν z| := sum_congr rfl fun z _ ↦ by
            have hz := congrFun (hstat.pow s) z
            simp only [Matrix.vecMul, dotProduct] at hz; rw [hz]
        _ ≤ 1 / 4 := hdiff_le
    have hrev_pow : ∀ y : Y, π y * (Q ^ s *ᵥ μ) y = (Q ^ (r + s)) x y := fun y ↦ by
      rw [pow_add Q r s, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      have hdb : π y * (Q ^ s) y z = π z * (Q ^ s) z y := (hrev.pow s) y z
      have hmul_z : π z * μ z = (Q ^ r) x z := mul_div_cancel₀ _ (hπ_pos z).ne'
      calc π y * ((Q ^ s) y z * μ z) = (Q ^ s) z y * (π z * μ z) := by rw [← mul_assoc, hdb]; ring
        _ = (Q ^ r) x z * (Q ^ s) z y := by rw [hmul_z, mul_comm]
    set g : Y → ℝ := fun y ↦ ν y - 1
    have hg_mean : l2Inner π g (fun _ ↦ 1) = 0 := by
      rw [← probExpect_eq_l2Inner_one]
      change probExpect π (ν - fun _ ↦ 1) = 0
      rw [probExpect_sub, hν_exp, probExpect_const hπ_prob, sub_self]
    have hQsg : ∀ y : Y, (Q ^ s *ᵥ ν) y - 1 = (Q ^ s *ᵥ g) y := fun y ↦ by
      have h1 : (Q ^ s *ᵥ (fun _ : Y ↦ (1 : ℝ))) y = 1 := by
        simp [Matrix.mulVec, dotProduct, (hQ.pow s).row_sum y]
      have hg_eq : g = ν - fun _ : Y ↦ (1 : ℝ) := rfl
      rw [hg_eq, Matrix.mulVec_sub, Pi.sub_apply, h1]
    have hl2_bound : ∑ y : Y, π y * ((Q ^ s *ᵥ ν) y - 1) ^ 2 ≤
        Q.secondEigenvalue ^ (2 * s) * probVar π ν := by
      have hlhs : ∑ y : Y, π y * ((Q ^ s *ᵥ ν) y - 1) ^ 2 =
          l2Inner π (Q ^ s *ᵥ g) (Q ^ s *ᵥ g) := by
        rw [l2Inner_def]; exact sum_congr rfl fun y _ ↦ by rw [hQsg y, sq]
      have hrhs : l2Inner π g g = probVar π ν := by
        rw [probVar_def, hν_exp, l2Inner_def]; exact sum_congr rfl fun _ _ ↦ by dsimp [g]; ring
      rw [hlhs, ← hrhs, ← heig_eq]
      exact Matrix.l2Inner_pow_mulVec_le hQ hrev hπ_prob hπ_pos s hg_mean
    have hcs : ∑ y : Y, π y * |(Q ^ s *ᵥ ν) y - 1| ≤
        Real.sqrt (∑ y : Y, π y * ((Q ^ s *ᵥ ν) y - 1) ^ 2) := by
      have h := abs_l2Inner_le_sqrt_weightedNormSq hπ_prob.nonneg
        (fun y ↦ |(Q ^ s *ᵥ ν) y - 1|) (fun _ ↦ 1)
      have h1 : weightedNormSq π (fun _ ↦ 1) = 1 := by simp [weightedNormSq_def, hπ_prob.sum_eq_one]
      have h2 : weightedNormSq π (fun y ↦ |(Q ^ s *ᵥ ν) y - 1|) =
          ∑ y : Y, π y * ((Q ^ s *ᵥ ν) y - 1) ^ 2 := by
        rw [weightedNormSq_def]; exact sum_congr rfl fun _ _ ↦ by rw [sq_abs]
      have h3 : |l2Inner π (fun y ↦ |(Q ^ s *ᵥ ν) y - 1|) (fun _ ↦ 1)| =
          ∑ y : Y, π y * |(Q ^ s *ᵥ ν) y - 1| := by
        rw [l2Inner_def]; simp only [mul_one]
        exact abs_of_nonneg (sum_nonneg fun y _ ↦ mul_nonneg (hπ_pos y).le (abs_nonneg _))
      rwa [h1, Real.sqrt_one, mul_one, h2, h3] at h
    have hpow_exp : Q.secondEigenvalue ^ s * Real.sqrt (probVar π ν) ≤ 1 / 4 := by
      have hbase : Q.secondEigenvalue ≤ Real.exp (-(1 - Q.secondEigenvalue)) := by
        linarith [Real.add_one_le_exp (-(1 - Q.secondEigenvalue))]
      have hpow_le : Q.secondEigenvalue ^ s ≤ Real.exp (-(s : ℝ) * (1 - Q.secondEigenvalue)) :=
        (pow_le_pow_left₀ hlam2_nn hbase s).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hsqrt_le : Real.sqrt (probVar π ν) ≤ Real.exp (1 + 4 * K) := by
        rw [show Real.exp (1 + 4 * K) = Real.sqrt (Real.exp (2 + 8 * K)) by
          rw [← Real.sqrt_sq (Real.exp_pos (1 + 4 * K)).le, ← Real.exp_nat_mul]; congr 2; ring]
        exact Real.sqrt_le_sqrt hν_var
      have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
        have he2 : (4 : ℝ) ≤ Real.exp 2 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) he2
      exact (mul_le_mul hpow_le hsqrt_le (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, show -(s : ℝ) * (1 - Q.secondEigenvalue) + (1 + 4 * K) =
              1 + 4 * K - (s : ℝ) * (1 - Q.secondEigenvalue) by ring]
            exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg2)
    have htv_split : tvDistVec ((Q ^ (r + s)) x) π ≤
        (1 / 2 : ℝ) * (∑ y : Y, π y * |(Q ^ s *ᵥ (μ - ν)) y|) +
          (1 / 2 : ℝ) * (∑ y : Y, π y * |(Q ^ s *ᵥ ν) y - 1|) := by
      rw [tvDistVec_apply, ← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (by norm_num)
      have hid : (Q ^ (r + s)) x y - π y =
          π y * ((Q ^ s *ᵥ (μ - ν)) y + ((Q ^ s *ᵥ ν) y - 1)) := by
        rw [← hrev_pow y, Matrix.mulVec_sub, Pi.sub_apply]; ring
      rw [hid, abs_mul, abs_of_nonneg (hπ_pos y).le, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hπ_pos y).le
    have hsqrt_prod : Real.sqrt (∑ y : Y, π y * ((Q ^ s *ᵥ ν) y - 1) ^ 2) ≤
        Q.secondEigenvalue ^ s * Real.sqrt (probVar π ν) :=
      (Real.sqrt_le_sqrt hl2_bound).trans_eq
        (by rw [mul_comm 2 s, pow_mul, Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (pow_nonneg hlam2_nn s)])
    linarith
  rw [coe_tvMixingTime_le_coe_iff]
  refine ⟨⟨r + s, htv_rs⟩, ?_⟩
  have hm_le : (Q.mixingTime π (1 / 4) : ℝ) ≤ (r : ℝ) + (s : ℝ) := by
    exact_mod_cast Matrix.mixingTime_le_of_le
      (by rw [Matrix.maxTvDist_eq_sup']; exact sup'_le _ _ fun x _ ↦ htv_rs x)
  linarith

end SalezMixing

end Papers.arxiv_2610_09506
