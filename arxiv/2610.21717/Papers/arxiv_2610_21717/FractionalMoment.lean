module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of
   Dimensionality", arXiv:2610.21717v1, https://arxiv.org/abs/2610.21717v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21717.InitialDiscrepancy

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fractional-Moment Localization, Tensor Contraction, and Exponential Node-Count Lower Bounds

This module formalizes the fractional-moment localization and tensor-contraction arguments showing
that every nonnegative-weight quadrature rule on $[0, 1]^d$ whose $L\log L$-Luxemburg discrepancy
falls below an $\varepsilon$-fraction of the initial discrepancy requires exponentially many nodes
in the dimension $d$, under standard Lean axioms.

Specifically, for a point configuration $\mathcal{P} = \{\boldsymbol{x}_1, \ldots,
\boldsymbol{x}_N\} \subseteq [0, 1]^d$ and weights $\mathcal{A} = \{a_1, \ldots, a_N\}$, we define
the normalized empirical counting function $Z = G_{\mathcal{P}, \mathcal{A}} / v_d$ and relative
discrepancy $X = |Z - 1|$ with respect to the volume-biased probability measure $\nu_d$. Under
$\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le \varepsilon \|v_d\|_\Phi$
($\varepsilon \in (0, 1)$), we establish:
1. Volume-biased Orlicz modular and $L_1$ upper bounds on $X$ and $Z$;
2. Cramér–Chernoff localization to volume-typical boxes $A_{d, \delta} = \{S_d \le (1 / 2 + \delta)
   d\}$, yielding both an explicit all-dimension lower bound and a uniform positive lower bound
   $\mathbb{E}_{\nu_d}[Z^{1/2}] \ge b > 0$ for all sufficiently large $d$;
3. Exact tensor factorization and sharp one-dimensional fractional-moment contraction with factor
   $R = \sqrt{4\sqrt{3} - 6} < 1$ (attained at $x = (2 - \sqrt{3}) / 2$) for single-node ratios
   $Y_{\boldsymbol{x}}(\boldsymbol{t}) = \mathbf{1}_{\{\boldsymbol{x} < \boldsymbol{t}\}} /
   v_d(\boldsymbol{t})$;
4. Concave power subadditivity and Cauchy–Schwarz/Jensen mixture estimates giving
   $\mathbb{E}_{\nu_d}[Z^{1/2}] \le R^d N^{1/2} (\mathbb{E}_{\nu_d}[Z])^{1/2}$;
5. Explicit and asymptotic exponential node-count lower bounds
   $N \ge \frac{c_\varepsilon}{d} \left(\frac{3 + 2\sqrt{3}}{6}\right)^d$ for nonnegative-weight
   rules achieving relative $L\log L$-Luxemburg discrepancy at most $\varepsilon$.

## Main declarations

* `Papers.arxiv_2610_21717.countingRatio`,
  `Papers.arxiv_2610_21717.relativeDiscrepancy`,
  `Papers.arxiv_2610_21717.measurable_countingRatio`,
  `Papers.arxiv_2610_21717.measurable_relativeDiscrepancy`,
  `Papers.arxiv_2610_21717.countingRatio_nonneg`,
  `Papers.arxiv_2610_21717.ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy`,
  `Papers.arxiv_2610_21717.integrable_countingRatio_volumeBiasedMeasure`,
  `Papers.arxiv_2610_21717.integrable_relativeDiscrepancy_volumeBiasedMeasure`.
* `Papers.arxiv_2610_21717.integral_relativeDiscrepancy_mul_log_le`,
  `Papers.arxiv_2610_21717.integral_relativeDiscrepancy_le`,
  `Papers.arxiv_2610_21717.integral_countingRatio_le`.
* `Papers.arxiv_2610_21717.localizationRate`,
  `Papers.arxiv_2610_21717.localizationRate_pos`,
  `Papers.arxiv_2610_21717.localizationScale`,
  `Papers.arxiv_2610_21717.localizationScale_pos`,
  `Papers.arxiv_2610_21717.typicalVolumeSet`,
  `Papers.arxiv_2610_21717.ae_volume_ratio_lower_on_typicalVolumeSet`,
  `Papers.arxiv_2610_21717.ae_le_add_mul_log_div_localizationScale`,
  `Papers.arxiv_2610_21717.integral_indicator_typicalVolumeSet_relativeDiscrepancy_le`,
  `Papers.arxiv_2610_21717.explicit_lower_bound_integral_rpow_countingRatio`,
  `Papers.arxiv_2610_21717.exists_lower_bound_integral_rpow_countingRatio`.
* `Papers.arxiv_2610_21717.atomRatio`,
  `Papers.arxiv_2610_21717.contractionConst`,
  `Papers.arxiv_2610_21717.contractionConst_pos`,
  `Papers.arxiv_2610_21717.contractionConst_lt_one`,
  `Papers.arxiv_2610_21717.contractionConst_sq`,
  `Papers.arxiv_2610_21717.inv_contractionConst_sq`,
  `Papers.arxiv_2610_21717.one_dim_contraction_ineq`,
  `Papers.arxiv_2610_21717.one_dim_contraction_eq`,
  `Papers.arxiv_2610_21717.integral_rpow_atomRatio_le`.
* `Papers.arxiv_2610_21717.rpow_sum_le_sum_rpow`,
  `Papers.arxiv_2610_21717.sum_rpow_le_card_rpow_mul_rpow_sum`,
  `Papers.arxiv_2610_21717.integral_rpow_countingRatio_le`,
  `Papers.arxiv_2610_21717.explicit_node_count_lower_bound`,
  `Papers.arxiv_2610_21717.exists_explicit_node_count_lower_bound`,
  `Papers.arxiv_2610_21717.exists_node_count_lower_bound`.

## Source correspondence

Corresponds to `LlogLintractabilityv8.tex` Section 4:
* Normalized counting ratio and relative discrepancy (`\label{eq:Z}`, lines 385–391):
  `countingRatio`, `relativeDiscrepancy`,
  `ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy`,
  `ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy_volumeBiasedMeasure`.
* Modular and first-moment estimates (`\label{lem:modular-estimate}`, `\label{eq:small-norm}`,
  `\label{eq:modular-X}`, `\label{eq:EZ-upper}`, lines 394–441):
  `integral_relativeDiscrepancy_mul_log_le`, `integral_relativeDiscrepancy_le`,
  `integral_countingRatio_le`.
* Volume-typical localization (`\label{lem:localization}`, `\label{eq:delta-tau}`,
  `\label{eq:moment-lower-explicit}`, `\label{eq:moment-lower}`, `\label{eq:volume-ratio-lower}`,
  `\label{eq:pointwise-localization}`, `\label{eq:localized-X}`, lines 445–553):
  `localizationRate`, `localizationScale`, `typicalVolumeSet`,
  `ae_volume_ratio_lower_on_typicalVolumeSet`, `ae_le_add_mul_log_div_localizationScale`,
  `integral_indicator_typicalVolumeSet_relativeDiscrepancy_le`,
  `explicit_lower_bound_integral_rpow_countingRatio`,
  `exists_lower_bound_integral_rpow_countingRatio`.
* Single-atom tensor contraction (`\label{lem:one-dimensional}`, `\label{eq:Yx}`,
  `\label{eq:tensor-contraction}`, lines 555–578): `atomRatio`, `contractionConst`,
  `one_dim_contraction_ineq`, `one_dim_contraction_eq`, `integral_rpow_atomRatio_le`.
* Positive-mixture contraction and node-count lower bounds (`\label{lem:mixture}`,
  `\label{eq:subadditivity}`, `\label{eq:explicit-rule-bound}`, lines 580–635):
  `rpow_sum_le_sum_rpow`, `sum_rpow_le_card_rpow_mul_rpow_sum`,
  `integral_rpow_countingRatio_le`, `explicit_node_count_lower_bound`,
  `exists_explicit_node_count_lower_bound`, `exists_node_count_lower_bound`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_21717

/-! ### Normalized Counting Function $Z$ and Relative Discrepancy $X$ -/

/-- Normalized empirical counting function
$Z(\boldsymbol{t}) = G_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t}) / v_d(\boldsymbol{t})$ on
$\{v_d > 0\}$, extended by $0$ where $v_d(\boldsymbol{t}) \le 0$. -/
def countingRatio {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) : ℝ :=
  if 0 < boxVolume d t then weightedCount P a t / boxVolume d t else 0

theorem countingRatio_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) :
    countingRatio P a t =
      if 0 < boxVolume d t then weightedCount P a t / boxVolume d t else 0 := (rfl)

/-- On $\{v_d > 0\}$, `countingRatio P a t` equals `weightedCount P a t / boxVolume d t`. -/
theorem countingRatio_of_pos {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) {t : Fin d → ℝ}
    (ht : 0 < boxVolume d t) :
    countingRatio P a t = weightedCount P a t / boxVolume d t := by
  simp [countingRatio_def, ht]

/-- On $\{v_d \le 0\}$, `countingRatio P a t` vanishes. -/
theorem countingRatio_of_nonpos {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) {t : Fin d → ℝ}
    (ht : boxVolume d t ≤ 0) :
    countingRatio P a t = 0 := by
  rw [countingRatio_def]
  split_ifs with h
  · linarith
  · rfl

@[simp, grind =] theorem countingRatio_zero {d : ℕ} (P : Fin 0 → Fin d → ℝ) (a : Fin 0 → ℝ)
    (t : Fin d → ℝ) : countingRatio P a t = 0 := by
  rw [countingRatio_def]
  split_ifs <;> simp

/-- Relative local discrepancy $X(\boldsymbol{t}) = |Z(\boldsymbol{t}) - 1|$, which equals $1$
where $v_d(\boldsymbol{t}) \le 0$. -/
def relativeDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) (t : Fin d → ℝ) : ℝ :=
  |countingRatio P a t - 1|

theorem relativeDiscrepancy_def {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    (t : Fin d → ℝ) :
    relativeDiscrepancy P a t = |countingRatio P a t - 1| := (rfl)

/-- Nonnegativity of `relativeDiscrepancy P a t`. -/
theorem relativeDiscrepancy_nonneg {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    (t : Fin d → ℝ) : 0 ≤ relativeDiscrepancy P a t := by
  rw [relativeDiscrepancy_def]
  exact abs_nonneg _

/-- On $\{v_d \le 0\}$, `relativeDiscrepancy P a t` equals $1$. -/
theorem relativeDiscrepancy_of_nonpos {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    {t : Fin d → ℝ} (ht : boxVolume d t ≤ 0) :
    relativeDiscrepancy P a t = 1 := by
  rw [relativeDiscrepancy_def, countingRatio_of_nonpos P a ht]
  norm_num

@[simp, grind =] theorem relativeDiscrepancy_zero {d : ℕ} (P : Fin 0 → Fin d → ℝ) (a : Fin 0 → ℝ)
    (t : Fin d → ℝ) : relativeDiscrepancy P a t = 1 := by
  rw [relativeDiscrepancy_def, countingRatio_zero]
  norm_num

/-- Pointwise bound $Z(\boldsymbol{t}) \le 1 + X(\boldsymbol{t})$. -/
theorem countingRatio_le_one_add_relativeDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) (t : Fin d → ℝ) :
    countingRatio P a t ≤ 1 + relativeDiscrepancy P a t := by
  rw [relativeDiscrepancy_def]
  linarith [le_abs_self (countingRatio P a t - 1)]

/-- Borel measurability of `countingRatio P a` on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_countingRatio {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    Measurable (countingRatio P a) := by
  rw [show countingRatio P a =
      fun t ↦ if 0 < boxVolume d t then weightedCount P a t / boxVolume d t else 0 from
    funext (countingRatio_def P a)]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_boxVolume d))
    ((measurable_weightedCount P a).div (measurable_boxVolume d)) measurable_const

/-- Borel measurability of `relativeDiscrepancy P a` on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_relativeDiscrepancy {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) : Measurable (relativeDiscrepancy P a) := by
  rw [show relativeDiscrepancy P a = fun t ↦ |countingRatio P a t - 1| from
    funext (relativeDiscrepancy_def P a)]
  exact continuous_abs.measurable.comp ((measurable_countingRatio P a).sub measurable_const)

/-- Nonnegativity of `countingRatio P a t` when all quadrature weights $a_k \ge 0$. -/
theorem countingRatio_nonneg {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    (ha : ∀ k, 0 ≤ a k) (t : Fin d → ℝ) : 0 ≤ countingRatio P a t := by
  rw [countingRatio_def]
  split_ifs with ht
  · exact div_nonneg (weightedCount_nonneg ha t) ht.le
  · exact le_rfl

/-- Almost every point under `cubeMeasure d` has strictly positive coordinates in $(0, 1]$. -/
theorem ae_coord_pos_cubeMeasure (d : ℕ) :
    ∀ᵐ t ∂cubeMeasure d, ∀ j : Fin d, 0 < t j ∧ t j ≤ 1 := by
  have hae1d : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 < x ∧ x ≤ 1 := by
    have hmem : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have hne : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ≠ 0 := ae_iff.2 (by simp)
    filter_upwards [hmem, hne] with x hx hx0
    exact ⟨lt_of_le_of_ne hx.1 hx0.symm, hx.2⟩
  rw [cubeMeasure_eq_pi, ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) (i := j)).eventually hae1d

/-- Almost everywhere strict positivity $0 < v_d(\boldsymbol{t})$ under `cubeMeasure d`. -/
theorem ae_boxVolume_pos_cubeMeasure (d : ℕ) :
    ∀ᵐ t ∂cubeMeasure d, 0 < boxVolume d t :=
  (ae_coord_pos_cubeMeasure d).mono fun t ht ↦ by
    rw [boxVolume_def]
    exact Finset.prod_pos fun j _ ↦ (ht j).1

private lemma abs_discrepancyFun_eq_of_boxVolume_pos {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) {t : Fin d → ℝ} (ht : 0 < boxVolume d t) :
    |discrepancyFun P a t| = boxVolume d t * relativeDiscrepancy P a t := by
  rw [relativeDiscrepancy_def, countingRatio_of_pos P a ht, discrepancyFun_def]
  calc |weightedCount P a t - boxVolume d t|
      = |boxVolume d t * (weightedCount P a t / boxVolume d t - 1)| := by
          congr 1
          field_simp [ht.ne']
    _ = boxVolume d t * |weightedCount P a t / boxVolume d t - 1| := by
          rw [abs_mul, abs_of_pos ht]

/-- Almost everywhere factorization
$|\Delta_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t})| = v_d(\boldsymbol{t}) X(\boldsymbol{t})$
under `cubeMeasure d`. -/
theorem ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy {N d : ℕ}
    (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    ∀ᵐ t ∂cubeMeasure d, |discrepancyFun P a t| = boxVolume d t * relativeDiscrepancy P a t :=
  (ae_boxVolume_pos_cubeMeasure d).mono fun _ ht ↦ abs_discrepancyFun_eq_of_boxVolume_pos P a ht

/-- Almost everywhere factorization
$|\Delta_{\mathcal{P}, \mathcal{A}}(\boldsymbol{t})| = v_d(\boldsymbol{t}) X(\boldsymbol{t})$
under `volumeBiasedMeasure d`. -/
theorem ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy_volumeBiasedMeasure {N d : ℕ}
    (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) :
    ∀ᵐ t ∂volumeBiasedMeasure d,
      |discrepancyFun P a t| = boxVolume d t * relativeDiscrepancy P a t :=
  (ae_boxVolume_pos_volumeBiasedMeasure d).mono fun _ ht ↦
    abs_discrepancyFun_eq_of_boxVolume_pos P a ht

/-- Integrability of `countingRatio P a` under `volumeBiasedMeasure d`. -/
theorem integrable_countingRatio_volumeBiasedMeasure {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) :
    Integrable (countingRatio P a) (volumeBiasedMeasure d) := by
  rw [integrable_volumeBiasedMeasure_iff]
  have hint_wc : Integrable (weightedCount P a) (cubeMeasure d) :=
    Integrable.of_bound (measurable_weightedCount P a).aestronglyMeasurable (∑ k : Fin N, |a k|)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        exact abs_weightedCount_le P a t)
  refine hint_wc.congr ?_
  filter_upwards [ae_boxVolume_pos_cubeMeasure d] with t ht
  rw [countingRatio_of_pos P a ht, mul_div_cancel₀ _ ht.ne']

/-- Integrability of `relativeDiscrepancy P a` under `volumeBiasedMeasure d`. -/
theorem integrable_relativeDiscrepancy_volumeBiasedMeasure {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) :
    Integrable (relativeDiscrepancy P a) (volumeBiasedMeasure d) := by
  have hint : Integrable (fun t ↦ ‖countingRatio P a t - 1‖) (volumeBiasedMeasure d) :=
    ((integrable_countingRatio_volumeBiasedMeasure P a).sub (integrable_const 1)).norm
  exact hint.congr (Eventually.of_forall fun t ↦ by
    simp only [Real.norm_eq_abs, ← relativeDiscrepancy_def])

/-- Integrability of $\boldsymbol{t} \mapsto Z(\boldsymbol{t})^{1/2}$ under
`volumeBiasedMeasure d`. -/
theorem integrable_rpow_half_countingRatio_volumeBiasedMeasure {N d : ℕ} (P : Fin N → Fin d → ℝ)
    (a : Fin N → ℝ) :
    Integrable (fun t ↦ countingRatio P a t ^ ((1 : ℝ) / 2)) (volumeBiasedMeasure d) := by
  have hm : AEStronglyMeasurable (fun t ↦ countingRatio P a t ^ ((1 : ℝ) / 2))
      (volumeBiasedMeasure d) := by
    have hfun : (fun t ↦ countingRatio P a t ^ ((1 : ℝ) / 2)) =
        fun t ↦ Real.sqrt (countingRatio P a t) := by
      ext t
      rw [Real.sqrt_eq_rpow]
    rw [hfun]
    exact (Real.continuous_sqrt.measurable.comp (measurable_countingRatio P a)).aestronglyMeasurable
  have hdom : Integrable (fun t ↦ 1 + |countingRatio P a t|) (volumeBiasedMeasure d) :=
    (integrable_const 1).add (integrable_countingRatio_volumeBiasedMeasure P a).abs
  refine hdom.mono' hm (Eventually.of_forall fun t ↦ ?_)
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases le_or_gt (countingRatio P a t) 0 with hle | hgt
  · rw [Real.sqrt_eq_zero_of_nonpos hle]
    linarith [abs_nonneg (countingRatio P a t)]
  · have hsq : 0 ≤ (Real.sqrt (countingRatio P a t) - 1) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (countingRatio P a t) - 1) ^ 2 =
        countingRatio P a t - 2 * Real.sqrt (countingRatio P a t) + 1 := by
      calc (Real.sqrt (countingRatio P a t) - 1) ^ 2
          = Real.sqrt (countingRatio P a t) ^ 2 - 2 * Real.sqrt (countingRatio P a t) + 1 := by
              ring
        _ = countingRatio P a t - 2 * Real.sqrt (countingRatio P a t) + 1 := by
              rw [Real.sq_sqrt hgt.le]
    rw [abs_of_pos hgt]
    linarith [Real.sqrt_nonneg (countingRatio P a t)]

/-! ### Modular and First-Moment Bounds Under Small Normalized Discrepancy -/

/-- Integrability of
$\boldsymbol{t} \mapsto X(\boldsymbol{t}) \log\!\left(1 + \frac{v_d(\boldsymbol{t})}{\varepsilon
\|v_d\|_\Phi} X(\boldsymbol{t})\right)$ under `volumeBiasedMeasure d` for $\varepsilon > 0$. -/
theorem integrable_relativeDiscrepancy_mul_log_volumeBiasedMeasure {N d : ℕ}
    (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable
      (fun t ↦ relativeDiscrepancy P a t *
        Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * relativeDiscrepancy P a t))
      (volumeBiasedMeasure d) := by
  set K : ℝ := ε * initialDiscrepancy d
  have hK : 0 < K := mul_pos hε (initialDiscrepancy_pos d)
  rw [integrable_volumeBiasedMeasure_iff]
  have hint_phi : Integrable (fun t ↦ K * llogL (discrepancyFun P a t / K)) (cubeMeasure d) :=
    (integrable_llogL_div_of_memOrlicz (memOrlicz_discrepancyFun P a) hK).const_mul K
  refine hint_phi.congr ?_
  filter_upwards [ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy P a] with t habs
  have hratio : boxVolume d t / K * relativeDiscrepancy P a t = |discrepancyFun P a t| / K := by
    rw [div_mul_eq_mul_div, ← habs]
  have hphi : llogL (discrepancyFun P a t / K) =
      (|discrepancyFun P a t| / K) * Real.log (1 + |discrepancyFun P a t| / K) := by
    rw [← llogL_abs (discrepancyFun P a t / K), abs_div, abs_of_pos hK,
      llogL_of_nonneg (div_nonneg (abs_nonneg _) hK.le)]
  rw [hratio, hphi, ← mul_assoc, mul_div_cancel₀ _ hK.ne', habs, mul_assoc]

/-- Volume-biased modular inequality: if $\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le
\varepsilon \|v_d\|_\Phi$ with $\varepsilon \in (0, 1)$, then
$\mathbb{E}_{\nu_d}\!\left[X \log\!\left(1 + \frac{v_d}{\varepsilon \|v_d\|_\Phi} X\right)\right]
\le \varepsilon \alpha_d$. -/
theorem integral_relativeDiscrepancy_mul_log_le {N d : ℕ} {P : Fin N → Fin d → ℝ}
    {a : Fin N → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    ∫ t, relativeDiscrepancy P a t *
        Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * relativeDiscrepancy P a t)
        ∂volumeBiasedMeasure d ≤ ε * scaledInitialDiscrepancy d := by
  set K : ℝ := ε * initialDiscrepancy d
  have hK : 0 < K := mul_pos hε.1 (initialDiscrepancy_pos d)
  have hdisc' : llogLNorm d (discrepancyFun P a) ≤ K := by
    rwa [← luxemburgDiscrepancy_def]
  have hmod : llogLModular d (fun t ↦ discrepancyFun P a t / K) ≤ 1 :=
    (llogLNorm_le_iff_llogLModular_div_le_one (memOrlicz_discrepancyFun P a) hK).1 hdisc'
  rw [integral_volumeBiasedMeasure]
  have hcongr :
      (fun t ↦ boxVolume d t * (relativeDiscrepancy P a t *
        Real.log (1 + boxVolume d t / K * relativeDiscrepancy P a t)))
      =ᵐ[cubeMeasure d] fun t ↦ K * llogL (discrepancyFun P a t / K) := by
    filter_upwards [ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy P a] with t habs
    have hratio : boxVolume d t / K * relativeDiscrepancy P a t = |discrepancyFun P a t| / K := by
      rw [div_mul_eq_mul_div, ← habs]
    have hphi : llogL (discrepancyFun P a t / K) =
        (|discrepancyFun P a t| / K) * Real.log (1 + |discrepancyFun P a t| / K) := by
      rw [← llogL_abs (discrepancyFun P a t / K), abs_div, abs_of_pos hK,
        llogL_of_nonneg (div_nonneg (abs_nonneg _) hK.le)]
    rw [← mul_assoc, ← habs, hratio, hphi, ← mul_assoc, mul_div_cancel₀ _ hK.ne']
  rw [integral_congr_ae hcongr, integral_const_mul, ← llogLModular_def]
  calc (2 : ℝ) ^ d * (K * llogLModular d (fun t ↦ discrepancyFun P a t / K))
      ≤ (2 : ℝ) ^ d * (K * 1) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmod hK.le)
          (pow_nonneg zero_le_two d)
    _ = ε * ((2 : ℝ) ^ d * initialDiscrepancy d) := by dsimp [K]; ring
    _ = ε * scaledInitialDiscrepancy d := by rw [scaledInitialDiscrepancy_def]

/-- Volume-biased $L_1$ bound on $X$: if $\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le
\varepsilon \|v_d\|_\Phi$, then $\mathbb{E}_{\nu_d}[X] \le \kappa \varepsilon \alpha_d$. -/
theorem integral_relativeDiscrepancy_le {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    {ε : ℝ} (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    ∫ t, relativeDiscrepancy P a t ∂volumeBiasedMeasure d ≤
      kappa * ε * scaledInitialDiscrepancy d := by
  rw [integral_volumeBiasedMeasure]
  have hcongr : (fun t ↦ boxVolume d t * relativeDiscrepancy P a t) =ᵐ[cubeMeasure d]
      fun t ↦ |discrepancyFun P a t| :=
    (ae_abs_discrepancyFun_eq_boxVolume_mul_relativeDiscrepancy P a).mono fun _ h ↦ h.symm
  rw [integral_congr_ae hcongr]
  have hl1 := integral_abs_le_kappa_mul_llogLNorm (memOrlicz_discrepancyFun P a)
  rw [← luxemburgDiscrepancy_def] at hl1
  have hbound : ∫ t, |discrepancyFun P a t| ∂cubeMeasure d ≤
      kappa * (ε * initialDiscrepancy d) :=
    hl1.trans (mul_le_mul_of_nonneg_left hdisc kappa_nonneg)
  calc (2 : ℝ) ^ d * ∫ t, |discrepancyFun P a t| ∂cubeMeasure d
      ≤ (2 : ℝ) ^ d * (kappa * (ε * initialDiscrepancy d)) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg zero_le_two d)
    _ = kappa * ε * ((2 : ℝ) ^ d * initialDiscrepancy d) := by ring
    _ = kappa * ε * scaledInitialDiscrepancy d := by rw [scaledInitialDiscrepancy_def]

/-- Volume-biased first-moment bound on $Z$: if $\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le
\varepsilon \|v_d\|_\Phi$, then $\mathbb{E}_{\nu_d}[Z] \le 1 + \kappa \varepsilon \alpha_d$. -/
theorem integral_countingRatio_le {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    {ε : ℝ} (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    ∫ t, countingRatio P a t ∂volumeBiasedMeasure d ≤
      1 + kappa * ε * scaledInitialDiscrepancy d := by
  have hint_le : ∫ t, countingRatio P a t ∂volumeBiasedMeasure d ≤
      ∫ t, (1 + relativeDiscrepancy P a t) ∂volumeBiasedMeasure d :=
    integral_mono (integrable_countingRatio_volumeBiasedMeasure P a)
      ((integrable_const 1).add (integrable_relativeDiscrepancy_volumeBiasedMeasure P a))
      (countingRatio_le_one_add_relativeDiscrepancy P a)
  rw [integral_add (integrable_const 1) (integrable_relativeDiscrepancy_volumeBiasedMeasure P a),
    integral_const, probReal_univ, one_smul] at hint_le
  exact hint_le.trans (by linarith [integral_relativeDiscrepancy_le hdisc])

/-! ### Volume-Typical Localization and Fractional-Moment Lower Bound -/

/-- Exponential localization rate $I_\delta = 2\delta - \log(1 + 2\delta)$ governing the tail
probability $\nu_d(A_{d, \delta}^c)$. -/
def localizationRate (δ : ℝ) : ℝ := 2 * δ - Real.log (1 + 2 * δ)

theorem localizationRate_def (δ : ℝ) :
    localizationRate δ = 2 * δ - Real.log (1 + 2 * δ) := (rfl)

/-- Strict positivity $0 < I_\delta$ for every $\delta > 0$. -/
theorem localizationRate_pos {δ : ℝ} (hδ : 0 < δ) : 0 < localizationRate δ := by
  rw [localizationRate_def]
  have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 2 * δ) (by linarith : 1 + 2 * δ ≠ 1)
  linarith

/-- Logarithmic localization scale
$L_d = \log\!\left(1 + \frac{\tau \exp((c_0 - \delta) d)}{\varepsilon \alpha_d}\right)$. -/
def localizationScale (ε δ τ : ℝ) (d : ℕ) : ℝ :=
  Real.log (1 + τ * Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) /
    (ε * scaledInitialDiscrepancy d))

theorem localizationScale_def (ε δ τ : ℝ) (d : ℕ) :
    localizationScale ε δ τ d =
      Real.log (1 + τ * Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) /
        (ε * scaledInitialDiscrepancy d)) := (rfl)

/-- Strict positivity $0 < L_d$ whenever $\varepsilon > 0$ and $\tau > 0$. -/
theorem localizationScale_pos {ε δ τ : ℝ} {d : ℕ} (hε : 0 < ε) (hτ : 0 < τ) :
    0 < localizationScale ε δ τ d := by
  rw [localizationScale_def]
  have hfrac : 0 < τ * Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) /
      (ε * scaledInitialDiscrepancy d) :=
    div_pos (mul_pos hτ (Real.exp_pos _)) (mul_pos hε (scaledInitialDiscrepancy_pos d))
  exact Real.log_pos (by linarith)

/-- Volume-typical box event $A_{d, \delta} = \{\boldsymbol{t} : S_d(\boldsymbol{t}) \le
(1 / 2 + \delta) d\}$. -/
def typicalVolumeSet (d : ℕ) (δ : ℝ) : Set (Fin d → ℝ) :=
  {t | logVolumeSum d t ≤ (1 / 2 + δ) * (d : ℝ)}

theorem typicalVolumeSet_def (d : ℕ) (δ : ℝ) :
    typicalVolumeSet d δ = {t | logVolumeSum d t ≤ (1 / 2 + δ) * (d : ℝ)} := (rfl)

@[simp, grind =] theorem mem_typicalVolumeSet {d : ℕ} {δ : ℝ} {t : Fin d → ℝ} :
    t ∈ typicalVolumeSet d δ ↔ logVolumeSum d t ≤ (1 / 2 + δ) * (d : ℝ) := Iff.rfl

/-- Borel measurability of `typicalVolumeSet d δ`. -/
@[measurability] theorem measurableSet_typicalVolumeSet (d : ℕ) (δ : ℝ) :
    MeasurableSet (typicalVolumeSet d δ) := by
  rw [typicalVolumeSet_def]
  exact measurableSet_le (measurable_logVolumeSum d) measurable_const

/-- Complement probability bound $\nu_d(A_{d, \delta}^c) \le \exp(-I_\delta d)$ for $\delta > 0$. -/
theorem volumeBiasedMeasure_compl_typicalVolumeSet_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (volumeBiasedMeasure d).real (typicalVolumeSet d δ)ᶜ ≤
      Real.exp (-localizationRate δ * (d : ℝ)) := by
  have hcompl : (typicalVolumeSet d δ)ᶜ =
      {t : Fin d → ℝ | (1 / 2 + δ) * (d : ℝ) < logVolumeSum d t} := by
    ext t
    simp [mem_typicalVolumeSet]
  rw [hcompl, localizationRate_def]
  exact volumeBiasedMeasure_logVolumeSum_gt_le hδ

/-- Lower bound $1 - \exp(-I_\delta d) \le \nu_d(A_{d, \delta})$ on the volume-typical event for
$\delta > 0$. -/
theorem one_sub_exp_le_volumeBiasedMeasure_typicalVolumeSet {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    1 - Real.exp (-localizationRate δ * (d : ℝ)) ≤
      (volumeBiasedMeasure d).real (typicalVolumeSet d δ) := by
  let A : Set (Fin d → ℝ) := typicalVolumeSet d δ
  have hA : MeasurableSet A := measurableSet_typicalVolumeSet d δ
  have hsum : (volumeBiasedMeasure d).real A + (volumeBiasedMeasure d).real Aᶜ = 1 := by
    have h1 : ∫ t, (Set.indicator A (fun _ ↦ (1 : ℝ)) t +
        Set.indicator Aᶜ (fun _ ↦ (1 : ℝ)) t) ∂volumeBiasedMeasure d = 1 := by
      have heq : (fun t ↦ Set.indicator A (fun _ ↦ (1 : ℝ)) t +
          Set.indicator Aᶜ (fun _ ↦ (1 : ℝ)) t) = fun _ ↦ (1 : ℝ) := by
        ext t
        exact congrFun (Set.indicator_self_add_compl A (fun _ ↦ (1 : ℝ))) t
      rw [heq, integral_const, probReal_univ, one_smul]
    rw [integral_add ((integrable_const 1).indicator hA) ((integrable_const 1).indicator hA.compl),
      integral_indicator hA, integral_indicator hA.compl, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    exact h1
  linarith [volumeBiasedMeasure_compl_typicalVolumeSet_le (d := d) hδ]

/-- Almost everywhere lower bound
$\frac{\exp((c_0 - \delta) d)}{\varepsilon \alpha_d} \le \frac{v_d(\boldsymbol{t})}{\varepsilon
\|v_d\|_\Phi}$ on $A_{d, \delta}$ under `volumeBiasedMeasure d` for $\varepsilon > 0$. -/
theorem ae_volume_ratio_lower_on_typicalVolumeSet {d : ℕ} {ε δ : ℝ} (hε : 0 < ε) :
    ∀ᵐ t ∂volumeBiasedMeasure d, t ∈ typicalVolumeSet d δ →
      Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) / (ε * scaledInitialDiscrepancy d) ≤
        boxVolume d t / (ε * initialDiscrepancy d) := by
  filter_upwards [ae_exp_neg_logVolumeSum d] with t hexp ht
  rw [mem_typicalVolumeSet] at ht
  have hvol : Real.exp (-(1 / 2 + δ) * (d : ℝ)) ≤ boxVolume d t := by
    rw [← hexp]
    exact Real.exp_le_exp.2 (by linarith)
  have h2pow : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
    rw [← Real.exp_log two_pos, ← Real.exp_nat_mul, Real.exp_log two_pos]
  have hden_pos : 0 < ε * scaledInitialDiscrepancy d := mul_pos hε (scaledInitialDiscrepancy_pos d)
  have hrew : boxVolume d t / (ε * initialDiscrepancy d) =
      (2 : ℝ) ^ d * boxVolume d t / (ε * scaledInitialDiscrepancy d) := by
    rw [initialDiscrepancy_eq_scaled_mul_two_pow_inv, mul_div_assoc', div_div_eq_mul_div, mul_comm]
  rw [hrew]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (pow_nonneg zero_le_two d))
    hden_pos.le).trans_eq' ?_
  congr 1
  rw [h2pow, ← Real.exp_add, initialDiscrepancyConst_def]
  congr 1
  ring

/-- Pointwise localization inequality on $A_{d, \delta}$: almost everywhere under
`volumeBiasedMeasure d`, for every $x \ge 0$,
$x \le \tau + \frac{x \log(1 + (v_d(\boldsymbol{t}) / (\varepsilon \|v_d\|_\Phi)) x)}{L_d}$. -/
theorem ae_le_add_mul_log_div_localizationScale {d : ℕ} {ε δ τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᵐ t ∂volumeBiasedMeasure d, t ∈ typicalVolumeSet d δ → ∀ x : ℝ, 0 ≤ x →
      x ≤ τ + x * Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * x) /
        localizationScale ε δ τ d := by
  have hL : 0 < localizationScale ε δ τ d := localizationScale_pos hε hτ
  filter_upwards [ae_boxVolume_pos_volumeBiasedMeasure d,
    ae_volume_ratio_lower_on_typicalVolumeSet (d := d) (δ := δ) hε] with t ht_pos hratio ht x hx
  rcases lt_or_ge x τ with hlt | hge
  · have harg_nn : 0 ≤ boxVolume d t / (ε * initialDiscrepancy d) * x :=
      mul_nonneg (div_nonneg ht_pos.le (mul_pos hε (initialDiscrepancy_pos d)).le) hx
    have hterm_nn : 0 ≤ x * Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * x) /
        localizationScale ε δ τ d :=
      div_nonneg (mul_nonneg hx (Real.log_nonneg (by linarith))) hL.le
    linarith
  · have hprod : τ * Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) /
        (ε * scaledInitialDiscrepancy d) ≤
        boxVolume d t / (ε * initialDiscrepancy d) * x := by
      calc τ * Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) /
            (ε * scaledInitialDiscrepancy d)
          = (Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) /
              (ε * scaledInitialDiscrepancy d)) * τ := by ring
        _ ≤ (boxVolume d t / (ε * initialDiscrepancy d)) * x :=
            mul_le_mul (hratio ht) hge hτ.le
              (div_nonneg ht_pos.le (mul_pos hε (initialDiscrepancy_pos d)).le)
    have hlog_ge : localizationScale ε δ τ d ≤
        Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * x) := by
      rw [localizationScale_def]
      have hpos : 0 < τ * Real.exp ((initialDiscrepancyConst - δ) * (d : ℝ)) /
          (ε * scaledInitialDiscrepancy d) :=
        div_pos (mul_pos hτ (Real.exp_pos _)) (mul_pos hε (scaledInitialDiscrepancy_pos d))
      exact Real.log_le_log (by linarith) (by linarith)
    have hdiv_ge : 1 ≤ Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * x) /
        localizationScale ε δ τ d := (one_le_div hL).2 hlog_ge
    have hmul_ge : x ≤ x * Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * x) /
        localizationScale ε δ τ d := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right hx hdiv_ge
    linarith

/-- Localized expectation bound on $X$: under $\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le
\varepsilon \|v_d\|_\Phi$ ($\varepsilon \in (0, 1)$, $\tau > 0$),
$\mathbb{E}_{\nu_d}[X \mathbf{1}_{A_{d, \delta}}] \le \tau + \frac{\varepsilon \alpha_d}{L_d}$. -/
theorem integral_indicator_typicalVolumeSet_relativeDiscrepancy_le {N d : ℕ}
    {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ} {ε δ τ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hτ : 0 < τ)
    (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    ∫ t, Set.indicator (typicalVolumeSet d δ) (relativeDiscrepancy P a) t
        ∂volumeBiasedMeasure d ≤
      τ + ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d := by
  have hL : 0 < localizationScale ε δ τ d := localizationScale_pos hε.1 hτ
  let g : (Fin d → ℝ) → ℝ := fun t ↦
    relativeDiscrepancy P a t *
      Real.log (1 + boxVolume d t / (ε * initialDiscrepancy d) * relativeDiscrepancy P a t)
  have hg_int : Integrable g (volumeBiasedMeasure d) :=
    integrable_relativeDiscrepancy_mul_log_volumeBiasedMeasure P a hε.1
  have hind_int : Integrable (Set.indicator (typicalVolumeSet d δ) (relativeDiscrepancy P a))
      (volumeBiasedMeasure d) :=
    (integrable_relativeDiscrepancy_volumeBiasedMeasure P a).indicator
      (measurableSet_typicalVolumeSet d δ)
  have hrhs_int : Integrable (fun t ↦ τ + g t / localizationScale ε δ τ d)
      (volumeBiasedMeasure d) :=
    (integrable_const τ).add (hg_int.div_const _)
  have hpt : ∀ᵐ t ∂volumeBiasedMeasure d,
      Set.indicator (typicalVolumeSet d δ) (relativeDiscrepancy P a) t ≤
        τ + g t / localizationScale ε δ τ d := by
    filter_upwards [ae_boxVolume_pos_volumeBiasedMeasure d,
      ae_le_add_mul_log_div_localizationScale (d := d) (δ := δ) hε.1 hτ] with t ht_pos hloc
    by_cases ht : t ∈ typicalVolumeSet d δ
    · rw [Set.indicator_of_mem ht]
      exact hloc ht (relativeDiscrepancy P a t) (relativeDiscrepancy_nonneg P a t)
    · rw [Set.indicator_of_notMem ht]
      have harg_nn : 0 ≤ boxVolume d t / (ε * initialDiscrepancy d) * relativeDiscrepancy P a t :=
        mul_nonneg (div_nonneg ht_pos.le (mul_pos hε.1 (initialDiscrepancy_pos d)).le)
          (relativeDiscrepancy_nonneg P a t)
      have hg_nn : 0 ≤ g t / localizationScale ε δ τ d :=
        div_nonneg (mul_nonneg (relativeDiscrepancy_nonneg P a t)
          (Real.log_nonneg (by linarith))) hL.le
      linarith
  have hint_le := integral_mono_ae hind_int hrhs_int hpt
  rw [integral_add (integrable_const τ) (hg_int.div_const _), integral_const, probReal_univ,
    one_smul, integral_div] at hint_le
  have hmod := div_le_div_of_nonneg_right
    (integral_relativeDiscrepancy_mul_log_le hε hdisc) hL.le
  linarith

private lemma one_sub_abs_sub_one_le_rpow_half {z : ℝ} (hz : 0 ≤ z) :
    1 - |z - 1| ≤ z ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_or_gt z 1 with hle | hgt
  · have habs : |z - 1| = 1 - z := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have hsq : z ≤ Real.sqrt z := by
      have h1 : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz
      have h2 : Real.sqrt z ≤ 1 := Real.sqrt_le_one.2 hle
      nlinarith [Real.sqrt_nonneg z]
    linarith
  · have habs : |z - 1| = z - 1 := abs_of_pos (by linarith)
    have hsq : 1 ≤ Real.sqrt z := Real.one_le_sqrt.2 hgt.le
    linarith

/-- Explicit all-dimension lower bound on $\mathbb{E}_{\nu_d}[Z^{1/2}]$: for
$\varepsilon \in (0, 1)$, $\delta > 0$, $\tau > 0$, nonnegative weights $a_k \ge 0$, and
$\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le \varepsilon \|v_d\|_\Phi$,
$1 - \exp(-I_\delta d) - \tau - \frac{\varepsilon \alpha_d}{L_d} \le
\mathbb{E}_{\nu_d}[Z^{1/2}]$. -/
theorem explicit_lower_bound_integral_rpow_countingRatio {N d : ℕ} {P : Fin N → Fin d → ℝ}
    {a : Fin N → ℝ} {ε δ τ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ) (hτ0 : 0 < τ)
    (ha : ∀ k, 0 ≤ a k) (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    1 - Real.exp (-localizationRate δ * (d : ℝ)) - τ -
        ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d ≤
      ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d := by
  let A : Set (Fin d → ℝ) := typicalVolumeSet d δ
  have hA_meas : MeasurableSet A := measurableSet_typicalVolumeSet d δ
  have hint_z : Integrable (fun t ↦ countingRatio P a t ^ ((1 : ℝ) / 2)) (volumeBiasedMeasure d) :=
    integrable_rpow_half_countingRatio_volumeBiasedMeasure P a
  have hint_one : Integrable (Set.indicator A fun _ ↦ (1 : ℝ)) (volumeBiasedMeasure d) :=
    (integrable_const 1).indicator hA_meas
  have hint_x : Integrable (Set.indicator A (relativeDiscrepancy P a)) (volumeBiasedMeasure d) :=
    (integrable_relativeDiscrepancy_volumeBiasedMeasure P a).indicator hA_meas
  have hpt : ∀ t,
      Set.indicator A (fun _ ↦ (1 : ℝ)) t - Set.indicator A (relativeDiscrepancy P a) t ≤
        countingRatio P a t ^ ((1 : ℝ) / 2) := fun t ↦ by
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, relativeDiscrepancy_def]
      exact one_sub_abs_sub_one_le_rpow_half (countingRatio_nonneg ha t)
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, sub_zero]
      exact Real.rpow_nonneg (countingRatio_nonneg ha t) _
  have hint_le : ∫ t, (Set.indicator A (fun _ ↦ (1 : ℝ)) t -
      Set.indicator A (relativeDiscrepancy P a) t) ∂volumeBiasedMeasure d ≤
      ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d :=
    integral_mono (hint_one.sub hint_x) hint_z hpt
  rw [integral_sub hint_one hint_x, integral_indicator hA_meas, setIntegral_const, smul_eq_mul,
    mul_one] at hint_le
  have hprob := one_sub_exp_le_volumeBiasedMeasure_typicalVolumeSet (d := d) hδ0
  have hloc := integral_indicator_typicalVolumeSet_relativeDiscrepancy_le (δ := δ) hε hτ0 hdisc
  linarith

/-- Linear growth rate $\lim_{d \to \infty} L_d / d = c_0 - \delta$ whenever $\varepsilon > 0$,
$\tau > 0$, and $\delta < c_0$. -/
theorem tendsto_localizationScale_div_atTop {ε δ τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hδ : δ < initialDiscrepancyConst) :
    Tendsto (fun d : ℕ ↦ localizationScale ε δ τ d / (d : ℝ))
      atTop (𝓝 (initialDiscrepancyConst - δ)) := by
  let q : ℕ → ℝ := fun d ↦
    (initialDiscrepancyConst - δ) * (d : ℝ) -
      Real.log (scaledInitialDiscrepancy d) + Real.log (τ / ε)
  have hq_tend : Tendsto (fun d : ℕ ↦ q d / (d : ℝ)) atTop (𝓝 (initialDiscrepancyConst - δ)) := by
    have hbase : Tendsto
        (fun d : ℕ ↦ (initialDiscrepancyConst - δ) -
          Real.log (scaledInitialDiscrepancy d) / (d : ℝ) + Real.log (τ / ε) / (d : ℝ))
        atTop (𝓝 ((initialDiscrepancyConst - δ) - 0 + 0)) :=
      (tendsto_const_nhds.sub tendsto_log_scaledInitialDiscrepancy_div_atTop).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero, add_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp [q]
    rw [add_div, sub_div, mul_div_cancel_right₀ _ hd0]
  have hup_tend : Tendsto (fun d : ℕ ↦ q d / (d : ℝ) + Real.log 2 / (d : ℝ))
      atTop (𝓝 (initialDiscrepancyConst - δ)) := by
    simpa using hq_tend.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hL_eq : ∀ d : ℕ, localizationScale ε δ τ d = Real.log (1 + Real.exp (q d)) := fun d ↦ by
    rw [localizationScale_def]
    congr 2
    dsimp [q]
    rw [Real.exp_add, Real.exp_sub, Real.exp_log (scaledInitialDiscrepancy_pos d),
      Real.exp_log (div_pos hτ hε)]
    field_simp [hε.ne', (scaledInitialDiscrepancy_pos d).ne']
  have hq_pos_ev : ∀ᶠ d : ℕ in atTop, 0 < q d / (d : ℝ) :=
    (tendsto_order.1 hq_tend).1 0 (sub_pos.2 hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq_tend hup_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    rw [hL_eq d]
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    calc q d = Real.log (Real.exp (q d)) := (Real.log_exp (q d)).symm
      _ ≤ Real.log (1 + Real.exp (q d)) := Real.log_le_log (Real.exp_pos _) (by linarith)
  · filter_upwards [eventually_ge_atTop 1, hq_pos_ev] with d hd hqd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    have hq_nn : 0 ≤ q d := by
      have hm := mul_pos hqd hd_pos
      rw [div_mul_cancel₀ _ hd_pos.ne'] at hm
      exact hm.le
    have hexp_ge1 : 1 ≤ Real.exp (q d) := Real.one_le_exp hq_nn
    rw [hL_eq d, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    calc Real.log (1 + Real.exp (q d))
        ≤ Real.log (Real.exp (q d) * 2) :=
          Real.log_le_log (by linarith) (by linarith)
      _ = q d + Real.log 2 := by
          rw [Real.log_mul (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]

/-- Asymptotic ratio limit
$\lim_{d \to \infty} \frac{\varepsilon \alpha_d}{L_d} = \frac{\varepsilon c_0}{c_0 - \delta}$
for $\varepsilon > 0$, $\tau > 0$, and $\delta < c_0$. -/
theorem tendsto_scaledInitialDiscrepancy_div_localizationScale_atTop {ε δ τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hδ : δ < initialDiscrepancyConst) :
    Tendsto (fun d : ℕ ↦ ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d)
      atTop (𝓝 (ε * initialDiscrepancyConst / (initialDiscrepancyConst - δ))) := by
  have hnum : Tendsto (fun d : ℕ ↦ ε * (scaledInitialDiscrepancy d / (d : ℝ)))
      atTop (𝓝 (ε * initialDiscrepancyConst)) :=
    tendsto_scaledInitialDiscrepancy_div_atTop.const_mul ε
  have hden := tendsto_localizationScale_div_atTop hε hτ hδ
  have hquot := hnum.div hden (sub_pos.2 hδ).ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Pi.div_apply]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ hd0]

/-- Uniform dimension-independent fractional-moment lower bound: for $\varepsilon \in (0, 1)$,
$0 < \delta < c_0 (1 - \varepsilon)$, and $0 < \tau < 1 - \frac{\varepsilon c_0}{c_0 - \delta}$,
there exist $b > 0$ and $d_1 \in \mathbb{N}$ (independent of $N$, $\mathcal{P}$, and
$\mathcal{A}$) such that $\mathbb{E}_{\nu_d}[Z^{1/2}] \ge b$ for all $d \ge d_1$ and every
nonnegative-weight rule with $\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le
\varepsilon \|v_d\|_\Phi$. -/
theorem exists_lower_bound_integral_rpow_countingRatio {ε δ τ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ)
    (hδ1 : δ < initialDiscrepancyConst * (1 - ε)) (hτ0 : 0 < τ)
    (hτ1 : τ < 1 - ε * initialDiscrepancyConst / (initialDiscrepancyConst - δ)) :
    ∃ b > 0, ∃ d₁ : ℕ, ∀ d ≥ d₁, ∀ (N : ℕ) (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, 0 ≤ a k) → luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d →
        b ≤ ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d := by
  have hc0_pos : 0 < initialDiscrepancyConst := initialDiscrepancyConst_pos
  have hδ_lt_c0 : δ < initialDiscrepancyConst := by
    nlinarith [hε.1]
  let b_inf : ℝ := 1 - τ - ε * initialDiscrepancyConst / (initialDiscrepancyConst - δ)
  have hb_inf_pos : 0 < b_inf := by dsimp [b_inf]; linarith
  have hexp_tend : Tendsto (fun d : ℕ ↦ Real.exp (-localizationRate δ * (d : ℝ)))
      atTop (𝓝 0) := by
    have hrate : 0 < localizationRate δ := localizationRate_pos hδ0
    have hbot : Tendsto (fun d : ℕ ↦ -localizationRate δ * (d : ℝ)) atTop atBot := by
      have htop : Tendsto (fun d : ℕ ↦ localizationRate δ * (d : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hrate tendsto_natCast_atTop_atTop
      exact (tendsto_neg_atTop_atBot.comp htop).congr fun d ↦ by
        simp only [Function.comp_apply]
        ring
    exact Real.tendsto_exp_atBot.comp hbot
  have hbound_tend : Tendsto
      (fun d : ℕ ↦ 1 - Real.exp (-localizationRate δ * (d : ℝ)) - τ -
        ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d)
      atTop (𝓝 b_inf) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend).sub
      (tendsto_const_nhds (x := τ))).sub
      (tendsto_scaledInitialDiscrepancy_div_localizationScale_atTop hε.1 hτ0 hδ_lt_c0)
    simpa [b_inf] using h
  have hev : ∀ᶠ d : ℕ in atTop,
      b_inf / 2 < 1 - Real.exp (-localizationRate δ * (d : ℝ)) - τ -
        ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d :=
    (tendsto_order.1 hbound_tend).1 (b_inf / 2) (half_lt_self hb_inf_pos)
  obtain ⟨d₁, hd₁⟩ := eventually_atTop.1 hev
  refine ⟨b_inf / 2, half_pos hb_inf_pos, d₁, fun d hd N P a ha hdisc ↦ ?_⟩
  exact (hd₁ d hd).le.trans
    (explicit_lower_bound_integral_rpow_countingRatio hε hδ0 hτ0 ha hdisc)

/-! ### Single-Atom Ratio $Y_{\boldsymbol{x}}$ and One-Dimensional Tensor Contraction -/

/-- Normalized single-node anchored-box indicator
$Y_{\boldsymbol{x}}(\boldsymbol{t}) = \mathbf{1}_{\{\boldsymbol{x} < \boldsymbol{t}\}} /
v_d(\boldsymbol{t})$ on $\{v_d > 0\}$, extended by $0$ where $v_d(\boldsymbol{t}) \le 0$. -/
def atomRatio {d : ℕ} (x t : Fin d → ℝ) : ℝ :=
  if 0 < boxVolume d t then Set.indicator {s | coordLt x s} 1 t / boxVolume d t else 0

theorem atomRatio_def {d : ℕ} (x t : Fin d → ℝ) :
    atomRatio x t =
      if 0 < boxVolume d t then Set.indicator {s | coordLt x s} 1 t / boxVolume d t else 0 := (rfl)

/-- On $\{v_d > 0\}$, `atomRatio x t` equals
`Set.indicator {s | coordLt x s} 1 t / boxVolume d t`. -/
theorem atomRatio_of_pos {d : ℕ} (x : Fin d → ℝ) {t : Fin d → ℝ} (ht : 0 < boxVolume d t) :
    atomRatio x t = Set.indicator {s | coordLt x s} 1 t / boxVolume d t := by
  simp [atomRatio_def, ht]

/-- On $\{v_d \le 0\}$, `atomRatio x t` vanishes. -/
theorem atomRatio_of_nonpos {d : ℕ} (x : Fin d → ℝ) {t : Fin d → ℝ} (ht : boxVolume d t ≤ 0) :
    atomRatio x t = 0 := by
  rw [atomRatio_def]
  split_ifs with h
  · linarith
  · rfl

/-- Nonnegativity of `atomRatio x t`. -/
theorem atomRatio_nonneg {d : ℕ} (x t : Fin d → ℝ) : 0 ≤ atomRatio x t := by
  rw [atomRatio_def]
  split_ifs with ht
  · exact div_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t) ht.le
  · exact le_rfl

/-- Borel measurability of `atomRatio x` on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_atomRatio {d : ℕ} (x : Fin d → ℝ) : Measurable (atomRatio x) := by
  rw [show atomRatio x =
      fun t ↦ if 0 < boxVolume d t then Set.indicator {s | coordLt x s} 1 t / boxVolume d t else 0
      from funext (atomRatio_def x)]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_boxVolume d))
    ((measurable_const.indicator (measurableSet_coordLt x)).div (measurable_boxVolume d))
    measurable_const

/-- Coordinate fractional-moment contraction constant $R = \sqrt{4\sqrt{3} - 6}$. -/
def contractionConst : ℝ := Real.sqrt (4 * Real.sqrt 3 - 6)

theorem contractionConst_def : contractionConst = Real.sqrt (4 * Real.sqrt 3 - 6) := (rfl)

private lemma four_mul_sqrt_three_sub_six_pos : 0 < 4 * Real.sqrt 3 - 6 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- Exact square $R^2 = 4\sqrt{3} - 6$. -/
theorem contractionConst_sq : contractionConst ^ 2 = 4 * Real.sqrt 3 - 6 := by
  rw [contractionConst_def]
  exact Real.sq_sqrt four_mul_sqrt_three_sub_six_pos.le

/-- Strict positivity $0 < R$ of `contractionConst`. -/
theorem contractionConst_pos : 0 < contractionConst := by
  rw [contractionConst_def]
  exact Real.sqrt_pos.2 four_mul_sqrt_three_sub_six_pos

/-- Nonnegativity $0 \le R$ of `contractionConst`. -/
theorem contractionConst_nonneg : 0 ≤ contractionConst := contractionConst_pos.le

/-- Strict contraction $R < 1$. -/
theorem contractionConst_lt_one : contractionConst < 1 := by
  rw [contractionConst_def]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : 4 * Real.sqrt 3 - 6 < 1 := by nlinarith [Real.sqrt_nonneg 3]
  exact (Real.sqrt_lt_sqrt four_mul_sqrt_three_sub_six_pos.le hlt).trans_eq Real.sqrt_one

/-- Rationalized reciprocal square $(R^2)^{-1} = \frac{3 + 2\sqrt{3}}{6}$. -/
theorem inv_contractionConst_sq :
    (contractionConst ^ 2)⁻¹ = (3 + 2 * Real.sqrt 3) / 6 := by
  rw [contractionConst_sq]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine inv_eq_of_mul_eq_one_right ?_
  nlinarith

/-- Sharp one-dimensional fractional-moment contraction inequality: for every $x \in [0, 1]$,
$\frac{4}{3} (1 - x^{3 / 2}) \le R (2 (1 - x))^{1 / 2}$. -/
theorem one_dim_contraction_ineq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 / 3 * (1 - x ^ ((3 : ℝ) / 2)) ≤ contractionConst * (2 * (1 - x)) ^ ((1 : ℝ) / 2) := by
  set u : ℝ := Real.sqrt x
  set s : ℝ := Real.sqrt 3
  have hu0 : 0 ≤ u := Real.sqrt_nonneg x
  have hu1 : u ≤ 1 := Real.sqrt_le_one.2 hx1
  have hu2 : u ^ 2 = x := Real.sq_sqrt hx0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx32 : x ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [← hu2, ← Real.rpow_two u, ← Real.rpow_mul hu0,
      show (2 : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hlhs_nn : 0 ≤ 4 / 3 * (1 - u ^ 3) := by
    have hpow : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    linarith
  have hrhs_nn : 0 ≤ contractionConst * (2 * (1 - x)) ^ ((1 : ℝ) / 2) :=
    mul_nonneg contractionConst_nonneg (Real.rpow_nonneg (by linarith) _)
  rw [hx32]
  have hsq_le : (4 / 3 * (1 - u ^ 3)) ^ 2 ≤
      (contractionConst * (2 * (1 - x)) ^ ((1 : ℝ) / 2)) ^ 2 := by
    have hrhs_sq : (contractionConst * (2 * (1 - x)) ^ ((1 : ℝ) / 2)) ^ 2 =
        (4 * s - 6) * (2 * (1 - u ^ 2)) := by
      rw [mul_pow, contractionConst_sq, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (by linarith : 0 ≤ 2 * (1 - x)), hu2]
    rw [hrhs_sq]
    have hpoly : (36 * s - 54) * (1 + u) - 8 * (1 - u) * (1 + u + u ^ 2) ^ 2 =
        (2 * u + 1 - s) ^ 2 * (2 * u ^ 3 + 2 * s * u ^ 2 + (6 - s) * u + (5 * s - 8)) -
          (s ^ 2 - 3) * (-6 * u ^ 3 + 2 * s * u ^ 2 - (12 + s) * u + (5 * s - 8 - 10)) := by ring
    have h5s : 0 < 5 * s - 8 := by nlinarith
    have h6s : 0 < 6 - s := by nlinarith
    have hQ : 0 < 2 * u ^ 3 + 2 * s * u ^ 2 + (6 - s) * u + (5 * s - 8) := by
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
      have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
      have hsu2 : 0 ≤ s * u ^ 2 := mul_nonneg hs0 hu2_nn
      have h6su : 0 ≤ (6 - s) * u := mul_nonneg h6s.le hu0
      linarith
    have hcore_nn : 0 ≤ (36 * s - 54) * (1 + u) - 8 * (1 - u) * (1 + u + u ^ 2) ^ 2 := by
      rw [hpoly, hs2, sub_self, zero_mul, sub_zero]
      exact mul_nonneg (sq_nonneg _) hQ.le
    have hdiff : (4 * s - 6) * (2 * (1 - u ^ 2)) - (4 / 3 * (1 - u ^ 3)) ^ 2 =
        2 / 9 * (1 - u) * ((36 * s - 54) * (1 + u) - 8 * (1 - u) * (1 + u + u ^ 2) ^ 2) := by
      ring
    have hprod_nn : 0 ≤ 2 / 9 * (1 - u) *
        ((36 * s - 54) * (1 + u) - 8 * (1 - u) * (1 + u + u ^ 2) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hcore_nn
    linarith
  nlinarith

/-- Sharpness of `contractionConst`: at $x = (2 - \sqrt{3}) / 2 \in (0, 1)$, equality holds in
`one_dim_contraction_ineq`. -/
theorem one_dim_contraction_eq :
    (2 - Real.sqrt 3) / 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      4 / 3 * (1 - ((2 - Real.sqrt 3) / 2) ^ ((3 : ℝ) / 2)) =
        contractionConst * (2 * (1 - (2 - Real.sqrt 3) / 2)) ^ ((1 : ℝ) / 2) := by
  set s : ℝ := Real.sqrt 3
  set x : ℝ := (2 - s) / 2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_gt1 : 1 < s := by nlinarith
  have hs_lt2 : s < 2 := by nlinarith
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  refine ⟨hx_mem, ?_⟩
  set u : ℝ := (s - 1) / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu2 : u ^ 2 = x := by dsimp [u, x]; nlinarith
  have hx32 : x ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [← hu2, ← Real.rpow_two u, ← Real.rpow_mul hu0,
      show (2 : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hlhs_nn : 0 ≤ 4 / 3 * (1 - x ^ ((3 : ℝ) / 2)) := by
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
    rw [hx32]
    linarith
  have hrhs_nn : 0 ≤ contractionConst * (2 * (1 - x)) ^ ((1 : ℝ) / 2) :=
    mul_nonneg contractionConst_nonneg (Real.rpow_nonneg (by linarith [hx_mem.2]) _)
  have hsq_eq : (4 / 3 * (1 - x ^ ((3 : ℝ) / 2))) ^ 2 =
      (contractionConst * (2 * (1 - x)) ^ ((1 : ℝ) / 2)) ^ 2 := by
    have hrhs : (contractionConst * (2 * (1 - x)) ^ ((1 : ℝ) / 2)) ^ 2 =
        (4 * s - 6) * (2 * (1 - x)) := by
      rw [mul_pow, contractionConst_sq, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (by linarith [hx_mem.2] : 0 ≤ 2 * (1 - x))]
    have hu3_eq : u ^ 3 = (3 * s - 5) / 4 := by
      calc u ^ 3 = u * u ^ 2 := by ring
        _ = (s - 1) / 2 * ((2 - s) / 2) := by rw [hu2]
        _ = (3 * s - 2 - s ^ 2) / 4 := by ring
        _ = (3 * s - 5) / 4 := by rw [hs2]; ring
    rw [hx32, hu3_eq, hrhs]
    dsimp [x]
    nlinarith [hs2]
  nlinarith

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma indicator_coordLt_eq_prod {d : ℕ} (x t : Fin d → ℝ) :
    Set.indicator {s | coordLt x s} (1 : (Fin d → ℝ) → ℝ) t =
      ∏ j : Fin d, Set.indicator (Set.Ioi (x j)) (fun _ : ℝ ↦ (1 : ℝ)) (t j) := by
  by_cases h : t ∈ {s | coordLt x s}
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    have hall : ∀ j : Fin d, t j ∈ Set.Ioi (x j) := fun j ↦ (coordLt_iff.1 h) j
    symm
    exact Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hall j) _
  · rw [Set.indicator_of_notMem h]
    have hex : ∃ j : Fin d, t j ∉ Set.Ioi (x j) := by
      rw [Set.mem_ofPred_eq, coordLt_iff] at h
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, not_lt.2 hj⟩
    obtain ⟨j, hj⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

private lemma ae_atomRatio_eq_prod {d : ℕ} (x : Fin d → ℝ) :
    atomRatio x =ᵐ[volumeBiasedMeasure d]
      fun t : Fin d → ℝ ↦ ∏ j : Fin d, Set.indicator (Set.Ioi (x j)) (fun s : ℝ ↦ s⁻¹) (t j) := by
  filter_upwards [ae_coord_pos_volumeBiasedMeasure d] with t ht
  have hv_pos : 0 < boxVolume d t := by
    rw [boxVolume_def]
    exact Finset.prod_pos fun j _ ↦ (ht j).1
  rw [atomRatio_of_pos x hv_pos, indicator_coordLt_eq_prod, boxVolume_def,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : t j ∈ Set.Ioi (x j)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_div]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_div]

private lemma ae_rpow_half_atomRatio_eq_prod {d : ℕ} (x : Fin d → ℝ) :
    (fun t ↦ atomRatio x t ^ ((1 : ℝ) / 2)) =ᵐ[volumeBiasedMeasure d]
      fun t : Fin d → ℝ ↦
        ∏ j : Fin d, Set.indicator (Set.Ioi (x j)) (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (t j) := by
  filter_upwards [ae_coord_pos_volumeBiasedMeasure d, ae_atomRatio_eq_prod x] with t ht hprod
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ Set.indicator (Set.Ioi (x j)) (fun s : ℝ ↦ s⁻¹) (t j) := fun j _ ↦ by
    by_cases h : t j ∈ Set.Ioi (x j)
    · rw [Set.indicator_of_mem h]
      exact inv_nonneg.2 (ht j).1.le
    · rw [Set.indicator_of_notMem h]
  rw [hprod, prod_rpow_of_nonneg Finset.univ hnn]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : t j ∈ Set.Ioi (x j)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Real.inv_rpow (ht j).1.le,
      ← Real.sqrt_eq_rpow]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Real.zero_rpow (by norm_num)]

/-- Integrability of `atomRatio x` under `volumeBiasedMeasure d`. -/
theorem integrable_atomRatio_volumeBiasedMeasure {d : ℕ} (x : Fin d → ℝ) :
    Integrable (atomRatio x) (volumeBiasedMeasure d) := by
  refine ( ?_ : Integrable
    (fun t : Fin d → ℝ ↦ ∏ j : Fin d, Set.indicator (Set.Ioi (x j)) (fun s : ℝ ↦ s⁻¹) (t j))
    (volumeBiasedMeasure d)).congr (ae_atomRatio_eq_prod x).symm
  rw [volumeBiasedMeasure_def]
  exact Integrable.fintype_prod fun j ↦ integrable_indicator_Ioi_inv_biasedCoordMeasure (x j)

/-- Exact volume-biased expectation
$\mathbb{E}_{\nu_d}[Y_{\boldsymbol{x}}] = \prod_{j=1}^d 2(1 - x_j)$ for
$\boldsymbol{x} \in [0, 1]^d$. -/
theorem integral_atomRatio_volumeBiasedMeasure {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ∫ t, atomRatio x t ∂volumeBiasedMeasure d = ∏ j : Fin d, (2 * (1 - x j)) := by
  rw [integral_congr_ae (ae_atomRatio_eq_prod x), volumeBiasedMeasure_def,
    MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun j : Fin d ↦ Set.indicator (Set.Ioi (x j)) (fun s : ℝ ↦ s⁻¹))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hxj := mem_unitCube.1 hx j
  exact integral_indicator_Ioi_inv_biasedCoordMeasure hxj.1 hxj.2

/-- Integrability of $\boldsymbol{t} \mapsto Y_{\boldsymbol{x}}(\boldsymbol{t})^{1/2}$ under
`volumeBiasedMeasure d`. -/
theorem integrable_rpow_half_atomRatio_volumeBiasedMeasure {d : ℕ} (x : Fin d → ℝ) :
    Integrable (fun t ↦ atomRatio x t ^ ((1 : ℝ) / 2)) (volumeBiasedMeasure d) := by
  refine ( ?_ : Integrable
    (fun t : Fin d → ℝ ↦
      ∏ j : Fin d, Set.indicator (Set.Ioi (x j)) (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (t j))
    (volumeBiasedMeasure d)).congr (ae_rpow_half_atomRatio_eq_prod x).symm
  rw [volumeBiasedMeasure_def]
  exact Integrable.fintype_prod fun j ↦ integrable_indicator_Ioi_inv_sqrt_biasedCoordMeasure (x j)

/-- Exact volume-biased fractional expectation
$\mathbb{E}_{\nu_d}[Y_{\boldsymbol{x}}^{1/2}] = \prod_{j=1}^d \frac{4}{3}(1 - x_j^{3/2})$ for
$\boldsymbol{x} \in [0, 1]^d$. -/
theorem integral_rpow_half_atomRatio_volumeBiasedMeasure {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) :
    ∫ t, atomRatio x t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d =
      ∏ j : Fin d, (4 / 3 * (1 - (x j) ^ ((3 : ℝ) / 2))) := by
  rw [integral_congr_ae (ae_rpow_half_atomRatio_eq_prod x), volumeBiasedMeasure_def,
    MeasureTheory.integral_fin_nat_prod_eq_prod
      (fun j : Fin d ↦ Set.indicator (Set.Ioi (x j)) (fun s : ℝ ↦ (Real.sqrt s)⁻¹))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hxj := mem_unitCube.1 hx j
  exact integral_indicator_Ioi_inv_sqrt_biasedCoordMeasure hxj.1 hxj.2

/-- Tensorized single-atom fractional-moment contraction: for every
$\boldsymbol{x} \in [0, 1]^d$,
$\mathbb{E}_{\nu_d}[Y_{\boldsymbol{x}}^{1/2}] \le R^d
(\mathbb{E}_{\nu_d}[Y_{\boldsymbol{x}}])^{1/2}$. -/
theorem integral_rpow_atomRatio_le {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ∫ t, atomRatio x t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d ≤
      contractionConst ^ d * (∫ t, atomRatio x t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2) := by
  rw [integral_rpow_half_atomRatio_volumeBiasedMeasure hx,
    integral_atomRatio_volumeBiasedMeasure hx]
  have hprod_le : ∏ j : Fin d, (4 / 3 * (1 - (x j) ^ ((3 : ℝ) / 2))) ≤
      ∏ j : Fin d, (contractionConst * (2 * (1 - x j)) ^ ((1 : ℝ) / 2)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hxj := mem_unitCube.1 hx j
      have hpow : (x j) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hxj.1 hxj.2 (by norm_num)
      linarith
    · have hxj := mem_unitCube.1 hx j
      exact one_dim_contraction_ineq hxj.1 hxj.2
  refine hprod_le.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← prod_rpow_of_nonneg Finset.univ
      (fun j _ ↦ by linarith [(mem_unitCube.1 hx j).2] : ∀ j ∈ Finset.univ, 0 ≤ 2 * (1 - x j))]

/-! ### Concave Power Subadditivity, Positive-Mixture Estimate, and Node-Count Lower Bounds -/

/-- Subadditivity $\left(\sum_{k=1}^N z_k\right)^\theta \le \sum_{k=1}^N z_k^\theta$ for
$\theta \in (0, 1)$ and $z_k \ge 0$. -/
theorem rpow_sum_le_sum_rpow {N : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : Fin N → ℝ}
    (hz : ∀ k, 0 ≤ z k) :
    (∑ k : Fin N, z k) ^ θ ≤ ∑ k : Fin N, z k ^ θ := by
  have hgen : ∀ s : Finset (Fin N), (∑ k ∈ s, z k) ^ θ ≤ ∑ k ∈ s, z k ^ θ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hθ.1.ne']
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Real.rpow_add_le_add_rpow (hz a) (Finset.sum_nonneg fun k _ ↦ hz k)
        hθ.1.le hθ.2.le).trans (add_le_add_right ih _)
  exact hgen Finset.univ

/-- Concave-Jensen reverse power bound
$\sum_{k=1}^N z_k^\theta \le N^{1 - \theta} \left(\sum_{k=1}^N z_k\right)^\theta$ for
$\theta \in (0, 1)$ and $z_k \ge 0$. -/
theorem sum_rpow_le_card_rpow_mul_rpow_sum {N : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {z : Fin N → ℝ} (hz : ∀ k, 0 ≤ z k) :
    ∑ k : Fin N, z k ^ θ ≤ (N : ℝ) ^ (1 - θ) * (∑ k : Fin N, z k) ^ θ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Real.zero_rpow hθ.1.ne']
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hp : 1 ≤ 1 / θ := (one_le_div hθ.1).2 hθ.2.le
  let w : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w k := fun _ _ ↦ by dsimp [w]; positivity
  have hw_sum : ∑ k ∈ (Finset.univ : Finset (Fin N)), w k = 1 := by
    dsimp [w]
    simp [hN_pos.ne']
  have hzθ_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ z k ^ θ :=
    fun k _ ↦ Real.rpow_nonneg (hz k) θ
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun k ↦ z k ^ θ)
    hw_nn hw_sum hzθ_nn hp
  have hrhs_simp : ∑ k : Fin N, w k * (z k ^ θ) ^ (1 / θ) = (1 / (N : ℝ)) * ∑ k : Fin N, z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [w]
    rw [← Real.rpow_mul (hz k), mul_one_div_cancel hθ.1.ne', Real.rpow_one]
  have hlhs_simp : ∑ k : Fin N, w k * z k ^ θ = (1 / (N : ℝ)) * ∑ k : Fin N, z k ^ θ := by
    dsimp [w]
    rw [Finset.mul_sum]
  rw [hlhs_simp, hrhs_simp] at hjensen
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hzθ_nn k
      (Finset.mem_univ k))) _) hjensen hθ.1.le
  rw [← Real.rpow_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
    Real.rpow_nonneg (hz k) θ)), one_div_mul_cancel hθ.1.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun k _ ↦ hz k)] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hN_pos.le
  rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul, ← mul_assoc] at hmul
  refine hmul.trans_eq ?_
  congr 1
  rw [one_div, Real.inv_rpow hN_pos.le, ← div_eq_mul_inv,
    ← Real.rpow_one_sub' hN_pos.le (by linarith [hθ.2])]

/-- Pointwise mixture decomposition $Z(\boldsymbol{t}) = \sum_{k=1}^N a_k
Y_{\boldsymbol{x}_k}(\boldsymbol{t})$. -/
theorem countingRatio_eq_sum_atomRatio {N d : ℕ} (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ)
    (t : Fin d → ℝ) :
    countingRatio P a t = ∑ k : Fin N, a k * atomRatio (P k) t := by
  by_cases ht : 0 < boxVolume d t
  · rw [countingRatio_of_pos P a ht, weightedCount_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [atomRatio_of_pos (P k) ht]
    by_cases hmem : t ∈ {s | coordLt (P k) s}
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply]
      ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_div, mul_zero]
  · push Not at ht
    rw [countingRatio_of_nonpos P a ht]
    symm
    exact Finset.sum_eq_zero fun k _ ↦ by rw [atomRatio_of_nonpos (P k) ht, mul_zero]

/-- Positive-mixture fractional-moment bound: for nodes $\boldsymbol{x}_k \in [0, 1]^d$ and
nonnegative weights $a_k \ge 0$,
$\mathbb{E}_{\nu_d}[Z^{1/2}] \le R^d N^{1/2} (\mathbb{E}_{\nu_d}[Z])^{1/2}$. -/
theorem integral_rpow_countingRatio_le {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) (ha : ∀ k, 0 ≤ a k) :
    ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d ≤
      contractionConst ^ d * (N : ℝ) ^ ((1 : ℝ) / 2) *
        (∫ t, countingRatio P a t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2) := by
  have hθ : ((1 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpt : ∀ t, countingRatio P a t ^ ((1 : ℝ) / 2) ≤
      ∑ k : Fin N, a k ^ ((1 : ℝ) / 2) * atomRatio (P k) t ^ ((1 : ℝ) / 2) := fun t ↦ by
    rw [countingRatio_eq_sum_atomRatio P a t]
    refine (rpow_sum_le_sum_rpow hθ
      (fun k ↦ mul_nonneg (ha k) (atomRatio_nonneg (P k) t))).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Real.mul_rpow (ha k) (atomRatio_nonneg (P k) t)
  have hint_sum : Integrable
      (fun t ↦ ∑ k : Fin N, a k ^ ((1 : ℝ) / 2) * atomRatio (P k) t ^ ((1 : ℝ) / 2))
      (volumeBiasedMeasure d) :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_rpow_half_atomRatio_volumeBiasedMeasure (P k)).const_mul _
  have hstep1 : ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d ≤
      ∑ k : Fin N, a k ^ ((1 : ℝ) / 2) *
        ∫ t, atomRatio (P k) t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d := by
    refine (integral_mono (integrable_rpow_half_countingRatio_volumeBiasedMeasure P a)
      hint_sum hpt).trans_eq ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (integrable_rpow_half_atomRatio_volumeBiasedMeasure (P k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hstep2 : ∑ k : Fin N, a k ^ ((1 : ℝ) / 2) *
        ∫ t, atomRatio (P k) t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d ≤
      contractionConst ^ d *
        ∑ k : Fin N, (a k * ∫ t, atomRatio (P k) t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := mul_le_mul_of_nonneg_left (integral_rpow_atomRatio_le (hP k))
      (Real.rpow_nonneg (ha k) ((1 : ℝ) / 2))
    refine hk.trans_eq ?_
    rw [Real.mul_rpow (ha k) (integral_nonneg fun t ↦ atomRatio_nonneg (P k) t)]
    ring
  have hsum_z : ∫ t, countingRatio P a t ∂volumeBiasedMeasure d =
      ∑ k : Fin N, a k * ∫ t, atomRatio (P k) t ∂volumeBiasedMeasure d := by
    have hfun : countingRatio P a = fun t ↦ ∑ k : Fin N, a k * atomRatio (P k) t :=
      funext (countingRatio_eq_sum_atomRatio P a)
    rw [hfun, integral_finsetSum Finset.univ fun k _ ↦
      (integrable_atomRatio_volumeBiasedMeasure (P k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hstep3 : ∑ k : Fin N,
        (a k * ∫ t, atomRatio (P k) t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2) ≤
      (N : ℝ) ^ ((1 : ℝ) / 2) *
        (∫ t, countingRatio P a t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2) := by
    have hj := sum_rpow_le_card_rpow_mul_rpow_sum hθ
      (fun k : Fin N ↦ mul_nonneg (ha k)
        (integral_nonneg (μ := volumeBiasedMeasure d) fun t ↦ atomRatio_nonneg (P k) t))
    rw [show (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 by norm_num, ← hsum_z] at hj
    exact hj
  calc ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d
      ≤ contractionConst ^ d *
          ∑ k : Fin N,
            (a k * ∫ t, atomRatio (P k) t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2) :=
        hstep1.trans hstep2
    _ ≤ contractionConst ^ d * ((N : ℝ) ^ ((1 : ℝ) / 2) *
          (∫ t, countingRatio P a t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hstep3 (pow_nonneg contractionConst_nonneg d)
    _ = contractionConst ^ d * (N : ℝ) ^ ((1 : ℝ) / 2) *
          (∫ t, countingRatio P a t ∂volumeBiasedMeasure d) ^ ((1 : ℝ) / 2) := by ring

/-- Any quadrature rule reducing the $L\log L$-Luxemburg discrepancy below an
$\varepsilon$-fraction of the initial discrepancy ($\varepsilon < 1$) must use at least one
node ($1 \le N$). -/
theorem pos_of_luxemburgDiscrepancy_le {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    {ε : ℝ} (hε : ε < 1) (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    1 ≤ N := by
  by_contra hN
  have hN0 : N = 0 := by omega
  subst hN0
  have heq : luxemburgDiscrepancy P a = initialDiscrepancy d := by
    rw [luxemburgDiscrepancy_def,
      show discrepancyFun P a = -boxVolume d from funext fun t ↦ discrepancyFun_zero P a t,
      llogLNorm_neg, initialDiscrepancy_def]
  rw [heq] at hdisc
  have hpos : 0 < initialDiscrepancy d := initialDiscrepancy_pos d
  nlinarith

/-- Moment-to-cardinality bridge: under $\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le
\varepsilon \|v_d\|_\Phi$ ($\varepsilon \in (0, 1)$, $\boldsymbol{x}_k \in [0, 1]^d$,
$a_k \ge 0$),
$(\mathbb{E}_{\nu_d}[Z^{1/2}])^2 (1 + \kappa \varepsilon \alpha_d)^{-1} (R^2)^{-d} \le N$. -/
theorem sq_integral_rpow_countingRatio_mul_le_natCast {N d : ℕ} {P : Fin N → Fin d → ℝ}
    {a : Fin N → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hP : ∀ k, P k ∈ unitCube d) (ha : ∀ k, 0 ≤ a k)
    (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    (∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d) ^ 2 *
        (1 + kappa * ε * scaledInitialDiscrepancy d)⁻¹ * (contractionConst ^ 2)⁻¹ ^ d ≤
      (N : ℝ) := by
  have hm_nn : 0 ≤ ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (countingRatio_nonneg ha t) _
  have hEZ_nn : 0 ≤ ∫ t, countingRatio P a t ∂volumeBiasedMeasure d :=
    integral_nonneg fun t ↦ countingRatio_nonneg ha t
  have h1_pos : 0 < 1 + kappa * ε * scaledInitialDiscrepancy d :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg kappa_nonneg hε.1.le) (scaledInitialDiscrepancy_nonneg d))
  have hEZ_le := integral_countingRatio_le hdisc
  have hupper : ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d ≤
      contractionConst ^ d * (N : ℝ) ^ ((1 : ℝ) / 2) *
        (1 + kappa * ε * scaledInitialDiscrepancy d) ^ ((1 : ℝ) / 2) := by
    refine (integral_rpow_countingRatio_le hP ha).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hEZ_nn hEZ_le (by norm_num))
      (mul_nonneg (pow_nonneg contractionConst_nonneg d) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hsq : (∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d) ^ 2 ≤
      (contractionConst ^ 2) ^ d * (N : ℝ) * (1 + kappa * ε * scaledInitialDiscrepancy d) := by
    have hpow := pow_le_pow_left₀ hm_nn hupper 2
    refine hpow.trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_mul, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Nat.cast_nonneg N), ← Real.sqrt_eq_rpow, Real.sq_sqrt h1_pos.le]
  have hR2_pos : 0 < (contractionConst ^ 2) ^ d := pow_pos (sq_pos_of_pos contractionConst_pos) d
  calc (∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d) ^ 2 *
          (1 + kappa * ε * scaledInitialDiscrepancy d)⁻¹ * (contractionConst ^ 2)⁻¹ ^ d
      ≤ ((contractionConst ^ 2) ^ d * (N : ℝ) * (1 + kappa * ε * scaledInitialDiscrepancy d)) *
          (1 + kappa * ε * scaledInitialDiscrepancy d)⁻¹ * (contractionConst ^ 2)⁻¹ ^ d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 h1_pos.le))
          (pow_nonneg (inv_nonneg.2 (sq_nonneg _)) d)
    _ = (N : ℝ) := by
        rw [inv_pow, mul_inv_cancel_right₀ h1_pos.ne', mul_comm ((contractionConst ^ 2) ^ d),
          mul_inv_cancel_right₀ hR2_pos.ne']

/-- Explicit all-dimension node-count lower bound for nonnegative-weight quadrature rules on
$[0, 1]^d$ satisfying $\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le \varepsilon \|v_d\|_\Phi$. -/
theorem explicit_node_count_lower_bound {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    {ε δ τ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ) (hτ0 : 0 < τ)
    (hP : ∀ k, P k ∈ unitCube d) (ha : ∀ k, 0 ≤ a k)
    (hdisc : luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d) :
    (max (1 - Real.exp (-localizationRate δ * (d : ℝ)) - τ -
        ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d) 0) ^ 2 *
        (1 + kappa * ε * scaledInitialDiscrepancy d)⁻¹ *
        ((3 + 2 * Real.sqrt 3) / 6) ^ d ≤ (N : ℝ) := by
  have hm_nn : 0 ≤ ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (countingRatio_nonneg ha t) _
  have hmax_le : max (1 - Real.exp (-localizationRate δ * (d : ℝ)) - τ -
        ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d) 0 ≤
      ∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d :=
    max_le (explicit_lower_bound_integral_rpow_countingRatio hε hδ0 hτ0 ha hdisc) hm_nn
  have hsq_le : (max (1 - Real.exp (-localizationRate δ * (d : ℝ)) - τ -
        ε * scaledInitialDiscrepancy d / localizationScale ε δ τ d) 0) ^ 2 ≤
      (∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
  have h1_pos : 0 < 1 + kappa * ε * scaledInitialDiscrepancy d :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg kappa_nonneg hε.1.le) (scaledInitialDiscrepancy_nonneg d))
  rw [← inv_contractionConst_sq]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.2 h1_pos.le))
    (pow_nonneg (inv_nonneg.2 (sq_nonneg _)) d)).trans
    (sq_integral_rpow_countingRatio_mul_le_natCast hε hP ha hdisc)

/-- Explicit rule bound $N \ge b^2 (1 + \kappa \varepsilon \alpha_d)^{-1} R^{-2 d}$ for all
$d \ge d_1$ under the localization parameter conditions. -/
theorem exists_explicit_node_count_lower_bound {ε δ τ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ0 : 0 < δ)
    (hδ1 : δ < initialDiscrepancyConst * (1 - ε)) (hτ0 : 0 < τ)
    (hτ1 : τ < 1 - ε * initialDiscrepancyConst / (initialDiscrepancyConst - δ)) :
    ∃ b > 0, ∃ d₁ : ℕ, ∀ d ≥ d₁, ∀ (N : ℕ) (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, P k ∈ unitCube d) → (∀ k, 0 ≤ a k) →
        luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d →
          b ^ 2 * (1 + kappa * ε * scaledInitialDiscrepancy d)⁻¹ *
            (contractionConst ^ 2)⁻¹ ^ d ≤ (N : ℝ) := by
  obtain ⟨b, hb, d₁, hd₁⟩ := exists_lower_bound_integral_rpow_countingRatio hε hδ0 hδ1 hτ0 hτ1
  refine ⟨b, hb, d₁, fun d hd N P a hP ha hdisc ↦ ?_⟩
  have hsq : b ^ 2 ≤ (∫ t, countingRatio P a t ^ ((1 : ℝ) / 2) ∂volumeBiasedMeasure d) ^ 2 :=
    pow_le_pow_left₀ hb.le (hd₁ d hd N P a ha hdisc) 2
  have h1_pos : 0 < 1 + kappa * ε * scaledInitialDiscrepancy d :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg kappa_nonneg hε.1.le) (scaledInitialDiscrepancy_nonneg d))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 h1_pos.le))
    (pow_nonneg (inv_nonneg.2 (sq_nonneg _)) d)).trans
    (sq_integral_rpow_countingRatio_mul_le_natCast hε hP ha hdisc)

/-- Exponential node-count lower bound for nonnegative-weight quadrature rules: for every
$\varepsilon \in (0, 1)$, there exist $c > 0$ and $d_0 \in \mathbb{N}$ ($1 \le d_0$) such that for
every $d \ge d_0$, every $N \in \mathbb{N}$, every $N$-point set $\mathcal{P}$ in $[0, 1]^d$, and
every nonnegative weight vector $\mathcal{A}$, if
$\|\Delta_{\mathcal{P}, \mathcal{A}}\|_\Phi \le \varepsilon \|v_d\|_\Phi$, then
$\frac{c}{d} \left(\frac{3 + 2\sqrt{3}}{6}\right)^d \le N$. -/
theorem exists_node_count_lower_bound {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ d ≥ d₀, ∀ (N : ℕ) (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
        (∀ k, P k ∈ unitCube d) → (∀ k, 0 ≤ a k) →
          luxemburgDiscrepancy P a ≤ ε * initialDiscrepancy d →
            c / (d : ℝ) * ((3 + 2 * Real.sqrt 3) / 6) ^ d ≤ (N : ℝ) := by
  have hc0_pos : 0 < initialDiscrepancyConst := initialDiscrepancyConst_pos
  set δ : ℝ := initialDiscrepancyConst * (1 - ε) / 2
  have hδ0 : 0 < δ := by
    dsimp [δ]
    exact div_pos (mul_pos hc0_pos (sub_pos.2 hε.2)) two_pos
  have hδ1 : δ < initialDiscrepancyConst * (1 - ε) :=
    half_lt_self (mul_pos hc0_pos (sub_pos.2 hε.2))
  have hc0_sub_pos : 0 < initialDiscrepancyConst - δ := by
    dsimp [δ]
    nlinarith [hε.1]
  have htau_bound_pos : 0 < 1 - ε * initialDiscrepancyConst / (initialDiscrepancyConst - δ) := by
    rw [sub_pos, div_lt_one hc0_sub_pos]
    dsimp [δ]
    nlinarith [hε.2]
  set τ : ℝ := (1 - ε * initialDiscrepancyConst / (initialDiscrepancyConst - δ)) / 2
  have hτ0 : 0 < τ := half_pos htau_bound_pos
  have hτ1 : τ < 1 - ε * initialDiscrepancyConst / (initialDiscrepancyConst - δ) :=
    half_lt_self htau_bound_pos
  obtain ⟨b, hb, d₁, hd₁⟩ := exists_explicit_node_count_lower_bound hε hδ0 hδ1 hτ0 hτ1
  have had_ev : ∀ᶠ d : ℕ in atTop,
      scaledInitialDiscrepancy d / (d : ℝ) < 2 * initialDiscrepancyConst :=
    (tendsto_order.1 tendsto_scaledInitialDiscrepancy_div_atTop).2
      (2 * initialDiscrepancyConst) (by linarith)
  obtain ⟨d₂, hd₂⟩ := eventually_atTop.1 had_ev
  set c : ℝ := b ^ 2 * (1 + 2 * kappa * ε * initialDiscrepancyConst)⁻¹
  have hden_c_pos : 0 < 1 + 2 * kappa * ε * initialDiscrepancyConst := by
    have hkε : 0 ≤ 2 * kappa * ε * initialDiscrepancyConst :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two kappa_nonneg) hε.1.le) hc0_pos.le
    linarith
  have hc_pos : 0 < c := mul_pos (sq_pos_of_pos hb) (inv_pos.2 hden_c_pos)
  set d₀ : ℕ := max 1 (max d₁ d₂)
  refine ⟨c, hc_pos, d₀, le_max_left 1 _, fun d hd N P a hP ha hdisc ↦ ?_⟩
  have hd_ge1 : 1 ≤ d := (le_max_left 1 _).trans hd
  have hd_ge_d1 : d₁ ≤ d := (le_max_left d₁ d₂).trans ((le_max_right 1 _).trans hd)
  have hd_ge_d2 : d₂ ≤ d := (le_max_right d₁ d₂).trans ((le_max_right 1 _).trans hd)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd_one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd_ge1
  have had_le : scaledInitialDiscrepancy d ≤ 2 * initialDiscrepancyConst * (d : ℝ) :=
    (div_le_iff₀ hd_pos).1 (hd₂ d hd_ge_d2).le
  have h1_pos : 0 < 1 + kappa * ε * scaledInitialDiscrepancy d :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg kappa_nonneg hε.1.le) (scaledInitialDiscrepancy_nonneg d))
  have hlin_le : 1 + kappa * ε * scaledInitialDiscrepancy d ≤
      (1 + 2 * kappa * ε * initialDiscrepancyConst) * (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left had_le (mul_nonneg kappa_nonneg hε.1.le)
    nlinarith
  have hinv_ge : ((1 + 2 * kappa * ε * initialDiscrepancyConst) * (d : ℝ))⁻¹ ≤
      (1 + kappa * ε * scaledInitialDiscrepancy d)⁻¹ :=
    inv_anti₀ h1_pos hlin_le
  have hexp_bound := hd₁ d hd_ge_d1 N P a hP ha hdisc
  rw [inv_contractionConst_sq] at hexp_bound
  have hbase_pos : 0 ≤ ((3 + 2 * Real.sqrt 3) / 6) ^ d := by
    rw [← inv_contractionConst_sq]
    exact pow_nonneg (inv_nonneg.2 (sq_nonneg _)) d
  calc c / (d : ℝ) * ((3 + 2 * Real.sqrt 3) / 6) ^ d
      = b ^ 2 * ((1 + 2 * kappa * ε * initialDiscrepancyConst) * (d : ℝ))⁻¹ *
          ((3 + 2 * Real.sqrt 3) / 6) ^ d := by
        dsimp [c]
        rw [div_eq_mul_inv, mul_inv_rev]
        ring
    _ ≤ b ^ 2 * (1 + kappa * ε * scaledInitialDiscrepancy d)⁻¹ *
          ((3 + 2 * Real.sqrt 3) / 6) ^ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_ge (sq_nonneg b)) hbase_pos
    _ ≤ (N : ℝ) := hexp_bound

end Papers.arxiv_2610_21717
