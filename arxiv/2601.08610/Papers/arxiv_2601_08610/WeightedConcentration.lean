module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2601_08610.ConcentrationBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weighted Truncation Concentration, Lemma A7, and Corollary 8

This module formalizes truncation-based concentration inequalities for weighted sums of centered
i.i.d. random variables, the weak law of large numbers for weighted centered squares (Lemma A7 of
Wen et al. (2025)), and finite-sample as well as uniform eventual concentration bounds under
$(1+t)$-th moment assumptions for $t \in [0, 1)$ (Corollary 8 / Lemma A8 of Wen et al. (2025))
used in Appendix G.1 and Appendix I.2 of Guo, Toulis, and Wang (2026), *Finite-sample Valid
Permutation Inference under Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `integrable_pi_sq_weighted_sum_comp`, `integral_pi_sq_weighted_sum_comp_eq`,
  `integrable_sq_sub_integral`, `integral_sq_sub_integral_le`,
  `integral_pi_sq_weighted_sum_centered_le`, `integrable_pi_weighted_sum_centered`,
  `integral_pi_abs_weighted_sum_centered_le`: Moment bounds for weighted sums of centered i.i.d.
  random variables on `Measure.pi`.
* `truncFun`, `tailFun`, `truncFun_add_tailFun`, `measurable_truncFun`, `measurable_tailFun`,
  `integrable_truncFun`, `integrable_tailFun`: Truncation and tail decomposition around threshold
  $L$.
* `measureReal_abs_weighted_sum_centered_ge_le`, `tendsto_integral_abs_tailFun_zero`:
  Master truncation concentration inequality and dominated convergence for tail integrals.
* `measureReal_weighted_sq_centered_ge_le`, `tendsto_measureReal_weighted_sq_centered`:
  Lemma A7 of Wen et al. (2025): finite-sample tail bound and weak law of large numbers for
  weighted centered squares.
* `measureReal_weighted_sum_l1AddT_gt_le`, `eventually_measureReal_weighted_sum_l1AddT_lt`:
  Corollary 8 / Lemma A8 of Wen et al. (2025): finite-sample tail bound and uniform eventual
  concentration for weighted sums under $(1+t)$-th moment assumptions.

## Source correspondence

* Appendix G.1 (lines 1321–1332, 1343, 1415) and Appendix I.2:
  Applications of Lemma A7 and Corollary 8 / Lemma A8 of
  Wen et al. (2025).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08610

open Filter MeasureTheory Topology
open scoped Finset

/-! ### 1. Truncated Concentration Bounds for Weighted Sums -/

theorem integrable_pi_sq_weighted_sum_comp {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_sq : Integrable (fun x : ℝ ↦ (g x) ^ 2) ν)
    (a : Fin m → ℝ) :
    Integrable (fun u : Fin m → ℝ ↦ (∑ i : Fin m, a i * g (u i)) ^ 2)
      (Measure.pi fun _ : Fin m ↦ ν) := by
  have hexp : (fun u : Fin m → ℝ ↦ (∑ i : Fin m, a i * g (u i)) ^ 2) =
      fun u ↦ ∑ i : Fin m, ∑ j : Fin m, (a i * a j) * (g (u i) * g (u j)) := by
    ext u; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_pi_comp_mul_comp hg_meas hg_sq i j).const_mul _

theorem integral_pi_sq_weighted_sum_comp_eq {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mean : ∫ x : ℝ, g x ∂ν = 0)
    (hg_sq : Integrable (fun x : ℝ ↦ (g x) ^ 2) ν) (a : Fin m → ℝ) :
    (∫ u : Fin m → ℝ, (∑ i : Fin m, a i * g (u i)) ^ 2
      ∂(Measure.pi fun _ : Fin m ↦ ν)) =
      (∫ x : ℝ, (g x) ^ 2 ∂ν) * ∑ i : Fin m, (a i) ^ 2 := by
  have hexp : (fun u : Fin m → ℝ ↦ (∑ i : Fin m, a i * g (u i)) ^ 2) =
      fun u ↦ ∑ i : Fin m, ∑ j : Fin m, (a i * a j) * (g (u i) * g (u j)) := by
    ext u; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : Fin m,
      Integrable (fun u : Fin m → ℝ ↦ (a i * a j) * (g (u i) * g (u j)))
        (Measure.pi fun _ : Fin m ↦ ν) :=
    fun i j ↦ (integrable_pi_comp_mul_comp hg_meas hg_sq i j).const_mul _
  rw [hexp, integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j)]
  have hinner : ∀ i : Fin m,
      (∫ u : Fin m → ℝ, ∑ j : Fin m, (a i * a j) * (g (u i) * g (u j))
        ∂(Measure.pi fun _ : Fin m ↦ ν)) =
        (∫ x : ℝ, (g x) ^ 2 ∂ν) * (a i) ^ 2 := fun i ↦ by
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hint i j)]
    have hj : ∀ j : Fin m,
        (∫ u : Fin m → ℝ, (a i * a j) * (g (u i) * g (u j))
          ∂(Measure.pi fun _ : Fin m ↦ ν)) =
          if j = i then (∫ x : ℝ, (g x) ^ 2 ∂ν) * (a i) ^ 2 else 0 := fun j ↦ by
      rw [integral_const_mul, integral_pi_comp_mul_comp hg_meas hg_mean hg_sq i j]
      by_cases hji : j = i
      · subst hji; simp [sq]; ring
      · have hij : i ≠ j := Ne.symm hji; simp [hij, hji]
    simp_rw [hj]; simp
  simp_rw [hinner, ← Finset.mul_sum]

theorem integrable_sq_sub_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf_int : Integrable f ν) (hf_sq : Integrable (fun x : ℝ ↦ (f x) ^ 2) ν) :
    Integrable (fun x : ℝ ↦ (f x - ∫ y : ℝ, f y ∂ν) ^ 2) ν := by
  let μ_f := ∫ y : ℝ, f y ∂ν
  have hrew : (fun x : ℝ ↦ (f x - μ_f) ^ 2) =
      fun x ↦ ((f x) ^ 2 - 2 * μ_f * f x) + μ_f ^ 2 := by ext x; ring
  rw [hrew]
  exact (hf_sq.sub (hf_int.const_mul (2 * μ_f))).add (integrable_const _)

theorem integral_sq_sub_integral_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf_int : Integrable f ν) (hf_sq : Integrable (fun x : ℝ ↦ (f x) ^ 2) ν) :
    (∫ x : ℝ, (f x - ∫ y : ℝ, f y ∂ν) ^ 2 ∂ν) ≤ ∫ x : ℝ, (f x) ^ 2 ∂ν := by
  let μ_f := ∫ y : ℝ, f y ∂ν
  let g : ℝ → ℝ := fun x ↦ f x - μ_f
  have hg_int : Integrable g ν := hf_int.sub (integrable_const μ_f)
  have hg_sq : Integrable (fun x ↦ (g x) ^ 2) ν := integrable_sq_sub_integral hf_int hf_sq
  have hpoint : ∀ x : ℝ, (g x) ^ 2 ≤ (f x) ^ 2 - 2 * μ_f * g x := fun x ↦ by
    dsimp [g]; nlinarith [sq_nonneg μ_f]
  have hg_mean : ∫ x : ℝ, g x ∂ν = 0 := by
    dsimp [g, μ_f]
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  calc (∫ x : ℝ, (g x) ^ 2 ∂ν)
      ≤ ∫ x : ℝ, (f x) ^ 2 - 2 * μ_f * g x ∂ν :=
        integral_mono hg_sq (hf_sq.sub (hg_int.const_mul (2 * μ_f))) hpoint
    _ = (∫ x : ℝ, (f x) ^ 2 ∂ν) - ∫ x : ℝ, 2 * μ_f * g x ∂ν :=
        integral_sub hf_sq (hg_int.const_mul (2 * μ_f))
    _ = ∫ x : ℝ, (f x) ^ 2 ∂ν := by rw [integral_const_mul, hg_mean, mul_zero, sub_zero]

theorem integral_pi_sq_weighted_sum_centered_le {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    (hf_sq : Integrable (fun x : ℝ ↦ (f x) ^ 2) ν) (a : Fin m → ℝ) :
    (∫ u : Fin m → ℝ, (∑ i : Fin m, a i * (f (u i) - ∫ y : ℝ, f y ∂ν)) ^ 2
      ∂(Measure.pi fun _ : Fin m ↦ ν)) ≤
      (∫ x : ℝ, (f x) ^ 2 ∂ν) * ∑ i : Fin m, (a i) ^ 2 := by
  let μ_f := ∫ y : ℝ, f y ∂ν
  let g : ℝ → ℝ := fun x ↦ f x - μ_f
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hg_mean : ∫ x : ℝ, g x ∂ν = 0 := by
    dsimp [g, μ_f]
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hg_sq : Integrable (fun x ↦ (g x) ^ 2) ν := integrable_sq_sub_integral hf_int hf_sq
  rw [integral_pi_sq_weighted_sum_comp_eq hg_meas hg_mean hg_sq a]
  exact mul_le_mul_of_nonneg_right (integral_sq_sub_integral_le hf_int hf_sq)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem integrable_pi_weighted_sum_centered {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} (hh_int : Integrable h ν) (a : Fin m → ℝ) :
    Integrable (fun u : Fin m → ℝ ↦ ∑ i : Fin m, a i * (h (u i) - ∫ y : ℝ, h y ∂ν))
      (Measure.pi fun _ : Fin m ↦ ν) :=
  integrable_finsetSum Finset.univ fun i _ ↦
    ((integrable_comp_eval (i := i) hh_int).sub (integrable_const _)).const_mul (a i)

theorem integral_pi_abs_weighted_sum_centered_le {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {h : ℝ → ℝ} (hh_int : Integrable h ν) (a : Fin m → ℝ) :
    (∫ u : Fin m → ℝ, |∑ i : Fin m, a i * (h (u i) - ∫ y : ℝ, h y ∂ν)|
      ∂(Measure.pi fun _ : Fin m ↦ ν)) ≤
      2 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |h x| ∂ν := by
  let μ_h := ∫ y : ℝ, h y ∂ν
  have hh_abs : Integrable (fun x : ℝ ↦ |h x|) ν := by simpa [Real.norm_eq_abs] using hh_int.norm
  have hμ_le : |μ_h| ≤ ∫ x : ℝ, |h x| ∂ν := by
    simpa [Real.norm_eq_abs, μ_h] using norm_integral_le_integral_norm h
  have hpoint : ∀ u : Fin m → ℝ,
      |∑ i : Fin m, a i * (h (u i) - μ_h)| ≤ ∑ i : Fin m, |a i| * (|h (u i)| + |μ_h|) := fun u ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub (h (u i)) μ_h) (abs_nonneg _)
  have hint_rhs : ∀ i : Fin m,
      Integrable (fun u : Fin m → ℝ ↦ |a i| * (|h (u i)| + |μ_h|))
        (Measure.pi fun _ : Fin m ↦ ν) := fun i ↦
    ((integrable_comp_eval (μ := fun _ : Fin m ↦ ν) (i := i) hh_abs).add
      (integrable_const _)).const_mul _
  have hint_lhs : Integrable (fun u : Fin m → ℝ ↦ |∑ i : Fin m, a i * (h (u i) - μ_h)|)
      (Measure.pi fun _ : Fin m ↦ ν) := by
    simpa [Real.norm_eq_abs] using (integrable_pi_weighted_sum_centered hh_int a).norm
  have hle := integral_mono hint_lhs (integrable_finsetSum Finset.univ fun i _ ↦ hint_rhs i) hpoint
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_rhs i)] at hle
  have hterm : ∀ i : Fin m,
      (∫ u : Fin m → ℝ, |a i| * (|h (u i)| + |μ_h|) ∂(Measure.pi fun _ : Fin m ↦ ν)) ≤
        |a i| * (2 * ∫ x : ℝ, |h x| ∂ν) := fun i ↦ by
    have hcomp := integrable_comp_eval (μ := fun _ : Fin m ↦ ν) (i := i) hh_abs
    rw [integral_const_mul, integral_add hcomp (integrable_const _),
      integral_comp_eval (μ := fun _ : Fin m ↦ ν) (i := i) hh_abs.1,
      integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  calc (∫ u : Fin m → ℝ, |∑ i : Fin m, a i * (h (u i) - μ_h)| ∂(Measure.pi fun _ : Fin m ↦ ν))
      ≤ ∑ i : Fin m, |a i| * (2 * ∫ x : ℝ, |h x| ∂ν) :=
        hle.trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = 2 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |h x| ∂ν := by rw [← Finset.sum_mul]; ring

/-- Truncated function $Y(x) \mathbf{1}_{|x| \le L}$ at threshold $L$. -/
noncomputable def truncFun (Y : ℝ → ℝ) (L : ℝ) (x : ℝ) : ℝ :=
  Set.indicator {x : ℝ | |x| ≤ L} Y x

/-- Tail function $Y(x) \mathbf{1}_{|x| > L}$ above threshold $L$. -/
noncomputable def tailFun (Y : ℝ → ℝ) (L : ℝ) (x : ℝ) : ℝ :=
  Set.indicator {x : ℝ | L < |x|} Y x

theorem truncFun_def (Y : ℝ → ℝ) (L x : ℝ) :
    truncFun Y L x = Set.indicator {x : ℝ | |x| ≤ L} Y x := by rfl

theorem tailFun_def (Y : ℝ → ℝ) (L x : ℝ) :
    tailFun Y L x = Set.indicator {x : ℝ | L < |x|} Y x := by rfl

@[simp, grind =]
theorem truncFun_add_tailFun (Y : ℝ → ℝ) (L x : ℝ) :
    truncFun Y L x + tailFun Y L x = Y x := by
  by_cases h : |x| ≤ L
  · simp [truncFun, tailFun, h, not_lt.mpr h]
  · simp [truncFun, tailFun, h, not_le.mp h]

theorem measurable_truncFun {Y : ℝ → ℝ} (hY : Measurable Y) (L : ℝ) :
    Measurable (truncFun Y L) :=
  hY.indicator (measurableSet_le measurable_id.norm measurable_const)

theorem measurable_tailFun {Y : ℝ → ℝ} (hY : Measurable Y) (L : ℝ) :
    Measurable (tailFun Y L) :=
  hY.indicator (measurableSet_lt measurable_const measurable_id.norm)

theorem integrable_truncFun {ν : Measure ℝ} {Y : ℝ → ℝ} (hY : Integrable Y ν) (L : ℝ) :
    Integrable (truncFun Y L) ν :=
  hY.indicator (measurableSet_le measurable_id.norm measurable_const)

theorem integrable_tailFun {ν : Measure ℝ} {Y : ℝ → ℝ} (hY : Integrable Y ν) (L : ℝ) :
    Integrable (tailFun Y L) ν :=
  hY.indicator (measurableSet_lt measurable_const measurable_id.norm)

/-- Master truncation concentration inequality for a weighted sum of centered i.i.d. random
variables $Y(u_i) - \mathbb{E}[Y(u_1)]$. -/
theorem measureReal_abs_weighted_sum_centered_ge_le {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Y : ℝ → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y ν)
    (L : ℝ) (hY_trunc_sq : Integrable (fun x : ℝ ↦ (truncFun Y L x) ^ 2) ν)
    (a : Fin m → ℝ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ | c ≤ |∑ i : Fin m, a i * (Y (u i) - ∫ y : ℝ, Y y ∂ν)|} ≤
      (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (truncFun Y L x) ^ 2 ∂ν) / c ^ 2 +
        (4 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |tailFun Y L x| ∂ν) / c := by
  let f := truncFun Y L
  let h := tailFun Y L
  have hf_meas : Measurable f := measurable_truncFun hY_meas L
  have hh_meas : Measurable h := measurable_tailFun hY_meas L
  have hf_int : Integrable f ν := integrable_truncFun hY_int L
  have hh_int : Integrable h ν := integrable_tailFun hY_int L
  have hmean_split : ∫ y : ℝ, Y y ∂ν = (∫ y : ℝ, f y ∂ν) + ∫ y : ℝ, h y ∂ν := by
    have hfun : Y = fun y ↦ f y + h y := funext fun y ↦ (truncFun_add_tailFun Y L y).symm
    rw [hfun, integral_add hf_int hh_int]
  let S_f : (Fin m → ℝ) → ℝ := fun u ↦ ∑ i : Fin m, a i * (f (u i) - ∫ y : ℝ, f y ∂ν)
  let S_h : (Fin m → ℝ) → ℝ := fun u ↦ ∑ i : Fin m, a i * (h (u i) - ∫ y : ℝ, h y ∂ν)
  have hS_split : ∀ u : Fin m → ℝ,
      (∑ i : Fin m, a i * (Y (u i) - ∫ y : ℝ, Y y ∂ν)) = S_f u + S_h u := fun u ↦ by
    dsimp [S_f, S_h]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy : Y (u i) = f (u i) + h (u i) := (truncFun_add_tailFun Y L (u i)).symm
    rw [hy, hmean_split]; ring
  have hsub : {u : Fin m → ℝ | c ≤ |∑ i : Fin m, a i * (Y (u i) - ∫ y : ℝ, Y y ∂ν)|} ⊆
      {u : Fin m → ℝ | c / 2 ≤ |S_f u|} ∪ {u : Fin m → ℝ | c / 2 ≤ |S_h u|} := fun u hu ↦ by
    change c ≤ _ at hu; rw [hS_split u] at hu
    by_cases h1 : c / 2 ≤ |S_f u|
    · exact Or.inl h1
    · right; change c / 2 ≤ |S_h u|
      linarith [hu.trans (abs_add_le (S_f u) (S_h u)), not_le.mp h1]
  have hS_f_meas : Measurable S_f :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((hf_meas.comp (measurable_pi_apply i)).sub measurable_const)
  have hS_h_meas : Measurable S_h :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((hh_meas.comp (measurable_pi_apply i)).sub measurable_const)
  have hS_f_sq : Integrable (fun u ↦ (S_f u) ^ 2) (Measure.pi fun _ : Fin m ↦ ν) :=
    integrable_pi_sq_weighted_sum_comp (hf_meas.sub measurable_const)
      (integrable_sq_sub_integral hf_int hY_trunc_sq) a
  have hS_h_int : Integrable S_h (Measure.pi fun _ : Fin m ↦ ν) :=
    integrable_pi_weighted_sum_centered hh_int a
  have hc2 : 0 < c / 2 := half_pos hc
  have h1 := measureReal_abs_ge_le_integral_sq_div hS_f_meas hS_f_sq hc2
  have h2 := measureReal_abs_ge_le_integral_abs_div hS_h_meas hS_h_int hc2
  have h1_bound : (∫ u, (S_f u) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ ν)) / (c / 2) ^ 2 ≤
      (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (f x) ^ 2 ∂ν) / c ^ 2 := by
    have hv := integral_pi_sq_weighted_sum_centered_le hf_meas hf_int hY_trunc_sq a
    calc (∫ u, (S_f u) ^ 2 ∂(Measure.pi fun _ : Fin m ↦ ν)) / (c / 2) ^ 2
        ≤ ((∫ x : ℝ, (f x) ^ 2 ∂ν) * ∑ i : Fin m, (a i) ^ 2) / (c / 2) ^ 2 :=
          div_le_div_of_nonneg_right hv (by positivity)
      _ = (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (f x) ^ 2 ∂ν) / c ^ 2 := by ring
  have h2_bound : (∫ u, |S_h u| ∂(Measure.pi fun _ : Fin m ↦ ν)) / (c / 2) ≤
      (4 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |h x| ∂ν) / c := by
    have hm := integral_pi_abs_weighted_sum_centered_le hh_int a
    calc (∫ u, |S_h u| ∂(Measure.pi fun _ : Fin m ↦ ν)) / (c / 2)
        ≤ (2 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |h x| ∂ν) / (c / 2) :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ = (4 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |h x| ∂ν) / c := by ring
  calc (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ | c ≤ |∑ i : Fin m, a i * (Y (u i) - ∫ y : ℝ, Y y ∂ν)|}
      ≤ (Measure.pi fun _ : Fin m ↦ ν).real {u : Fin m → ℝ | c / 2 ≤ |S_f u|} +
          (Measure.pi fun _ : Fin m ↦ ν).real {u : Fin m → ℝ | c / 2 ≤ |S_h u|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (f x) ^ 2 ∂ν) / c ^ 2 +
          (4 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |h x| ∂ν) / c :=
        add_le_add (h1.trans h1_bound) (h2.trans h2_bound)

/-- Dominated convergence for tail integrals:
$\lim_{L \to \infty} \int_{|x| > L} |Y(x)| \,\mathrm{d}\nu = 0$ whenever $Y$ is $\nu$-integrable. -/
theorem tendsto_integral_abs_tailFun_zero {ν : Measure ℝ}
    {Y : ℝ → ℝ} (hY_int : Integrable Y ν) :
    Tendsto (fun L : ℝ ↦ ∫ x : ℝ, |tailFun Y L x| ∂ν) atTop (𝓝 0) := by
  have hY_abs : Integrable (fun x : ℝ ↦ |Y x|) ν := by simpa [Real.norm_eq_abs] using hY_int.norm
  have hzero : (0 : ℝ) = ∫ x : ℝ, (0 : ℝ) ∂ν := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ |Y x|) ?_ ?_ hY_abs ?_
  · refine Eventually.of_forall fun L ↦ ?_
    have h_eq : (fun x : ℝ ↦ |tailFun Y L x|) =
        Set.indicator {x : ℝ | L < |x|} (fun x : ℝ ↦ |Y x|) := by
      ext x; by_cases hx : L < |x| <;> simp [tailFun, hx]
    rw [h_eq]; exact (hY_abs.indicator (measurableSet_lt measurable_const measurable_id.norm)).1
  · refine Eventually.of_forall fun L ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]; by_cases hx : L < |x| <;> simp [tailFun, hx]
  · refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with L hL
    simp [tailFun, not_lt.mpr hL]

/-! ### 2. Wen et al. Lemma A7 and Corollary 8 / Lemma A8 -/

/-- Finite-sample tail bound for a weighted sum of centered squares
$\sum_i a_i (u_i^2 - \mathbb{E}[u_1^2])$ when $|a_i| \le B / m$ (Lemma A7 of Wen et al. (2025)). -/
theorem measureReal_weighted_sq_centered_ge_le {m : ℕ} (hm : 0 < m)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    {B : ℝ} {a : Fin m → ℝ} (ha : ∀ i : Fin m, |a i| ≤ B / (m : ℝ))
    (L : ℝ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ | c ≤ |∑ i : Fin m, a i * ((u i) ^ 2 - ∫ y : ℝ, y ^ 2 ∂ν)|} ≤
      (4 * B ^ 2 * L ^ 4) / (c ^ 2 * (m : ℝ)) +
        (4 * B * ∫ x : ℝ, |tailFun (fun y : ℝ ↦ y ^ 2) L x| ∂ν) / c := by
  let Y : ℝ → ℝ := fun y ↦ y ^ 2
  have hY_meas : Measurable Y := measurable_id.pow_const 2
  have h_trunc_le : ∀ x : ℝ, (truncFun Y L x) ^ 2 ≤ L ^ 4 := fun x ↦ by
    by_cases hx : |x| ≤ L
    · rw [truncFun_def, Set.indicator_of_mem hx]; dsimp [Y]
      have h1 : x ^ 2 ≤ L ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
      calc (x ^ 2) ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) h1 2
        _ = L ^ 4 := by ring
    · rw [truncFun_def, Set.indicator_of_notMem hx, sq, zero_mul]
      linarith [sq_nonneg (L ^ 2), show (L ^ 2) ^ 2 = L ^ 4 by ring]
  have hY_trunc_sq : Integrable (fun x : ℝ ↦ (truncFun Y L x) ^ 2) ν := by
    refine (integrable_const (L ^ 4)).mono'
      ((measurable_truncFun hY_meas L).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h_trunc_le x
  have hint_trunc : (∫ x : ℝ, (truncFun Y L x) ^ 2 ∂ν) ≤ L ^ 4 := by
    simpa [probReal_univ] using integral_mono hY_trunc_sq (integrable_const (L ^ 4)) h_trunc_le
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_abs : (∑ i : Fin m, |a i|) ≤ B := by
    calc (∑ i : Fin m, |a i|) ≤ ∑ _ : Fin m, B / (m : ℝ) := Finset.sum_le_sum fun i _ ↦ ha i
      _ = B := by simp [mul_div_cancel₀ B hm0]
  have hsum_sq : (∑ i : Fin m, (a i) ^ 2) ≤ B ^ 2 / (m : ℝ) := by
    calc (∑ i : Fin m, (a i) ^ 2) ≤ ∑ _ : Fin m, (B / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (a i)]; exact pow_le_pow_left₀ (abs_nonneg (a i)) (ha i) 2
      _ = B ^ 2 / (m : ℝ) := by simp; field_simp [hm0]
  have hmaster := measureReal_abs_weighted_sum_centered_ge_le hY_meas hsq L hY_trunc_sq a hc
  have hterm1 : (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (truncFun Y L x) ^ 2 ∂ν) / c ^ 2 ≤
      (4 * B ^ 2 * L ^ 4) / (c ^ 2 * (m : ℝ)) := by
    have hmul := mul_le_mul hsum_sq hint_trunc (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    calc (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (truncFun Y L x) ^ 2 ∂ν) / c ^ 2
        = (4 * ((∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (truncFun Y L x) ^ 2 ∂ν)) / c ^ 2 := by ring
      _ ≤ (4 * ((B ^ 2 / (m : ℝ)) * L ^ 4)) / c ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (by positivity)
      _ = (4 * B ^ 2 * L ^ 4) / (c ^ 2 * (m : ℝ)) := by ring
  have hterm2 : (4 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |tailFun Y L x| ∂ν) / c ≤
      (4 * B * ∫ x : ℝ, |tailFun Y L x| ∂ν) / c :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_abs (by norm_num))
        (integral_nonneg fun _ ↦ abs_nonneg _)) hc.le
  exact hmaster.trans (add_le_add hterm1 hterm2)

/-- Weighted weak law of large numbers for centered squares (Lemma A7 of Wen et al. (2025)). -/
theorem tendsto_measureReal_weighted_sq_centered {m : ℕ → ℕ}
    (hm_tendsto : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    {B : ℝ} {a : (n : ℕ) → Fin (m n) → ℝ}
    (ha : ∀ n : ℕ, ∀ i : Fin (m n), |a n i| ≤ B / (m n : ℝ))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
      {u : Fin (m n) → ℝ | c ≤ |∑ i : Fin (m n), a n i * ((u i) ^ 2 - ∫ y : ℝ, y ^ 2 ∂ν)|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto
      (fun L : ℝ ↦ (4 * B * ∫ x : ℝ, |tailFun (fun y : ℝ ↦ y ^ 2) L x| ∂ν) / c)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (4 * B * 0) / c := by ring
    rw [h0]; exact ((tendsto_integral_abs_tailFun_zero hsq).const_mul (4 * B)).div_const c
  obtain ⟨L, hL_bound⟩ := (htail_lim.eventually (gt_mem_nhds (half_pos hε))).exists
  have htrunc_lim : Tendsto
      (fun n : ℕ ↦ (4 * B ^ 2 * L ^ 4) / (c ^ 2 * (m n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (c ^ 2 * (m n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (sq_pos_of_pos hc) hm_tendsto)
    simpa [div_eq_mul_inv] using h1.const_mul (4 * B ^ 2 * L ^ 4)
  filter_upwards [htrunc_lim.eventually (gt_mem_nhds (half_pos hε)),
    hm_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with n hn_trunc hn_pos
  have hle := measureReal_weighted_sq_centered_ge_le (Nat.cast_pos.mp hn_pos) hsq (ha n) L hc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith

private lemma truncFun_id_sq_le_rpow {t L : ℝ} (ht1 : t < 1) (hL : 0 < L) (x : ℝ) :
    (truncFun id L x) ^ 2 ≤ L ^ (1 - t) * |x| ^ (1 + t) := by
  by_cases hx : |x| ≤ L
  · rw [truncFun_def, Set.indicator_of_mem hx, id_eq]
    rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
    · rw [abs_eq_zero.mp h0.symm, sq, zero_mul]; positivity
    · have h1 : |x| ^ (1 - t) ≤ L ^ (1 - t) := Real.rpow_le_rpow hpos.le hx (by linarith)
      have h2 : |x| ^ (1 - t) * |x| ^ (1 + t) = x ^ 2 := by
        rw [← Real.rpow_add hpos, show (1 - t) + (1 + t) = (2 : ℝ) by ring,
          Real.rpow_two, sq_abs]
      nlinarith [Real.rpow_nonneg hpos.le (1 + t)]
  · rw [truncFun_def, Set.indicator_of_notMem hx, sq, zero_mul]; positivity

private lemma abs_tailFun_id_le_rpow {t L : ℝ} (ht0 : 0 ≤ t) (hL : 0 < L) (x : ℝ) :
    |tailFun id L x| ≤ L ^ (-t) * |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| := by
  by_cases hx : L < |x|
  · rw [tailFun_def, tailFun_def, Set.indicator_of_mem hx, Set.indicator_of_mem hx, id_eq]
    have hpos : 0 < |x| := hL.trans hx
    have h1 : |x| ^ (-t) ≤ L ^ (-t) := by
      rw [Real.rpow_neg hpos.le, Real.rpow_neg hL.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL t) (Real.rpow_le_rpow hL.le hx.le ht0)
    have h2 : |x| ^ (-t) * |x| ^ (1 + t) = |x| := by
      rw [← Real.rpow_add hpos, show -t + (1 + t) = (1 : ℝ) by ring, Real.rpow_one]
    rw [abs_of_nonneg (Real.rpow_nonneg hpos.le (1 + t))]
    nlinarith [Real.rpow_nonneg hpos.le (1 + t)]
  · rw [tailFun_def, tailFun_def, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp

/-- Finite-sample tail bound for a weighted sum $\sum_{i=1}^m a_i u_i$ of mean-zero i.i.d. random
variables with finite $(1+t)$-th moment ($t \in [0, 1)$) at scale
$\delta \sqrt{\sum_{i=1}^m a_i^2}\, m^{(1-t)/(2(1+t))}$
(Corollary 8 / Lemma A8 of Wen et al. (2025), Appendix G.1, lines 1321–1332). -/
theorem measureReal_weighted_sum_l1AddT_gt_le {m : ℕ} (hm : 0 < m)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x : ℝ, x ∂ν = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (ht_int : Integrable (fun x : ℝ ↦ |x| ^ (1 + t)) ν)
    (a : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ |
          δ * Real.sqrt (∑ i : Fin m, (a i) ^ 2) * (m : ℝ) ^ ((1 - t) / (2 * (1 + t))) <
            |∑ i : Fin m, a i * u i|} ≤
      (4 / δ ^ 2) * η ^ (1 - t) * (∫ x : ℝ, |x| ^ (1 + t) ∂ν) +
        (4 / δ) * η ^ (-t) *
          ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) (η * (m : ℝ) ^ (1 / (1 + t))) x| ∂ν := by
  let W : ℝ := Real.sqrt (∑ i : Fin m, (a i) ^ 2)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hsum_nn : 0 ≤ ∑ i : Fin m, (a i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha : (∑ i : Fin m, (a i) ^ 2) ≤ W ^ 2 := (Real.sq_sqrt hsum_nn).symm.le
  have h_rhs_nn : 0 ≤ (4 / δ ^ 2) * η ^ (1 - t) * (∫ x : ℝ, |x| ^ (1 + t) ∂ν) +
      (4 / δ) * η ^ (-t) *
        ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) (η * (m : ℝ) ^ (1 / (1 + t))) x| ∂ν :=
    add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _))
      (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (integral_nonneg fun _ ↦ abs_nonneg _))
  rcases eq_or_lt_of_le hW with hW0 | hW_pos
  · have hW_zero : W = 0 := hW0.symm
    have hsum_zero : ∑ i : Fin m, (a i) ^ 2 = 0 := by
      have hsq : W ^ 2 = ∑ i : Fin m, (a i) ^ 2 := Real.sq_sqrt hsum_nn
      rw [hW_zero, sq, zero_mul] at hsq
      exact hsq.symm
    have ha0 : ∀ i : Fin m, a i = 0 := fun i ↦ by
      have hle : (a i) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)).trans hsum_zero.le
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hempty : {u : Fin m → ℝ |
        δ * W * (m : ℝ) ^ ((1 - t) / (2 * (1 + t))) < |∑ i : Fin m, a i * u i|} = ∅ := by
      ext u; simp [hW_zero, ha0]
    change (Measure.pi fun _ : Fin m ↦ ν).real
        {u : Fin m → ℝ |
          δ * W * (m : ℝ) ^ ((1 - t) / (2 * (1 + t))) < |∑ i : Fin m, a i * u i|} ≤ _
    rw [hempty, measureReal_empty]; exact h_rhs_nn
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let L : ℝ := η * (m : ℝ) ^ (1 / (1 + t))
    have hL : 0 < L := by positivity
    let c : ℝ := δ * W * (m : ℝ) ^ ((1 - t) / (2 * (1 + t)))
    have hc : 0 < c := by positivity
    have hid_int : Integrable id ν := integrable_id_of_integrable_rpow ht0 ht_int
    have h_trunc_sq : Integrable (fun x : ℝ ↦ (truncFun id L x) ^ 2) ν := by
      refine (ht_int.const_mul (L ^ (1 - t))).mono'
        ((measurable_truncFun measurable_id L).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact truncFun_id_sq_le_rpow ht1 hL x
    have hint_trunc : (∫ x : ℝ, (truncFun id L x) ^ 2 ∂ν) ≤
        L ^ (1 - t) * ∫ x : ℝ, |x| ^ (1 + t) ∂ν := by
      rw [← integral_const_mul]
      exact integral_mono h_trunc_sq (ht_int.const_mul _) (truncFun_id_sq_le_rpow ht1 hL)
    have hint_tail : (∫ x : ℝ, |tailFun id L x| ∂ν) ≤
        L ^ (-t) * ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν := by
      rw [← integral_const_mul]
      have h1 : Integrable (fun x : ℝ ↦ |tailFun id L x|) ν := by
        simpa [Real.norm_eq_abs] using (integrable_tailFun hid_int L).norm
      have h2 : Integrable (fun x : ℝ ↦ |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x|) ν := by
        simpa [Real.norm_eq_abs] using (integrable_tailFun ht_int L).norm
      exact integral_mono h1 (h2.const_mul _) (abs_tailFun_id_le_rpow ht0 hL)
    have hsum_abs : (∑ i : Fin m, |a i|) ≤ (m : ℝ) ^ (1 / 2 : ℝ) * W := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |a i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hsq_le : (∑ i : Fin m, |a i|) ^ 2 ≤ ((m : ℝ) ^ (1 / 2 : ℝ) * W) ^ 2 := by
        calc (∑ i : Fin m, |a i|) ^ 2 ≤ (m : ℝ) * W ^ 2 :=
              hcs.trans (mul_le_mul_of_nonneg_left ha hm_pos.le)
          _ = ((m : ℝ) ^ (1 / 2 : ℝ) * W) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)) 2,
                ← Real.rpow_mul hm_pos.le]
              norm_num
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have hL_pow : L ^ (1 - t) =
        η ^ (1 - t) * ((m : ℝ) ^ ((1 - t) / (2 * (1 + t)))) ^ 2 := by
      dsimp [L]
      have ht1_ne : (1 + t : ℝ) ≠ 0 := by linarith
      rw [Real.mul_rpow hη.le (by positivity),
        ← Real.rpow_natCast ((m : ℝ) ^ ((1 - t) / (2 * (1 + t)))) 2,
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hm_pos.le]
      congr 2; push_cast; field_simp [ht1_ne]
    have hL_neg : (m : ℝ) ^ (1 / 2 : ℝ) * L ^ (-t) =
        η ^ (-t) * (m : ℝ) ^ ((1 - t) / (2 * (1 + t))) := by
      dsimp [L]
      have ht1_ne : (1 + t : ℝ) ≠ 0 := by linarith
      rw [Real.mul_rpow hη.le (by positivity), ← Real.rpow_mul hm_pos.le,
        mul_left_comm, ← Real.rpow_add hm_pos]
      congr 2; field_simp [ht1_ne]; ring
    have hsub : {u : Fin m → ℝ | c < |∑ i : Fin m, a i * u i|} ⊆
        {u : Fin m → ℝ | c ≤ |∑ i : Fin m, a i * (id (u i) - ∫ y : ℝ, id y ∂ν)|} := by
      intro u (hu : c < _)
      change c ≤ _
      simpa [hmean] using hu.le
    have hmaster := (measureReal_mono hsub).trans
      (measureReal_abs_weighted_sum_centered_ge_le measurable_id hid_int L h_trunc_sq a hc)
    have hterm1 : (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (truncFun id L x) ^ 2 ∂ν) / c ^ 2 ≤
        (4 / δ ^ 2) * η ^ (1 - t) * (∫ x : ℝ, |x| ^ (1 + t) ∂ν) := by
      have hmul := mul_le_mul ha hint_trunc (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg W)
      have h_eq : (4 * (W ^ 2 * (L ^ (1 - t) * ∫ x : ℝ, |x| ^ (1 + t) ∂ν))) / c ^ 2 =
          (4 / δ ^ 2) * η ^ (1 - t) * (∫ x : ℝ, |x| ^ (1 + t) ∂ν) := by
        dsimp [c]; rw [hL_pow]
        have hW_ne : W ≠ 0 := hW_pos.ne'
        have hm_rpow_ne : (m : ℝ) ^ ((1 - t) / (2 * (1 + t))) ≠ 0 :=
          (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp [hδ.ne', hW_ne, hm_rpow_ne]
      calc (4 * (∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (truncFun id L x) ^ 2 ∂ν) / c ^ 2
          = (4 * ((∑ i : Fin m, (a i) ^ 2) * ∫ x : ℝ, (truncFun id L x) ^ 2 ∂ν)) / c ^ 2 := by ring
        _ ≤ (4 * (W ^ 2 * (L ^ (1 - t) * ∫ x : ℝ, |x| ^ (1 + t) ∂ν))) / c ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmul (by norm_num)) (by positivity)
        _ = (4 / δ ^ 2) * η ^ (1 - t) * (∫ x : ℝ, |x| ^ (1 + t) ∂ν) := h_eq
    have hterm2 : (4 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |tailFun id L x| ∂ν) / c ≤
        (4 / δ) * η ^ (-t) *
          ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν := by
      have hmul := mul_le_mul hsum_abs hint_tail
        (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      have h_eq : (4 * (((m : ℝ) ^ (1 / 2 : ℝ) * W) *
            (L ^ (-t) * ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν))) / c =
          (4 / δ) * η ^ (-t) *
            ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν := by
        dsimp [c]
        have hrew : ((m : ℝ) ^ (1 / 2 : ℝ) * W) *
            (L ^ (-t) * ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν) =
            W * ((m : ℝ) ^ (1 / 2 : ℝ) * L ^ (-t)) *
              ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν := by ring
        rw [hrew, hL_neg]
        have hW_ne : W ≠ 0 := hW_pos.ne'
        have hm_rpow_ne : (m : ℝ) ^ ((1 - t) / (2 * (1 + t))) ≠ 0 :=
          (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp [hδ.ne', hW_ne, hm_rpow_ne]
      calc (4 * (∑ i : Fin m, |a i|) * ∫ x : ℝ, |tailFun id L x| ∂ν) / c
          = (4 * ((∑ i : Fin m, |a i|) * ∫ x : ℝ, |tailFun id L x| ∂ν)) / c := by ring
        _ ≤ (4 * (((m : ℝ) ^ (1 / 2 : ℝ) * W) *
              (L ^ (-t) * ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν))) / c :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) hc.le
        _ = (4 / δ) * η ^ (-t) *
              ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) L x| ∂ν := h_eq
    exact hmaster.trans (add_le_add hterm1 hterm2)

/-- Uniform eventual concentration for weighted sums of mean-zero i.i.d. random variables with
finite $(1+t)$-th moment ($t \in [0, 1)$): for any $\delta, \varepsilon > 0$, eventually in $n$,
$\mathbb{P}(|\sum_i a_i u_i| > \delta W m_n^{(1-t)/(2(1+t))}) \le \varepsilon$ uniformly over all
$W \ge 0$ and $\sum_i a_i^2 \le W^2$ (Corollary 8 / Lemma A8 of Wen et al. (2025)). -/
theorem eventually_measureReal_weighted_sum_l1AddT_lt {m : ℕ → ℕ}
    (hm_tendsto : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x : ℝ, x ∂ν = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (ht_int : Integrable (fun x : ℝ ↦ |x| ^ (1 + t)) ν)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : ℝ), 0 ≤ W → ∀ (a : Fin (m n) → ℝ),
      (∑ i : Fin (m n), (a i) ^ 2) ≤ W ^ 2 →
      (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {u : Fin (m n) → ℝ |
          δ * W * (m n : ℝ) ^ ((1 - t) / (2 * (1 + t))) < |∑ i : Fin (m n), a i * u i|} ≤ ε := by
  let M_t := ∫ x : ℝ, |x| ^ (1 + t) ∂ν
  have hMt_nn : 0 ≤ M_t := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
  let base : ℝ := (ε * δ ^ 2) / (16 * (M_t + 1))
  have hbase : 0 < base := by positivity
  let η : ℝ := base ^ (1 / (1 - t))
  have hη : 0 < η := Real.rpow_pos_of_pos hbase _
  have hη_pow : η ^ (1 - t) = base := by
    dsimp [η]
    have h1t : (1 - t : ℝ) ≠ 0 := by linarith
    rw [← Real.rpow_mul hbase.le, div_mul_cancel₀ 1 h1t, Real.rpow_one]
  have hterm1_lt : (4 / δ ^ 2) * η ^ (1 - t) * M_t < ε / 2 := by
    rw [hη_pow]; dsimp [base]
    have h1 : (4 / δ ^ 2) * ((ε * δ ^ 2) / (16 * (M_t + 1))) * M_t =
        (ε / 4) * (M_t / (M_t + 1)) := by
      field_simp [hδ.ne', show (M_t + 1 : ℝ) ≠ 0 by linarith]; ring
    have h2 : M_t / (M_t + 1) ≤ 1 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    rw [h1]
    nlinarith
  have hL_tendsto : Tendsto (fun n : ℕ ↦ η * (m n : ℝ) ^ (1 / (1 + t))) atTop atTop :=
    Tendsto.const_mul_atTop hη
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (1 + t))).comp hm_tendsto)
  have htail_lim : Tendsto
      (fun n : ℕ ↦ (4 / δ) * η ^ (-t) *
        ∫ x : ℝ, |tailFun (fun y : ℝ ↦ |y| ^ (1 + t)) (η * (m n : ℝ) ^ (1 / (1 + t))) x| ∂ν)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (4 / δ) * η ^ (-t) * 0 := by ring
    rw [h0]
    exact ((tendsto_integral_abs_tailFun_zero ht_int).comp hL_tendsto).const_mul _
  filter_upwards [htail_lim.eventually (gt_mem_nhds (half_pos hε)),
    hm_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with n hn_tail hn_pos W hW a ha
  have hmn : 0 < m n := Nat.cast_pos.mp hn_pos
  have hsqrt_le : Real.sqrt (∑ i : Fin (m n), (a i) ^ 2) ≤ W :=
    Real.sqrt_le_iff.mpr ⟨hW, ha⟩
  have hrpow_nn : 0 ≤ (m n : ℝ) ^ ((1 - t) / (2 * (1 + t))) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hscale_le :
      δ * Real.sqrt (∑ i : Fin (m n), (a i) ^ 2) * (m n : ℝ) ^ ((1 - t) / (2 * (1 + t))) ≤
        δ * W * (m n : ℝ) ^ ((1 - t) / (2 * (1 + t))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hδ.le) hrpow_nn
  have hsub :
      {u : Fin (m n) → ℝ |
        δ * W * (m n : ℝ) ^ ((1 - t) / (2 * (1 + t))) < |∑ i : Fin (m n), a i * u i|} ⊆
      {u : Fin (m n) → ℝ |
        δ * Real.sqrt (∑ i : Fin (m n), (a i) ^ 2) * (m n : ℝ) ^ ((1 - t) / (2 * (1 + t))) <
          |∑ i : Fin (m n), a i * u i|} :=
    fun u (hu : _ < _) ↦ hscale_le.trans_lt hu
  have hle := (measureReal_mono hsub).trans
    (measureReal_weighted_sum_l1AddT_gt_le hmn hmean ht0 ht1 ht_int a hδ hη)
  linarith

end Papers.arxiv_2601_08610
