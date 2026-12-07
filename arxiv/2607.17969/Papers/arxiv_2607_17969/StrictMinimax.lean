module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A multiplicity theorem for
   a class of nonlocal elliptic equations involving even nonlinearities", arXiv:2607.17969,
   https://arxiv.org/abs/2607.17969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2607_17969.Defs

import PaperLib.Analysis.CalculusOfVariations.RicceriThreeCritical
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Test-Function Potential Positivity and Strict Minimax Inequality

This module establishes the variational and minimax ingredients of the proof of Theorem 1 in
Biagio Ricceri, *"A multiplicity theorem for a class of nonlocal elliptic equations involving even
nonlinearities"* (`arXiv:2607.17969`).

## Main declarations

* `exists_integral_primitive_pos`: constructs a smooth test function `u \in H^1_0(\Omega)` with
  `\int_\Omega F(x, u(x))\,dx > 0` for any even nonlinearity `f \in \mathcal{A}` not vanishing
  almost everywhere on `\Omega`.
* `gammaPrim`, `gammaPrim_even`, `gammaPrim_pos_of_ne_zero`, `gammaPrim_nonneg`,
  `gammaPrim_mono_abs`, `exists_linear_bound_gammaPrim`: basic symmetry, positivity, monotonicity
  in `|t|`, and linear upper growth for `\Gamma(t) = \int_0^t \gamma(s)\,ds`.
* `etaStar`, `etaStar_pos`, `gammaPrim_le_etaStar_mul_norm_sq`: strict positivity of the
  Rayleigh-type supremum `\eta^* \in (0, +\infty]` and its quadratic upper bound when finite.
* `auxP`, `concaveOn_auxP_lam`, `continuous_auxP_lam`, `bddAbove_range_auxP_lam`,
  `isNormCoercive_auxP`, `bddBelow_range_auxP_u`, `bddAbove_range_iInf_auxP`,
  `bddBelow_range_iSup_auxP`, `strict_minimax_auxP`: concavity, coercivity, fiber boundedness,
  and the strict minimax inequality `\sup_{\lambda \in \mathbb{R}} \inf_{u \in H^1_0(\Omega)}
  P(u, \lambda) < \inf_{u \in H^1_0(\Omega)} \sup_{\lambda \in \mathbb{R}} P(u, \lambda)`.

## Source correspondence

* `even.tex` lines 77–102: existence of `u \in H^1_0(\Omega)` with `\int_\Omega F(x, u(x))\,dx > 0`.
* `even.tex` lines 103–105: positivity of `\eta^*`.
* `even.tex` lines 108–166: definition of `P(u, \lambda)`, coercivity in `u`, and proof of the
  strict minimax inequality `(2)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17969

open MeasureTheory TopologicalSpace Filter Set
open scoped InnerProductSpace ENNReal NNReal Topology Distributions

/-! ### Test-function potential positivity (`even.tex` lines 77–102) -/

section TestPotentialPositivity

private lemma aestronglyMeasurable_primitive {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsCaratheodoryOn Omega f) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ primitive f x t)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  let rsum : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N x ↦
    ∑ k ∈ Finset.range (N + 1),
      (t / ((N : ℝ) + 1)) * f x ((k : ℝ) * (t / ((N : ℝ) + 1)))
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable (rsum N) μ := by
    intro N
    refine (Finset.aestronglyMeasurable_sum (Finset.range (N + 1)) fun k _ ↦
      (hf.aestronglyMeasurable ((k : ℝ) * (t / ((N : ℝ) + 1)))).const_mul
        (t / ((N : ℝ) + 1))).congr ?_
    exact Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x (Finset.range (N + 1)) _
  have htendsto : ∀ᵐ x ∂μ, Tendsto (fun N ↦ rsum N x) atTop (𝓝 (primitive f x t)) := by
    filter_upwards [((isCaratheodoryOn_def Omega f).mp hf).2] with x hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨0, fun N _ ↦ ?_⟩
      simp [rsum, hε]
    · have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have huc : UniformContinuousOn (fun s : ℝ ↦ f x s) (uIcc 0 t) :=
        isCompact_uIcc.uniformContinuousOn_of_continuous hcont.continuousOn
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.uniformContinuousOn_iff.mp huc (ε / (2 * |t|)) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t| / δ)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      let h : ℝ := t / ((N : ℝ) + 1)
      let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hh_abs : |h| < δ := by
        rw [abs_div, abs_of_pos hN1_pos, div_lt_iff₀ hN1_pos]
        have hlt1 : |t| / δ < (N : ℝ) + 1 :=
          hN₀.trans_le (le_add_of_le_of_nonneg (Nat.cast_le.mpr hN) zero_le_one)
        calc
          |t| = (|t| / δ) * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
          _ < δ * ((N : ℝ) + 1) := by
            rw [mul_comm δ]
            exact mul_lt_mul_of_pos_right hlt1 hδ_pos
      have ha_mem : ∀ k ≤ N + 1, a k ∈ uIcc 0 t := by
        intro k hk
        have hk0 : (0 : ℝ) ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
        have hk1 : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hN1_pos]
          exact_mod_cast hk
        have hak : a k = (1 - (k : ℝ) / ((N : ℝ) + 1)) * 0 + ((k : ℝ) / ((N : ℝ) + 1)) * t := by
          dsimp only [a, h]
          ring
        rw [hak]
        exact (convex_uIcc (0 : ℝ) t)
          (left_mem_uIcc (a := (0 : ℝ)) (b := t))
          (right_mem_uIcc (a := (0 : ℝ)) (b := t))
          (sub_nonneg.mpr hk1) hk0 (sub_add_cancel (1 : ℝ) _)
      have ha_zero : a 0 = 0 := by simp [a]
      have ha_end : a (N + 1) = t := by
        dsimp only [a, h]
        push_cast
        field_simp [hN1_pos.ne']
      have hsplit : primitive f x t =
          ∑ k ∈ Finset.range (N + 1), ∫ s in a k..a (k + 1), f x s := by
        rw [primitive_def, ← ha_zero, ← ha_end]
        exact (intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ ↦ hcont.intervalIntegrable (a k) (a (k + 1)))).symm
      have hterm : ∀ k ∈ Finset.range (N + 1),
          ‖h * f x (a k) - ∫ s in a k..a (k + 1), f x s‖ ≤ (ε / (2 * |t|)) * |h| := by
        intro k hk
        have hk_le : k ≤ N := Finset.mem_range_succ_iff.mp hk
        have hadj : a (k + 1) - a k = h := by
          dsimp only [a]; push_cast; ring
        have hconst_int : h * f x (a k) = ∫ _ in a k..a (k + 1), f x (a k) := by
          rw [intervalIntegral.integral_const, hadj, smul_eq_mul]
        rw [hconst_int, ← intervalIntegral.integral_sub
          intervalIntegrable_const (hcont.intervalIntegrable _ _)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * |t|))
          fun s hs ↦ ?_).trans ?_
        · have hs_mem : s ∈ uIcc 0 t :=
            uIcc_subset_uIcc (ha_mem k (by omega)) (ha_mem (k + 1) (by omega))
              (Ioc_subset_Icc_self hs)
          have hdist_s : dist s (a k) < δ := by
            rw [Real.dist_eq]
            have hle_diff : |s - a k| ≤ |a (k + 1) - a k| := by
              rw [uIoc] at hs
              rcases le_total (a k) (a (k + 1)) with hle | hge
              · rw [min_eq_left hle, max_eq_right hle] at hs
                rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le), abs_of_nonneg (sub_nonneg.mpr hle)]
                linarith [hs.2]
              · rw [min_eq_right hge, max_eq_left hge] at hs
                rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hge)]
                linarith [hs.1]
            rw [hadj] at hle_diff
            exact hle_diff.trans_lt hh_abs
          rw [← dist_eq_norm, dist_comm]
          exact (hδ s hs_mem (a k) (ha_mem k (by omega)) hdist_s).le
        · rw [hadj]
      rw [Real.dist_eq, hsplit]
      have hdiff_eq : rsum N x - ∑ k ∈ Finset.range (N + 1), ∫ s in a k..a (k + 1), f x s =
          ∑ k ∈ Finset.range (N + 1), (h * f x (a k) - ∫ s in a k..a (k + 1), f x s) := by
        dsimp only [rsum, a, h]
        rw [← Finset.sum_sub_distrib]
      rw [hdiff_eq]
      have hsum_le :
          ‖∑ k ∈ Finset.range (N + 1), (h * f x (a k) - ∫ s in a k..a (k + 1), f x s)‖ ≤
            ∑ k ∈ Finset.range (N + 1), ((ε / (2 * |t|)) * |h|) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      rw [Real.norm_eq_abs, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      have htotal : ((N + 1 : ℕ) : ℝ) * ((ε / (2 * |t|)) * |h|) = ε / 2 := by
        dsimp only [h]
        rw [abs_div, abs_of_pos hN1_pos]
        push_cast
        field_simp [hN1_pos.ne', habs_pos.ne']
      linarith
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas htendsto

private lemma aestronglyMeasurable_primitive_comp {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsCaratheodoryOn Omega f) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : AEStronglyMeasurable v
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)) :
    AEStronglyMeasurable (fun x ↦ primitive f x (v x))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  let v₀ := hv.mk v
  have hv₀_meas : Measurable v₀ := hv.measurable_mk
  let approx : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    primitive f x (SimpleFunc.approxOn v₀ hv₀_meas Set.univ 0 trivial k x)
  have happrox_meas : ∀ k : ℕ, AEStronglyMeasurable (approx k) μ := by
    intro k
    let s := SimpleFunc.approxOn v₀ hv₀_meas Set.univ 0 trivial k
    have heq : approx k =
        fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun z ↦ primitive f z c) x := by
      ext x
      rw [Finset.sum_indicator_eq_sum_filter]
      have h1 : Finset.filter (fun c ↦ x ∈ s ⁻¹' {c}) s.range = {s x} := by
        ext c
        simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ SimpleFunc.mem_range_self s x, h.symm⟩⟩
      rw [h1, Finset.sum_singleton]
    rw [heq]
    exact (Finset.aestronglyMeasurable_sum s.range fun c _ ↦
      (aestronglyMeasurable_primitive hf c).indicator
        (s.measurableSet_preimage {c})).congr
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x s.range _)
  have happrox_tendsto : ∀ᵐ x ∂μ, Tendsto (fun k ↦ approx k x) atTop (𝓝 (primitive f x (v x))) := by
    filter_upwards [((isCaratheodoryOn_def Omega f).mp hf).2, hv.ae_eq_mk] with x hcont hxv
    rw [hxv]
    have hprim_cont : Continuous (primitive f x) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitive hcont t).continuousAt
    exact (hprim_cont.tendsto (v₀ x)).comp
      (SimpleFunc.tendsto_approxOn hv₀_meas trivial (by simp))
  exact aestronglyMeasurable_of_tendsto_ae atTop happrox_meas happrox_tendsto

private lemma exists_integrableOn_bound_of_inClassA {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) {r : ℝ} (hr : 0 < r) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn h Omega volume ∧ (∀ x, 0 ≤ h x) ∧
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
        ∀ t : ℝ, |t| ≤ r → |primitive f x t| ≤ h x := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  have hbdd_om : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))) := Fact.out
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd_om.measure_lt_top⟩
  have hs_le_of_mem : ∀ {t s : ℝ}, |t| ≤ r → s ∈ uIoc 0 t → |s| ≤ r := by
    intro t s ht hs
    rw [uIoc] at hs
    rcases le_total 0 t with ht0 | ht0
    · rw [min_eq_left ht0, max_eq_right ht0] at hs
      rw [abs_of_nonneg hs.1.le]
      exact hs.2.trans ((le_abs_self t).trans ht)
    · rw [min_eq_right ht0, max_eq_left ht0] at hs
      rw [abs_of_nonpos hs.2]
      linarith [hs.1, abs_of_nonpos ht0]
  by_cases hn : 2 ≤ n
  · obtain ⟨_, q, C, hq_pos, _, hC_nonneg, hbound⟩ := (inClassA_iff_of_two_le hn Omega f).mp hf
    let B : ℝ := C * (1 + r ^ q)
    refine ⟨fun _ ↦ r * B, integrableOn_const (hs := hbdd_om.measure_lt_top.ne),
      fun _ ↦ by positivity, ?_⟩
    filter_upwards [hbound] with x hx t ht
    rw [primitive_def, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun s hs ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs]
      refine (hx s).trans ?_
      have hpow : |s| ^ q ≤ r ^ q :=
        Real.rpow_le_rpow (abs_nonneg s) (hs_le_of_mem ht hs) hq_pos.le
      dsimp only [B]
      nlinarith
    · rw [sub_zero]
      have hmul : B * |t| ≤ B * r := mul_le_mul_of_nonneg_left ht (by positivity)
      linarith
  · obtain ⟨_, hdom⟩ := (inClassA_iff_of_lt_two (not_le.mp hn) Omega f).mp hf
    obtain ⟨h₀, hh₀_int, hh₀_bound⟩ := hdom r hr
    refine ⟨fun x ↦ r * max (h₀ x) 0, (hh₀_int.sup (integrableOn_const
      (hs := hbdd_om.measure_lt_top.ne))).const_mul r,
      fun x ↦ mul_nonneg hr.le (le_max_right _ _), ?_⟩
    filter_upwards [hh₀_bound] with x hx t ht
    rw [primitive_def, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max (h₀ x) 0)
      fun s hs ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs]
      exact (hx s (hs_le_of_mem ht hs)).trans (le_max_left _ _)
    · rw [sub_zero]
      have hmul : max (h₀ x) 0 * |t| ≤ max (h₀ x) 0 * r :=
        mul_le_mul_of_nonneg_left ht (le_max_right _ _)
      linarith

/-- **Test-function potential positivity (`even.tex` lines 77–102)**: if `f \in \mathcal{A}` is
even in `t` for almost every `x \in \Omega` and does not vanish identically in `t` on a set of
positive measure, then there exists `u \in H^1_0(\Omega)` such that
`\int_\Omega F(x, u(x))\,dx > 0`. -/
theorem exists_integral_primitive_pos {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (_hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hf : InClassA n Omega f)
    (heven : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
      ∀ t : ℝ, f x (-t) = f x t)
    (hpos_meas : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
      {x : EuclideanSpace ℝ (Fin n) | ∃ t : ℝ, f x t ≠ 0}) :
    ∃ u : DirichletH10 Omega, 0 < ∫ x in Omega, primitive f x (DirichletH10.valLp u x) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  have hbdd_om : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))) := Fact.out
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd_om.measure_lt_top⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∃ t : ℝ, f x t ≠ 0}
  let Eq : ℚ → Set (EuclideanSpace ℝ (Fin n)) := fun q ↦ {x | 0 < primitive f x (q : ℝ)}
  have hae_cover : ∀ᵐ x ∂μ, x ∈ S → x ∈ ⋃ q : ℚ, Eq q := by
    filter_upwards [((isCaratheodoryOn_def Omega f).mp hf.isCaratheodoryOn).2, heven]
      with x hcont hev ⟨t₀, ht₀⟩
    have hderiv0 : HasDerivAt (primitive f x) (f x t₀) t₀ := hasDerivAt_primitive hcont t₀
    have hex_ne : ∃ t : ℝ, primitive f x t ≠ 0 := by
      by_contra! hall0
      have heq_const : primitive f x = fun _ ↦ (0 : ℝ) := funext hall0
      rw [heq_const] at hderiv0
      exact ht₀ (hderiv0.unique (hasDerivAt_const t₀ (0 : ℝ)))
    obtain ⟨t₁, ht₁⟩ := hex_ne
    have hex_pos : ∃ t : ℝ, 0 < primitive f x t := by
      rcases lt_trichotomy (primitive f x t₁) 0 with hlt | heq | hgt
      · refine ⟨-t₁, ?_⟩
        rw [primitive_neg_of_even hev t₁]
        linarith
      · exact absurd heq ht₁
      · exact ⟨t₁, hgt⟩
    obtain ⟨t₂, ht₂⟩ := hex_pos
    have hprim_cont : Continuous (primitive f x) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitive hcont t).continuousAt
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
      (isOpen_lt continuous_const hprim_cont) ⟨t₂, ht₂⟩
    exact mem_iUnion.mpr ⟨q, hq⟩
  have hex_q₀ : ∃ q₀ : ℚ, 0 < μ (Eq q₀) := by
    by_contra! hall_zero
    have hunion_zero : μ (⋃ q : ℚ, Eq q) = 0 :=
      measure_iUnion_null fun q ↦ nonpos_iff_eq_zero.mp (hall_zero q)
    exact hpos_meas.ne' (nonpos_iff_eq_zero.mp ((measure_mono_ae hae_cover).trans hunion_zero.le))
  obtain ⟨q₀, hq₀_pos⟩ := hex_q₀
  let D : Set (EuclideanSpace ℝ (Fin n)) := (Omega : Set (EuclideanSpace ℝ (Fin n))) ∩ Eq q₀
  have hD_sub : D ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) := inter_subset_left
  have hD_vol_pos : 0 < volume D := by
    have heq : μ (Eq q₀) = volume D := by
      rw [Measure.restrict_apply' Omega.isOpen.measurableSet, inter_comm]
    rwa [← heq]
  have hmeas_ae := aestronglyMeasurable_primitive hf.isCaratheodoryOn (q₀ : ℝ)
  let g_mk : EuclideanSpace ℝ (Fin n) → ℝ := hmeas_ae.mk (fun x ↦ primitive f x (q₀ : ℝ))
  obtain ⟨N, hN_sub, hN_meas, _⟩ := exists_measurable_superset_of_null hmeas_ae.ae_eq_mk
  let D₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    ((Omega : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | 0 < g_mk x}) \ N
  have hD₁_meas : MeasurableSet D₁ :=
    (Omega.isOpen.measurableSet.inter (measurableSet_Ioi.preimage hmeas_ae.measurable_mk)).diff
      hN_meas
  have hD₁_sub_D : D₁ ⊆ D := by
    intro x ⟨⟨hxOm, hgx⟩, hxN⟩
    have heq_x : primitive f x (q₀ : ℝ) = g_mk x := by
      by_contra hne
      exact hxN (hN_sub hne)
    exact ⟨hxOm, by simpa [Eq, heq_x] using hgx⟩
  have hN_vol : volume (N ∩ (Omega : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    rwa [← Measure.restrict_apply' Omega.isOpen.measurableSet]
  have hD_sub_D₁N' : D ⊆ D₁ ∪ (N ∩ (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro x ⟨hxOm, hxEq⟩
    by_cases hxN : x ∈ N
    · exact Or.inr ⟨hxN, hxOm⟩
    · have heq_x : primitive f x (q₀ : ℝ) = g_mk x := by
        by_contra hne
        exact hxN (hN_sub hne)
      exact Or.inl ⟨⟨hxOm, by simpa [Eq, heq_x] using hxEq⟩, hxN⟩
  have hD₁_vol_pos : 0 < volume D₁ := by
    have hle : volume D ≤ volume D₁ := by
      calc
        volume D ≤ volume (D₁ ∪ (N ∩ (Omega : Set (EuclideanSpace ℝ (Fin n))))) :=
          measure_mono hD_sub_D₁N'
        _ ≤ volume D₁ + volume (N ∩ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
          measure_union_le _ _
        _ = volume D₁ := by rw [hN_vol, add_zero]
    exact hD_vol_pos.trans_le hle
  have hD₁_vol_lt_top : volume D₁ < ⊤ :=
    (measure_mono (hD₁_sub_D.trans hD_sub)).trans_lt hbdd_om.measure_lt_top
  obtain ⟨K, hKD₁, hK_comp, hK_lt_add⟩ :=
    hD₁_meas.exists_isCompact_lt_add hD₁_vol_lt_top.ne hD₁_vol_pos.ne'
  have hK_pos : 0 < volume K := by
    by_contra! h0
    rw [nonpos_iff_eq_zero.mp h0, zero_add] at hK_lt_add
    exact lt_irrefl _ hK_lt_add
  have hKD : K ⊆ D := hKD₁.trans hD₁_sub_D
  have hK_om : K ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) := hKD.trans hD_sub
  let r₀ : ℝ := |(q₀ : ℝ)| + 1
  obtain ⟨hdom, hhdom_int, _, hhdom_bound⟩ :=
    exists_integrableOn_bound_of_inClassA hf (by positivity : 0 < r₀)
  let I_K : ℝ := ∫ x in K, primitive f x (q₀ : ℝ)
  have hK_int : IntegrableOn (fun x ↦ primitive f x (q₀ : ℝ)) K volume := by
    refine (hhdom_int.mono_set hK_om).mono'
      (hmeas_ae.mono_measure (Measure.restrict_mono hK_om le_rfl)) ?_
    filter_upwards [ae_mono (Measure.restrict_mono hK_om le_rfl) hhdom_bound] with x hx
    rw [Real.norm_eq_abs]
    exact hx (q₀ : ℝ) (by dsimp only [r₀]; linarith)
  have hIK_pos : 0 < I_K := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hK_int]
    · refine hK_pos.trans_le (measure_mono fun x hxK ↦ ?_)
      exact Set.mem_inter (Function.mem_support.mpr (ne_of_gt (hKD hxK).2)) hxK
    · filter_upwards [ae_restrict_mem hK_comp.measurableSet] with x hxK
      exact le_of_lt (hKD hxK).2
  have htend_zero := hhdom_int.integrable.tendsto_setIntegral_nhds_zero
    (tendsto_comap : Tendsto (⇑μ) (comap (⇑μ) (𝓝 0)) (𝓝 0))
  have hev_ball : ∀ᶠ E in comap (⇑μ) (𝓝 0), ∫ x in E, hdom x ∂μ ∈ Metric.ball 0 (I_K / 2) :=
    htend_zero.eventually (Metric.ball_mem_nhds 0 (half_pos hIK_pos))
  rw [Filter.eventually_comap] at hev_ball
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := (ENNReal.nhds_zero_basis.mem_iff).mp hev_ball
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  obtain ⟨V, hKV, hV_open, hV_lt⟩ := hK_comp.exists_isOpen_lt_add (μ := volume) hδ_pos.ne'
  let U : Set (EuclideanSpace ℝ (Fin n)) := V ∩ (Omega : Set (EuclideanSpace ℝ (Fin n)))
  have hU_open : IsOpen U := hV_open.inter Omega.isOpen
  have hKU : K ⊆ U := subset_inter hKV hK_om
  have hU_om : U ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) := inter_subset_right
  have hUK_lt : volume (U \ K) < δ := by
    refine (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans_lt ?_
    have hadd : volume (V \ K) + volume (V ∩ K) = volume V :=
      measure_sdiff_add_inter V hK_meas
    have hadd' : volume (V \ K) + volume K = volume V := by
      simpa only [inter_eq_right.mpr hKV] using hadd
    exact (ENNReal.add_lt_add_iff_right hK_comp.measure_lt_top.ne).mp
      (hadd'.trans_lt (add_comm (volume K) δ ▸ hV_lt))
  obtain ⟨φ, hφ01, hφ1_nhds, hφ_supp⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞)) hK_comp hU_open hKU hU_om
  have hφ1 : ∀ x ∈ K, φ x = 1 := hφ1_nhds.self_of_nhdsSet
  let u₀ : DirichletH10 Omega :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let u : DirichletH10 Omega := (q₀ : ℝ) • u₀
  refine ⟨u, ?_⟩
  have hu_ae : ∀ᵐ x ∂μ, DirichletH10.valLp u x = (q₀ : ℝ) * φ x := by
    have h1 : DirichletH10.valLp u = (q₀ : ℝ) • DirichletH10.valLp u₀ := map_smul _ _ _
    have h2 : DirichletH10.valLp u₀ =ᵐ[μ] (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [DirichletH10.valLp_apply]
      exact TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) φ
    filter_upwards [Lp.coeFn_smul (q₀ : ℝ) (DirichletH10.valLp u₀), h2] with x hx1 hx2
    rw [h1, hx1, Pi.smul_apply, hx2, smul_eq_mul]
  let g_u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ primitive f x ((q₀ : ℝ) * φ x)
  have hg_meas : AEStronglyMeasurable g_u μ :=
    aestronglyMeasurable_primitive_comp hf.isCaratheodoryOn
      (measurable_const.mul φ.continuous.measurable).aestronglyMeasurable
  have hg_int : IntegrableOn g_u Omega volume := by
    refine hhdom_int.mono' hg_meas ?_
    filter_upwards [hhdom_bound] with x hx
    rw [Real.norm_eq_abs]
    refine hx ((q₀ : ℝ) * φ x) ?_
    rw [abs_mul, abs_of_nonneg (hφ01 x).1]
    have hmul : |(q₀ : ℝ)| * φ x ≤ |(q₀ : ℝ)| * 1 :=
      mul_le_mul_of_nonneg_left (hφ01 x).2 (abs_nonneg _)
    dsimp only [r₀]
    linarith
  have hint_eq : (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) = ∫ x in Omega, g_u x :=
    integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hint_eq]
  have hint_Om : ∫ x in Omega, g_u x =
      (∫ x in U, g_u x) + ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))) \ U, g_u x := by
    nth_rw 1 [(union_sdiff_cancel hU_om).symm]
    exact setIntegral_union disjoint_sdiff_self_right
      (Omega.isOpen.measurableSet.diff hU_open.measurableSet)
      (hg_int.mono_set hU_om) (hg_int.mono_set sdiff_subset)
  have hint_U : ∫ x in U, g_u x = (∫ x in K, g_u x) + ∫ x in U \ K, g_u x := by
    nth_rw 1 [(union_sdiff_cancel hKU).symm]
    exact setIntegral_union disjoint_sdiff_self_right
      (hU_open.measurableSet.diff hK_meas)
      (hg_int.mono_set hK_om) (hg_int.mono_set (sdiff_subset.trans hU_om))
  have hint_compl : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))) \ U, g_u x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [g_u, image_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 (hφ_supp h))]
  have hint_K : ∫ x in K, g_u x = I_K :=
    setIntegral_congr_fun hK_meas fun x hxK ↦ by simp [g_u, hφ1 x hxK]
  have hint_UK : -(∫ x in U \ K, hdom x) ≤ ∫ x in U \ K, g_u x := by
    rw [← integral_neg]
    refine setIntegral_mono_ae_restrict (hhdom_int.mono_set (sdiff_subset.trans hU_om)).neg
      (hg_int.mono_set (sdiff_subset.trans hU_om)) ?_
    filter_upwards [ae_mono (Measure.restrict_mono (sdiff_subset.trans hU_om) le_rfl) hhdom_bound]
      with x hx
    have hle := hx ((q₀ : ℝ) * φ x) (by
      rw [abs_mul, abs_of_nonneg (hφ01 x).1]
      have hmul : |(q₀ : ℝ)| * φ x ≤ |(q₀ : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left (hφ01 x).2 (abs_nonneg _)
      dsimp only [r₀]
      linarith)
    linarith [neg_abs_le (primitive f x ((q₀ : ℝ) * φ x))]
  have hUK_bound : ∫ x in U \ K, hdom x < I_K / 2 := by
    have hμ_lt : μ (U \ K) < δ :=
      (Measure.restrict_apply_le (Omega : Set (EuclideanSpace ℝ (Fin n))) (U \ K)).trans_lt hUK_lt
    have hmem_ball := hδ_ball hμ_lt (U \ K) rfl
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      Measure.restrict_restrict_of_subset (sdiff_subset.trans hU_om)] at hmem_ball
    exact (le_abs_self _).trans_lt hmem_ball
  linarith

end TestPotentialPositivity

/-! ### Properties of `\Gamma(t) = \int_0^t \gamma(s)\,ds` (`even.tex` lines 103, 124–130) -/

section GammaPrimitive

/-- The primitive `\Gamma(t) = \int_0^t \gamma(s)\,ds` of `\gamma : \mathbb{R} \to \mathbb{R}`. -/
def gammaPrim (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, γ s

/-- Unfolding formula for `gammaPrim`. -/
theorem gammaPrim_def (γ : ℝ → ℝ) (t : ℝ) :
    gammaPrim γ t = ∫ s in (0 : ℝ)..t, γ s := by
  simp [gammaPrim]

/-- `\Gamma(0) = 0`. -/
@[simp]
theorem gammaPrim_zero (γ : ℝ → ℝ) : gammaPrim γ 0 = 0 := by
  simp [gammaPrim]

/-- Fundamental theorem of calculus for `gammaPrim`. -/
theorem hasDerivAt_gammaPrim {γ : ℝ → ℝ} (hcont : Continuous γ) (t : ℝ) :
    HasDerivAt (gammaPrim γ) (γ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- If `\gamma` is odd, then `\Gamma(t) = \int_0^t \gamma(s)\,ds` is even. -/
theorem gammaPrim_even {γ : ℝ → ℝ} (hodd : ∀ s : ℝ, γ (-s) = -γ s) (t : ℝ) :
    gammaPrim γ (-t) = gammaPrim γ t := by
  simp only [gammaPrim]
  have h1 : (∫ s in (0 : ℝ)..t, γ (-s)) = ∫ s in (0 : ℝ)..t, (-γ s) :=
    intervalIntegral.integral_congr fun s _ ↦ hodd s
  rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm,
    intervalIntegral.integral_neg] at h1
  linarith

private lemma gamma_pos_of_pos {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hzero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hpos1 : 0 < γ 1) {s : ℝ} (hs : 0 < s) :
    0 < γ s := by
  by_contra! hle
  have hlt : γ s < 0 := lt_of_le_of_ne hle fun heq ↦ hs.ne' ((hzero s).mp heq)
  rcases le_total s 1 with hs1 | h1s
  · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hs1 hcont.continuousOn
      ⟨hlt.le, hpos1.le⟩
    exact (hs.trans_le hc_mem.1).ne' ((hzero c).mp hc_eq)
  · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' h1s hcont.continuousOn
      ⟨hlt.le, hpos1.le⟩
    exact (zero_lt_one.trans_le hc_mem.1).ne' ((hzero c).mp hc_eq)

/-- Under the hypotheses of Theorem 1 on `\gamma`, `\Gamma(t) > 0` for every `t \neq 0`. -/
theorem gammaPrim_pos_of_ne_zero {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hodd : ∀ s : ℝ, γ (-s) = -γ s) (hzero : ∀ s : ℝ, γ s = 0 ↔ s = 0)
    (hpos1 : 0 < γ 1) {t : ℝ} (ht : t ≠ 0) :
    0 < gammaPrim γ t := by
  have hpos_int : ∀ r : ℝ, 0 < r → 0 < gammaPrim γ r := by
    intro r hr
    rw [gammaPrim_def]
    exact intervalIntegral.integral_pos hr hcont.continuousOn
      (fun s hs ↦ le_of_lt (gamma_pos_of_pos hcont hzero hpos1 hs.1))
      ⟨r / 2, ⟨(half_pos hr).le, (half_lt_self hr).le⟩,
        gamma_pos_of_pos hcont hzero hpos1 (half_pos hr)⟩
  rcases lt_trichotomy t 0 with hlt | heq | hgt
  · rw [← gammaPrim_even hodd]
    exact hpos_int (-t) (neg_pos.mpr hlt)
  · exact absurd heq ht
  · exact hpos_int t hgt

/-- Under the hypotheses of Theorem 1 on `\gamma`, `\Gamma(t) \ge 0` for all `t \in \mathbb{R}`. -/
theorem gammaPrim_nonneg {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hodd : ∀ s : ℝ, γ (-s) = -γ s) (hzero : ∀ s : ℝ, γ s = 0 ↔ s = 0)
    (hpos1 : 0 < γ 1) (t : ℝ) :
    0 ≤ gammaPrim γ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact le_of_lt (gammaPrim_pos_of_ne_zero hcont hodd hzero hpos1 ht)

/-- Under the hypotheses of Theorem 1 on `\gamma`, `|s| \le |t|` implies
`\Gamma(s) \le \Gamma(t)`. -/
theorem gammaPrim_mono_abs {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hodd : ∀ s : ℝ, γ (-s) = -γ s) (hzero : ∀ s : ℝ, γ s = 0 ↔ s = 0)
    (hpos1 : 0 < γ 1) {s t : ℝ} (hst : |s| ≤ |t|) :
    gammaPrim γ s ≤ gammaPrim γ t := by
  have hmono_nonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → gammaPrim γ a ≤ gammaPrim γ b := by
    intro a b ha hab
    have hsub : gammaPrim γ b - gammaPrim γ a = ∫ u in a..b, γ u := by
      simp only [gammaPrim]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
      linarith
    have hint_nonneg : 0 ≤ ∫ u in a..b, γ u := by
      refine intervalIntegral.integral_nonneg hab fun u hu ↦ ?_
      have hu0 : 0 ≤ u := ha.trans hu.1
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · rw [(hzero 0).mpr rfl]
      · exact le_of_lt (gamma_pos_of_pos hcont hzero hpos1 hu_pos)
    linarith
  have heq_abs : ∀ r : ℝ, gammaPrim γ r = gammaPrim γ |r| := by
    intro r
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, gammaPrim_even hodd]
  rw [heq_abs s, heq_abs t]
  exact hmono_nonneg |s| |t| (abs_nonneg s) hst

/-- Linear upper growth for `\Gamma(t)`: if `\limsup_{t \to +\infty} \Gamma(t) / t < +\infty`,
then there exist `c_1, c_2 > 0` such that `\Gamma(t) \le c_1 |t| + c_2` for all
`t \in \mathbb{R}`. -/
theorem exists_linear_bound_gammaPrim {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hodd : ∀ s : ℝ, γ (-s) = -γ s)
    (hlimsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t : ℝ, gammaPrim γ t ≤ c₁ * |t| + c₂ := by
  set L : EReal := Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop
  have hex_M : ∃ M : ℝ, 0 < M ∧ L < (M : EReal) := by
    rcases eq_bot_or_bot_lt L with hbot | hgt
    · exact ⟨1, zero_lt_one, hbot ▸ EReal.bot_lt_coe 1⟩
    · refine ⟨max L.toReal 0 + 1, by positivity, ?_⟩
      calc
        L = (L.toReal : EReal) := (EReal.coe_toReal hlimsup.ne hgt.ne').symm
        _ < ((max L.toReal 0 + 1 : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left L.toReal 0])
  obtain ⟨M, hM_pos, hLM⟩ := hex_M
  have hev_real : ∀ᶠ t : ℝ in Filter.atTop, gammaPrim γ t / t < M :=
    (Filter.eventually_lt_of_limsup_lt hLM).mono fun t ht ↦ EReal.coe_lt_coe_iff.mp ht
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_real
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := by positivity
  have hprim_cont : Continuous (gammaPrim γ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gammaPrim hcont t).continuousAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image (hprim_cont.continuousOn (s := Icc 0 T))
  refine ⟨M, max B₀ 0 + 1, hM_pos, by positivity, fun t ↦ ?_⟩
  have heq_abs : gammaPrim γ t = gammaPrim γ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, gammaPrim_even hodd]
  rw [heq_abs]
  rcases le_or_gt |t| T with hle | hgt
  · have hle_B : gammaPrim γ |t| ≤ B₀ := hB₀ (mem_image_of_mem _ ⟨abs_nonneg t, hle⟩)
    have hnonneg : 0 ≤ M * |t| := mul_nonneg hM_pos.le (abs_nonneg t)
    linarith [le_max_left B₀ 0]
  · have hdiv_le : gammaPrim γ |t| / |t| ≤ M := (hT₀ |t| ((le_max_left T₀ 1).trans hgt.le)).le
    have hmul_le : gammaPrim γ |t| ≤ M * |t| := (div_le_iff₀ (hT_pos.trans hgt)).mp hdiv_le
    linarith [le_max_right B₀ 0]

end GammaPrimitive

/-! ### Positivity of `\eta^*` (`even.tex` lines 103–105) -/

section EtaStar

private lemma integral_primitive_valLp_zero {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    ∫ x in Omega, primitive f x (DirichletH10.valLp (0 : DirichletH10 Omega) x) = 0 := by
  have hval0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
      DirichletH10.valLp (0 : DirichletH10 Omega) x = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)
  refine integral_eq_zero_of_ae (hval0.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, primitive_zero]
  rfl

/-- The Rayleigh-type supremum
`\eta^* := \sup_{u \in H^1_0(\Omega) \setminus \{0\}} \Gamma(\int_\Omega F(x, u(x))\,dx) / \|u\|^2`
in `[0, +\infty]`. -/
def etaStar {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (γ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (u : DirichletH10 Omega) (_ : u ≠ 0),
    ENNReal.ofReal
      (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) / ‖u‖ ^ 2)

/-- Unfolding formula for `etaStar`. -/
theorem etaStar_def {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (γ : ℝ → ℝ) :
    etaStar Omega f γ =
      ⨆ (u : DirichletH10 Omega) (_ : u ≠ 0),
        ENNReal.ofReal
          (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) / ‖u‖ ^ 2) := by
  simp [etaStar]

/-- Strict positivity of `\eta^*` under Theorem 1's hypotheses on `f` and `\gamma`. -/
theorem etaStar_pos {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hf : InClassA n Omega f)
    (heven : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
      ∀ t : ℝ, f x (-t) = f x t)
    (hpos_meas : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
      {x : EuclideanSpace ℝ (Fin n) | ∃ t : ℝ, f x t ≠ 0})
    (γ : ℝ → ℝ) (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1) :
    0 < etaStar Omega f γ := by
  obtain ⟨u₀, hu₀_pos⟩ := exists_integral_primitive_pos Omega hOmega f hf heven hpos_meas
  have hu₀_ne : u₀ ≠ 0 := by
    rintro rfl
    linarith [integral_primitive_valLp_zero Omega f]
  have hnorm_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  have hgamma_pos :
      0 < gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u₀ x)) :=
    gammaPrim_pos_of_ne_zero hγ_cont hγ_odd hγ_zero hγ_pos1 hu₀_pos.ne'
  have hterm_pos :
      0 < ENNReal.ofReal
        (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u₀ x)) / ‖u₀‖ ^ 2) :=
    ENNReal.ofReal_pos.mpr (div_pos hgamma_pos hnorm_pos)
  rw [etaStar_def]
  exact hterm_pos.trans_le
    ((le_iSup (fun _ : u₀ ≠ 0 ↦
      ENNReal.ofReal
        (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u₀ x)) / ‖u₀‖ ^ 2))
      hu₀_ne).trans
      (le_iSup (fun u : DirichletH10 Omega ↦ ⨆ (_ : u ≠ 0),
        ENNReal.ofReal
          (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) / ‖u‖ ^ 2)) u₀))

/-- Quadratic upper bound `\Gamma(\int_\Omega F(x, u(x))\,dx) \le \eta^* \|u\|^2` whenever
`\eta^* < +\infty`. -/
theorem gammaPrim_le_etaStar_mul_norm_sq {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (γ : ℝ → ℝ)
    (hfin : etaStar Omega f γ ≠ ⊤) (u : DirichletH10 Omega) :
    gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) ≤
      (etaStar Omega f γ).toReal * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [integral_primitive_valLp_zero Omega f]
    simp
  · have hle_iSup :
        ENNReal.ofReal
          (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) / ‖u‖ ^ 2) ≤
        etaStar Omega f γ := by
      rw [etaStar_def]
      exact (le_iSup (fun _ : u ≠ 0 ↦
        ENNReal.ofReal
          (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) / ‖u‖ ^ 2)) hu).trans
        (le_iSup (fun v : DirichletH10 Omega ↦ ⨆ (_ : v ≠ 0),
          ENNReal.ofReal
            (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp v x)) / ‖v‖ ^ 2)) u)
    have htoReal :
        gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) / ‖u‖ ^ 2 ≤
          (etaStar Omega f γ).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle_iSup
    exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp htoReal

end EtaStar

/-! ### Auxiliary functional `P(u, \lambda)` and strict minimax inequality (2)
(`even.tex` lines 108–166) -/

section AuxiliaryMinimax

/-- The auxiliary functional
`P(u, \lambda) = \frac{1}{2} \|u\|^2 - \lambda \int_\Omega F(x, u(x))\,dx
- \mu \alpha(\lambda) (\Gamma(\int_\Omega F(x, u(x))\,dx) + a)` from `even.tex` line 109. -/
def auxP {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (α : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (γ : ℝ → ℝ) (μ a : ℝ)
    (u : DirichletH10 Omega) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - lam * (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) -
    μ * α lam * (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) + a)

/-- Unfolding formula for `auxP`. -/
theorem auxP_def {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (α : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (γ : ℝ → ℝ) (μ a : ℝ)
    (u : DirichletH10 Omega) (lam : ℝ) :
    auxP Omega α f γ μ a u lam =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - lam * (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) -
        μ * α lam * (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) + a) := by
  simp [auxP]

/-- Evaluation of `auxP` at `u = 0`: `P(0, \lambda) = -\mu a \alpha(\lambda)`
(`even.tex` line 116). -/
@[simp]
theorem auxP_zero {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (α : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (γ : ℝ → ℝ) (μ a lam : ℝ) :
    auxP Omega α f γ μ a 0 lam = -μ * a * α lam := by
  rw [auxP_def, integral_primitive_valLp_zero Omega f]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_sub, gammaPrim_zero, zero_add]
  ring

/-- Concavity of `\lambda \mapsto P(u, \lambda)` on `\mathbb{R}`. -/
theorem concaveOn_auxP_lam {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    {α : ℝ → ℝ} (hα_conv : ConvexOn ℝ univ α)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {γ : ℝ → ℝ}
    (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1)
    {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (u : DirichletH10 Omega) :
    ConcaveOn ℝ univ (fun lam : ℝ ↦ auxP Omega α f γ μ a u lam) := by
  let I_u : ℝ := ∫ x in Omega, primitive f x (DirichletH10.valLp u x)
  let B_u : ℝ := gammaPrim γ I_u + a
  have hBu_nonneg : 0 ≤ μ * B_u := by
    have hgamma := gammaPrim_nonneg hγ_cont hγ_odd hγ_zero hγ_pos1 I_u
    dsimp only [B_u]
    positivity
  have hlin : ConcaveOn ℝ univ (fun lam : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - lam * I_u) := by
    refine ⟨convex_univ, fun x _ y _ a' b' _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith
  have hneg_α : ConcaveOn ℝ univ (-fun lam : ℝ ↦ (μ * B_u) • α lam) :=
    (hα_conv.smul hBu_nonneg).neg
  refine (hlin.add hneg_α).congr fun lam _ ↦ ?_
  rw [auxP_def]
  simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul, I_u, B_u]
  ring

/-- Continuity of `\lambda \mapsto P(u, \lambda)` on `\mathbb{R}`. -/
theorem continuous_auxP_lam {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    {α : ℝ → ℝ} (hα_cont : Continuous α)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (γ : ℝ → ℝ) (μ a : ℝ)
    (u : DirichletH10 Omega) :
    Continuous (fun lam : ℝ ↦ auxP Omega α f γ μ a u lam) := by
  simp_rw [auxP_def]
  fun_prop

private lemma convexOn_subgradient_le {α : ℝ → ℝ} (hconv : ConvexOn ℝ univ α)
    (hdiff : Differentiable ℝ α) (x y : ℝ) :
    α x + deriv α x * (y - x) ≤ α y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsl := ConvexOn.deriv_le_slope hconv (mem_univ x) (mem_univ y) hlt (hdiff x)
    rw [slope_def_field] at hsl
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hsl
    linarith
  · simp
  · have hsl := ConvexOn.slope_le_deriv hconv (mem_univ y) (mem_univ x) hgt (hdiff x)
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hsl
    linarith

private lemma strictConvexOn_strictMono_deriv {α : ℝ → ℝ}
    (hstrict : StrictConvexOn ℝ univ α) (hdiff : Differentiable ℝ α) :
    StrictMono (deriv α) := by
  intro x y hxy
  let m : ℝ := (x + y) / 2
  have hxm : x < m := by dsimp only [m]; linarith
  have hmy : m < y := by dsimp only [m]; linarith
  have hx_le := ConvexOn.deriv_le_slope hstrict.convexOn (mem_univ x) (mem_univ m) hxm (hdiff x)
  have hy_ge := ConvexOn.slope_le_deriv hstrict.convexOn (mem_univ m) (mem_univ y) hmy (hdiff y)
  have hmid_lt : α m < (1 / 2 : ℝ) * α x + (1 / 2 : ℝ) * α y := by
    have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = m := by
      simp only [m, smul_eq_mul]; ring
    have h := hstrict.2 (mem_univ x) (mem_univ y) hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rwa [hcomb, smul_eq_mul, smul_eq_mul] at h
  have hsl_lt : slope α x m < slope α m y := by
    rw [slope_def_field, slope_def_field]
    rw [div_lt_div_iff₀ (sub_pos.mpr hxm) (sub_pos.mpr hmy)]
    have hden_eq : y - m = m - x := by dsimp only [m]; ring
    rw [hden_eq]
    nlinarith
  exact hx_le.trans_lt (hsl_lt.trans_le hy_ge)

private lemma tendsto_auxP_lam_cocompact_atBot {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    {α : ℝ → ℝ} (hstrict : StrictConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hsurj : Function.Surjective (deriv α))
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {γ : ℝ → ℝ}
    (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1)
    {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (u : DirichletH10 Omega) :
    Tendsto (fun lam : ℝ ↦ auxP Omega α f γ μ a u lam) (cocompact ℝ) atBot := by
  let I_u : ℝ := ∫ x in Omega, primitive f x (DirichletH10.valLp u x)
  let B_u : ℝ := gammaPrim γ I_u + a
  have hBu_pos : 0 < μ * B_u := by
    have hgamma := gammaPrim_nonneg hγ_cont hγ_odd hγ_zero hγ_pos1 I_u
    dsimp only [B_u]
    positivity
  have hBu_ne : B_u ≠ 0 := right_ne_zero_of_mul hBu_pos.ne'
  obtain ⟨lam₁, hlam₁⟩ := hsurj ((-I_u - 1) / (μ * B_u))
  obtain ⟨lam₂, hlam₂⟩ := hsurj ((-I_u + 1) / (μ * B_u))
  have hatBot : Tendsto (fun lam : ℝ ↦ auxP Omega α f γ μ a u lam) atBot atBot := by
    let C₁ : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2 - (μ * B_u) * α lam₁ + (-I_u - 1) * lam₁
    have hle₁ : ∀ lam : ℝ, auxP Omega α f γ μ a u lam ≤ C₁ + lam := by
      intro lam
      have hsub := convexOn_subgradient_le hstrict.convexOn hdiff lam₁ lam
      rw [hlam₁] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub hBu_pos.le
      have hcancel : (μ * B_u) * ((-I_u - 1) / (μ * B_u) * (lam - lam₁)) =
          (-I_u - 1) * (lam - lam₁) := by
        field_simp [hBu_pos.ne', hBu_ne]
      rw [auxP_def]
      dsimp only [C₁, I_u, B_u] at hmul hcancel ⊢
      linarith
    exact tendsto_atBot_mono hle₁ (tendsto_const_nhds.add_atBot tendsto_id)
  have hatTop : Tendsto (fun lam : ℝ ↦ auxP Omega α f γ μ a u lam) atTop atBot := by
    let C₂ : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2 - (μ * B_u) * α lam₂ + (-I_u + 1) * lam₂
    have hle₂ : ∀ lam : ℝ, auxP Omega α f γ μ a u lam ≤ C₂ - lam := by
      intro lam
      have hsub := convexOn_subgradient_le hstrict.convexOn hdiff lam₂ lam
      rw [hlam₂] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub hBu_pos.le
      have hcancel : (μ * B_u) * ((-I_u + 1) / (μ * B_u) * (lam - lam₂)) =
          (-I_u + 1) * (lam - lam₂) := by
        field_simp [hBu_pos.ne', hBu_ne]
      rw [auxP_def]
      dsimp only [C₂, I_u, B_u] at hmul hcancel ⊢
      linarith
    have hsub_atBot : Tendsto (fun lam : ℝ ↦ C₂ - lam) atTop atBot := by
      have hneg : Tendsto (fun lam : ℝ ↦ -lam) atTop atBot := Filter.tendsto_neg_atTop_atBot
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg
    exact tendsto_atBot_mono hle₂ hsub_atBot
  rw [cocompact_eq_atBot_atTop]
  exact hatBot.sup hatTop

private lemma upperSemicontinuous_tendsto_cocompact_atBot_exists_max {g : ℝ → ℝ}
    (husc : UpperSemicontinuous g) (hcoc : Tendsto g (cocompact ℝ) atBot) :
    ∃ lam₀ : ℝ, ∀ lam : ℝ, g lam ≤ g lam₀ := by
  have hev : ∀ᶠ lam : ℝ in cocompact ℝ, g lam < g 0 :=
    hcoc.eventually (Iio_mem_atBot (g 0))
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.hasBasis_cocompact.eventually_iff.mp hev
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨lam₀, _, hlam₀_max⟩ :=
    (husc.upperSemicontinuousOn (Icc (-R) R)).exists_isMaxOn
      (⟨(0 : ℝ), ⟨by linarith, by linarith⟩⟩ : (Icc (-R) R).Nonempty) isCompact_Icc
  refine ⟨lam₀, fun lam ↦ ?_⟩
  rcases le_or_gt |lam| R with hle | hgt
  · rw [abs_le] at hle
    exact hlam₀_max hle
  · have hnotK : lam ∈ Kᶜ := by
      intro hmem
      have hdist := Metric.mem_closedBall.mp (hR₀ hmem)
      rw [Real.dist_eq, sub_zero] at hdist
      linarith [le_max_left R₀ 1]
    have hlt0 : g lam < g 0 := hK_out hnotK
    have h0_le : g 0 ≤ g lam₀ := hlam₀_max ⟨by linarith, by linarith⟩
    linarith

/-- Fiber upper boundedness of `\lambda \mapsto P(u, \lambda)` on `\mathbb{R}`. -/
theorem bddAbove_range_auxP_lam {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    {α : ℝ → ℝ} (hstrict : StrictConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hsurj : Function.Surjective (deriv α))
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {γ : ℝ → ℝ}
    (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1)
    {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) (u : DirichletH10 Omega) :
    BddAbove (range fun lam : ℝ ↦ auxP Omega α f γ μ a u lam) := by
  obtain ⟨lam₀, hmax⟩ := upperSemicontinuous_tendsto_cocompact_atBot_exists_max
    (continuous_auxP_lam Omega hdiff.continuous f γ μ a u).upperSemicontinuous
    (tendsto_auxP_lam_cocompact_atBot Omega hstrict hdiff hsurj f hγ_cont hγ_odd hγ_zero hγ_pos1
      hμ ha u)
  exact ⟨auxP Omega α f γ μ a u lam₀, by rintro _ ⟨lam, rfl⟩; exact hmax lam⟩

private lemma exists_subquadratic_bound {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn g Omega volume ∧
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
        ∀ t : ℝ, |primitive f x t| ≤ ε * t ^ 2 + g x := by
  have hev : ∀ᶠ t : ℝ in cocompact ℝ,
      (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2) < ENNReal.ofReal ε :=
    hsubquad.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.hasBasis_cocompact.eventually_iff.mp hev
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨hdom, hhdom_int, hhdom_nonneg, hhdom_bound⟩ :=
    exists_integrableOn_bound_of_inClassA hf hR_pos
  refine ⟨hdom, hhdom_int, ?_⟩
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hhdom_bound] with x hxOm hx_bd t
  rcases le_or_gt |t| R with hle | hgt
  · have h1 := hx_bd t hle
    have h2 : 0 ≤ ε * t ^ 2 := mul_nonneg hε.le (sq_nonneg t)
    linarith
  · have hnotK : t ∈ Kᶜ := by
      intro hmem
      have hdist := Metric.mem_closedBall.mp (hR₀ hmem)
      rw [Real.dist_eq, sub_zero] at hdist
      linarith [le_max_left R₀ 1]
    have hlt_div :
        (⨆ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal |primitive f y t|) / ENNReal.ofReal (t ^ 2) < ENNReal.ofReal ε :=
      hK_out hnotK
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero (abs_pos.mp (hR_pos.trans hgt))
    have hsq_ne_zero : ENNReal.ofReal (t ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hsq_pos).ne'
    have hsup_lt :
        (⨆ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal |primitive f y t|) < ENNReal.ofReal (ε * t ^ 2) := by
      have hmul :=
        (ENNReal.div_lt_iff (Or.inl hsq_ne_zero) (Or.inl ENNReal.ofReal_ne_top)).mp hlt_div
      rwa [← ENNReal.ofReal_mul hε.le] at hmul
    have hx_le_sup :
        ENNReal.ofReal |primitive f x t| ≤
          ⨆ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ENNReal.ofReal |primitive f y t| :=
      le_iSup_of_le x (le_iSup (fun _ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) ↦
        ENNReal.ofReal |primitive f x t|) hxOm)
    have hx_lt : |primitive f x t| < ε * t ^ 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hsq_pos)).mp (hx_le_sup.trans_lt hsup_lt)
    linarith [hhdom_nonneg x]

private lemma exists_quad_lower_bound_auxP {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {α : ℝ → ℝ} (hconv : ConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hα0_pos : 0 < α 0) (hderiv0 : deriv α 0 = 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_limsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤)
    {μ : ℝ} (hμ : 0 < μ) (a lam : ℝ) :
    ∃ β : ℝ, ∀ u : DirichletH10 Omega,
      (1 / 4 : ℝ) * ‖u‖ ^ 2 - β ≤ auxP Omega α f γ μ a u lam := by
  have hα_nonneg : 0 ≤ α lam := by
    have hsub := convexOn_subgradient_le hconv hdiff 0 lam
    rw [hderiv0] at hsub
    linarith
  obtain ⟨c₁, c₂, hc₁_pos, _, hgamma_lin⟩ :=
    exists_linear_bound_gammaPrim hγ_cont hγ_odd hγ_limsup
  let K_lam : ℝ := |lam| + μ * α lam * c₁
  have hK_nonneg : 0 ≤ K_lam := by dsimp only [K_lam]; positivity
  let lam₁ : ℝ := firstDirichletEigenvalue Omega
  have hlam₁_pos : 0 < lam₁ := firstDirichletEigenvalue_pos hOmega
  let ε : ℝ := lam₁ / (4 * (K_lam + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨g_ε, hg_int, hg_bound⟩ :=
    exists_subquadratic_bound hf hsubquad hε_pos
  let C_ε : ℝ := ∫ x in Omega, g_ε x
  refine ⟨K_lam * C_ε + μ * α lam * (c₂ + a), fun u ↦ ?_⟩
  have hval_sq_int : IntegrableOn (fun x ↦ (DirichletH10.valLp u x) ^ 2) Omega volume :=
    (Lp.memLp (DirichletH10.valLp u)).integrable_sq
  have hprim_abs_int :
      IntegrableOn (fun x ↦ |primitive f x (DirichletH10.valLp u x)|) Omega volume := by
    refine ((hval_sq_int.const_mul ε).add hg_int).mono'
      (aestronglyMeasurable_primitive_comp hf.isCaratheodoryOn
        (Lp.aestronglyMeasurable (DirichletH10.valLp u))).norm ?_
    filter_upwards [hg_bound] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    exact hx (DirichletH10.valLp u x)
  have hint_abs_le :
      (∫ x in Omega, |primitive f x (DirichletH10.valLp u x)|) ≤
        ε * (∫ x in Omega, (DirichletH10.valLp u x) ^ 2) + C_ε := by
    have hsum_int :
        (∫ x in Omega, (ε * (DirichletH10.valLp u x) ^ 2 + g_ε x)) =
          ε * (∫ x in Omega, (DirichletH10.valLp u x) ^ 2) + C_ε := by
      rw [integral_add (hval_sq_int.const_mul ε) hg_int, integral_const_mul]
    rw [← hsum_int]
    refine setIntegral_mono_ae_restrict hprim_abs_int ((hval_sq_int.const_mul ε).add hg_int) ?_
    filter_upwards [hg_bound] with x hx
    exact hx (DirichletH10.valLp u x)
  have hpoinc :
      ε * (∫ x in Omega, (DirichletH10.valLp u x) ^ 2) ≤ (ε / lam₁) * ‖u‖ ^ 2 := by
    have h2 : ∫ x in Omega, (DirichletH10.valLp u x) ^ 2 ≤ ‖u‖ ^ 2 / lam₁ :=
      (le_div_iff₀' hlam₁_pos).mpr (firstDirichletEigenvalue_mul_integral_sq_le u)
    calc
      ε * (∫ x in Omega, (DirichletH10.valLp u x) ^ 2) ≤ ε * (‖u‖ ^ 2 / lam₁) :=
        mul_le_mul_of_nonneg_left h2 hε_pos.le
      _ = (ε / lam₁) * ‖u‖ ^ 2 := by ring
  let I_u : ℝ := ∫ x in Omega, primitive f x (DirichletH10.valLp u x)
  have hIu_abs : |I_u| ≤ ∫ x in Omega, |primitive f x (DirichletH10.valLp u x)| :=
    abs_integral_le_integral_abs
  have hgamma_le :
      gammaPrim γ I_u ≤ c₁ * (∫ x in Omega, |primitive f x (DirichletH10.valLp u x)|) + c₂ := by
    have h1 := hgamma_lin I_u
    have h2 := mul_le_mul_of_nonneg_left hIu_abs hc₁_pos.le
    linarith
  have hterm1 : lam * I_u ≤ |lam| * (∫ x in Omega, |primitive f x (DirichletH10.valLp u x)|) :=
    (le_abs_self (lam * I_u)).trans
      ((abs_mul lam I_u).le.trans (mul_le_mul_of_nonneg_left hIu_abs (abs_nonneg lam)))
  have hterm2 :
      μ * α lam * (gammaPrim γ I_u + a) ≤
        (μ * α lam * c₁) * (∫ x in Omega, |primitive f x (DirichletH10.valLp u x)|) +
          μ * α lam * (c₂ + a) := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hgamma_le a)
      (by positivity : 0 ≤ μ * α lam)
    linarith
  have hK_eps : K_lam * (ε / lam₁) ≤ 1 / 4 := by
    dsimp only [ε]
    have hdiv : K_lam * (lam₁ / (4 * (K_lam + 1)) / lam₁) = (K_lam / (K_lam + 1)) * (1 / 4) := by
      field_simp [hlam₁_pos.ne', (by positivity : K_lam + 1 ≠ 0)]
    rw [hdiv]
    have hfrac : K_lam / (K_lam + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hcomb :
      lam * I_u + μ * α lam * (gammaPrim γ I_u + a) ≤
        (1 / 4 : ℝ) * ‖u‖ ^ 2 + (K_lam * C_ε + μ * α lam * (c₂ + a)) := by
    have hsum12 :
        lam * I_u + μ * α lam * (gammaPrim γ I_u + a) ≤
          K_lam * (∫ x in Omega, |primitive f x (DirichletH10.valLp u x)|) +
            μ * α lam * (c₂ + a) := by
      dsimp only [K_lam]
      linarith
    have hmulK :
        K_lam * (∫ x in Omega, |primitive f x (DirichletH10.valLp u x)|) ≤
          K_lam * ((ε / lam₁) * ‖u‖ ^ 2 + C_ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hK_nonneg
    have hquad_le : (K_lam * (ε / lam₁)) * ‖u‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hK_eps (sq_nonneg ‖u‖)
    linarith
  rw [auxP_def]
  dsimp only [I_u] at hcomb ⊢
  linarith

/-- Norm-coercivity of `u \mapsto P(u, \lambda)` on `H^1_0(\Omega)` for every
`\lambda \in \mathbb{R}` (`even.tex` lines 124–140). -/
theorem isNormCoercive_auxP {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {α : ℝ → ℝ} (hconv : ConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hα0_pos : 0 < α 0) (hderiv0 : deriv α 0 = 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_limsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤)
    {μ : ℝ} (hμ : 0 < μ) (a lam : ℝ) :
    TauCeti.IsNormCoercive
      (fun u : DirichletH10 Omega ↦ (auxP Omega α f γ μ a u lam : EReal)) := by
  obtain ⟨β, hβ⟩ := exists_quad_lower_bound_auxP Omega hOmega hconv hdiff hα0_pos hderiv0
    hf hsubquad hγ_cont hγ_odd hγ_limsup hμ a lam
  refine TauCeti.isNormCoercive_of_rpow_norm_le (β := β) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 : ℝ) ≤ 2) fun u ↦ ?_
  rw [Real.rpow_two, EReal.coe_le_coe_iff]
  exact hβ u

/-- Fiber lower boundedness of `u \mapsto P(u, \lambda)` on `H^1_0(\Omega)`. -/
theorem bddBelow_range_auxP_u {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {α : ℝ → ℝ} (hconv : ConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hα0_pos : 0 < α 0) (hderiv0 : deriv α 0 = 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_limsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤)
    {μ : ℝ} (hμ : 0 < μ) (a lam : ℝ) :
    BddBelow (range fun u : DirichletH10 Omega ↦ auxP Omega α f γ μ a u lam) := by
  obtain ⟨β, hβ⟩ := exists_quad_lower_bound_auxP Omega hOmega hconv hdiff hα0_pos hderiv0
    hf hsubquad hγ_cont hγ_odd hγ_limsup hμ a lam
  refine ⟨-β, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 := by positivity
  linarith [hβ u]

/-- Upper boundedness of `\lambda \mapsto \inf_{u \in H^1_0(\Omega)} P(u, \lambda)` on
`\mathbb{R}`. -/
theorem bddAbove_range_iInf_auxP {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {α : ℝ → ℝ} (hstrict : StrictConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hsurj : Function.Surjective (deriv α)) (hα0_pos : 0 < α 0) (hderiv0 : deriv α 0 = 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1)
    (hγ_limsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤)
    {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    BddAbove (range fun lam : ℝ ↦ ⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam) := by
  obtain ⟨M, hM⟩ := bddAbove_range_auxP_lam Omega hstrict hdiff hsurj f hγ_cont hγ_odd hγ_zero
    hγ_pos1 hμ ha 0
  refine ⟨M, ?_⟩
  rintro _ ⟨lam, rfl⟩
  have hbdd_u := bddBelow_range_auxP_u Omega hOmega hstrict.convexOn hdiff hα0_pos hderiv0
    hf hsubquad hγ_cont hγ_odd hγ_limsup hμ a lam
  exact (ciInf_le hbdd_u 0).trans (hM (mem_range_self lam))

/-- Lower boundedness of `u \mapsto \sup_{\lambda \in \mathbb{R}} P(u, \lambda)` on
`H^1_0(\Omega)`. -/
theorem bddBelow_range_iSup_auxP {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {α : ℝ → ℝ} (hstrict : StrictConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hsurj : Function.Surjective (deriv α)) (hα0_pos : 0 < α 0) (hderiv0 : deriv α 0 = 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1)
    (hγ_limsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤)
    {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    BddBelow (range fun u : DirichletH10 Omega ↦ ⨆ lam : ℝ, auxP Omega α f γ μ a u lam) := by
  obtain ⟨m, hm⟩ := bddBelow_range_auxP_u Omega hOmega hstrict.convexOn hdiff hα0_pos hderiv0
    hf hsubquad hγ_cont hγ_odd hγ_limsup hμ a 0
  refine ⟨m, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hbdd_lam := bddAbove_range_auxP_lam Omega hstrict hdiff hsurj f hγ_cont hγ_odd hγ_zero
    hγ_pos1 hμ ha u
  exact (hm (mem_range_self u)).trans (le_ciSup hbdd_lam 0)

/-- **Strict minimax inequality `(2)` (`even.tex` lines 112–166)**: under the hypotheses of
Theorem 1 and `\mu > \frac{1}{2 \alpha(0) \eta^*}`, the auxiliary functional `P(u, \lambda)`
satisfies `\sup_{\lambda \in \mathbb{R}} \inf_{u \in H^1_0(\Omega)} P(u, \lambda) <
\inf_{u \in H^1_0(\Omega)} \sup_{\lambda \in \mathbb{R}} P(u, \lambda)`. -/
theorem strict_minimax_auxP {n : ℕ} [NeZero n]
    (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {α : ℝ → ℝ} (hstrict : StrictConvexOn ℝ univ α) (hdiff : Differentiable ℝ α)
    (hα_coc : Tendsto α (cocompact ℝ) atTop)
    (hα0_pos : 0 < α 0) (hderiv0 : deriv α 0 = 0) (hsurj : Function.Surjective (deriv α))
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (heven : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
      ∀ t : ℝ, f x (-t) = f x t)
    (hpos_meas : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
      {x : EuclideanSpace ℝ (Fin n) | ∃ t : ℝ, f x t ≠ 0})
    (hsubquad : Tendsto
      (fun t : ℝ ↦ (⨆ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal |primitive f x t|) / ENNReal.ofReal (t ^ 2))
      (cocompact ℝ) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_cont : Continuous γ) (hγ_odd : ∀ s : ℝ, γ (-s) = -γ s)
    (hγ_zero : ∀ s : ℝ, γ s = 0 ↔ s = 0) (hγ_pos1 : 0 < γ 1)
    (hγ_limsup : Filter.limsup (fun t : ℝ ↦ ((gammaPrim γ t / t : ℝ) : EReal)) Filter.atTop < ⊤)
    {μ a : ℝ} (hμ_gt : 1 / (2 * ENNReal.ofReal (α 0) * etaStar Omega f γ) < ENNReal.ofReal μ)
    (ha : 0 < a)
    (hwlsc : ∀ lam : ℝ,
      TauCeti.IsWeakSeqLowerSemicontinuous
        (fun u : DirichletH10 Omega ↦ (auxP Omega α f γ μ a u lam : EReal))) :
    (⨆ lam : ℝ, (⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam)) <
      ⨅ u : DirichletH10 Omega, (⨆ lam : ℝ, auxP Omega α f γ μ a u lam) := by
  have hμ_pos : 0 < μ := ENNReal.ofReal_pos.mp (pos_of_gt hμ_gt)
  have hbdd_u : ∀ lam : ℝ,
      BddBelow (range fun u : DirichletH10 Omega ↦ auxP Omega α f γ μ a u lam) :=
    bddBelow_range_auxP_u Omega hOmega hstrict.convexOn hdiff hα0_pos hderiv0
      hf hsubquad hγ_cont hγ_odd hγ_limsup hμ_pos a
  have hbdd_lam : ∀ u : DirichletH10 Omega,
      BddAbove (range fun lam : ℝ ↦ auxP Omega α f γ μ a u lam) :=
    bddAbove_range_auxP_lam Omega hstrict hdiff hsurj f hγ_cont hγ_odd hγ_zero hγ_pos1 hμ_pos ha
  have hle_minmax :
      (⨆ lam : ℝ, (⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam)) ≤
        ⨅ u : DirichletH10 Omega, (⨆ lam : ℝ, auxP Omega α f γ μ a u lam) := by
    refine ciSup_le fun lam ↦ le_ciInf fun u ↦ ?_
    exact (ciInf_le (hbdd_u lam) u).trans (le_ciSup (hbdd_lam u) lam)
  refine lt_of_le_of_ne hle_minmax fun heq_minmax ↦ ?_
  -- Step 1: attain `sup_lam inf_u P(u, lam)` at some `lam_star` (`even.tex` lines 115–122)
  let phiInf : ℝ → ℝ := fun lam ↦ ⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam
  have hphiInf_usc : UpperSemicontinuous phiInf := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro y
    have heq_pre : phiInf ⁻¹' Ici y =
        ⋂ u : DirichletH10 Omega, {lam : ℝ | y ≤ auxP Omega α f γ μ a u lam} := by
      ext lam
      simp only [phiInf, mem_preimage, mem_Ici, mem_iInter, mem_ofPred_eq]
      exact le_ciInf_iff (hbdd_u lam)
    rw [heq_pre]
    exact isClosed_iInter fun u ↦
      isClosed_Ici.preimage (continuous_auxP_lam Omega hdiff.continuous f γ μ a u)
  have hphiInf_coc : Tendsto phiInf (cocompact ℝ) atBot := by
    have hle0 : ∀ lam : ℝ, phiInf lam ≤ -μ * a * α lam := fun lam ↦ by
      rw [← auxP_zero Omega α f γ μ a lam]
      exact ciInf_le (hbdd_u lam) 0
    exact tendsto_atBot_mono hle0 (hα_coc.const_mul_atTop_of_neg (by nlinarith))
  obtain ⟨lam_star, hlam_star⟩ :=
    upperSemicontinuous_tendsto_cocompact_atBot_exists_max hphiInf_usc hphiInf_coc
  have hsup_eq : (⨆ lam : ℝ, (⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam)) =
      ⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam_star :=
    le_antisymm (ciSup_le hlam_star)
      (le_ciSup (bddAbove_range_iInf_auxP Omega hOmega hstrict hdiff hsurj hα0_pos hderiv0
        hf hsubquad hγ_cont hγ_odd hγ_zero hγ_pos1 hγ_limsup hμ_pos ha) lam_star)
  -- Step 2: attain `inf_u sup_lam P(u, lam)` at some `u_star` (`even.tex` lines 123–142)
  let psiSup : DirichletH10 Omega → ℝ := fun u ↦ ⨆ lam : ℝ, auxP Omega α f γ μ a u lam
  have hpsiSup_coerc :
      TauCeti.IsNormCoercive (fun u : DirichletH10 Omega ↦ (psiSup u : EReal)) := by
    refine (isNormCoercive_auxP Omega hOmega hstrict.convexOn hdiff hα0_pos hderiv0
      hf hsubquad hγ_cont hγ_odd hγ_limsup hμ_pos a 0).mono fun u ↦ ?_
    rw [EReal.coe_le_coe_iff]
    exact le_ciSup (hbdd_lam u) 0
  have hpsiSup_wlsc :
      TauCeti.IsWeakSeqLowerSemicontinuous (fun u : DirichletH10 Omega ↦ (psiSup u : EReal)) := by
    have heq_fn : (fun u : DirichletH10 Omega ↦ (psiSup u : EReal)) =
        fun u ↦ ⨆ lam : ℝ, (auxP Omega α f γ μ a u lam : EReal) := by
      ext u
      apply le_antisymm
      · set S : EReal := ⨆ lam : ℝ, (auxP Omega α f γ μ a u lam : EReal)
        rcases eq_top_or_lt_top S with htop | hlt_top
        · simp [htop]
        · have hne_bot : S ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le
            (le_iSup (fun lam : ℝ ↦ (auxP Omega α f γ μ a u lam : EReal)) 0))
          rw [← EReal.coe_toReal hlt_top.ne hne_bot, EReal.coe_le_coe_iff]
          refine ciSup_le fun lam ↦ ?_
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hlt_top.ne hne_bot]
          exact le_iSup (fun lam : ℝ ↦ (auxP Omega α f γ μ a u lam : EReal)) lam
      · exact iSup_le fun lam ↦ EReal.coe_le_coe_iff.mpr (le_ciSup (hbdd_lam u) lam)
    rw [heq_fn]
    exact TauCeti.isWeakSeqLowerSemicontinuous_iSup hwlsc
  obtain ⟨u_star, _, hu_star⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      Set.univ_nonempty TauCeti.isWeakSeqClosed_univ
      (hpsiSup_wlsc.isWeakSeqLowerSemicontinuousOn univ)
      (Or.inr (hpsiSup_coerc.isNormCoerciveOn univ))
  have hinf_eq : (⨅ u : DirichletH10 Omega, (⨆ lam : ℝ, auxP Omega α f γ μ a u lam)) =
      ⨆ lam : ℝ, auxP Omega α f γ μ a u_star lam :=
    le_antisymm
      (ciInf_le (bddBelow_range_iSup_auxP Omega hOmega hstrict hdiff hsurj hα0_pos hderiv0
        hf hsubquad hγ_cont hγ_odd hγ_zero hγ_pos1 hγ_limsup hμ_pos ha) u_star)
      (le_ciInf fun u ↦ EReal.coe_le_coe_iff.mp (hu_star.1 (mem_univ u)))
  -- Step 3: saddle point identity `(6)` (`even.tex` lines 143–144)
  have hchain1 : (⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam_star) ≤
      auxP Omega α f γ μ a u_star lam_star :=
    ciInf_le (hbdd_u lam_star) u_star
  have hchain2 : auxP Omega α f γ μ a u_star lam_star ≤
      ⨆ lam : ℝ, auxP Omega α f γ μ a u_star lam :=
    le_ciSup (hbdd_lam u_star) lam_star
  have hsaddle_inf : auxP Omega α f γ μ a u_star lam_star =
      ⨅ u : DirichletH10 Omega, auxP Omega α f γ μ a u lam_star := by
    linarith [hsup_eq, hinf_eq, heq_minmax]
  have hsaddle_sup : auxP Omega α f γ μ a u_star lam_star =
      ⨆ lam : ℝ, auxP Omega α f γ μ a u_star lam := by
    linarith [hsup_eq, hinf_eq, heq_minmax]
  -- Step 4: stationarity in `\lambda` at `(u_star, lam_star)` (`even.tex` lines 145–152)
  let I_star : ℝ := ∫ x in Omega, primitive f x (DirichletH10.valLp u_star x)
  let B_star : ℝ := gammaPrim γ I_star + a
  have hBstar_pos : 0 < μ * B_star := by
    have hgamma := gammaPrim_nonneg hγ_cont hγ_odd hγ_zero hγ_pos1 I_star
    dsimp only [B_star]
    positivity
  have hmax_lam : IsLocalMax (fun lam : ℝ ↦ auxP Omega α f γ μ a u_star lam) lam_star := by
    refine Filter.Eventually.of_forall fun lam ↦ ?_
    dsimp only
    rw [hsaddle_sup]
    exact le_ciSup (hbdd_lam u_star) lam
  have hderiv_lam :
      HasDerivAt (fun lam : ℝ ↦ auxP Omega α f γ μ a u_star lam)
        (-I_star - (μ * B_star) * deriv α lam_star) lam_star := by
    have h1 : HasDerivAt (fun lam : ℝ ↦ (1 / 2 : ℝ) * ‖u_star‖ ^ 2 - lam * I_star)
        (-I_star) lam_star := by
      simpa using
        ((hasDerivAt_id' lam_star).mul_const I_star).const_sub ((1 / 2 : ℝ) * ‖u_star‖ ^ 2)
    have h2 : HasDerivAt (fun lam : ℝ ↦ (μ * B_star) * α lam)
        ((μ * B_star) * deriv α lam_star) lam_star :=
      (hdiff lam_star).hasDerivAt.const_mul (μ * B_star)
    refine (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ ?_)
    simp only [Pi.sub_apply, auxP_def, I_star, B_star]
    ring
  have hstat : deriv α lam_star = -I_star / (μ * B_star) := by
    have h0 := hmax_lam.hasDerivAt_eq_zero hderiv_lam
    rw [eq_div_iff hBstar_pos.ne']
    linarith
  have hmono_deriv : StrictMono (deriv α) := strictConvexOn_strictMono_deriv hstrict hdiff
  -- Step 5: deduce `I_star = 0` via oddness of `F(x, \cdot)` (`even.tex` lines 153–159)
  have hIstar_zero : I_star = 0 := by
    by_contra hI_ne
    have hprod_neg : lam_star * I_star < 0 := by
      rcases lt_trichotomy I_star 0 with hlt | heq | hgt
      · have hderiv_pos : deriv α 0 < deriv α lam_star := by
          rw [hderiv0, hstat]
          exact div_pos (neg_pos.mpr hlt) hBstar_pos
        exact mul_neg_of_pos_of_neg (hmono_deriv.lt_iff_lt.mp hderiv_pos) hlt
      · exact absurd heq hI_ne
      · have hderiv_neg : deriv α lam_star < deriv α 0 := by
          rw [hderiv0, hstat]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hgt) hBstar_pos
        exact mul_neg_of_neg_of_pos (hmono_deriv.lt_iff_lt.mp hderiv_neg) hgt
    have hneg_int :
        (∫ x in Omega, primitive f x (DirichletH10.valLp (-u_star) x)) = -I_star := by
      have hval_neg :
          DirichletH10.valLp (-u_star) =ᵐ[volume.restrict Omega]
            fun x ↦ -DirichletH10.valLp u_star x := by
        rw [map_neg]
        exact Lp.coeFn_neg (DirichletH10.valLp u_star)
      calc
        (∫ x in Omega, primitive f x (DirichletH10.valLp (-u_star) x))
          = ∫ x in Omega, -primitive f x (DirichletH10.valLp u_star x) := by
              refine integral_congr_ae ?_
              filter_upwards [hval_neg, heven] with x hx hfx
              rw [hx, primitive_neg_of_even hfx]
        _ = -I_star := integral_neg _
    have hP_neg :
        auxP Omega α f γ μ a (-u_star) lam_star =
          auxP Omega α f γ μ a u_star lam_star + 2 * (lam_star * I_star) := by
      rw [auxP_def, auxP_def, norm_neg, hneg_int, gammaPrim_even hγ_odd]
      dsimp only [I_star]
      ring
    have hlt_min : auxP Omega α f γ μ a (-u_star) lam_star <
        auxP Omega α f γ μ a u_star lam_star := by
      linarith
    have hge_min : auxP Omega α f γ μ a u_star lam_star ≤
        auxP Omega α f γ μ a (-u_star) lam_star := by
      rw [hsaddle_inf]
      exact ciInf_le (hbdd_u lam_star) (-u_star)
    linarith
  -- Step 6: deduce `lam_star = 0` and `u_star = 0`, contradicting `\mu > 1 / (2 \alpha(0) \eta^*)`
  have hlam_star_zero : lam_star = 0 := by
    have h0 : deriv α lam_star = deriv α 0 := by
      rw [hstat, hIstar_zero, hderiv0]
      simp
    exact hmono_deriv.injective h0
  have hP_ustar :
      auxP Omega α f γ μ a u_star lam_star = (1 / 2 : ℝ) * ‖u_star‖ ^ 2 - μ * α 0 * a := by
    rw [hlam_star_zero, auxP_def]
    dsimp only [I_star] at hIstar_zero
    rw [hIstar_zero]
    simp only [mul_zero, sub_zero, gammaPrim_zero, zero_add]
  have hustar_zero : u_star = 0 := by
    have hle0 : auxP Omega α f γ μ a u_star lam_star ≤ auxP Omega α f γ μ a 0 lam_star := by
      rw [hsaddle_inf]
      exact ciInf_le (hbdd_u lam_star) 0
    rw [hP_ustar, hlam_star_zero, auxP_zero] at hle0
    have hnorm0 : ‖u_star‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
  have hmin0 : auxP Omega α f γ μ a u_star lam_star = -μ * α 0 * a := by
    rw [hP_ustar, hustar_zero]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_sub]
    ring
  have hthresh_lt :
      ENNReal.ofReal (1 / (2 * μ * α 0)) < etaStar Omega f γ := by
    have hden_pos : (0 : ℝ≥0∞) < 2 * ENNReal.ofReal (α 0) * etaStar Omega f γ := by
      have heta_pos := etaStar_pos Omega hOmega f hf heven hpos_meas γ hγ_cont hγ_odd hγ_zero
        hγ_pos1
      have hα0_enn : (0 : ℝ≥0∞) < ENNReal.ofReal (α 0) := ENNReal.ofReal_pos.mpr hα0_pos
      positivity
    have hmul1 : 1 < ENNReal.ofReal μ * (2 * ENNReal.ofReal (α 0) * etaStar Omega f γ) := by
      rwa [ENNReal.div_lt_iff (Or.inl hden_pos.ne') (Or.inr ENNReal.one_ne_top)] at hμ_gt
    have heq_ofReal :
        ENNReal.ofReal (2 * μ * α 0) = 2 * ENNReal.ofReal (α 0) * ENNReal.ofReal μ := by
      rw [show (2 : ℝ) * μ * α 0 = 2 * α 0 * μ by ring, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hpos_prod : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * μ * α 0) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * μ * α 0), ENNReal.ofReal_one,
      ENNReal.div_lt_iff (Or.inl hpos_prod.ne') (Or.inr ENNReal.one_ne_top), heq_ofReal]
    calc
      (1 : ℝ≥0∞) < ENNReal.ofReal μ * (2 * ENNReal.ofReal (α 0) * etaStar Omega f γ) := hmul1
      _ = etaStar Omega f γ * (2 * ENNReal.ofReal (α 0) * ENNReal.ofReal μ) := by ring
  rw [etaStar_def, lt_iSup_iff] at hthresh_lt
  obtain ⟨w, hw_lt⟩ := hthresh_lt
  rw [lt_iSup_iff] at hw_lt
  obtain ⟨hw_ne, hw_gt⟩ := hw_lt
  have hw_real :
      1 / (2 * μ * α 0) <
        gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp w x)) / ‖w‖ ^ 2 := by
    by_contra! hle
    have hle_enn :
        ENNReal.ofReal
          (gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp w x)) / ‖w‖ ^ 2) ≤
        ENNReal.ofReal (1 / (2 * μ * α 0)) :=
      ENNReal.ofReal_le_ofReal hle
    exact not_lt_of_ge hle_enn hw_gt
  have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hPw_lt : auxP Omega α f γ μ a w 0 < auxP Omega α f γ μ a u_star lam_star := by
    have hmul1 : ‖w‖ ^ 2 <
        2 * μ * α 0 * gammaPrim γ (∫ x in Omega, primitive f x (DirichletH10.valLp w x)) := by
      have h1 := (div_lt_div_iff₀ (by positivity : 0 < 2 * μ * α 0) hw_norm_pos).mp hw_real
      linarith
    rw [hmin0, auxP_def]
    simp only [zero_mul, sub_zero]
    linarith
  have hPw_ge : auxP Omega α f γ μ a u_star lam_star ≤ auxP Omega α f γ μ a w 0 := by
    rw [hsaddle_inf, hlam_star_zero]
    exact ciInf_le (hbdd_u 0) w
  linarith

end AuxiliaryMinimax

end Papers.arxiv_2607_17969
