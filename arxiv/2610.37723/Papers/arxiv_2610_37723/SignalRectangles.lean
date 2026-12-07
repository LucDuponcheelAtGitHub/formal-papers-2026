/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and wander from
   Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the
   Fermat-Wiles theorem", arXiv:2610.37723v1, https://arxiv.org/abs/2610.37723v1. Original paper
   copyright (c) 2026 Jan Moser, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_37723.GramGrid

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2610_37723.HardyLittlewoodEvolution
import Papers.arxiv_2610_37723.JacobsLadder

/-!
# Rectangular Signals $\mathcal{A}_2(n)$ and Sum Asymptotics

This module formalizes the rectangular-signal constructions and Section 4.1 sum asymptotic
(eqs. (4.7)–(4.10)) of Jan Moser's preprint `arXiv:2610.37723v1` (`JL83.tex`) without extra
paper-level assumptions on canonical `Mathlib` and `PaperLib` carriers (`hardyZ`,
`RiemannZeta.zetaMeanSq`, `RiemannZeta.jacobsLadderRevStep`, and `MeasureTheory.volume` on
$\mathbb{R}^2$).

## Main declarations

* `Papers.arxiv_2610_37723.rect2D`, `Papers.arxiv_2610_37723.area2D`,
  `Papers.arxiv_2610_37723.area2D_rect2D`, `Papers.arxiv_2610_37723.measurableSet_rect2D`,
  `Papers.arxiv_2610_37723.volume_rect2D_inter_eq_zero_of_le_horiz`,
  `Papers.arxiv_2610_37723.volume_rect2D_inter_eq_zero_of_le_vert`,
  `Papers.arxiv_2610_37723.volume_biUnion_eq_sum_of_inter_null`: closed axis-aligned
  rectangles in $\mathbb{R}^2$ and Lebesgue area additivity over null-intersecting unions.
* `Papers.arxiv_2610_37723.exists_meanValuePoint_continuous`,
  `Papers.arxiv_2610_37723.exists_meanValuePoint_hardyZ_sq`,
  `Papers.arxiv_2610_37723.gramMeanPoint`,
  `Papers.arxiv_2610_37723.hardyZ_sq_gramMeanPoint`: integral mean-value points $\tilde{t}(n)
  \in [t_n, t_{n+1}]$ for $Z^2(t)$ (eq. (4.7)).
* `Papers.arxiv_2610_37723.signalRectA2`,
  `Papers.arxiv_2610_37723.area2D_signalRectA2`,
  `Papers.arxiv_2610_37723.signalRectA2_sum_isEquivalent`: rectangular signals
  $\mathcal{A}_2(n)$ (eqs. (4.8)–(4.9)) and asymptotic sum
  $\sum_{T < t_n < \overset{1}{T}(T)} |\mathcal{A}_2(n)| \sim (1 - c) T$ (eq. (4.10)).

## Source correspondence

* Equations (4.7)–(4.10): Sections 1 and 2 declarations.

## Formalization notes

None in this module.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2610_37723

public section

/-! ### 1. 2D closed rectangles and Lebesgue area -/

/-- Closed axis-aligned rectangle $[a, b] \times [c, d] \subset \mathbb{R}^2$. -/
def rect2D (a b c d : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc a b ×ˢ Set.Icc c d

/-- Defining formula for `rect2D`. -/
theorem rect2D_def (a b c d : ℝ) :
    rect2D a b c d = Set.Icc a b ×ˢ Set.Icc c d := by
  rw [rect2D]

/-- Membership characterization for `rect2D`. -/
@[simp]
theorem mem_rect2D_iff {a b c d : ℝ} {p : ℝ × ℝ} :
    p ∈ rect2D a b c d ↔ (a ≤ p.1 ∧ p.1 ≤ b) ∧ (c ≤ p.2 ∧ p.2 ≤ d) := by
  rw [rect2D_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

/-- Two-dimensional Lebesgue area `MeasureTheory.volume.real S` of a subset
$S \subset \mathbb{R}^2$. -/
noncomputable def area2D (S : Set (ℝ × ℝ)) : ℝ :=
  MeasureTheory.volume.real S

/-- Defining formula for `area2D`. -/
theorem area2D_def (S : Set (ℝ × ℝ)) :
    area2D S = MeasureTheory.volume.real S := by
  rw [area2D]

/-- Nonnegativity of `area2D`. -/
theorem area2D_nonneg (S : Set (ℝ × ℝ)) : 0 ≤ area2D S :=
  MeasureTheory.measureReal_nonneg

/-- Exact Lebesgue area formula $|[a, b] \times [c, d]| = (b - a)(d - c)$ for $a \le b$ and
$c \le d$. -/
theorem area2D_rect2D {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    area2D (rect2D a b c d) = (b - a) * (d - c) := by
  rw [area2D_def, rect2D_def, Measure.real, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

/-- Measurability of every closed axis-aligned rectangle `rect2D`. -/
theorem measurableSet_rect2D (a b c d : ℝ) : MeasurableSet (rect2D a b c d) := by
  rw [rect2D_def]
  exact measurableSet_Icc.prod measurableSet_Icc

/-- Null intersection of horizontally abutting rectangles. -/
theorem volume_rect2D_inter_eq_zero_of_le_horiz {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (h : b₁ ≤ a₂) :
    MeasureTheory.volume (rect2D a₁ b₁ c₁ d₁ ∩ rect2D a₂ b₂ c₂ d₂) = 0 := by
  refine measure_mono_null (μ := MeasureTheory.volume) (t := {a₂} ×ˢ (Set.univ : Set ℝ)) ?_ ?_
  · intro p hp
    simp only [Set.mem_inter_iff, mem_rect2D_iff, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true] at hp ⊢
    linarith
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Null intersection of vertically abutting rectangles. -/
theorem volume_rect2D_inter_eq_zero_of_le_vert {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (h : d₁ ≤ c₂) :
    MeasureTheory.volume (rect2D a₁ b₁ c₁ d₁ ∩ rect2D a₂ b₂ c₂ d₂) = 0 := by
  refine measure_mono_null (μ := MeasureTheory.volume) (t := (Set.univ : Set ℝ) ×ˢ {c₂}) ?_ ?_
  · intro p hp
    simp only [Set.mem_inter_iff, mem_rect2D_iff, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, true_and] at hp ⊢
    linarith
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Volume additivity over finite unions with pairwise null intersections. -/
theorem volume_biUnion_eq_sum_of_inter_null {α : Type*}
    (S : Finset α) (f : α → Set (ℝ × ℝ))
    (hmeas : ∀ x ∈ S, MeasurableSet (f x))
    (hnull : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → MeasureTheory.volume (f x ∩ f y) = 0) :
    MeasureTheory.volume (⋃ x ∈ S, f x) = ∑ x ∈ S, MeasureTheory.volume (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hmeas_a : MeasurableSet (f a) := hmeas a (Finset.mem_insert_self a s)
    have hmeas_s : MeasurableSet (⋃ x ∈ s, f x) :=
      s.measurableSet_biUnion fun x hx ↦ hmeas x (Finset.mem_insert_of_mem hx)
    have hinter : MeasureTheory.volume (f a ∩ ⋃ x ∈ s, f x) = 0 := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff s.countable_toSet).mpr fun x hx ↦ ?_
      refine hnull a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) ?_
      rintro rfl
      exact ha hx
    have hadd := measure_union_add_inter (μ := MeasureTheory.volume) (f a) hmeas_s
    rw [hinter, add_zero] at hadd
    rw [hadd, ih (fun x hx ↦ hmeas x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy hxy ↦ hnull x (Finset.mem_insert_of_mem hx)
        y (Finset.mem_insert_of_mem hy) hxy)]

/-! ### 2. Mean-value points $\tilde{t}(n)$ and rectangular signals $\mathcal{A}_2(n)$ -/

/-- Integral mean-value theorem for any continuous real function $g : \mathbb{R} \to \mathbb{R}$ on
a nondegenerate interval $[a, b]$ ($a < b$). -/
theorem exists_meanValuePoint_continuous {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Set.Icc a b, g ξ = (1 / (b - a)) * ∫ t in a..b, g t := by
  have hle : a ≤ b := le_of_lt hab
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hle
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint_g : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have hlo_int : ∫ t in a..b, g xmin ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_g
      fun t ht ↦ hxmin_min ht
  have hhi_int : ∫ t in a..b, g t ≤ ∫ t in a..b, g xmax :=
    intervalIntegral.integral_mono_on hle hint_g intervalIntegrable_const
      fun t ht ↦ hxmax_max ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int hhi_int
  set μ := (1 / (b - a)) * ∫ t in a..b, g t
  have hμ_lo : g xmin ≤ μ := by
    dsimp only [μ]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hba]
    linarith
  have hμ_hi : μ ≤ g xmax := by
    dsimp only [μ]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hba]
    linarith
  rcases le_total xmin xmax with hxx | hxx
  · obtain ⟨ξ, hξ_sub, hξ_eq⟩ := intermediate_value_Icc hxx hg.continuousOn ⟨hμ_lo, hμ_hi⟩
    exact ⟨ξ, Set.Icc_subset_Icc hxmin_mem.1 hxmax_mem.2 hξ_sub, hξ_eq⟩
  · obtain ⟨ξ, hξ_sub, hξ_eq⟩ := intermediate_value_Icc' hxx hg.continuousOn ⟨hμ_lo, hμ_hi⟩
    exact ⟨ξ, Set.Icc_subset_Icc hxmax_mem.1 hxmin_mem.2 hξ_sub, hξ_eq⟩

/-- Existence of the mean-value point $\tilde{t}(n) \in [t_n, t_{n+1}]$ satisfying
$Z^2(\tilde{t}(n)) = \frac{1}{t_{n+1} - t_n} \int_{t_n}^{t_{n+1}} Z^2(t) \, dt$ (eq. (4.7)). -/
theorem exists_meanValuePoint_hardyZ_sq {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Set.Icc a b, hardyZ ξ ^ 2 = (1 / (b - a)) * ∫ t in a..b, hardyZ t ^ 2 :=
  exists_meanValuePoint_continuous (continuous_hardyZ.pow 2) hab

/-- Chosen mean-value point $\tilde{t}(n) \in [t_n, t_{n+1}]$ for the $n$-th local Gram interval
(eq. (4.7)). -/
noncomputable def gramMeanPoint (tLocal : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : tLocal n < tLocal (n + 1) then
    Classical.choose (exists_meanValuePoint_hardyZ_sq h)
  else
    tLocal n

/-- Membership $\tilde{t}(n) \in [t_n, t_{n+1}]$ whenever $t_n \le t_{n+1}$. -/
theorem gramMeanPoint_mem {tLocal : ℕ → ℝ} {n : ℕ} (hle : tLocal n ≤ tLocal (n + 1)) :
    gramMeanPoint tLocal n ∈ Set.Icc (tLocal n) (tLocal (n + 1)) := by
  classical
  rw [gramMeanPoint]
  split_ifs with hlt
  · exact (Classical.choose_spec (exists_meanValuePoint_hardyZ_sq hlt)).1
  · exact Set.left_mem_Icc.mpr hle

/-- Mean-value identity (eq. (4.7)):
$Z^2(\tilde{t}(n)) = \frac{1}{t_{n+1} - t_n} \int_{t_n}^{t_{n+1}} Z^2(t) \, dt$. -/
theorem hardyZ_sq_gramMeanPoint {tLocal : ℕ → ℝ} {n : ℕ} (hlt : tLocal n < tLocal (n + 1)) :
    hardyZ (gramMeanPoint tLocal n) ^ 2 =
      (1 / (tLocal (n + 1) - tLocal n)) * ∫ t in tLocal n..tLocal (n + 1), hardyZ t ^ 2 := by
  classical
  rw [gramMeanPoint]
  split_ifs
  exact (Classical.choose_spec (exists_meanValuePoint_hardyZ_sq hlt)).2

/-- The $n$-th rectangular signal
$\mathcal{A}_2(n) = [t_n, t_{n+1}] \times [0, Z^2(\tilde{t}(n))] \subset \mathbb{R}^2$
(eq. (4.8)). -/
noncomputable def signalRectA2 (tLocal : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  rect2D (tLocal n) (tLocal (n + 1)) 0 (hardyZ (gramMeanPoint tLocal n) ^ 2)

/-- Defining formula for `signalRectA2`. -/
theorem signalRectA2_def (tLocal : ℕ → ℝ) (n : ℕ) :
    signalRectA2 tLocal n =
      rect2D (tLocal n) (tLocal (n + 1)) 0 (hardyZ (gramMeanPoint tLocal n) ^ 2) := by
  rw [signalRectA2]

/-- Area formula (eq. (4.9)): $|\mathcal{A}_2(n)| = Z^2(\tilde{t}(n))(t_{n+1} - t_n)$. -/
theorem area2D_signalRectA2 {tLocal : ℕ → ℝ} {n : ℕ} (hle : tLocal n ≤ tLocal (n + 1)) :
    area2D (signalRectA2 tLocal n) =
      hardyZ (gramMeanPoint tLocal n) ^ 2 * (tLocal (n + 1) - tLocal n) := by
  rw [signalRectA2_def, area2D_rect2D hle (sq_nonneg _), sub_zero, mul_comm]

/-- Equation (4.10): for every admissible cutoff $\mu$,
$\sum_{T < t_n < \overset{1}{T}(T)} |\mathcal{A}_2(n)| \sim (1 - c) T$ as $T \to \infty$. -/
theorem signalRectA2_sum_isEquivalent {μ : ℝ → ℝ}
    (hμ : RiemannZeta.IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
        ∑ n ∈ Finset.Icc 1 (localGramCount μ T),
          area2D (signalRectA2 (localGramPoint T) n)) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
  have hmain :
      (fun T : ℝ ↦
        ∫ t in T..RiemannZeta.jacobsLadderRevStep μ T,
          ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
    have h1 := revIter_piece_integral_isEquivalent_base hμ (by omega : 1 ≤ 1)
    refine h1.congr_left ?_
    refine Eventually.of_forall fun T ↦ ?_
    simp only [Nat.sub_self, RiemannZeta.jacobsLadderRevIter_zero,
      RiemannZeta.jacobsLadderRevIter_succ]
  have hshift_pos :=
    RiemannZeta.zetaMeanSq_add_sub_zetaMeanSq_isBigO (4 * Real.pi) (by norm_num : (0 : ℝ) < 1 / 6)
  have hshift_neg :=
    (RiemannZeta.zetaMeanSq_add_sub_zetaMeanSq_isBigO (-4 * Real.pi)
      (by norm_num : (0 : ℝ) < 1 / 6)).comp_tendsto
      (RiemannZeta.tendsto_jacobsLadderRevStep_atTop hμ)
  have hT1_half :
      (fun T : ℝ ↦ RiemannZeta.jacobsLadderRevStep μ T ^ ((1 / 3 : ℝ) + 1 / 6)) =O[atTop]
        fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + 1 / 6) := by
    have hdiv :=
      tendsto_div_id_of_isEquivalent_id (RiemannZeta.jacobsLadderRevStep_isEquivalent_id hμ)
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 ^ ((1 / 3 : ℝ) + 1 / 6), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hdiv.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))] with T hT hratio
    have hhi : RiemannZeta.jacobsLadderRevStep μ T ≤ 2 * T := (div_le_iff₀ hT).mp hratio.2.le
    have hpos : 0 < RiemannZeta.jacobsLadderRevStep μ T := by
      have := (le_div_iff₀ hT).mp hratio.1.le
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hT.le _),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT.le]
    exact Real.rpow_le_rpow hpos.le hhi (by positivity)
  have hneg_O := hshift_neg.trans hT1_half
  have hsum_O :
      (fun T : ℝ ↦
        (∫ t in T..RiemannZeta.jacobsLadderRevStep μ T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          ∑ n ∈ Finset.Icc 1 (localGramCount μ T), area2D (signalRectA2 (localGramPoint T) n))
        =O[atTop] fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + 1 / 6) := by
    have hcomb := hshift_pos.norm_left.add hneg_O.norm_left
    rw [Asymptotics.isBigO_iff] at hcomb ⊢
    obtain ⟨C, hC_ev⟩ := hcomb
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (36 : ℝ), eventually_localGram_partition hμ,
      eventually_localGram_step_le_four_pi, hC_ev] with
      T hT36 ⟨h0, hN1, h36, ht0, ht1, hN1_lt, hN2_le, _, hmono⟩ h4pi hC
    have hsum_eq :
        ∑ n ∈ Finset.Icc 1 (localGramCount μ T), area2D (signalRectA2 (localGramPoint T) n) =
          RiemannZeta.zetaMeanSq (localGramPoint T (localGramCount μ T + 1)) -
            RiemannZeta.zetaMeanSq (localGramPoint T 1) := by
      have hterm : ∀ n ∈ Finset.Icc 1 (localGramCount μ T),
          area2D (signalRectA2 (localGramPoint T) n) =
            RiemannZeta.zetaMeanSq (localGramPoint T (n + 1)) -
              RiemannZeta.zetaMeanSq (localGramPoint T n) := by
        intro n _
        have hlt : localGramPoint T n < localGramPoint T (n + 1) := hmono (Nat.lt_succ_self n)
        rw [area2D_signalRectA2 hlt.le, hardyZ_sq_gramMeanPoint hlt]
        have hne : localGramPoint T (n + 1) - localGramPoint T n ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hmul : ((1 / (localGramPoint T (n + 1) - localGramPoint T n)) *
            ∫ t in localGramPoint T n..localGramPoint T (n + 1), hardyZ t ^ 2) *
            (localGramPoint T (n + 1) - localGramPoint T n) =
            ∫ t in localGramPoint T n..localGramPoint T (n + 1), hardyZ t ^ 2 := by
          field_simp [hne]
        rw [hmul]
        have hint_eq : ∫ t in localGramPoint T n..localGramPoint T (n + 1), hardyZ t ^ 2 =
            ∫ t in localGramPoint T n..localGramPoint T (n + 1),
              ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          exact (RiemannZeta.norm_riemannZeta_half_add_mul_I_sq_eq_hardyZ_sq t).symm
        rw [hint_eq, RiemannZeta.zetaMeanSq_def, RiemannZeta.zetaMeanSq_def]
        exact (intervalIntegral.integral_interval_sub_left
          (RiemannZeta.continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable _ _)
          (RiemannZeta.continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable _ _)).symm
      rw [Finset.sum_congr rfl hterm]
      have hIcc : Finset.Icc 1 (localGramCount μ T) =
          (Finset.range (localGramCount μ T)).image (fun j ↦ j + 1) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hr1, hrN⟩; exact ⟨r - 1, by omega, by omega⟩
        · rintro ⟨j, hjN, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_sub (fun j ↦ RiemannZeta.zetaMeanSq (localGramPoint T (j + 1)))
          (localGramCount μ T))
    have hint_eq :
        ∫ t in T..RiemannZeta.jacobsLadderRevStep μ T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
          RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T) -
            RiemannZeta.zetaMeanSq T := by
      rw [RiemannZeta.zetaMeanSq_def, RiemannZeta.zetaMeanSq_def]
      exact (intervalIntegral.integral_interval_sub_left
        (RiemannZeta.continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable _ _)
        (RiemannZeta.continuous_norm_riemannZeta_half_add_mul_I_sq.intervalIntegrable _ _)).symm
    have hsplit_diff :
        (∫ t in T..RiemannZeta.jacobsLadderRevStep μ T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          ∑ n ∈ Finset.Icc 1 (localGramCount μ T), area2D (signalRectA2 (localGramPoint T) n) =
        (RiemannZeta.zetaMeanSq (localGramPoint T 1) - RiemannZeta.zetaMeanSq T) +
          (RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T) -
            RiemannZeta.zetaMeanSq (localGramPoint T (localGramCount μ T + 1))) := by
      rw [hint_eq, hsum_eq]
      ring
    have hT_nn : 0 ≤ T := by linarith
    have ht1_le : localGramPoint T 1 ≤ T + 4 * Real.pi := by
      have h01 := h4pi 0
      rw [zero_add] at h01
      linarith
    have hb1_nn : 0 ≤ RiemannZeta.zetaMeanSq (localGramPoint T 1) - RiemannZeta.zetaMeanSq T :=
      sub_nonneg.mpr (RiemannZeta.strictMonoOn_zetaMeanSq.monotoneOn hT_nn
        (Set.mem_Ici.mpr (by linarith)) ht1.le)
    have hb1_le : RiemannZeta.zetaMeanSq (localGramPoint T 1) - RiemannZeta.zetaMeanSq T ≤
        ‖RiemannZeta.zetaMeanSq (T + 4 * Real.pi) - RiemannZeta.zetaMeanSq T‖ := by
      have hmono_b1 := RiemannZeta.strictMonoOn_zetaMeanSq.monotoneOn
        (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ localGramPoint T 1))
        (Set.mem_Ici.mpr (by linarith [Real.pi_pos])) ht1_le
      rw [Real.norm_eq_abs]
      exact (sub_le_sub_right hmono_b1 _).trans (le_abs_self _)
    have hN1_ge0 : 0 ≤ localGramPoint T (localGramCount μ T + 1) := by
      have := hmono.monotone (Nat.zero_le (localGramCount μ T + 1))
      linarith
    have hstepN : localGramPoint T (localGramCount μ T + 2) -
        localGramPoint T (localGramCount μ T + 1) ≤ 4 * Real.pi := by
      have hraw := h4pi (localGramCount μ T + 1)
      simpa only [add_assoc] using hraw
    have hT1_m_ge0 : 0 ≤ RiemannZeta.jacobsLadderRevStep μ T + (-4 * Real.pi) := by
      have h0_le : localGramPoint T 0 ≤ localGramPoint T (localGramCount μ T + 1) :=
        hmono.monotone (Nat.zero_le _)
      linarith [Real.pi_lt_four]
    have htN_ge : RiemannZeta.jacobsLadderRevStep μ T + (-4 * Real.pi) ≤
        localGramPoint T (localGramCount μ T + 1) := by
      linarith
    have hb2_nn : 0 ≤ RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T) -
        RiemannZeta.zetaMeanSq (localGramPoint T (localGramCount μ T + 1)) :=
      sub_nonneg.mpr (RiemannZeta.strictMonoOn_zetaMeanSq.monotoneOn hN1_ge0
        (Set.mem_Ici.mpr (by linarith)) hN1_lt.le)
    have hb2_le : RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T) -
        RiemannZeta.zetaMeanSq (localGramPoint T (localGramCount μ T + 1)) ≤
        ‖RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T + (-4 * Real.pi)) -
          RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T)‖ := by
      have hmono_b2 := RiemannZeta.strictMonoOn_zetaMeanSq.monotoneOn hT1_m_ge0 hN1_ge0 htN_ge
      rw [Real.norm_eq_abs, abs_sub_comm]
      have h1 : RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T) -
          RiemannZeta.zetaMeanSq (localGramPoint T (localGramCount μ T + 1)) ≤
          RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T) -
          RiemannZeta.zetaMeanSq (RiemannZeta.jacobsLadderRevStep μ T + (-4 * Real.pi)) :=
        sub_le_sub_left hmono_b2 _
      exact h1.trans (le_abs_self _)
    rw [hsplit_diff, Real.norm_of_nonneg (add_nonneg hb1_nn hb2_nn)]
    dsimp only [Pi.add_apply, Function.comp_def] at hC
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hC
    exact (add_le_add hb1_le hb2_le).trans hC
  have hdom : (fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + 1 / 6)) =o[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * T := by
    have hT : (fun T : ℝ ↦ T ^ ((1 / 3 : ℝ) + 1 / 6)) =o[atTop] fun T : ℝ ↦ T := by
      refine isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT h0
        exact absurd h0 hT.ne'
      · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by norm_num,
          show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hT, Real.rpow_one]
    exact hT.trans_isBigO
      ((isBigO_refl _ atTop).const_mul_right one_sub_eulerMascheroniConstant_ne_zero)
  have hsub := hmain.sub_isLittleO (hsum_O.trans_isLittleO hdom)
  refine hsub.congr_left ?_
  refine Eventually.of_forall fun T ↦ ?_
  dsimp only [Pi.sub_apply]
  ring

end

end Papers.arxiv_2610_37723
