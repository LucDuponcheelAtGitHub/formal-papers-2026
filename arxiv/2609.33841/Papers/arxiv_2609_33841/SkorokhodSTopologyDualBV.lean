module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841, https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33841.SkorokhodSTopologyBV

import Mathlib.Analysis.BoundedVariation
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Dual Total-Variation Estimate via Continuous Test Functions on `[0, T]`

This module proves the dual total-variation bound
(`totalVariationOn_toReal_le_of_stieltjesIntegralOn_le`) for càdlàg finite-variation functions
on `[0, T]` tested against continuous functions on `[0, T]` with uniform norm at most `1`, as
needed for the Banach–Steinhaus characterization of $S$-compactness in Example 4.11
(`Cadlaguity_ArXiv.tex:463–516`) of Adam Jakubowski, *Càdlàguity and compactness in submetric
spaces* (`arXiv:2609.33841v1`).

## Main declarations

- `Papers.arxiv_2609_33841.totalVariationOn_toReal_le_of_stieltjesIntegralOn_le`:
  dual bounded-variation estimate via continuous test functions on `[0, T]`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

section DualBVEstimate

private noncomputable def unitRamp (a b t : ℝ) : ℝ :=
  max 0 (min 1 ((t - a) / (b - a)))

private lemma continuous_unitRamp {a b : ℝ} : Continuous (unitRamp a b) := by
  unfold unitRamp
  have h1 : Continuous (fun t : ℝ ↦ (t - a) / (b - a)) :=
    (continuous_id.sub continuous_const).div_const _
  exact continuous_const.max (continuous_const.min h1)

private lemma unitRamp_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    unitRamp a b t = 0 := by
  unfold unitRamp
  have h1 : (t - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le
  have h2 : min 1 ((t - a) / (b - a)) ≤ 0 := min_le_of_right_le h1
  exact max_eq_left h2

private lemma unitRamp_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    unitRamp a b t = 1 := by
  unfold unitRamp
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  have h2 : min 1 ((t - a) / (b - a)) = 1 := min_eq_left h1
  rw [h2]
  norm_num

private lemma unitRamp_mem_Icc (a b t : ℝ) : unitRamp a b t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitRamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_sum_step_eval_le_one {N : ℕ} (σ₀ : ℝ) (σ : Fin N → ℝ)
    (hσ₀ : |σ₀| ≤ 1) (hσ : ∀ j : Fin N, |σ j| ≤ 1)
    (r : Fin N → ℝ) (hr_mem : ∀ j : Fin N, r j ∈ Set.Icc (0 : ℝ) 1)
    (hr_mono : ∀ j k : Fin N, j < k → 0 < r k → r j = 1) :
    let σprev : Fin N → ℝ := fun j ↦ if _h : j.1 = 0 then σ₀ else σ ⟨j.1 - 1, by omega⟩
    |σ₀ + ∑ j : Fin N, (σ j - σprev j) * r j| ≤ 1 := by
  classical
  intro σprev
  by_cases hnone : ∀ j : Fin N, r j = 0
  · simp [hnone, hσ₀]
  · push Not at hnone
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < r j
    have hS_ne : S.Nonempty := by
      rcases hnone with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (hr_mem j).1 (Ne.symm hj)⟩⟩
    let j₀ := S.max' hS_ne
    have hj₀_mem := S.max'_mem hS_ne
    have hsum : σ₀ + ∑ j : Fin N, (σ j - σprev j) * r j =
        (1 - r j₀) * σprev j₀ + r j₀ * σ j₀ := by
      have hpart : ∀ j : Fin N, (σ j - σprev j) * r j =
          (if j.1 < j₀.1 then σ j - σprev j else 0) +
            (if j = j₀ then (σ j₀ - σprev j₀) * r j₀ else 0) := by
        intro j
        rcases lt_trichotomy j j₀ with hlt | rfl | hgt
        · have hr1 : r j = 1 := hr_mono j j₀ hlt (Finset.mem_filter.mp hj₀_mem).2
          have hne : j ≠ j₀ := hlt.ne
          have hlt' : j.1 < j₀.1 := hlt
          simp [hlt', hne, hr1]
        · simp
        · have hnot : j ∉ S := fun h ↦ not_lt_of_ge (S.le_max' j h) hgt
          have hr0 : r j = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne (hr_mem j).1 (Ne.symm hne)⟩)
          have hlt' : ¬ j.1 < j₀.1 := not_lt.mpr hgt.le
          have hne : j ≠ j₀ := hgt.ne'
          simp [hlt', hne, hr0]
      rw [Finset.sum_congr rfl (fun j _ ↦ hpart j), Finset.sum_add_distrib]
      have htele : ∀ (m : ℕ) (hm : m < N),
          σ₀ + ∑ j : Fin N, (if j.1 < m then σ j - σprev j else 0) = σprev ⟨m, hm⟩ := by
        intro m hm
        induction m with
        | zero => simp [σprev]
        | succ m ih =>
          have hm0 : m < N := by omega
          have hstep : ∀ j : Fin N,
              (if j.1 < m + 1 then σ j - σprev j else 0) =
                (if j.1 < m then σ j - σprev j else 0) +
                  (if j.1 = m then σ j - σprev j else 0) := by
            intro j
            by_cases h1 : j.1 < m <;> by_cases h2 : j.1 = m <;> simp [h1, h2] <;> omega
          simp_rw [hstep, Finset.sum_add_distrib]
          have hsingle : (∑ j : Fin N, if j.1 = m then σ j - σprev j else 0) =
              σ ⟨m, hm0⟩ - σprev ⟨m, hm0⟩ := by
            rw [Finset.sum_eq_single ⟨m, hm0⟩]
            · simp
            · intro j _ hne
              have : j.1 ≠ m := fun h ↦ hne (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hprev_eq : σprev ⟨m + 1, hm⟩ = σ ⟨m, hm0⟩ := by
            simp [σprev]
          rw [hsingle, hprev_eq]
          linarith [ih hm0]
      have hsingle0 : (∑ j : Fin N, if j = j₀ then (σ j₀ - σprev j₀) * r j₀ else 0) =
          (σ j₀ - σprev j₀) * r j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 := htele j₀.1 j₀.2
      have hj₀_eq : (⟨j₀.1, j₀.2⟩ : Fin N) = j₀ := Fin.ext rfl
      rw [hj₀_eq] at h1
      rw [hsingle0]
      linarith
    rw [hsum]
    have hprev_bd : |σprev j₀| ≤ 1 := by
      dsimp only [σprev]
      split_ifs
      · exact hσ₀
      · exact hσ _
    have hr0 : 0 ≤ r j₀ := (hr_mem j₀).1
    have hr1 : 0 ≤ 1 - r j₀ := sub_nonneg.mpr (hr_mem j₀).2
    calc |(1 - r j₀) * σprev j₀ + r j₀ * σ j₀|
        ≤ |(1 - r j₀) * σprev j₀| + |r j₀ * σ j₀| := abs_add_le _ _
      _ = (1 - r j₀) * |σprev j₀| + r j₀ * |σ j₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr1, abs_of_nonneg hr0]
      _ ≤ (1 - r j₀) * 1 + r j₀ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hprev_bd hr1)
            (mul_le_mul_of_nonneg_left (hσ j₀) hr0)
      _ = 1 := by ring

/-- Dual total-variation bound: if a càdlàg finite-variation function `v` on `[0, T]` satisfies
`|stieltjesIntegralOn T f v| ≤ M` for every continuous `f` on `[0, T]` with `‖f‖_∞ ≤ 1`, then
`(totalVariationOn T v).toReal ≤ M`. -/
theorem totalVariationOn_toReal_le_of_stieltjesIntegralOn_le {T M : ℝ} (hT : 0 ≤ T) (_hM : 0 ≤ M)
    {v : ℝ → ℝ} (hv_cad : IsCadlagOn T v) (hv : eVariationOn v (Set.Icc (0 : ℝ) T) < ⊤)
    (hf_bound : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) T) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, |f t| ≤ 1) → |stieltjesIntegralOn T f v| ≤ M) :
    (totalVariationOn T v).toReal ≤ M := by
  classical
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hvar0 : eVariationOn v (Set.Icc (0 : ℝ) 0) = 0 :=
      eVariationOn.constant_on fun x hx y hy ↦ by
        rcases hx with ⟨x', hx', rfl⟩; rcases hy with ⟨y', hy', rfl⟩
        rw [le_antisymm hx'.2 hx'.1, le_antisymm hy'.2 hy'.1]
    rw [totalVariationOn_def, hvar0, add_zero, ENNReal.toReal_ofReal (abs_nonneg _)]
    have h1 := hf_bound (fun _ ↦ 1) continuousOn_const (fun _ _ ↦ by norm_num)
    simpa [stieltjesIntegralOn_one] using h1
  · suffices hforall : ∀ η : ℝ, 0 < η → (totalVariationOn T v).toReal ≤ M + η by
      by_contra hgt
      push Not at hgt
      have h1 := hforall (((totalVariationOn T v).toReal - M) / 2) (by linarith)
      linarith
    intro η hη
    have hpart_le : ∀ (N : ℕ) (_hN : 1 ≤ N) (w : Fin (N + 1) → ℝ),
        StrictMono w → w 0 = 0 → w ⟨N, Nat.lt_succ_self N⟩ = T →
        |v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)| ≤ M + η := by
      intro N hN w hw_mono hw0 hwT
      have hw_Icc : ∀ j : Fin (N + 1), w j ∈ Set.Icc (0 : ℝ) T := fun j ↦ by
        refine ⟨?_, ?_⟩
        · calc (0 : ℝ) = w 0 := hw0.symm
            _ ≤ w j := hw_mono.monotone (Fin.zero_le j)
        · calc w j ≤ w ⟨N, Nat.lt_succ_self N⟩ := hw_mono.monotone (Fin.le_last j)
            _ = T := hwT
      let σ₀ : ℝ := if 0 ≤ v 0 then 1 else -1
      let σ : Fin N → ℝ := fun j ↦ if 0 ≤ v (w j.succ) - v (w j.castSucc) then 1 else -1
      let σprev : Fin N → ℝ := fun j ↦ if h : j.1 = 0 then σ₀ else σ ⟨j.1 - 1, by omega⟩
      have hσ₀_abs : |σ₀| ≤ 1 := by
        by_cases h : 0 ≤ v 0
        · simp only [σ₀, h, ↓reduceIte]; norm_num
        · simp only [σ₀, h, ↓reduceIte]; norm_num
      have hσ_abs : ∀ j : Fin N, |σ j| ≤ 1 := fun j ↦ by
        by_cases h : 0 ≤ v (w j.succ) - v (w j.castSucc)
        · simp only [σ, h, ↓reduceIte]; norm_num
        · simp only [σ, h, ↓reduceIte]; norm_num
      have hσ₀_mul : σ₀ * v 0 = |v 0| := by
        by_cases h : 0 ≤ v 0
        · simp only [σ₀, h, ↓reduceIte, one_mul]; exact (abs_of_nonneg h).symm
        · simp only [σ₀, h, ↓reduceIte, neg_one_mul]; exact (abs_of_neg (lt_of_not_ge h)).symm
      have hσ_mul : ∀ j : Fin N, σ j * (v (w j.succ) - v (w j.castSucc)) =
          |v (w j.succ) - v (w j.castSucc)| := fun j ↦ by
        by_cases h : 0 ≤ v (w j.succ) - v (w j.castSucc)
        · simp only [σ, h, ↓reduceIte, one_mul]; exact (abs_of_nonneg h).symm
        · simp only [σ, h, ↓reduceIte, neg_one_mul]
          exact (abs_of_neg (lt_of_not_ge h)).symm
      let η₁ : ℝ := η / (8 * (N : ℝ))
      have hη₁_pos : 0 < η₁ := by positivity
      have hex_b : ∀ j : Fin N, ∃ b ∈ Set.Ioc (w j.castSucc) T,
          (eVariationOn v (Set.Icc (w j.castSucc) b)).toReal < η₁ := by
        intro j
        have hj_lt : j.castSucc < j.succ := Fin.lt_def.mpr (Nat.lt_succ_self j.1)
        have hj_Ico : w j.castSucc ∈ Set.Ico (0 : ℝ) T :=
          ⟨(hw_Icc j.castSucc).1, lt_of_lt_of_le (hw_mono hj_lt) (hw_Icc j.succ).2⟩
        exact eVariationOn_tendsto_zero_right hT_pos.le hj_Ico hη₁_pos hv_cad hv
      choose b hb_mem hb_var using hex_b
      have hN_fin_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let gaps : Fin N → ℝ := fun j ↦ min (b j - w j.castSucc) (w j.succ - w j.castSucc)
      have hgaps_pos : ∀ j : Fin N, 0 < gaps j := fun j ↦
        lt_min (sub_pos.mpr (hb_mem j).1)
          (sub_pos.mpr (hw_mono (Fin.lt_def.mpr (Nat.lt_succ_self j.1))))
      let gmin := Finset.univ.inf' hN_fin_ne gaps
      have hgmin_pos : 0 < gmin :=
        (Finset.lt_inf'_iff hN_fin_ne).mpr fun j _ ↦ hgaps_pos j
      let δ := gmin / 4
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt : ∀ j : Fin N, 3 * δ < b j - w j.castSucc ∧
          3 * δ < w j.succ - w j.castSucc := fun j ↦ by
        have hle : gmin ≤ gaps j := Finset.inf'_le gaps (Finset.mem_univ j)
        have h1 : gmin ≤ b j - w j.castSucc := hle.trans (min_le_left _ _)
        have h2 : gmin ≤ w j.succ - w j.castSucc := hle.trans (min_le_right _ _)
        exact ⟨by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
      have hvar_δ : ∀ j : Fin N,
          (eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ))).toReal < η₁ := by
        intro j
        have hsub : Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ) ⊆ Set.Icc (w j.castSucc) (b j) :=
          Set.Icc_subset_Icc le_rfl (by linarith [(hδ_lt j).1])
        have hv_jb : eVariationOn v (Set.Icc (w j.castSucc) (b j)) < ⊤ :=
          lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc (hw_Icc _).1 (hb_mem j).2)) hv
        have hmono_var := eVariationOn.mono v hsub
        exact lt_of_le_of_lt ((ENNReal.toReal_le_toReal
          (lt_of_le_of_lt hmono_var hv_jb).ne hv_jb.ne).mpr hmono_var) (hb_var j)
      let f : ℝ → ℝ := fun t ↦
        σ₀ + ∑ j : Fin N, (σ j - σprev j) * unitRamp (w j.castSucc + δ) (w j.castSucc + 2 * δ) t
      have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) T) := by
        have hsum_cont : ∀ S : Finset (Fin N),
            Continuous (fun t ↦ ∑ j ∈ S,
              (σ j - σprev j) * unitRamp (w j.castSucc + δ) (w j.castSucc + 2 * δ) t) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact continuous_const
          | @insert a S ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_const.mul continuous_unitRamp).add ih
        exact (continuous_const.add (hsum_cont Finset.univ)).continuousOn
      have hf_unit : ∀ t ∈ Set.Icc (0 : ℝ) T, |f t| ≤ 1 := fun t _ ↦ by
        refine abs_sum_step_eval_le_one σ₀ σ hσ₀_abs hσ_abs
          (fun j ↦ unitRamp (w j.castSucc + δ) (w j.castSucc + 2 * δ) t)
          (fun j ↦ unitRamp_mem_Icc _ _ t) fun j k hjk hk_pos ↦ ?_
        have hlt_a : w j.castSucc + 2 * δ < w k.castSucc + δ := by
          have hj1_le_k : j.succ ≤ k.castSucc := Fin.mk_le_mk.mpr (by omega)
          have h1 : w j.castSucc + 3 * δ < w j.succ := by linarith [(hδ_lt j).2]
          have h2 : w j.succ ≤ w k.castSucc := hw_mono.monotone hj1_le_k
          linarith
        have hlt_t : w k.castSucc + δ < t := by
          by_contra hle
          push Not at hle
          rw [unitRamp_eq_zero (by linarith) hle] at hk_pos
          exact lt_irrefl 0 hk_pos
        exact unitRamp_eq_one (by linarith) (by linarith)
      have hf0 : f 0 = σ₀ := by
        dsimp only [f]
        have hzero : ∀ j : Fin N,
            unitRamp (w j.castSucc + δ) (w j.castSucc + 2 * δ) 0 = 0 := fun j ↦ by
          refine unitRamp_eq_zero (by linarith) ?_
          have hj0 : 0 ≤ w j.castSucc := (hw_Icc j.castSucc).1
          linarith
        simp [hzero]
      have hf_plat : ∀ (j : Fin N) {t : ℝ},
          w j.castSucc + 2 * δ ≤ t →
          (∀ hj : j.1 + 1 < N, t ≤ w j.succ + δ) → f t = σ j := by
        intro j t hlo hhi
        dsimp only [f]
        have hterm : ∀ i : Fin N,
            (σ i - σprev i) * unitRamp (w i.castSucc + δ) (w i.castSucc + 2 * δ) t =
              if i.1 ≤ j.1 then σ i - σprev i else 0 := by
          intro i
          by_cases hij : i.1 ≤ j.1
          · have hi_le : i.castSucc ≤ j.castSucc := Fin.mk_le_mk.mpr hij
            have hle_t : w i.castSucc + 2 * δ ≤ t :=
              (add_le_add (hw_mono.monotone hi_le) le_rfl).trans hlo
            have hram : unitRamp (w i.castSucc + δ) (w i.castSucc + 2 * δ) t = 1 :=
              unitRamp_eq_one (by linarith) hle_t
            simp [hij, hram]
          · have hj1_lt_N : j.1 + 1 < N := by omega
            have hj1_le_i : j.succ ≤ i.castSucc := Fin.mk_le_mk.mpr (by omega)
            have hram : unitRamp (w i.castSucc + δ) (w i.castSucc + 2 * δ) t = 0 :=
              unitRamp_eq_zero (by linarith)
                ((hhi hj1_lt_N).trans (add_le_add (hw_mono.monotone hj1_le_i) le_rfl))
            simp [hij, hram]
        simp_rw [hterm]
        have htele : ∀ (m : ℕ) (hm : m < N),
            σ₀ + ∑ i : Fin N, (if i.1 ≤ m then σ i - σprev i else 0) = σ ⟨m, hm⟩ := by
          intro m hm
          induction m with
          | zero =>
            have h0 : (∑ i : Fin N, if i.1 ≤ 0 then σ i - σprev i else 0) =
                σ ⟨0, hm⟩ - σprev ⟨0, hm⟩ := by
              rw [Finset.sum_eq_single ⟨0, hm⟩]
              · simp
              · intro i _ hne
                have hi0 : ¬ i.1 ≤ 0 := fun h ↦ hne (Fin.ext (Nat.eq_zero_of_le_zero h))
                simp [hi0]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h0]
            simp [σprev]
          | succ m ih =>
            have hm0 : m < N := by omega
            have hstep : ∀ i : Fin N,
                (if i.1 ≤ m + 1 then σ i - σprev i else 0) =
                  (if i.1 ≤ m then σ i - σprev i else 0) +
                    (if i.1 = m + 1 then σ i - σprev i else 0) := by
              intro i
              by_cases h1 : i.1 ≤ m <;> by_cases h2 : i.1 = m + 1 <;> simp [h1, h2] <;> omega
            simp_rw [hstep, Finset.sum_add_distrib]
            have hsingle : (∑ i : Fin N, if i.1 = m + 1 then σ i - σprev i else 0) =
                σ ⟨m + 1, hm⟩ - σprev ⟨m + 1, hm⟩ := by
              rw [Finset.sum_eq_single ⟨m + 1, hm⟩]
              · simp
              · intro i _ hne
                have : i.1 ≠ m + 1 := fun h ↦ hne (Fin.ext h)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hprev_eq : σprev ⟨m + 1, hm⟩ = σ ⟨m, hm0⟩ := by simp [σprev]
            rw [hsingle, hprev_eq]
            linarith [ih hm0]
        have heq := htele j.1 j.2
        have hj_eq : (⟨j.1, j.2⟩ : Fin N) = j := Fin.ext rfl
        rwa [hj_eq] at heq
      have hlim := tendsto_add_rsSum_stieltjesIntegralOn hT_pos.le hf_cont hv
      have happrox : ∀ᶠ m : ℕ in atTop,
          |(f 0 * v 0 + rsSum T f v m) -
            (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)| ≤ η / 2 := by
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos (by positivity : 0 < δ / 2) hT_pos)
        refine Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩
        let t : ℕ → ℝ := fun k ↦ (k : ℝ) / ((m : ℝ) + 1) * T
        have ht_mono : Monotone t := fun a b hab ↦ by dsimp only [t]; gcongr
        have ht_step : T / ((m : ℝ) + 1) < δ / 2 := by
          have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hm) le_rfl)
          calc T / ((m : ℝ) + 1) = T * (1 / ((m : ℝ) + 1)) := by ring
            _ < T * ((δ / 2) / T) := mul_lt_mul_of_pos_left (h1.trans_lt hK) hT_pos
            _ = δ / 2 := mul_div_cancel₀ (δ / 2) hT_pos.ne'
        have ht_diff : ∀ k : ℕ, t (k + 1) - t k = T / ((m : ℝ) + 1) := fun k ↦ by
          dsimp only [t]; push_cast; ring
        have ht_top : t (m + 1) = T := by
          dsimp only [t]; push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
        let kLo : Fin N → ℕ := fun j ↦
          ((Finset.range (m + 2)).filter fun k ↦ w j.castSucc + 2 * δ ≤ t k).min'
            ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
              rw [ht_top]
              linarith [(hδ_lt j).2, (hw_Icc j.succ).2]⟩⟩
        let kHi : Fin N → ℕ := fun j ↦
          if hj : j.1 + 1 < N then
            ((Finset.range (m + 2)).filter fun k ↦ w j.succ + δ < t k).min'
              ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
                rw [ht_top]
                have hle : w j.succ + 3 * δ < w ⟨N, Nat.lt_succ_self N⟩ := by
                  have hnext := (hδ_lt ⟨j.1 + 1, hj⟩).2
                  have hsuc : (⟨j.1 + 1, hj⟩ : Fin N).succ ≤ ⟨N, Nat.lt_succ_self N⟩ :=
                    Fin.le_last _
                  have heq_j : (⟨j.1 + 1, hj⟩ : Fin N).castSucc = j.succ := Fin.ext rfl
                  rw [heq_j] at hnext
                  exact lt_of_lt_of_le (by linarith) (hw_mono.monotone hsuc)
                rw [← hwT]
                linarith⟩⟩
          else m + 1
        have hkLo_mem : ∀ j : Fin N,
            kLo j ≤ m + 1 ∧ w j.castSucc + 2 * δ ≤ t (kLo j) := fun j ↦ by
          have hm' := Finset.mem_filter.mp (Finset.min'_mem
            ((Finset.range (m + 2)).filter (fun k ↦ w j.castSucc + 2 * δ ≤ t k))
            ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
              rw [ht_top]; linarith [(hδ_lt j).2, (hw_Icc j.succ).2]⟩⟩)
          exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'.1), hm'.2⟩
        have hkLo_upper : ∀ j : Fin N, t (kLo j) < w j.castSucc + 2 * δ + δ / 2 := by
          intro j
          by_cases hk0 : kLo j = 0
          · rw [hk0]; simp only [t, Nat.cast_zero, zero_div, zero_mul]
            linarith [(hw_Icc j.castSucc).1]
          · have hlt : kLo j - 1 < kLo j := Nat.sub_lt (Nat.pos_of_ne_zero hk0) one_pos
            have hnot := fun h ↦ not_lt_of_ge (Finset.min'_le _ _ h) hlt
            have hk_le_m : kLo j ≤ m + 1 := (hkLo_mem j).1
            have hnot_lt : t (kLo j - 1) < w j.castSucc + 2 * δ := by
              by_contra hge
              exact hnot (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩)
            have hstep : t (kLo j) = t (kLo j - 1) + T / ((m : ℝ) + 1) := by
              have h1 : kLo j = (kLo j - 1) + 1 :=
                (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm
              conv_lhs => rw [h1]
              linarith [ht_diff (kLo j - 1)]
            linarith
        have hkHi_mem : ∀ j : Fin N, kHi j ≤ m + 1 ∧
            (∀ hj : j.1 + 1 < N, w j.succ + δ < t (kHi j) ∧
              t (kHi j) ≤ w j.succ + δ + δ / 2) := by
          intro j
          by_cases hj : j.1 + 1 < N
          · have hm' := Finset.mem_filter.mp (Finset.min'_mem
              ((Finset.range (m + 2)).filter fun k ↦ w j.succ + δ < t k)
              ⟨m + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
                rw [ht_top]
                have hnext := (hδ_lt ⟨j.1 + 1, hj⟩).2
                have hsuc : (⟨j.1 + 1, hj⟩ : Fin N).succ ≤ ⟨N, Nat.lt_succ_self N⟩ :=
                  Fin.le_last _
                have heq_j : (⟨j.1 + 1, hj⟩ : Fin N).castSucc = j.succ := Fin.ext rfl
                rw [heq_j] at hnext
                have hle : w j.succ + 3 * δ < w ⟨N, Nat.lt_succ_self N⟩ :=
                  lt_of_lt_of_le (by linarith) (hw_mono.monotone hsuc)
                rw [← hwT]
                linarith⟩⟩)
            have hk_le : kHi j ≤ m + 1 := by
              simpa [kHi, hj] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hm'.1)
            have hk_gt : w j.succ + δ < t (kHi j) := by
              simpa [kHi, hj] using hm'.2
            refine ⟨hk_le, fun _ ↦ ⟨hk_gt, ?_⟩⟩
            have hk_pos : 0 < kHi j := by
              by_contra h0
              have h0' : kHi j = 0 := Nat.eq_zero_of_not_pos h0
              rw [h0'] at hk_gt
              simp only [t, Nat.cast_zero, zero_div, zero_mul] at hk_gt
              linarith [(hw_Icc j.succ).1]
            have hlt : kHi j - 1 < kHi j := Nat.sub_lt hk_pos one_pos
            have hnot_mem : kHi j - 1 ∉
                (Finset.range (m + 2)).filter (fun k ↦ w j.succ + δ < t k) := by
              intro hmem
              have hle := Finset.min'_le
                ((Finset.range (m + 2)).filter (fun k ↦ w j.succ + δ < t k)) (kHi j - 1) hmem
              have hkHi_le : kHi j ≤ kHi j - 1 := by
                simpa only [kHi, hj, ↓reduceDIte] using hle
              omega
            have hle_prev : t (kHi j - 1) ≤ w j.succ + δ := by
              by_contra hgt
              exact hnot_mem (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), not_le.mp hgt⟩)
            have hstep : t (kHi j) = t (kHi j - 1) + T / ((m : ℝ) + 1) := by
              have h1 : kHi j = (kHi j - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
              conv_lhs => rw [h1]
              linarith [ht_diff (kHi j - 1)]
            linarith
          · simp [kHi, hj]
        have hkLo_le_kHi : ∀ j : Fin N, kLo j ≤ kHi j := by
          intro j
          by_cases hj : j.1 + 1 < N
          · refine Finset.min'_le _ _ (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hkHi_mem j).1), ?_⟩)
            have hgt := ((hkHi_mem j).2 hj).1
            have h2 := (hδ_lt j).2
            linarith
          · exact (hkLo_mem j).1.trans (by simp [kHi, hj])
        have hkHi_le_kLo : ∀ (j : Fin N) (hj : j.1 + 1 < N),
            kHi j ≤ kLo ⟨j.1 + 1, hj⟩ := by
          intro j hj
          have hj_eq : (⟨j.1 + 1, hj⟩ : Fin N).castSucc = j.succ := Fin.ext rfl
          by_contra hlt
          push Not at hlt
          have hlt_real : t (kLo ⟨j.1 + 1, hj⟩) < t (kHi j) := by
            by_cases hk0 : kHi j = 0
            · omega
            · refine (ht_mono (by omega)).lt_of_ne fun heq ↦ ?_
              have : (kLo ⟨j.1 + 1, hj⟩ : ℝ) < (kHi j : ℝ) := by exact_mod_cast hlt
              dsimp only [t] at heq
              have hdiv : (kLo ⟨j.1 + 1, hj⟩ : ℝ) / ((m : ℝ) + 1) =
                  (kHi j : ℝ) / ((m : ℝ) + 1) :=
                mul_right_cancel₀ hT_pos.ne' heq
              have : (kLo ⟨j.1 + 1, hj⟩ : ℝ) = (kHi j : ℝ) :=
                (div_left_inj₀ (by positivity : (m : ℝ) + 1 ≠ 0)).mp hdiv
              linarith
          have hcontra := ((hkHi_mem j).2 hj).2
          have hlo_ge := (hkLo_mem ⟨j.1 + 1, hj⟩).2
          rw [hj_eq] at hlo_ge
          linarith
        have hIco_sum : ∀ j : Fin N,
            (∑ k ∈ Finset.Ico (kLo j) (kHi j), f (t k) * (v (t (k + 1)) - v (t k))) =
              σ j * (v (t (kHi j)) - v (t (kLo j))) := by
          intro j
          have hfk : ∀ k ∈ Finset.Ico (kLo j) (kHi j), f (t k) = σ j := by
            intro k hk
            rw [Finset.mem_Ico] at hk
            refine hf_plat j ((hkLo_mem j).2.trans (ht_mono hk.1)) fun hj ↦ ?_
            have hk_lt_hi : t k ≤ w j.succ + δ := by
              by_contra hgt
              push Not at hgt
              have hk_lt_m : k < m + 2 :=
                lt_of_lt_of_le hk.2 ((hkHi_mem j).1.trans (Nat.le_succ _))
              have hmem : k ∈ (Finset.range (m + 2)).filter (fun r ↦ w j.succ + δ < t r) :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_m, hgt⟩
              have hmin : kHi j ≤ k := by simpa [kHi, hj] using Finset.min'_le _ k hmem
              omega
            exact hk_lt_hi
          calc (∑ k ∈ Finset.Ico (kLo j) (kHi j), f (t k) * (v (t (k + 1)) - v (t k)))
              = ∑ k ∈ Finset.Ico (kLo j) (kHi j), σ j * (v (t (k + 1)) - v (t k)) :=
                Finset.sum_congr rfl fun k hk ↦ by rw [hfk k hk]
            _ = σ j * ∑ k ∈ Finset.Ico (kLo j) (kHi j), (v (t (k + 1)) - v (t k)) :=
                (Finset.mul_sum _ _ _).symm
            _ = σ j * (v (t (kHi j)) - v (t (kLo j))) := by
                rw [Finset.sum_Ico_sub (fun k ↦ v (t k)) (hkLo_le_kHi j)]
        let mainSet : Finset ℕ := (Finset.univ : Finset (Fin N)).biUnion
          (fun j ↦ Finset.Ico (kLo j) (kHi j))
        have hmain_disj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin N))
            (fun j ↦ Finset.Ico (kLo j) (kHi j)) := by
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro k hki hkj
          rw [Finset.mem_Ico] at hki hkj
          have hchain : ∀ d : ℕ, ∀ (a b : Fin N), b.1 = a.1 + d + 1 → kHi a ≤ kLo b := by
            intro d
            induction d with
            | zero =>
              intro a b hab
              have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hab
              rw [hb_eq]
              exact hkHi_le_kLo a (by omega)
            | succ d ih =>
              intro a b hab
              have hbd : a.1 + d + 1 + 1 < N := by have := b.2; omega
              have h1 := ih a ⟨a.1 + d + 1, by omega⟩ rfl
              have h2 := hkLo_le_kHi ⟨a.1 + d + 1, by omega⟩
              have h3 := hkHi_le_kLo ⟨a.1 + d + 1, by omega⟩ hbd
              have hb_eq : b = ⟨a.1 + d + 1 + 1, hbd⟩ := Fin.ext hab
              rw [hb_eq]
              exact h1.trans (h2.trans h3)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hlt)
            have hle := hchain d i j (by omega)
            omega
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hgt)
            have hle := hchain d j i (by omega)
            omega
        have hmain_sub : mainSet ⊆ Finset.range (m + 1) := by
          refine Finset.biUnion_subset.mpr fun j _ k hk ↦ Finset.mem_range.mpr ?_
          rw [Finset.mem_Ico] at hk
          exact lt_of_lt_of_le hk.2 (hkHi_mem j).1
        let gapSet : Fin N → Finset ℕ := fun j ↦
          if hj : j.1 = 0 then Finset.range (kLo j)
          else Finset.Ico (kHi ⟨j.1 - 1, by omega⟩) (kLo j)
        have hgap_sub : ∀ j : Fin N, gapSet j ⊆ Finset.range (m + 1) \ mainSet := by
          intro j k hk
          dsimp only [gapSet] at hk
          split_ifs at hk with hj0
          · rw [Finset.mem_range] at hk
            refine Finset.mem_sdiff.mpr
              ⟨Finset.mem_range.mpr (lt_of_lt_of_le hk (hkLo_mem j).1), ?_⟩
            simp only [mainSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists,
              Finset.mem_Ico]
            intro i hik
            have hle_j : kLo j ≤ kLo i := by
              have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj0
              rw [hj_eq]
              have hchain : ∀ r : ℕ, ∀ (b : Fin N), b.1 = r → kLo ⟨0, hN⟩ ≤ kLo b := by
                intro r
                induction r with
                | zero => intro b hb; have hb0 : b = ⟨0, hN⟩ := Fin.ext hb; rw [hb0]
                | succ r ih =>
                  intro b hb
                  have hbr : r + 1 < N := by have := b.2; omega
                  have h1 := ih ⟨r, by omega⟩ rfl
                  have h2 := hkLo_le_kHi ⟨r, by omega⟩
                  have h3 := hkHi_le_kLo ⟨r, by omega⟩ hbr
                  have hb_eq : b = ⟨r + 1, hbr⟩ := Fin.ext hb
                  rw [hb_eq]
                  exact h1.trans (h2.trans h3)
              exact hchain i.1 i rfl
            omega
          · rw [Finset.mem_Ico] at hk
            refine Finset.mem_sdiff.mpr
              ⟨Finset.mem_range.mpr (lt_of_lt_of_le hk.2 (hkLo_mem j).1), ?_⟩
            simp only [mainSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists,
              Finset.mem_Ico]
            intro i hik
            rcases lt_or_ge i.1 j.1 with hlt | hge
            · have hi_le : i.1 ≤ j.1 - 1 := by omega
              have hle_hi : kHi i ≤ kHi ⟨j.1 - 1, by omega⟩ := by
                have hchain : ∀ d : ℕ, ∀ (a b : Fin N), b.1 = a.1 + d → kHi a ≤ kHi b := by
                  intro d
                  induction d with
                  | zero => intro a b hab; have hba : b = a := Fin.ext hab; rw [hba]
                  | succ d ih =>
                    intro a b hab
                    have hbd : a.1 + d + 1 < N := by have := b.2; omega
                    have h1 := ih a ⟨a.1 + d, by omega⟩ rfl
                    have h2 := hkHi_le_kLo ⟨a.1 + d, by omega⟩ (by omega)
                    have h3 := hkLo_le_kHi ⟨a.1 + d + 1, hbd⟩
                    have hb_eq : b = ⟨a.1 + d + 1, hbd⟩ := Fin.ext hab
                    rw [hb_eq]
                    exact h1.trans (h2.trans h3)
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi_le
                exact hchain d i ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
              omega
            · have hj_le : j.1 ≤ i.1 := hge
              have hle_lo : kLo j ≤ kLo i := by
                have hchain : ∀ d : ℕ, ∀ (a b : Fin N), b.1 = a.1 + d → kLo a ≤ kLo b := by
                  intro d
                  induction d with
                  | zero => intro a b hab; have hba : b = a := Fin.ext hab; rw [hba]
                  | succ d ih =>
                    intro a b hab
                    have hbd : a.1 + d + 1 < N := by have := b.2; omega
                    have h1 := ih a ⟨a.1 + d, by omega⟩ rfl
                    have h2 := hkLo_le_kHi ⟨a.1 + d, by omega⟩
                    have h3 := hkHi_le_kLo ⟨a.1 + d, by omega⟩ (by omega)
                    have hb_eq : b = ⟨a.1 + d + 1, hbd⟩ := Fin.ext hab
                    rw [hb_eq]
                    exact h1.trans (h2.trans h3)
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj_le
                exact hchain d j i (by omega)
              omega
        have hgap_cov : Finset.range (m + 1) \ mainSet ⊆
            (Finset.univ : Finset (Fin N)).biUnion gapSet := by
          intro k hk
          rw [Finset.mem_sdiff, Finset.mem_range] at hk
          rcases hk with ⟨hk_lt, hk_not⟩
          simp only [mainSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists,
            Finset.mem_Ico] at hk_not
          let Tset : Finset (Fin N) := Finset.univ.filter fun j ↦ k < kLo j
          by_cases hT_ne : Tset.Nonempty
          · let j₀ := Tset.min' hT_ne
            have hj₀_gt : k < kLo j₀ := (Finset.mem_filter.mp (Tset.min'_mem hT_ne)).2
            refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, ?_⟩
            dsimp only [gapSet]
            by_cases hj₀0 : j₀.1 = 0
            · simp [hj₀0, Finset.mem_range, hj₀_gt]
            · simp only [hj₀0, ↓reduceDIte, Finset.mem_Ico]
              have hnot_prev : ⟨j₀.1 - 1, by omega⟩ ∉ Tset := by
                intro hmem
                have hle := Tset.min'_le _ hmem
                change j₀.1 ≤ j₀.1 - 1 at hle
                omega
              have hge_lo : kLo ⟨j₀.1 - 1, by omega⟩ ≤ k := by
                by_contra hlt
                exact hnot_prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
              have hnot_in := hk_not ⟨j₀.1 - 1, by omega⟩
              have hge_hi : kHi ⟨j₀.1 - 1, by omega⟩ ≤ k := by
                by_contra hlt
                exact hnot_in ⟨hge_lo, not_le.mp hlt⟩
              exact ⟨hge_hi, hj₀_gt⟩
          · exfalso
            rw [Finset.not_nonempty_iff_eq_empty] at hT_ne
            have hle_last : kLo ⟨N - 1, by omega⟩ ≤ k := by
              by_contra hlt
              have hmem : ⟨N - 1, by omega⟩ ∈ Tset :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
              rw [hT_ne] at hmem
              exact Finset.notMem_empty _ hmem
            have hhi_last : kHi ⟨N - 1, by omega⟩ = m + 1 := by
              have hnot_lt : ¬ ((N - 1) + 1 < N) := by omega
              simp [kHi, hnot_lt]
            exact hk_not ⟨N - 1, by omega⟩ ⟨hle_last, hhi_last ▸ hk_lt⟩
        have hgap_sum_le : ∀ j : Fin N,
            |∑ k ∈ gapSet j, f (t k) * (v (t (k + 1)) - v (t k))| ≤
              (eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ))).toReal := by
          intro j
          have hv_j_lt : eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ)) < ⊤ :=
            lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc (hw_Icc _).1
              (by linarith [(hδ_lt j).1, (hb_mem j).2]))) hv
          have hk_sub : ∀ k ∈ gapSet j,
              t k ∈ Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ) ∧
              t (k + 1) ∈ Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ) := by
            intro k hk
            dsimp only [gapSet] at hk
            split_ifs at hk with hj0
            · rw [Finset.mem_range] at hk
              have hj_eq : j = ⟨0, hN⟩ := Fin.ext hj0
              have hw0' : w j.castSucc = 0 := by
                have hzc : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
                rw [hj_eq, hzc]; exact hw0
              have hlo : w j.castSucc ≤ t k := by rw [hw0']; dsimp only [t]; positivity
              have hk_lt_hi : t k < w j.castSucc + 2 * δ := by
                by_contra hge
                push Not at hge
                have hk_lt_m : k < m + 2 :=
                  lt_of_lt_of_le hk ((hkLo_mem j).1.trans (Nat.le_succ _))
                have hmem : k ∈
                    (Finset.range (m + 2)).filter (fun r ↦ w j.castSucc + 2 * δ ≤ t r) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_m, hge⟩
                have hmin := Finset.min'_le _ k hmem
                change kLo j ≤ k at hmin
                omega
              have hstep_k : t (k + 1) = t k + T / ((m : ℝ) + 1) := by linarith [ht_diff k]
              exact ⟨⟨hlo, by linarith⟩, ⟨hlo.trans (ht_mono (Nat.le_succ k)), by linarith⟩⟩
            · rw [Finset.mem_Ico] at hk
              let jprev : Fin N := ⟨j.1 - 1, by omega⟩
              have hjprev_lt : jprev.1 + 1 < N := by dsimp [jprev]; omega
              have hjprev_succ : jprev.succ = j.castSucc := by
                rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
                dsimp only [jprev]; omega
              have hlo_gt : w j.castSucc + δ < t (kHi jprev) := by
                rw [← hjprev_succ]
                exact ((hkHi_mem jprev).2 hjprev_lt).1
              have hlo : w j.castSucc ≤ t k := by
                have := hlo_gt.le.trans (ht_mono hk.1)
                linarith
              have hhi : t k < w j.castSucc + 2 * δ := by
                by_contra hge
                push Not at hge
                have hk_lt_m : k < m + 2 :=
                  lt_of_lt_of_le hk.2 ((hkLo_mem j).1.trans (Nat.le_succ _))
                have hmem : k ∈
                    (Finset.range (m + 2)).filter (fun r ↦ w j.castSucc + 2 * δ ≤ t r) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_m, hge⟩
                have hmin := Finset.min'_le _ k hmem
                change kLo j ≤ k at hmin
                omega
              have hstep_k : t (k + 1) = t k + T / ((m : ℝ) + 1) := by linarith [ht_diff k]
              exact ⟨⟨hlo, by linarith⟩, ⟨hlo.trans (ht_mono (Nat.le_succ k)), by linarith⟩⟩
          dsimp only [gapSet]
          split_ifs with hj0
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            let len := kLo j
            have hle_sum : (∑ k ∈ Finset.range len, |f (t k) * (v (t (k + 1)) - v (t k))|) ≤
                ∑ k ∈ Finset.range len, |v (t (k + 1)) - v (t k)| := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [abs_mul]
              have hk_mem : k ∈ gapSet j := by simp only [gapSet, hj0, ↓reduceDIte]; exact hk
              have hk_Icc : t k ∈ Set.Icc (0 : ℝ) T :=
                ⟨(hw_Icc _).1.trans (hk_sub k hk_mem).1.1,
                  (hk_sub k hk_mem).1.2.trans (by linarith [(hδ_lt j).1, (hb_mem j).2])⟩
              exact mul_le_of_le_one_left (abs_nonneg _) (hf_unit (t k) hk_Icc)
            refine hle_sum.trans ?_
            by_cases hlen0 : len = 0
            · simp [hlen0, ENNReal.toReal_nonneg]
            · let u : ℕ → ℝ := fun r ↦
                if r ≤ len then t r else w j.castSucc + 3 * δ
              have hu_mono : Monotone u := fun a b hab ↦ by
                by_cases ha : a ≤ len <;> by_cases hb : b ≤ len <;>
                  simp only [u, ha, hb, ↓reduceIte]
                · exact ht_mono hab
                · rcases eq_or_lt_of_le ha with rfl | hlt
                  · have hmem : len - 1 ∈ gapSet j := by
                      dsimp only [len] at hlen0
                      simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_range]
                      exact Nat.sub_lt (Nat.pos_of_ne_zero hlen0) one_pos
                    have := (hk_sub (len - 1) hmem).2.2
                    rwa [show len - 1 + 1 = len by omega] at this
                  · have hmem : a ∈ gapSet j := by
                      simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_range]; exact hlt
                    exact (hk_sub a hmem).1.2
                · exfalso; omega
                · exact le_rfl
              have hu_Icc : ∀ r : ℕ, u r ∈ Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ) :=
                fun r ↦ by
                  by_cases hr : r ≤ len <;> simp only [u, hr, ↓reduceIte]
                  · rcases eq_or_lt_of_le hr with rfl | hlt
                    · have hmem : len - 1 ∈ gapSet j := by
                        dsimp only [len] at hlen0
                        simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_range]
                        exact Nat.sub_lt (Nat.pos_of_ne_zero hlen0) one_pos
                      have := (hk_sub (len - 1) hmem).2
                      rwa [show len - 1 + 1 = len by omega] at this
                    · have hmem : r ∈ gapSet j := by
                        simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_range]; exact hlt
                      exact (hk_sub r hmem).1
                  · exact ⟨by linarith, le_rfl⟩
              have heq : (∑ k ∈ Finset.range len, |v (t (k + 1)) - v (t k)|) =
                  ∑ k ∈ Finset.range len, |v (u (k + 1)) - v (u k)| := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_range] at hk
                have h1 : k ≤ len := by omega
                have h2 : k + 1 ≤ len := by omega
                simp [u, h1, h2]
              rw [heq]
              exact sum_abs_monotone_le_eVariationOn hv_j_lt hu_mono hu_Icc
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            let a₀ := kHi ⟨j.1 - 1, by omega⟩
            let b₀ := kLo j
            by_cases hlt_ab : b₀ ≤ a₀
            · have heq : Finset.Ico a₀ b₀ = ∅ := Finset.Ico_eq_empty_of_le hlt_ab
              rw [heq, Finset.sum_empty]
              exact ENNReal.toReal_nonneg
            · push Not at hlt_ab
              let len := b₀ - a₀
              have hsum_eq : (∑ k ∈ Finset.Ico a₀ b₀, |f (t k) * (v (t (k + 1)) - v (t k))|) ≤
                  ∑ r ∈ Finset.range len, |v (t (a₀ + r + 1)) - v (t (a₀ + r))| := by
                have hreindex : (∑ k ∈ Finset.Ico a₀ b₀, |f (t k) * (v (t (k + 1)) - v (t k))|) =
                    ∑ r ∈ Finset.range len,
                      |f (t (a₀ + r)) * (v (t (a₀ + r + 1)) - v (t (a₀ + r)))| := by
                  rw [Finset.sum_Ico_eq_sum_range]
                rw [hreindex]
                refine Finset.sum_le_sum fun r hr ↦ ?_
                rw [Finset.mem_range] at hr
                rw [abs_mul]
                have hk_mem : a₀ + r ∈ gapSet j := by
                  simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_Ico]
                  exact ⟨Nat.le_add_right a₀ r, by omega⟩
                have hk_Icc : t (a₀ + r) ∈ Set.Icc (0 : ℝ) T :=
                  ⟨(hw_Icc _).1.trans (hk_sub _ hk_mem).1.1,
                    (hk_sub _ hk_mem).1.2.trans (by linarith [(hδ_lt j).1, (hb_mem j).2])⟩
                exact mul_le_of_le_one_left (abs_nonneg _) (hf_unit _ hk_Icc)
              refine hsum_eq.trans ?_
              let u : ℕ → ℝ := fun r ↦
                if r ≤ len then t (a₀ + r) else w j.castSucc + 3 * δ
              have hu_mono : Monotone u := fun a b hab ↦ by
                by_cases ha : a ≤ len <;> by_cases hb : b ≤ len <;>
                  simp only [u, ha, hb, ↓reduceIte]
                · exact ht_mono (Nat.add_le_add_left hab a₀)
                · rcases eq_or_lt_of_le ha with rfl | hlt
                  · have hmem : a₀ + (len - 1) ∈ gapSet j := by
                      simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_Ico]
                      omega
                    have := (hk_sub _ hmem).2.2
                    rwa [show a₀ + (len - 1) + 1 = a₀ + len by omega] at this
                  · have hmem : a₀ + a ∈ gapSet j := by
                      simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_Ico]
                      omega
                    exact (hk_sub _ hmem).1.2
                · exfalso; omega
                · exact le_rfl
              have hu_Icc : ∀ r : ℕ, u r ∈ Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ) :=
                fun r ↦ by
                  by_cases hr : r ≤ len <;> simp only [u, hr, ↓reduceIte]
                  · rcases eq_or_lt_of_le hr with rfl | hlt
                    · have hmem : a₀ + (len - 1) ∈ gapSet j := by
                        simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_Ico]
                        omega
                      have := (hk_sub _ hmem).2
                      rwa [show a₀ + (len - 1) + 1 = a₀ + len by omega] at this
                    · have hmem : a₀ + r ∈ gapSet j := by
                        simp only [gapSet, hj0, ↓reduceDIte, Finset.mem_Ico]
                        omega
                      exact (hk_sub _ hmem).1
                  · exact ⟨by linarith, le_rfl⟩
              have heq : (∑ r ∈ Finset.range len, |v (t (a₀ + r + 1)) - v (t (a₀ + r))|) =
                  ∑ r ∈ Finset.range len, |v (u (r + 1)) - v (u r)| := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                rw [Finset.mem_range] at hr
                have h1 : r ≤ len := by omega
                have h2 : r + 1 ≤ len := by omega
                simp [u, h1, h2, add_assoc]
              rw [heq]
              exact sum_abs_monotone_le_eVariationOn hv_j_lt hu_mono hu_Icc
        have hgap_disj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin N)) gapSet := by
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro k hki hkj
          have hchain : ∀ d : ℕ, ∀ (a b : Fin N), b.1 = a.1 + d → kLo a ≤ kHi b := by
            intro d
            induction d with
            | zero => intro a b hab; have hba : b = a := Fin.ext hab; rw [hba]; exact hkLo_le_kHi a
            | succ d ih =>
              intro a b hab
              have hbd : a.1 + d + 1 < N := by have := b.2; omega
              have h1 := ih a ⟨a.1 + d, by omega⟩ rfl
              have h2 := hkHi_le_kLo ⟨a.1 + d, by omega⟩ (by omega)
              have h3 := hkLo_le_kHi ⟨a.1 + d + 1, hbd⟩
              have hba : b = ⟨a.1 + d + 1, hbd⟩ := Fin.ext hab
              rw [hba]
              exact h1.trans (h2.trans h3)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hj0 : j.1 ≠ 0 := by omega
            dsimp only [gapSet] at hki hkj
            simp only [hj0, ↓reduceDIte, Finset.mem_Ico] at hkj
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 - 1 by omega)
            have hle_i := hchain d i ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
            split_ifs at hki with hi0
            · rw [Finset.mem_range] at hki; omega
            · rw [Finset.mem_Ico] at hki; omega
          · have hi0 : i.1 ≠ 0 := by omega
            dsimp only [gapSet] at hki hkj
            simp only [hi0, ↓reduceDIte, Finset.mem_Ico] at hki
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j.1 ≤ i.1 - 1 by omega)
            have hle_j := hchain d j ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
            split_ifs at hkj with hj0
            · rw [Finset.mem_range] at hkj; omega
            · rw [Finset.mem_Ico] at hkj; omega
        have hgap_eq_sdiff : Finset.range (m + 1) \ mainSet =
            (Finset.univ : Finset (Fin N)).biUnion gapSet :=
          Finset.Subset.antisymm hgap_cov (Finset.biUnion_subset.mpr fun j _ ↦ hgap_sub j)
        have hrs_split : rsSum T f v m =
            (∑ j : Fin N, σ j * (v (t (kHi j)) - v (t (kLo j)))) +
              ∑ j : Fin N, ∑ k ∈ gapSet j, f (t k) * (v (t (k + 1)) - v (t k)) := by
          rw [rsSum_def]
          have hterm : ∀ k : ℕ,
              f ((k : ℝ) / ((m : ℝ) + 1) * T) *
                  (v (((k : ℝ) + 1) / ((m : ℝ) + 1) * T) - v ((k : ℝ) / ((m : ℝ) + 1) * T)) =
                f (t k) * (v (t (k + 1)) - v (t k)) := fun k ↦ by
            simp [t, Nat.cast_add, Nat.cast_one]
          simp_rw [hterm]
          rw [← Finset.sum_sdiff hmain_sub, add_comm]
          congr 1
          · rw [Finset.sum_biUnion hmain_disj]
            exact Finset.sum_congr rfl fun j _ ↦ hIco_sum j
          · rw [hgap_eq_sdiff, Finset.sum_biUnion hgap_disj]
        have hmain_err : ∀ j : Fin N,
            |v (t (kHi j)) - v (t (kLo j)) - (v (w j.succ) - v (w j.castSucc))| ≤
              (eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ))).toReal +
              (if hj : j.1 + 1 < N then
                (eVariationOn v (Set.Icc (w j.succ) (w j.succ + 3 * δ))).toReal else 0) := by
          intro j
          have hv_lo : |v (t (kLo j)) - v (w j.castSucc)| ≤
              (eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ))).toReal := by
            have hv_lt : eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ)) < ⊤ :=
              lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc (hw_Icc _).1
                (by linarith [(hδ_lt j).1, (hb_mem j).2]))) hv
            let u : ℕ → ℝ := fun i ↦ if i = 0 then w j.castSucc else t (kLo j)
            have hu_mono : Monotone u := fun a b hab ↦ by
              by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [u, ha, hb, ↓reduceIte]
              · exact le_rfl
              · exact le_trans (by linarith) (hkLo_mem j).2
              · exfalso; omega
              · exact le_rfl
            have hu_Icc : ∀ i : ℕ, u i ∈ Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ) :=
              fun i ↦ by
                by_cases hi : i = 0 <;> simp only [u, hi, ↓reduceIte]
                · exact ⟨le_rfl, by linarith⟩
                · exact ⟨le_trans (by linarith) (hkLo_mem j).2, by linarith [hkLo_upper j]⟩
            have hsum := sum_abs_monotone_le_eVariationOn (n := 1) hv_lt hu_mono hu_Icc
            simpa [u] using hsum
          have hv_hi : |v (t (kHi j)) - v (w j.succ)| ≤
              (if hj : j.1 + 1 < N then
                (eVariationOn v (Set.Icc (w j.succ) (w j.succ + 3 * δ))).toReal else 0) := by
            by_cases hj : j.1 + 1 < N
            · simp only [hj, ↓reduceDIte]
              let j' : Fin N := ⟨j.1 + 1, hj⟩
              have hj'_eq : w j'.castSucc = w j.succ := rfl
              have hv_lt : eVariationOn v (Set.Icc (w j.succ) (w j.succ + 3 * δ)) < ⊤ := by
                rw [← hj'_eq]
                exact lt_of_le_of_lt (eVariationOn.mono v (Set.Icc_subset_Icc (hw_Icc _).1
                  (by linarith [(hδ_lt j').1, (hb_mem j').2]))) hv
              let u : ℕ → ℝ := fun i ↦ if i = 0 then w j.succ else t (kHi j)
              have hu_mono : Monotone u := fun a b hab ↦ by
                by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [u, ha, hb, ↓reduceIte]
                · exact le_rfl
                · exact le_trans (by linarith) ((hkHi_mem j).2 hj).1.le
                · exfalso; omega
                · exact le_rfl
              have hu_Icc : ∀ i : ℕ, u i ∈ Set.Icc (w j.succ) (w j.succ + 3 * δ) := fun i ↦ by
                by_cases hi : i = 0 <;> simp only [u, hi, ↓reduceIte]
                · exact ⟨le_rfl, by linarith⟩
                · exact ⟨le_trans (by linarith) ((hkHi_mem j).2 hj).1.le,
                    by linarith [((hkHi_mem j).2 hj).2]⟩
              have hsum := sum_abs_monotone_le_eVariationOn (n := 1) hv_lt hu_mono hu_Icc
              simpa [u] using hsum
            · simp only [hj, ↓reduceDIte]
              have hkHi_top : kHi j = m + 1 := by simp [kHi, hj]
              have hw_top : w j.succ = T := by
                have hj_last : j.succ = ⟨N, Nat.lt_succ_self N⟩ :=
                  Fin.ext (by change j.1 + 1 = N; omega)
                rw [hj_last, hwT]
              rw [hkHi_top, ht_top, hw_top, sub_self, abs_zero]
          calc |v (t (kHi j)) - v (t (kLo j)) - (v (w j.succ) - v (w j.castSucc))|
              = |(v (t (kHi j)) - v (w j.succ)) - (v (t (kLo j)) - v (w j.castSucc))| := by
                ring_nf
            _ ≤ |v (t (kHi j)) - v (w j.succ)| + |v (t (kLo j)) - v (w j.castSucc)| :=
                abs_sub _ _
            _ ≤ (if hj : j.1 + 1 < N then
                  (eVariationOn v (Set.Icc (w j.succ) (w j.succ + 3 * δ))).toReal else 0) +
                  (eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ))).toReal :=
                add_le_add hv_hi hv_lo
            _ = _ := add_comm _ _
        have hdiff_total : |(f 0 * v 0 + rsSum T f v m) -
            (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)| =
            |(∑ j : Fin N, σ j * (v (t (kHi j)) - v (t (kLo j)) -
                (v (w j.succ) - v (w j.castSucc)))) +
              ∑ j : Fin N, ∑ k ∈ gapSet j, f (t k) * (v (t (k + 1)) - v (t k))| := by
          rw [hf0, hσ₀_mul, hrs_split]
          have hsum_σ : (∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|) =
              ∑ j : Fin N, σ j * (v (w j.succ) - v (w j.castSucc)) :=
            Finset.sum_congr rfl fun j _ ↦ (hσ_mul j).symm
          rw [hsum_σ]
          congr 1
          have hsub : (∑ j : Fin N, σ j * (v (t (kHi j)) - v (t (kLo j)))) -
              (∑ j : Fin N, σ j * (v (w j.succ) - v (w j.castSucc))) =
              ∑ j : Fin N, σ j * (v (t (kHi j)) - v (t (kLo j)) -
                (v (w j.succ) - v (w j.castSucc))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          linarith
        rw [hdiff_total]
        refine (abs_add_le _ _).trans ?_
        have hmain_bound : |∑ j : Fin N, σ j * (v (t (kHi j)) - v (t (kLo j)) -
            (v (w j.succ) - v (w j.castSucc)))| ≤ 2 * (N : ℝ) * η₁ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin N, |σ j * (v (t (kHi j)) - v (t (kLo j)) -
                  (v (w j.succ) - v (w j.castSucc)))|
              ≤ ∑ j : Fin N,
                  ((eVariationOn v (Set.Icc (w j.castSucc) (w j.castSucc + 3 * δ))).toReal +
                  (if hj : j.1 + 1 < N then
                    (eVariationOn v (Set.Icc (w j.succ) (w j.succ + 3 * δ))).toReal else 0)) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact (mul_le_of_le_one_left (abs_nonneg _) (hσ_abs j)).trans (hmain_err j)
            _ ≤ ∑ _j : Fin N, (η₁ + η₁) := by
                refine Finset.sum_le_sum fun j _ ↦ add_le_add (hvar_δ j).le ?_
                by_cases hj : j.1 + 1 < N
                · simp only [hj, ↓reduceDIte]
                  exact (hvar_δ ⟨j.1 + 1, hj⟩).le
                · simp only [hj, ↓reduceDIte]
                  exact hη₁_pos.le
            _ = 2 * (N : ℝ) * η₁ := by simp [Finset.sum_const]; ring
        have hgap_bound : |∑ j : Fin N, ∑ k ∈ gapSet j, f (t k) * (v (t (k + 1)) - v (t k))| ≤
            (N : ℝ) * η₁ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin N, |∑ k ∈ gapSet j, f (t k) * (v (t (k + 1)) - v (t k))|
              ≤ ∑ _j : Fin N, η₁ := Finset.sum_le_sum fun j _ ↦ (hgap_sum_le j).trans (hvar_δ j).le
            _ = (N : ℝ) * η₁ := by simp [Finset.sum_const]
        calc _ ≤ 2 * (N : ℝ) * η₁ + (N : ℝ) * η₁ := add_le_add hmain_bound hgap_bound
          _ ≤ 4 * (N : ℝ) * η₁ := by nlinarith
          _ = η / 2 := by
              dsimp only [η₁]
              rw [show 4 * (N : ℝ) * (η / (8 * (N : ℝ))) = η / 2 by
                field_simp [show (N : ℝ) ≠ 0 by positivity]; ring]
      have hlim_abs : Tendsto (fun m : ℕ ↦ |(f 0 * v 0 + rsSum T f v m) -
          (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)|) atTop
          (𝓝 |stieltjesIntegralOn T f v -
            (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)|) :=
        continuous_abs.continuousAt.tendsto.comp (hlim.sub tendsto_const_nhds)
      have hdiff_le : |stieltjesIntegralOn T f v -
          (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)| ≤ η / 2 :=
        le_of_tendsto hlim_abs happrox
      have hst_le := hf_bound f hf_cont hf_unit
      have htri : |v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)| ≤
          |stieltjesIntegralOn T f v| + |stieltjesIntegralOn T f v -
            (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)| := by
        have h1 := abs_sub_le (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)
          (stieltjesIntegralOn T f v) 0
        simp only [sub_zero] at h1
        rw [abs_sub_comm (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)] at h1
        have h2 := (le_abs_self (|v 0| + ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)|)).trans h1
        linarith
      linarith
    have hv0_le : |v 0| ≤ M + η := by
      let w0 : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else T
      have hw0_mono : StrictMono w0 := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [w0]
      have h := hpart_le 1 le_rfl w0 hw0_mono (by simp [w0]) (by simp [w0])
      have hnn : 0 ≤ ∑ j : Fin 1, |v (w0 j.succ) - v (w0 j.castSucc)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hvar_le : eVariationOn v (Set.Icc (0 : ℝ) T) ≤ ENNReal.ofReal (M + η - |v 0|) := by
      refine iSup_le fun p ↦ ?_
      let S : Finset ℝ := insert 0 (insert T ((Finset.range (p.1 + 1)).image p.2.1))
      let L := S.sort (· ≤ ·)
      have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
      have hTS : T ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self T _)
      have h0L : (0 : ℝ) ∈ L := (Finset.mem_sort _).mpr h0S
      have hTL : T ∈ L := (Finset.mem_sort _).mpr hTS
      have hnd : L.Nodup := Finset.sort_nodup _ _
      have hsorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
      have hsorted : L.Pairwise (· < ·) := by
        have h1 := List.pairwise_iff_getElem.mp hsorted_le
        have h2 := List.nodup_iff_injective_getElem.mp hnd
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        refine lt_of_le_of_ne (h1 i j hi hj hij) fun heq ↦ ?_
        have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ := h2 heq
        exact hij.ne (congrArg Fin.val hfin)
      have hlen2 : 2 ≤ L.length := by
        rcases List.mem_iff_getElem.mp h0L with ⟨i0, hi0, hLi0⟩
        rcases List.mem_iff_getElem.mp hTL with ⟨iT, hiT, hLiT⟩
        have hne : i0 ≠ iT := by
          intro heq
          subst heq
          linarith
        omega
      let N := L.length - 1
      have hN1 : 1 ≤ N := by omega
      have hN_len : N + 1 = L.length := by dsimp only [N]; omega
      let w : Fin (N + 1) → ℝ := fun j ↦ L[j.1]'(by omega)
      have hw_mono : StrictMono w := fun a b hab ↦
        (List.pairwise_iff_getElem.mp hsorted) a.1 b.1 (by omega) (by omega) hab
      have hS_bounds : ∀ x ∈ S, 0 ≤ x ∧ x ≤ T := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
        rcases hx with rfl | rfl | ⟨i, _, rfl⟩
        · exact ⟨le_rfl, hT_pos.le⟩
        · exact ⟨hT_pos.le, le_rfl⟩
        · exact p.2.2.2 i
      have hw0 : w 0 = 0 := by
        rcases List.mem_iff_getElem.mp h0L with ⟨i0, hi0, hLi0⟩
        have h0_lt_L : 0 < L.length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hlen2
        have hi0_lt : i0 < N + 1 := hN_len.symm ▸ hi0
        have hw0_S : w 0 ∈ S := (Finset.mem_sort _).mp (List.getElem_mem h0_lt_L)
        have hge : 0 ≤ w 0 := (hS_bounds (w 0) hw0_S).1
        have hle : w 0 ≤ 0 := by
          have h1 : w 0 ≤ w ⟨i0, hi0_lt⟩ := hw_mono.monotone (Fin.zero_le _)
          simpa [w, hLi0] using h1
        exact le_antisymm hle hge
      have hwT : w ⟨N, Nat.lt_succ_self N⟩ = T := by
        rcases List.mem_iff_getElem.mp hTL with ⟨iT, hiT, hLiT⟩
        have hN_lt_L : N < L.length := hN_len ▸ Nat.lt_succ_self N
        have hiT_lt : iT < N + 1 := hN_len.symm ▸ hiT
        have hiT_le_N : iT ≤ N := Nat.lt_succ_iff.mp hiT_lt
        have hwT_S : w ⟨N, Nat.lt_succ_self N⟩ ∈ S :=
          (Finset.mem_sort _).mp (List.getElem_mem hN_lt_L)
        have hle : w ⟨N, Nat.lt_succ_self N⟩ ≤ T := (hS_bounds _ hwT_S).2
        have hge : T ≤ w ⟨N, Nat.lt_succ_self N⟩ := by
          have hiT_le : (⟨iT, hiT_lt⟩ : Fin (N + 1)) ≤ ⟨N, Nat.lt_succ_self N⟩ :=
            Fin.mk_le_mk.mpr hiT_le_N
          have h1 : w ⟨iT, hiT_lt⟩ ≤ w ⟨N, Nat.lt_succ_self N⟩ := hw_mono.monotone hiT_le
          simpa [w, hLiT] using h1
        exact le_antisymm hle hge
      have hex_idx : ∀ i ≤ p.1, ∃ k : Fin (N + 1), w k = p.2.1 i := by
        intro i hi
        have hiS : p.2.1 i ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
        have hiL : p.2.1 i ∈ L := (Finset.mem_sort _).mpr hiS
        rcases List.mem_iff_getElem.mp hiL with ⟨k, hk, hLk⟩
        exact ⟨⟨k, by omega⟩, hLk⟩
      let idx : ℕ → Fin (N + 1) := fun i ↦
        if hi : i ≤ p.1 then Classical.choose (hex_idx i hi) else 0
      have hidx_eq : ∀ i ≤ p.1, w (idx i) = p.2.1 i := fun i hi ↦ by
        simp only [idx, hi, ↓reduceDIte]
        exact Classical.choose_spec (hex_idx i hi)
      have hidx_mono : ∀ i < p.1, idx i ≤ idx (i + 1) := fun i hi ↦ by
        rw [← hw_mono.le_iff_le, hidx_eq i hi.le, hidx_eq (i + 1) hi]
        exact p.2.2.1 (Nat.le_succ i)
      have htele_abs : ∀ (a : Fin (N + 1)) (k : ℕ) (hk : k < N + 1), a.1 ≤ k →
          |v (w ⟨k, hk⟩) - v (w a)| ≤ ∑ j : Fin N,
            if a.1 ≤ j.1 ∧ j.1 < k then |v (w j.succ) - v (w j.castSucc)| else 0 := by
        intro a k
        induction k with
        | zero =>
          intro hk ha0
          have ha_eq : (⟨0, hk⟩ : Fin (N + 1)) = a := Fin.ext (Nat.eq_zero_of_le_zero ha0).symm
          rw [ha_eq, sub_self, abs_zero]
          exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
        | succ k ih =>
          intro hk hak
          rcases eq_or_lt_of_le hak with ha_eq_k | _
          · have ha_eq : (⟨k + 1, hk⟩ : Fin (N + 1)) = a := Fin.ext ha_eq_k.symm
            rw [ha_eq, sub_self, abs_zero]
            exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
          · have hk_lt : k < N + 1 := Nat.lt_of_succ_lt hk
            have hk_N : k < N := Nat.lt_of_succ_lt_succ hk
            have hstep := ih hk_lt (by omega)
            let j₀ : Fin N := ⟨k, hk_N⟩
            have htri : |v (w ⟨k + 1, hk⟩) - v (w a)| ≤
                |v (w j₀.succ) - v (w j₀.castSucc)| + |v (w ⟨k, hk_lt⟩) - v (w a)| := by
              have h1 : v (w ⟨k + 1, hk⟩) - v (w a) =
                  (v (w j₀.succ) - v (w j₀.castSucc)) + (v (w ⟨k, hk_lt⟩) - v (w a)) := by
                have hj1 : j₀.succ = ⟨k + 1, hk⟩ := Fin.ext rfl
                have hj0 : j₀.castSucc = ⟨k, hk_lt⟩ := Fin.ext rfl
                rw [hj1, hj0]; ring
              rw [h1]
              exact abs_add_le _ _
            have hsplit : (∑ j : Fin N, if a.1 ≤ j.1 ∧ j.1 < k + 1 then
                  |v (w j.succ) - v (w j.castSucc)| else 0) =
                (∑ j : Fin N, if a.1 ≤ j.1 ∧ j.1 < k then
                  |v (w j.succ) - v (w j.castSucc)| else 0) +
                |v (w j₀.succ) - v (w j₀.castSucc)| := by
              have hpt : ∀ j : Fin N,
                  (if a.1 ≤ j.1 ∧ j.1 < k + 1 then
                    |v (w j.succ) - v (w j.castSucc)| else 0) =
                  (if a.1 ≤ j.1 ∧ j.1 < k then
                    |v (w j.succ) - v (w j.castSucc)| else 0) +
                  (if j = j₀ then |v (w j₀.succ) - v (w j₀.castSucc)| else 0) := by
                intro j
                have hak_le : a.1 ≤ k := by omega
                by_cases hjj : j = j₀
                · subst hjj
                  have h1 : a.1 ≤ j₀.1 ∧ j₀.1 < k + 1 := ⟨hak_le, Nat.lt_succ_self k⟩
                  have h2 : ¬ (a.1 ≤ j₀.1 ∧ j₀.1 < k) := fun h ↦ lt_irrefl k h.2
                  rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, zero_add]
                · have hne : j.1 ≠ k := fun h ↦ hjj (Fin.ext h)
                  by_cases h1 : a.1 ≤ j.1 ∧ j.1 < k
                  · have h2 : a.1 ≤ j.1 ∧ j.1 < k + 1 := ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩
                    rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right hjj, add_zero]
                  · have h2 : ¬ (a.1 ≤ j.1 ∧ j.1 < k + 1) := fun ⟨ha1, hk1⟩ ↦
                      h1 ⟨ha1, lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1) hne⟩
                    rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right hjj, add_zero]
              simp_rw [hpt, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            linarith
      have hp_sum_le : (∑ i ∈ Finset.range p.1, |v (p.2.1 (i + 1)) - v (p.2.1 i)|) ≤
          ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)| := by
        calc ∑ i ∈ Finset.range p.1, |v (p.2.1 (i + 1)) - v (p.2.1 i)|
            = ∑ i ∈ Finset.range p.1, |v (w (idx (i + 1))) - v (w (idx i))| := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              rw [hidx_eq i hi.le, hidx_eq (i + 1) hi]
          _ ≤ ∑ i ∈ Finset.range p.1, ∑ j : Fin N,
                if (idx i).1 ≤ j.1 ∧ j.1 < (idx (i + 1)).1 then
                  |v (w j.succ) - v (w j.castSucc)| else 0 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              have hle := hidx_mono i hi
              simpa using htele_abs (idx i) (idx (i + 1)).1 (idx (i + 1)).2 hle
          _ = ∑ j : Fin N, ∑ i ∈ Finset.range p.1,
                if (idx i).1 ≤ j.1 ∧ j.1 < (idx (i + 1)).1 then
                  |v (w j.succ) - v (w j.castSucc)| else 0 := Finset.sum_comm
          _ ≤ ∑ j : Fin N, |v (w j.succ) - v (w j.castSucc)| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hex : ∃ i ∈ Finset.range p.1,
                  (idx i).1 ≤ j.1 ∧ j.1 < (idx (i + 1)).1
              · rcases hex with ⟨i₀, hi₀, hij₀⟩
                have huniq : ∀ i ∈ Finset.range p.1, i ≠ i₀ →
                    ¬ ((idx i).1 ≤ j.1 ∧ j.1 < (idx (i + 1)).1) := by
                  intro i hi hne ⟨hlo, hhi⟩
                  have hidx_le : ∀ a b : ℕ, a ≤ b → b ≤ p.1 → (idx a).1 ≤ (idx b).1 := by
                    intro a b hab hbp
                    induction b with
                    | zero => rw [Nat.le_zero.mp hab]
                    | succ b ih =>
                      rcases eq_or_lt_of_le hab with rfl | hlt
                      · exact le_rfl
                      · exact (ih (by omega) (by omega)).trans (hidx_mono b (by omega))
                  rw [Finset.mem_range] at hi hi₀
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have : (idx (i + 1)).1 ≤ (idx i₀).1 := hidx_le (i + 1) i₀ hlt hi₀.le
                    omega
                  · have : (idx (i₀ + 1)).1 ≤ (idx i).1 := hidx_le (i₀ + 1) i hgt hi.le
                    omega
                rw [Finset.sum_eq_single i₀]
                · simp [hij₀]
                · intro i hi hne; simp [huniq i hi hne]
                · intro h; exact absurd hi₀ h
              · push Not at hex
                have h0 : (∑ i ∈ Finset.range p.1,
                    if (idx i).1 ≤ j.1 ∧ j.1 < (idx (i + 1)).1 then
                      |v (w j.succ) - v (w j.castSucc)| else 0) = 0 :=
                  Finset.sum_eq_zero fun i hi ↦
                    ite_eq_right fun ⟨h1, h2⟩ ↦ Nat.not_le.mpr h2 (hex i hi h1)
                rw [h0]
                exact abs_nonneg _
      have hp_real : ∑ i ∈ Finset.range p.1, |v (p.2.1 (i + 1)) - v (p.2.1 i)| ≤
          M + η - |v 0| := by
        linarith [hpart_le N hN1 w hw_mono hw0 hwT]
      have hcast : (∑ i ∈ Finset.range p.1, edist (v (p.2.1 (i + 1))) (v (p.2.1 i))) =
          ENNReal.ofReal (∑ i ∈ Finset.range p.1, |v (p.2.1 (i + 1)) - v (p.2.1 i)|) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [edist_dist, Real.dist_eq]
      rw [hcast]
      exact ENNReal.ofReal_le_ofReal hp_real
    have htv_le : totalVariationOn T v ≤ ENNReal.ofReal (M + η) := by
      rw [totalVariationOn_def]
      calc ENNReal.ofReal |v 0| + eVariationOn v (Set.Icc (0 : ℝ) T)
          ≤ ENNReal.ofReal |v 0| + ENNReal.ofReal (M + η - |v 0|) := add_le_add le_rfl hvar_le
        _ = ENNReal.ofReal (|v 0| + (M + η - |v 0|)) :=
            (ENNReal.ofReal_add (abs_nonneg _) (sub_nonneg.mpr hv0_le)).symm
        _ = ENNReal.ofReal (M + η) := by ring_nf
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) htv_le

end DualBVEstimate

end Papers.arxiv_2609_33841
