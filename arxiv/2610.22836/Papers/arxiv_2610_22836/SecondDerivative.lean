module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.ExponentialSum.KusminLandau

/-!
# Uniform $C^2$ Second-Derivative Exponential Sum Bound

This module establishes the uniform Graham--Kolesnik second-derivative exponential sum bound used
in the Weyl--van der Corput differencing proof of Lemma 3.3 in Bo Tan, Zhen Zhang, and Qing-Long
Zhou, *Metric Poissonian Pair Correlation Property Part 1: The Case $n + \log n$*
(`arXiv:2610.22836v2`).

Starting from the discrete Kusmin--Landau inequality
(`CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau`), we prove:

- **General $C^2$ second-derivative bound**
  (`Papers.arxiv_2610_22836.norm_sum_stdExp_second_deriv_Ioo_le`, Graham--Kolesnik Theorem 2.2):
  for any $C^2$ phase $f$ on $[u + 1, u + M]$ satisfying $\mu \le |f''(x)| \le A_0 \mu$ on
  $(u + 1, u + M)$ with $A_0 \ge 1$ and $\mu > 0$,
  $$\left|\sum_{m=1}^M e(f(u + m))\right| \le (9 A_0 + 32)\bigl(M \mu^{1/2} + \mu^{-1/2}\bigr).$$

## Main declarations

- `Papers.arxiv_2610_22836.norm_sum_stdExp_second_deriv_Ioo_le`: explicit-constant $C^2$
  second-derivative exponential sum bound uniform in location and length.

## Source correspondence

- Subsection 3.3, Graham--Kolesnik second-derivative input
  (`n+logn.tex`, lines 912--918):
  `Papers.arxiv_2610_22836.norm_sum_stdExp_second_deriv_Ioo_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22836

/-! ### General $C^2$ second-derivative bound -/

section SecondDerivative

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |f x| ∧ |f x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ f x ∧ f x ≤ U) ∨
      (∀ x ∈ Set.Ioo a b, -U ≤ f x ∧ f x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1; rw [hz, abs_zero] at hlo; linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hlt0 : f x < 0 := by
      by_contra! hge0
      have hgt0 : 0 < f x := lt_of_le_of_ne hge0 (hne x hx).symm
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rw [abs_of_neg hlt0] at hb; exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hgt0 : 0 < f x := by
      by_contra! hle0
      have hlt0 : f x < 0 := lt_of_le_of_ne hle0 (hne x hx)
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rwa [abs_of_pos hgt0] at hb

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma continuousOn_iteratedDeriv_two_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 2 f (Set.Icc a b)) :
    ContinuousOn (iteratedDeriv 2 f) (Set.Ioo a b) := by
  rw [iteratedDeriv_two_eq_deriv_deriv]; intro x hx
  have hf1 : ContDiffAt ℝ 1 (deriv f) x :=
    ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (by norm_num)
  exact (ContDiffAt.derivWithin (m := (0 : ℕ)) hf1 (by norm_num)).continuousAt.continuousWithinAt

private lemma exists_iteratedDeriv_two_eq_second_diff {u : ℤ} {M m : ℕ} {f : ℝ → ℝ}
    (hm : m ∈ Finset.Ico 1 (M - 1))
    (hcd : ContDiffOn ℝ 2 f (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)))) :
    ∃ c ∈ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
      (f ((u : ℝ) + ((m + 2 : ℕ) : ℝ)) - f ((u : ℝ) + ((m + 1 : ℕ) : ℝ))) -
        (f ((u : ℝ) + ((m + 1 : ℕ) : ℝ)) - f ((u : ℝ) + (m : ℝ))) =
          iteratedDeriv 2 f c := by
  rw [Finset.mem_Ico] at hm
  set a : ℝ := (u : ℝ) + 1; set b : ℝ := (u : ℝ) + (M : ℝ); set x₀ : ℝ := (u : ℝ) + (m : ℝ)
  have hcd_at : ∀ x ∈ Set.Ioo a b, ContDiffAt ℝ 2 f x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_f : ContinuousOn f (Set.Icc a b) := hcd.continuousOn
  have hx₀_ge : a ≤ x₀ := by dsimp [a, x₀]; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm.1]
  have hx₀_add2_le : x₀ + 2 ≤ b := by
    dsimp [b, x₀]; linarith [show (m : ℝ) + 2 ≤ M by exact_mod_cast (show m + 2 ≤ M by omega)]
  have hh_cont : ContinuousOn (fun t ↦ f (t + 1) - f t) (Set.Icc x₀ (x₀ + 1)) :=
    (hcont_f.comp (f := fun t : ℝ ↦ t + 1) (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩).sub
      (hcont_f.mono (Set.Icc_subset_Icc hx₀_ge (by linarith)))
  have hh_deriv : ∀ t ∈ Set.Ioo x₀ (x₀ + 1),
      HasDerivAt (fun x ↦ f (x + 1) - f x) (deriv f (t + 1) - deriv f t) t := fun t ht ↦ by
    have ht0 : t ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht1 : t + 1 ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ((((hcd_at (t + 1) ht1).differentiableAt (by norm_num)).hasDerivAt).comp t
      ((hasDerivAt_id t).add_const 1)).sub
        (((hcd_at t ht0).differentiableAt (by norm_num)).hasDerivAt) |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f (x + 1) - f x)
    (fun t ↦ deriv f (t + 1) - deriv f t) (by linarith : x₀ < x₀ + 1) hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo a b :=
    fun y hy ↦ ⟨by linarith [hξ.1, hy.1], by linarith [hξ.2, hy.2]⟩
  obtain ⟨c, hc, hslope2⟩ := exists_deriv_eq_slope (deriv f) (by linarith : ξ < ξ + 1)
    (fun x hx ↦ ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub hx))
      (by norm_num)).continuousAt).continuousWithinAt)
    (fun x hx ↦ ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub ⟨hx.1.le, hx.2.le⟩))
      (by norm_num)).differentiableAt one_ne_zero).differentiableWithinAt)
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [iteratedDeriv_two_eq_deriv_deriv,
    show (u : ℝ) + ((m + 1 : ℕ) : ℝ) = x₀ + 1 by dsimp [x₀]; push_cast; ring,
    show (u : ℝ) + ((m + 2 : ℕ) : ℝ) = x₀ + 1 + 1 by dsimp [x₀]; push_cast; ring]
  rw [show x₀ + 1 - x₀ = 1 by ring, div_one] at hslope1
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hslope2
  linarith

private lemma norm_sum_Ico_partition_le {M : ℕ} {φ : ℕ → ℝ} {k₀ k₁ : ℤ} {mu θ : ℝ}
    (hmu : 0 < mu) (hθ_pos : 0 < θ) (hθ_quarter : θ ≤ 1 / 4)
    (hmono_lo : ∀ n₁ ∈ Finset.Ico 1 M, ∀ n₂ ∈ Finset.Ico 1 M,
      n₁ ≤ n₂ → (φ (n₁ + 1) - φ n₁) + ((n₂ - n₁ : ℕ) : ℝ) * mu ≤ φ (n₂ + 1) - φ n₂)
    (hk_range : ∀ n ∈ Finset.Ico 1 M,
      (k₀ : ℝ) ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ (k₁ : ℝ)) :
    ‖∑ n ∈ Finset.Ico 1 M, CircleMethod.stdExp (φ n)‖ ≤
      ((Finset.Icc k₀ k₁).card : ℝ) * (2 * θ / mu + 2 + 1 / θ) := by
  set Δ : ℕ → ℝ := fun n ↦ φ (n + 1) - φ n
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico 1 M).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico 1 M).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : ∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂') := fun k₁' k₂' ↦ by
    rw [Finset.disjoint_left]; intro n hnB hnG
    simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have : (k₁' : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hnB.2.2, hnG.2.1]
    · have : (k₂' : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast hge
      linarith [hnB.2.1, hnG.2.2]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := fun a _ b _ hab ↦ by
    change Disjoint (Bset a) (Bset b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Bset, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · linarith [show (a : ℝ) + 1 ≤ b by exact_mod_cast hlt, hna.2.2, hnb.2.1, hθ_quarter]
    · linarith [show (b : ℝ) + 1 ≤ a by exact_mod_cast hgt, hna.2.1, hnb.2.2, hθ_quarter]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := fun a _ b _ hab ↦ by
    change Disjoint (Gopen a) (Gopen b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Gopen, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · linarith [show (a : ℝ) + 1 ≤ b by exact_mod_cast hlt, hna.2.2, hnb.2.1, hθ_pos]
    · linarith [show (b : ℝ) + 1 ≤ a by exact_mod_cast hgt, hna.2.1, hnb.2.2, hθ_pos]
  have hpart : Finset.Ico 1 M = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · obtain ⟨hlo, hhi⟩ := hk_range n hn
      set m : ℤ := ⌊Δ n⌋
      have hm_le : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
      have hm_gt : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
      have hm_k₀ : k₀ ≤ m := by
        by_contra! hlt
        have : (m : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        linarith
      have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
      by_cases hleft : Δ n ≤ (m : ℝ) + θ
      · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
      · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
        · have hm1_k₁ : m + 1 ≤ k₁ := by
            by_contra! hgt
            have : (m : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by exact_mod_cast hgt
            linarith [hθ_quarter]
          exact Or.inl ⟨m + 1, ⟨by omega, hm1_k₁⟩, hn,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
    · rintro (⟨k, _, hn, _⟩ | ⟨k, _, hn, _⟩) <;> exact hn
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / mu + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne
      set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne
      have hv_mem := Finset.max'_mem (Bset k) hne
      have huv : u ≤ v := Finset.min'_le (Bset k) _ hv_mem
      have hsub : Bset k ⊆ Finset.Icc u v := fun n hn ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 : (Bset k).card ≤ v + 1 - u :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        exact_mod_cast h1.trans_eq (by omega)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := hmono_lo u hu_mem.1 v hv_mem.1 huv
      have hdiv : ((v - u : ℕ) : ℝ) ≤ 2 * θ / mu :=
        (le_div_iff₀ hmu).mpr (by dsimp [Δ] at hu_mem hv_mem; linarith [hu_mem.2.1, hv_mem.2.2])
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, CircleMethod.stdExp (φ n)‖ ≤ 1 + 1 / θ := fun k _ ↦ by
    have hmono_Δ : ∀ n₁ ∈ Finset.Ico 1 M, ∀ n₂ ∈ Finset.Ico 1 M,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      have h := hmono_lo n₁ hn₁ n₂ hn₂ hle
      dsimp [Δ]; linarith [show (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * mu by positivity]
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let u := u₀ - 1; let v := (Gopen k).max' hne
      have hu₀_mem : u₀ ∈ Gopen k := Finset.min'_mem (Gopen k) hne
      have hv_mem : v ∈ Gopen k := Finset.max'_mem (Gopen k) hne
      have hu₀_Ico : 1 ≤ u₀ ∧ u₀ < M := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
      have hv_Ico : 1 ≤ v ∧ v < M := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
      have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
      have hG_eq : Gopen k = Finset.Ioc u v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_Ico : n ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hn_Ico,
          lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
          lt_of_le_of_lt (hmono_Δ n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_bd.2⟩
      rw [hG_eq]
      refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half
        (fun n hn ↦ ?_) (Or.inl ?_)
      · rw [Finset.mem_Ico] at hn
        have hn_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        exact ⟨hn_bd.1.le, hn_bd.2.le⟩
      · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
        exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  have hdisj_union : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; intro k₂' _; exact hdisj_BG k₁' k₂'
  rw [hpart, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, CircleMethod.stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (2 * θ / mu + 1) :=
    calc ‖∑ k ∈ Ks, ∑ n ∈ Bset k, CircleMethod.stdExp (φ n)‖
        ≤ ∑ k ∈ Ks, ((Bset k).card : ℝ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans_eq (by simp))
      _ ≤ ∑ _k ∈ Ks, (2 * θ / mu + 1) := Finset.sum_le_sum hB_card
      _ = (Ks.card : ℝ) * (2 * θ / mu + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, CircleMethod.stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 + 1 / θ) :=
    calc ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, CircleMethod.stdExp (φ n)‖
        ≤ ∑ _k ∈ Ks, (1 + 1 / θ) := (norm_sum_le _ _).trans (Finset.sum_le_sum hG_sum)
      _ = (Ks.card : ℝ) * (1 + 1 / θ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have htri := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, CircleMethod.stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, CircleMethod.stdExp (φ n))
  linarith [show (Ks.card : ℝ) * (2 * θ / mu + 1) + (Ks.card : ℝ) * (1 + 1 / θ) =
    (Ks.card : ℝ) * (2 * θ / mu + 2 + 1 / θ) by ring]

private lemma norm_sum_Ioc_zero_stdExp_inc_second_diff {M : ℕ} {φ : ℕ → ℝ} {mu U2 : ℝ}
    (hM : 3 ≤ M) (hmu : 0 < mu) (hU2_lt : U2 < Real.sqrt mu)
    (hstep_lo : ∀ n ∈ Finset.Ico 1 (M - 1),
      mu ≤ (φ (n + 2) - φ (n + 1)) - (φ (n + 1) - φ n))
    (hstep_hi : ∀ n ∈ Finset.Ico 1 (M - 1),
      (φ (n + 2) - φ (n + 1)) - (φ (n + 1) - φ n) ≤ U2) :
    ‖∑ n ∈ Finset.Ioc 0 M, CircleMethod.stdExp (φ n)‖ ≤
      9 * (M : ℝ) * U2 / Real.sqrt mu + 28 / Real.sqrt mu := by
  set Δ : ℕ → ℝ := fun n ↦ φ (n + 1) - φ n
  have hsqrt_pos : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
  set θ : ℝ := min (1 / 4) (Real.sqrt mu / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt mu := by linarith [min_le_right (1 / 4) (Real.sqrt mu / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt mu := by
    rcases le_total (1 / 4) (Real.sqrt mu / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      linarith [show (0 : ℝ) ≤ 2 / Real.sqrt mu by positivity]
    · rw [show θ = Real.sqrt mu / 2 from min_eq_right hle,
        show 1 / (Real.sqrt mu / 2) = 2 / Real.sqrt mu by field_simp [hsqrt_pos.ne']]
      linarith
  have hmono_diff : ∀ (d n₁ : ℕ), 1 ≤ n₁ → n₁ + d < M →
      Δ n₁ + (d : ℝ) * mu ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := by
    intro d; induction d with
    | zero => intro n₁ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂
      obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hmem : n₁ + r ∈ Finset.Ico 1 (M - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlo : mu ≤ Δ (n₁ + r + 1) - Δ (n₁ + r) := hstep_lo (n₁ + r) hmem
      have hhi : Δ (n₁ + r + 1) - Δ (n₁ + r) ≤ U2 := hstep_hi (n₁ + r) hmem
      rw [← Nat.add_assoc]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico 1 M, ∀ n₂ ∈ Finset.Ico 1 M,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * mu ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hmu_le_U2 : mu ≤ U2 := by
    have hmem : 1 ∈ Finset.Ico 1 (M - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo 1 hmem, hstep_hi 1 hmem]
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt mu := by
    refine (one_le_div hsqrt_pos).mpr (lt_of_mul_lt_mul_right ?_ hsqrt_pos.le).le
    rw [Real.mul_self_sqrt hmu.le, one_mul]; exact hmu_le_U2.trans_lt hU2_lt
  set k₀ : ℤ := ⌊Δ 1⌋
  set k₁ : ℤ := ⌊Δ (M - 1)⌋ + 1
  have h1_mem : 1 ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hM_mem : M - 1 ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hk_range : ∀ n ∈ Finset.Ico 1 M, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair 1 h1_mem n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (M - 1) hM_mem (by omega)).1
    exact ⟨(Int.floor_le (Δ 1)).trans
        (by linarith [show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * mu by positivity]),
      (by linarith [show (0 : ℝ) ≤ ((M - 1 - n : ℕ) : ℝ) * mu by positivity] :
          Δ n ≤ Δ (M - 1)).trans
        (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (M - 1))])⟩
  have hk₀_le_k₁ : k₀ ≤ k₁ := by exact_mod_cast (hk_range 1 h1_mem).1.trans (hk_range 1 h1_mem).2
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ (M : ℝ) * U2 + 2 := by
    have hdiff := (hmono_pair 1 h1_mem (M - 1) hM_mem (by omega)).2
    have hlen : ((M - 1 - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show M - 1 - 1 ≤ M by omega)
    have hk0_gt : Δ 1 - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (M - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (M - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hmu hmu_le_U2]
  have hKs_card : ((Finset.Icc k₀ k₁).card : ℝ) ≤ (M : ℝ) * U2 + 3 := by
    rw [Int.card_Icc k₀ k₁, show (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)]
    push_cast at hk_span ⊢; linarith
  have hpart := norm_sum_Ico_partition_le hmu hθ_pos hθ_quarter
    (fun n₁ hn₁ n₂ hn₂ hle ↦ (hmono_pair n₁ hn₁ n₂ hn₂ hle).1) hk_range
  have h2θ_mu : 2 * θ / mu ≤ 1 / Real.sqrt mu := by
    rw [div_le_div_iff₀ hmu hsqrt_pos, one_mul, show 2 * θ * Real.sqrt mu ≤ mu ↔
      2 * θ * Real.sqrt mu ≤ Real.sqrt mu * Real.sqrt mu by rw [Real.mul_self_sqrt hmu.le]]
    exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
  have hfactor_le : 2 * θ / mu + 2 + 1 / θ ≤ 9 / Real.sqrt mu := by
    have h6 : 6 ≤ 6 / Real.sqrt mu := by
      rw [show 6 / Real.sqrt mu = 6 * (1 / Real.sqrt mu) by ring]
      exact le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
    linarith [show 1 / Real.sqrt mu + 6 / Real.sqrt mu + 2 / Real.sqrt mu =
      9 / Real.sqrt mu by ring]
  rw [show Finset.Ioc 0 M = insert M (Finset.Ico 1 M) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have htri := norm_add_le (CircleMethod.stdExp (φ M))
    (∑ n ∈ Finset.Ico 1 M, CircleMethod.stdExp (φ n))
  rw [CircleMethod.norm_stdExp] at htri
  have hm1 := mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg (Finset.Icc k₀ k₁).card)
  have hm2 := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt mu)
  linarith [hone_le_inv_sqrt,
    show ((M : ℝ) * U2 + 3) * (9 / Real.sqrt mu) =
      9 * (M : ℝ) * U2 / Real.sqrt mu + 27 / Real.sqrt mu by ring,
    show 1 / Real.sqrt mu + 27 / Real.sqrt mu = 28 / Real.sqrt mu by ring]

/-- **Uniform $C^2$ second-derivative exponential sum bound**: if
$A_0 \ge 1$, $u \in \mathbb{Z}$, $M \ge 1$, $\mu > 0$, and $f : \mathbb{R} \to \mathbb{R}$ is $C^2$
on $[u + 1, u + M]$ with $\mu \le |f''(x)| \le A_0 \mu$ for all $x \in (u + 1, u + M)$, then
$$\left|\sum_{m=1}^M e(f(u + m))\right| \le (9 A_0 + 32)\bigl(M \mu^{1/2} + \mu^{-1/2}\bigr).$$ -/
theorem norm_sum_stdExp_second_deriv_Ioo_le {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (u : ℤ) {M : ℕ}
    (hM : 1 ≤ M) {mu : ℝ} (hmu : 0 < mu) {f : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 2 f (Set.Icc ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ))))
    (hd2 : ∀ x ∈ Set.Ioo ((u : ℝ) + 1) ((u : ℝ) + (M : ℝ)),
      mu ≤ |iteratedDeriv 2 f x| ∧ |iteratedDeriv 2 f x| ≤ A₀ * mu) :
    ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (f ((u : ℝ) + (m : ℝ)))‖ ≤
      (9 * A₀ + 32) * ((M : ℝ) * mu ^ (1 / 2 : ℝ) + mu ^ (-(1 / 2 : ℝ))) := by
  have hsqrt_pos : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
  have hsqrt_eq : Real.sqrt mu = mu ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow mu
  have hinv_sqrt_eq : 1 / Real.sqrt mu = mu ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, hsqrt_eq, ← Real.rpow_neg hmu.le]
  have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hsum_ge_one : 1 ≤ (M : ℝ) * mu ^ (1 / 2 : ℝ) + mu ^ (-(1 / 2 : ℝ)) := by
    rcases le_or_gt 1 (mu ^ (1 / 2 : ℝ)) with h1 | h1
    · have : 1 ≤ (M : ℝ) * mu ^ (1 / 2 : ℝ) := one_le_mul_of_one_le_of_one_le hM_ge1 h1
      linarith [Real.rpow_nonneg hmu.le (-(1 / 2 : ℝ))]
    · rw [← hinv_sqrt_eq, hsqrt_eq]
      have : 1 ≤ 1 / mu ^ (1 / 2 : ℝ) := (one_le_div (Real.rpow_pos_of_pos hmu _)).mpr h1.le
      linarith [show (0 : ℝ) ≤ (M : ℝ) * mu ^ (1 / 2 : ℝ) by positivity]
  have htriv : ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (f ((u : ℝ) + (m : ℝ)))‖ ≤ M := by
    calc ‖∑ m ∈ Finset.Icc 1 M, CircleMethod.stdExp (f ((u : ℝ) + (m : ℝ)))‖
        ≤ ((Finset.Icc 1 M).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
      _ = M := by rw [Nat.card_Icc]; exact_mod_cast (show M + 1 - 1 = M by omega)
  by_cases hM3 : M ≤ 3
  · have hM_le3 : (M : ℝ) ≤ 3 := by exact_mod_cast hM3
    exact htriv.trans (hM_le3.trans (by nlinarith))
  push Not at hM3
  by_cases hmu_big : Real.sqrt mu ≤ A₀ * mu
  · have hone_le : 1 ≤ A₀ * mu ^ (1 / 2 : ℝ) := by
      rw [← hsqrt_eq]
      refine le_of_mul_le_mul_left ?_ hsqrt_pos
      calc Real.sqrt mu * 1 = Real.sqrt mu := mul_one _
        _ ≤ A₀ * (Real.sqrt mu * Real.sqrt mu) := by rwa [Real.mul_self_sqrt hmu.le]
        _ = Real.sqrt mu * (A₀ * Real.sqrt mu) := by ring
    have hM_bound : (M : ℝ) ≤ A₀ * ((M : ℝ) * mu ^ (1 / 2 : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hone_le (Nat.cast_nonneg M)]
    refine htriv.trans (hM_bound.trans ?_)
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) * mu ^ (1 / 2 : ℝ) by positivity,
      Real.rpow_nonneg hmu.le (-(1 / 2 : ℝ))]
  push Not at hmu_big
  have hab : (u : ℝ) + 1 < (u : ℝ) + (M : ℝ) := by
    linarith [show (1 : ℝ) < M by exact_mod_cast (show 1 < M by omega)]
  have hsign := const_sign_of_continuousOn_Ioo hab hmu (continuousOn_iteratedDeriv_two_Ioo hcd) hd2
  have hIcc_eq : Finset.Icc 1 M = Finset.Ioc 0 M := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc_eq]
  have hkl : ‖∑ m ∈ Finset.Ioc 0 M, CircleMethod.stdExp (f ((u : ℝ) + (m : ℝ)))‖ ≤
      9 * (M : ℝ) * (A₀ * mu) / Real.sqrt mu + 28 / Real.sqrt mu := by
    rcases hsign with hpos | hneg
    · refine norm_sum_Ioc_zero_stdExp_inc_second_diff (by omega) hmu hmu_big
        (fun m hm ↦ ?_) (fun m hm ↦ ?_)
      · obtain ⟨c, hc, heq⟩ := exists_iteratedDeriv_two_eq_second_diff hm hcd
        rw [heq]; exact (hpos c hc).1
      · obtain ⟨c, hc, heq⟩ := exists_iteratedDeriv_two_eq_second_diff hm hcd
        rw [heq]; exact (hpos c hc).2
    · rw [show ‖∑ m ∈ Finset.Ioc 0 M, CircleMethod.stdExp (f ((u : ℝ) + (m : ℝ)))‖ =
          ‖∑ m ∈ Finset.Ioc 0 M, CircleMethod.stdExp (-f ((u : ℝ) + (m : ℝ)))‖ by
        rw [← norm_star, star_sum]; congr 1
        exact Finset.sum_congr rfl fun m _ ↦ CircleMethod.star_stdExp _]
      refine norm_sum_Ioc_zero_stdExp_inc_second_diff (φ := fun m ↦ -f ((u : ℝ) + (m : ℝ)))
        (by omega) hmu hmu_big (fun m hm ↦ ?_) (fun m hm ↦ ?_)
      · obtain ⟨c, hc, heq⟩ := exists_iteratedDeriv_two_eq_second_diff hm hcd
        linarith [(hneg c hc).2]
      · obtain ⟨c, hc, heq⟩ := exists_iteratedDeriv_two_eq_second_diff hm hcd
        linarith [(hneg c hc).1]
  have hmu_div : mu / Real.sqrt mu = mu ^ (1 / 2 : ℝ) := by
    rw [← hsqrt_eq]
    exact (congrArg (· / Real.sqrt mu) (Real.mul_self_sqrt hmu.le).symm).trans
      (mul_div_cancel_right₀ _ hsqrt_pos.ne')
  rw [show 9 * (M : ℝ) * (A₀ * mu) / Real.sqrt mu + 28 / Real.sqrt mu =
      9 * A₀ * ((M : ℝ) * (mu / Real.sqrt mu)) + 28 * (1 / Real.sqrt mu) by ring,
    hmu_div, hinv_sqrt_eq] at hkl
  refine hkl.trans ?_; nlinarith [show (0 : ℝ) ≤ (M : ℝ) * mu ^ (1 / 2 : ℝ) by positivity,
    Real.rpow_nonneg hmu.le (-(1 / 2 : ℝ))]

end SecondDerivative

end Papers.arxiv_2610_22836
